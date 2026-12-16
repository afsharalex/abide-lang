//! QA script runner — executes `.qa` scripts against loaded specs.

#![allow(clippy::items_after_test_module)]

use std::path::{Path, PathBuf};

use crate::ir;
use crate::loader;
use abide_ir::ir::types::{
    IRAssumptionSet, IRExpr, IRStoreDecl, IRType, IRVerify, IRVerifySystem, LitVal,
};
use abide_syntax::diagnostic::Diagnostic;
use abide_verify::verify::{
    explore_verify_state_space, verify_all, ExplicitStateSpace, VerifyConfig,
};

use super::artifacts::{ArtifactStore, SimulationArtifact, StateSpaceArtifact};
use super::ast::{QAStatement, Query, SimulationRequest, StateSpaceRequest};
use super::exec::{self, QueryResult, Verb};
use super::extract;
use super::fmt;
use super::model::FlowModel;
use super::parse;

/// Result of running a QA script.
pub struct QARunResult {
    /// Number of assertions that passed.
    pub passed: usize,
    /// Number of assertions that failed.
    pub failed: usize,
    /// Total statements executed (excluding load).
    pub executed: usize,
    /// Output lines for display.
    pub output: Vec<String>,
    /// Structured diagnostics for hosts such as the CLI and LSP.
    pub diagnostics: Vec<Diagnostic>,
}

/// Pluggable hooks for the runner to defer expensive work to a host.
///
/// `simulate` is unimplemented by default — embeddings that need the
/// simulator (e.g. the CLI binary) override it. `explore_state_space`
/// has a working in-tree default backed by the verifier, but hosts can
/// override it to inject custom bounds or instrumentation.
pub trait RunnerHooks {
    /// Run one seeded forward simulation and produce a
    /// [`SimulationArtifact`]. Default implementation refuses.
    fn simulate(
        &mut self,
        _ir_program: &ir::types::IRProgram,
        _request: &SimulationRequest,
    ) -> Result<SimulationArtifact, String> {
        Err("simulation is not available in this QA runner".to_owned())
    }

    /// Build a bounded composite state-space artifact. The default
    /// implementation calls into the verifier's explicit-state backend.
    fn explore_state_space(
        &mut self,
        ir_program: &ir::types::IRProgram,
        request: &StateSpaceRequest,
    ) -> Result<StateSpaceArtifact, String> {
        explore_state_space(ir_program, request)
    }
}

#[derive(Default)]
struct NoopRunnerHooks;

impl RunnerHooks for NoopRunnerHooks {}

/// Run a `.qa` script file.
///
/// If `spec_dir` is provided, it's loaded before the script's `load` statements.
/// Returns the run result with pass/fail counts and output.
pub fn run_qa_script(script_path: &Path, spec_dir: Option<&Path>, json_mode: bool) -> QARunResult {
    let mut hooks = NoopRunnerHooks;
    run_qa_script_with_hooks(script_path, spec_dir, json_mode, &mut hooks)
}

pub fn run_qa_source(
    script_path: &Path,
    script_content: &str,
    spec_dir: Option<&Path>,
    json_mode: bool,
) -> QARunResult {
    let mut hooks = NoopRunnerHooks;
    run_qa_source_with_hooks(script_path, script_content, spec_dir, json_mode, &mut hooks)
}

pub fn run_qa_script_with_hooks<H: RunnerHooks>(
    script_path: &Path,
    spec_dir: Option<&Path>,
    json_mode: bool,
    hooks: &mut H,
) -> QARunResult {
    let script_content = match std::fs::read_to_string(script_path) {
        Ok(s) => s,
        Err(e) => {
            return QARunResult {
                passed: 0,
                failed: 0,
                executed: 0,
                output: vec![message(
                    json_mode,
                    "load",
                    "error",
                    format!("error: cannot read {}: {e}", script_path.display()),
                )],
                diagnostics: Vec::new(),
            };
        }
    };

    run_qa_source_with_hooks(script_path, &script_content, spec_dir, json_mode, hooks)
}

// Query results already have a structured schema. Other runner events must
// also occupy a single JSON line, even for multiline diagnostics and views.
fn message(json: bool, verb: &str, status: &str, text: String) -> String {
    if json {
        serde_json::json!({"verb":verb,"status":status,"message":text}).to_string()
    } else {
        text
    }
}

fn storage_notice(json: bool, count: usize) -> String {
    if json {
        serde_json::json!({"verb":"artifact","status":"stored","count":count}).to_string()
    } else {
        format!("stored {count} artifact(s)")
    }
}

fn overlay_failure(
    json: bool,
    stage: &str,
    error: impl std::fmt::Display,
    cleared: usize,
) -> String {
    if json {
        serde_json::json!({"verb":"abide","status":"error","stage":stage,
            "message":error.to_string(),"invalidated":cleared})
        .to_string()
    } else if stage == "rebuild" {
        format!("  ERROR: {error}")
    } else {
        format!("  ERROR: abide block {stage} error: {error}")
    }
}

pub fn run_qa_source_with_hooks<H: RunnerHooks>(
    script_path: &Path,
    script_content: &str,
    spec_dir: Option<&Path>,
    json_mode: bool,
    hooks: &mut H,
) -> QARunResult {
    let statements = match parse::parse_qa(script_content) {
        Ok(stmts) => stmts,
        Err(e) => {
            let diagnostic = e.to_diagnostic().in_file(script_path.display().to_string());
            return QARunResult {
                passed: 0,
                failed: 0,
                executed: 0,
                output: vec![message(
                    json_mode,
                    "parse",
                    "error",
                    format!("error: {}: {e}", script_path.display()),
                )],
                diagnostics: vec![diagnostic],
            };
        }
    };

    // Collect all load paths, then load specs
    let mut load_paths: Vec<PathBuf> = Vec::new();
    let script_dir = script_path.parent().unwrap_or(Path::new("."));

    // Pre-load from -f flag if provided
    if let Some(dir) = spec_dir {
        if dir.is_file() {
            load_paths.push(dir.to_owned());
        } else {
            collect_abide_files(dir, &mut load_paths);
        }
    }

    // Process load statements first
    for stmt in &statements {
        if let QAStatement::Load(path_str) = stmt {
            let load_path = resolve_load_path(script_dir, path_str);
            if load_path.is_dir() {
                collect_abide_files(&load_path, &mut load_paths);
            } else {
                load_paths.push(load_path);
            }
        }
    }

    // Load and elaborate all specs
    let (mut base_env, mut model) = match load_and_build_model(&load_paths) {
        Ok(pair) => pair,
        Err(errors) => {
            return QARunResult {
                passed: 0,
                failed: 0,
                executed: 0,
                output: errors
                    .into_iter()
                    .map(|e| message(json_mode, "load", "error", e))
                    .collect(),
                diagnostics: Vec::new(),
            };
        }
    };

    // Execute non-load statements
    let mut passed = 0;
    let mut failed = 0;
    let mut executed = 0;
    let mut output = Vec::new();
    let mut artifacts = ArtifactStore::default();

    for stmt in &statements {
        if matches!(stmt, QAStatement::Load(_)) {
            continue;
        }

        // Handle abide blocks: parse, merge into base env overlay, rebuild model
        if let QAStatement::AbideBlock(code) = stmt {
            match crate::parse::parse_string_recovering(code) {
                Ok(parsed) => {
                    if !parsed.errors.is_empty() {
                        for err in &parsed.errors {
                            output.push(overlay_failure(json_mode, "parse", err, 0));
                        }
                        failed += 1;
                        continue;
                    }
                    let overlay = crate::elab::collect::collect(&parsed.program);
                    merge_env_overlay(&mut base_env, &overlay);
                    let cleared = artifacts.invalidate();
                    // Rebuild model from merged env
                    match rebuild_model(&base_env) {
                        Ok(new_model) => {
                            model = new_model;
                            if json_mode {
                                output.push(serde_json::json!({"verb":"abide","status":"ok","invalidated":cleared}).to_string());
                            } else {
                                output.push("  OK: abide block applied (in-memory)".to_owned());
                                if cleared > 0 {
                                    output.push(format!(
                                    "  OK: invalidated {cleared} stored artifacts after model change"
                                ));
                                }
                            }
                        }
                        Err(errors) => {
                            for e in &errors {
                                output.push(overlay_failure(json_mode, "rebuild", e, cleared));
                            }
                            failed += 1;
                        }
                    }
                }
                Err(errors) => {
                    for err in errors {
                        output.push(overlay_failure(json_mode, "lex", err, 0));
                    }
                    failed += 1;
                }
            }
            continue;
        }
        if matches!(stmt, QAStatement::Verify) {
            executed += 1;
            match rebuild_ir_program(&base_env) {
                Ok(ir_program) => {
                    let results = verify_all(&ir_program, &VerifyConfig::default());
                    let stored = artifacts.record_verify_results(&results);
                    for result in &results {
                        output.push(message(json_mode, "verify", "result", result.to_string()));
                    }
                    output.push(storage_notice(json_mode, stored));
                }
                Err(errors) => {
                    failed += 1;
                    for e in errors {
                        output.push(message(
                            json_mode,
                            "verify",
                            "error",
                            format!("  ERROR: {e}"),
                        ));
                    }
                }
            }
            continue;
        }
        if let QAStatement::Simulate(request) = stmt {
            executed += 1;
            match rebuild_ir_program(&base_env) {
                Ok(ir_program) => match hooks.simulate(&ir_program, request) {
                    Ok(simulation) => {
                        let name = request
                            .system
                            .clone()
                            .or_else(|| simulation.systems.first().cloned())
                            .unwrap_or_else(|| "simulation".to_owned());
                        let stored = artifacts.record_simulation_result(name, simulation.clone());
                        output.push(message(
                            json_mode,
                            "simulate",
                            "result",
                            render_simulation_summary(&simulation),
                        ));
                        output.push(storage_notice(json_mode, stored));
                    }
                    Err(err) => {
                        failed += 1;
                        output.push(message(
                            json_mode,
                            "simulate",
                            "error",
                            format!("error: {err}"),
                        ));
                    }
                },
                Err(errors) => {
                    failed += 1;
                    for e in errors {
                        output.push(message(
                            json_mode,
                            "simulate",
                            "error",
                            format!("  ERROR: {e}"),
                        ));
                    }
                }
            }
            continue;
        }
        if let QAStatement::Explore(request) = stmt {
            executed += 1;
            match rebuild_ir_program(&base_env) {
                Ok(ir_program) => match hooks.explore_state_space(&ir_program, request) {
                    Ok(state_space) => {
                        let name = state_space_artifact_name(&state_space, request);
                        let stored = artifacts.record_state_space_result(name, state_space.clone());
                        output.push(message(
                            json_mode,
                            "explore",
                            "result",
                            render_state_space_summary(&state_space),
                        ));
                        output.push(storage_notice(json_mode, stored));
                    }
                    Err(err) => {
                        failed += 1;
                        output.push(message(
                            json_mode,
                            "explore",
                            "error",
                            format!("error: {err}"),
                        ));
                    }
                },
                Err(errors) => {
                    failed += 1;
                    for e in errors {
                        output.push(message(
                            json_mode,
                            "explore",
                            "error",
                            format!("  ERROR: {e}"),
                        ));
                    }
                }
            }
            continue;
        }
        if matches!(stmt, QAStatement::Artifacts) {
            executed += 1;
            if artifacts.is_empty() {
                output.push(message(
                    json_mode,
                    "artifacts",
                    "empty",
                    "No stored artifacts.".to_owned(),
                ));
            } else {
                for artifact in artifacts.artifacts() {
                    output.push(message(
                        json_mode,
                        "artifacts",
                        "result",
                        artifact.summary_line(),
                    ));
                }
            }
            continue;
        }
        if let Some(rendered) = handle_artifact_statement(stmt, &artifacts, json_mode) {
            executed += 1;
            match rendered {
                Ok(text) if matches!(stmt, QAStatement::ExportArtifact { .. }) => output.push(text),
                Ok(text) => output.push(message(json_mode, "artifact", "result", text)),
                Err(err) => {
                    failed += 1;
                    output.push(message(
                        json_mode,
                        "artifact",
                        "error",
                        format!("error: {err}"),
                    ));
                }
            }
            continue;
        }
        executed += 1;
        let outcome = exec::execute_statement_detailed_with_env(&model, Some(&base_env), stmt);
        let verb = outcome.verb;
        let result = outcome.result;
        let stored_temporal_artifact = if let Some(verification_result) = &outcome.semantic_artifact
        {
            temporal_artifact_name(stmt).and_then(|name| {
                artifacts.record_named_verification_result_id(name, verification_result)
            })
        } else {
            None
        };
        let stored_temporal = usize::from(stored_temporal_artifact.is_some());
        // An ordinary false answer is informational. A malformed query
        // failed to execute, regardless of output format or polarity.
        if verb != Verb::Assert && matches!(result, QueryResult::Error(_)) {
            failed += 1;
        }
        if json_mode {
            output.push(fmt::format_result_json(verb, &result));
            if let Some(artifact_id) = stored_temporal_artifact {
                if let Some(artifact) = artifacts.artifact(artifact_id) {
                    output.push(
                        serde_json::json!({
                            "verb": "artifact",
                            "status": "stored",
                            "id": artifact.id,
                            "name": artifact.name,
                            "kind": artifact.result_kind,
                            "selector": artifact.kind_name_selector(),
                        })
                        .to_string(),
                    );
                }
            }
            if verb == Verb::Assert {
                if matches!(
                    &result,
                    QueryResult::Bool(true) | QueryResult::BoolWithMode { value: true, .. }
                ) {
                    passed += 1;
                } else {
                    failed += 1;
                }
            }
        } else if verb == Verb::Assert {
            match &result {
                QueryResult::Bool(false) | QueryResult::BoolWithMode { value: false, .. } => {
                    failed += 1;
                    output.push(format!("  FAIL: {stmt}"));
                }
                QueryResult::Error(msg) => {
                    failed += 1;
                    output.push(format!("  ERROR: {stmt} — {msg}"));
                }
                QueryResult::Bool(true) | QueryResult::BoolWithMode { value: true, .. } => {
                    passed += 1;
                    output.push(format!("  PASS: {stmt}"));
                }
                _ => {
                    failed += 1;
                    output.push(format!(
                        "  ERROR: {stmt} — assert requires a Boolean result"
                    ));
                }
            }
            if stored_temporal > 0 {
                output.push(format!(
                    "  OK: stored {stored_temporal} temporal artifact(s)"
                ));
            }
        } else {
            output.push(fmt::format_result(verb, &result));
            if stored_temporal > 0 {
                output.push(format!("stored {stored_temporal} artifact(s)"));
            }
        }
    }

    QARunResult {
        passed,
        failed,
        executed,
        output,
        diagnostics: Vec::new(),
    }
}

fn temporal_artifact_name(stmt: &QAStatement) -> Option<String> {
    let query = match stmt {
        QAStatement::Ask(query) | QAStatement::Explain(query) | QAStatement::Assert(query) => query,
        _ => return None,
    };
    let Query::Temporal { .. } = query else {
        return None;
    };
    let mut out = String::from("qa_temporal_");
    let rendered = query.to_string();
    let mut last_was_sep = false;
    for ch in rendered.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_was_sep = false;
        } else if !last_was_sep {
            out.push('_');
            last_was_sep = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qa::artifacts::SimulationTermination;
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    struct StubSimulationHooks;

    impl RunnerHooks for StubSimulationHooks {
        fn simulate(
            &mut self,
            _ir_program: &ir::types::IRProgram,
            request: &SimulationRequest,
        ) -> Result<SimulationArtifact, String> {
            let transition = abide_witness::op::Transition::builder()
                .build()
                .expect("valid transition");
            let behavior = abide_witness::op::Behavior::builder()
                .state(abide_witness::op::State::builder().build())
                .transition(transition)
                .state(abide_witness::op::State::builder().build())
                .build()
                .expect("valid behavior");
            Ok(SimulationArtifact {
                systems: vec![request
                    .system
                    .clone()
                    .unwrap_or_else(|| "Commerce".to_owned())],
                seed: request.seed,
                steps_requested: request.steps,
                steps_executed: 0,
                termination: SimulationTermination::StepLimit,
                behavior,
            })
        }
    }

    struct FailingRunnerHooks;

    impl RunnerHooks for FailingRunnerHooks {
        fn simulate(
            &mut self,
            _ir_program: &ir::types::IRProgram,
            _request: &SimulationRequest,
        ) -> Result<SimulationArtifact, String> {
            Err("stub simulation failed".to_owned())
        }

        fn explore_state_space(
            &mut self,
            _ir_program: &ir::types::IRProgram,
            _request: &StateSpaceRequest,
        ) -> Result<StateSpaceArtifact, String> {
            Err("stub exploration failed".to_owned())
        }
    }

    fn write_basic_runner_spec(dir: &Path) {
        fs::write(
            dir.join("model.ab"),
            r"module QARunner;
enum TicketStatus = Open | Closed;
entity Ticket {
identity id;
status: TicketStatus = @Open;
}
system Commerce(tickets: Store<Ticket>) {
command tick() = {}
}
",
        )
        .expect("write model");
    }

    #[test]
    fn semantic_temporal_failures_are_stored_as_artifacts() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-runner-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");

        let spec_path = dir.join("spec.ab");
        let script_path = dir.join("script.qa");
        fs::write(
            &spec_path,
            r"
enum OrderStatus = Pending | Shipped;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
}

system Commerce(orders: Store<Order>) {
  command ship(order: Order) when order.status == @Pending = {
    order.status' = @Shipped;
  }
}
",
        )
        .expect("write spec");
        fs::write(
            &script_path,
            r#"
load "spec.ab"
ask always on Commerce true
artifacts
"#,
        )
        .expect("write script");

        let result = run_qa_script(&script_path, None, false);
        assert_eq!(result.failed, 0);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("true [semantic:proved[slots=4]]")));
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("No stored artifacts.")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn semantic_temporal_json_reports_stored_artifact_reference() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-runner-json-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");

        let spec_path = dir.join("spec.ab");
        let script_path = dir.join("script.qa");
        fs::write(
            &spec_path,
            r"
enum OrderStatus = Pending | Shipped;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
}

system Commerce(orders: Store<Order>) {
  command ship(order: Order) when order.status == @Pending = {
    order.status' = @Shipped;
  }
}
",
        )
        .expect("write spec");
        fs::write(
            &script_path,
            r#"
load "spec.ab"
ask always on Commerce true
"#,
        )
        .expect("write script");

        let result = run_qa_script(&script_path, None, true);
        assert_eq!(result.failed, 0);
        let json_lines = result
            .output
            .iter()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("json line"))
            .collect::<Vec<_>>();
        assert!(json_lines.iter().any(|value| {
            value["verb"] == "ask"
                && value["value"] == true
                && value["mode"] == "semantic:proved[slots=4]"
        }));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn explore_statements_store_state_space_artifacts() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-explore-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");

        let spec_path = dir.join("spec.ab");
        let script_path = dir.join("script.qa");
        fs::write(
            &spec_path,
            r"
enum OrderStatus = Pending | Confirmed;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
}

system Commerce(orders: Store<Order>) {
  command submit(order: Order) when order.status == @Pending = {
    order.status' = @Confirmed;
  }
}
",
        )
        .expect("write spec");
        fs::write(
            &script_path,
            r#"
load "spec.ab"
explore --system Commerce --depth 1 --slots 1
artifacts
show artifact state-space:state_space_commerce
draw artifact state-space:state_space_commerce
"#,
        )
        .expect("write script");

        let result = run_qa_script(&script_path, None, false);
        assert_eq!(result.failed, 0);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("State space")));
        assert!(result.output.iter().any(|line| line.contains("depth: 1")));
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("stored 1 artifact(s)")));
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("#1 state-space state_space_commerce")));
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("bounded state-space exploration")));
        assert!(result.output.iter().any(|line| line.contains("[state 0]")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn explore_rejects_unknown_scope_override() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-explore-scope-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");

        let spec_path = dir.join("spec.ab");
        let script_path = dir.join("script.qa");
        fs::write(
            &spec_path,
            r"
entity Order {
  identity id;
}

system Commerce(orders: Store<Order>) {
  command tick() = {}
}
",
        )
        .expect("write spec");
        fs::write(
            &script_path,
            r#"
load "spec.ab"
explore --system Commerce --scope Missing=1
"#,
        )
        .expect("write script");

        let result = run_qa_script(&script_path, None, false);
        assert_eq!(result.failed, 1);
        assert!(result
            .output
            .iter()
            .any(|line| { line.contains("unknown or unused entity `Missing`") }));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_executes_in_memory_script() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-source-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("model.ab"),
            r"module QASource;
enum TicketStatus = Open | Closed;
entity Ticket {
status: TicketStatus = @Open;
}
",
        )
        .expect("write model");

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            "load \"model.ab\"\nassert terminal Ticket.status == { @Open, @Closed }\n",
            None,
            false,
        );

        assert_eq!(result.passed, 1, "{:?}", result.output);
        assert_eq!(result.failed, 0, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);

        let _ = fs::remove_dir_all(&dir);
    }

    fn overlay_rows(result: &QARunResult) -> Vec<serde_json::Value> {
        result
            .output
            .join("\n")
            .lines()
            .map(|line| {
                serde_json::from_str(line)
                    .unwrap_or_else(|e| panic!("invalid JSON line {line:?}: {e}"))
            })
            .collect()
    }

    #[test]
    fn qa_overlay_json_invalidation_clears_artifacts_and_keeps_counts() {
        let dir = std::env::temp_dir().join(format!("abide-qa-overlay-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        write_basic_runner_spec(&dir);
        let result = run_qa_source_with_hooks(
            &dir.join("query.qa"),
            r#"load "model.ab"
assert terminal Ticket.status == { @Open, @Closed }
simulate --system Commerce --steps 1
export artifact 1 json
abide { entity Invoice { identity id; } }
artifacts
assert reachable Ticket.status -> @Closed
"#,
            None,
            true,
            &mut StubSimulationHooks,
        );
        let _ = fs::remove_dir_all(dir);
        assert_eq!(
            (result.passed, result.failed, result.executed),
            (1, 1, 5),
            "{:?}",
            result.output
        );
        let rows = overlay_rows(&result);
        assert_eq!(rows.len(), 7);
        assert_eq!(rows[0]["status"], "pass");
        assert_eq!(rows[1]["verb"], "simulate");
        assert_eq!(rows[2]["status"], "stored");
        assert_eq!(rows[2]["count"], 1);
        assert_eq!(rows[3]["systems"][0], "Commerce");
        assert_eq!(
            rows[4],
            serde_json::json!({"verb":"abide","status":"ok","invalidated":1})
        );
        assert_eq!(rows[5]["verb"], "artifacts");
        assert_eq!(rows[5]["status"], "empty");
        assert_eq!(rows[6]["status"], "fail");
    }

    #[test]
    fn qa_overlay_json_errors_identify_the_failed_stage() {
        let dir = std::env::temp_dir().join(format!("abide-qa-stages-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        write_basic_runner_spec(&dir);
        for (stage, code) in [
            ("lex", r#"entity Broken { status: int = " }"#),
            ("parse", "entity Broken { status: }"),
            ("rebuild", "entity Broken { status: MissingType; }"),
        ] {
            let result = run_qa_source(
                &dir.join("query.qa"),
                &format!("load \"model.ab\"\nabide {{ {code} }}\n"),
                None,
                true,
            );
            assert_eq!(
                (result.passed, result.failed, result.executed),
                (0, 1, 0),
                "{:?}",
                result.output
            );
            let rows = overlay_rows(&result);
            assert!(!rows.is_empty());
            for row in rows {
                assert_eq!(row["verb"], "abide");
                assert_eq!(row["status"], "error");
                assert_eq!(row["stage"], stage);
                assert!(!row["message"].as_str().unwrap().is_empty());
            }
        }
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn run_qa_source_applies_abide_blocks_and_invalidates_existing_artifacts() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-block-ok-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let mut hooks = StubSimulationHooks;
        let result = run_qa_source_with_hooks(
            &script_path,
            r#"load "model.ab"
abide { entity Customer { identity id; } }
simulate --system Commerce --steps 1
abide { entity Invoice { identity id; } }
artifacts
"#,
            None,
            false,
            &mut hooks,
        );

        assert_eq!(result.failed, 0, "{:?}", result.output);
        assert_eq!(result.executed, 2, "{:?}", result.output);
        assert!(result
            .output
            .iter()
            .any(|line| line == "  OK: abide block applied (in-memory)"));
        assert!(result
            .output
            .iter()
            .any(|line| line == "  OK: invalidated 1 stored artifacts after model change"));
        assert!(!result
            .output
            .iter()
            .any(|line| line.contains("invalidated 0 stored artifacts")));
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("No stored artifacts.")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_abide_block_parse_and_rebuild_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-block-errors-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let parse_error = run_qa_source(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: } }
"#,
            None,
            false,
        );
        assert_eq!(parse_error.failed, 1, "{:?}", parse_error.output);
        assert_eq!(parse_error.executed, 0, "{:?}", parse_error.output);
        assert!(parse_error
            .output
            .iter()
            .any(|line| line.contains("abide block parse error")));

        let rebuild_error = run_qa_source(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: MissingType; } }
"#,
            None,
            false,
        );
        assert_eq!(rebuild_error.failed, 1, "{:?}", rebuild_error.output);
        assert_eq!(rebuild_error.executed, 0, "{:?}", rebuild_error.output);
        assert!(rebuild_error
            .output
            .iter()
            .any(|line| line.contains("MissingType") || line.contains("unknown type")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_abide_block_lex_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-block-lex-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: int = " } }
"#,
            None,
            false,
        );

        assert_eq!(result.failed, 1, "{:?}", result.output);
        assert_eq!(result.executed, 0, "{:?}", result.output);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("abide block lex error")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_verify_rebuild_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-verify-error-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: MissingType; } }
verify
"#,
            None,
            false,
        );

        assert_eq!(result.failed, 2, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("MissingType") || line.contains("unknown type")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_simulate_hook_and_rebuild_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-sim-error-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let mut hooks = FailingRunnerHooks;
        let hook_error = run_qa_source_with_hooks(
            &script_path,
            r#"load "model.ab"
simulate --system Commerce --steps 1
"#,
            None,
            false,
            &mut hooks,
        );
        assert_eq!(hook_error.failed, 1, "{:?}", hook_error.output);
        assert_eq!(hook_error.executed, 1, "{:?}", hook_error.output);
        assert!(hook_error
            .output
            .iter()
            .any(|line| line.contains("stub simulation failed")));

        let mut hooks = StubSimulationHooks;
        let rebuild_error = run_qa_source_with_hooks(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: MissingType; } }
simulate --system Commerce --steps 1
"#,
            None,
            false,
            &mut hooks,
        );
        assert_eq!(rebuild_error.failed, 2, "{:?}", rebuild_error.output);
        assert_eq!(rebuild_error.executed, 1, "{:?}", rebuild_error.output);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_explore_hook_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-explore-error-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let mut hooks = FailingRunnerHooks;
        let result = run_qa_source_with_hooks(
            &script_path,
            r#"load "model.ab"
explore --system Commerce --depth 1 --slots 1
"#,
            None,
            false,
            &mut hooks,
        );

        assert_eq!(result.failed, 1, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("stub exploration failed")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_explore_rebuild_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-explore-rebuild-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let mut hooks = FailingRunnerHooks;
        let result = run_qa_source_with_hooks(
            &script_path,
            r#"load "model.ab"
abide { entity Broken { status: MissingType; } }
explore --system Commerce --depth 1 --slots 1
"#,
            None,
            false,
            &mut hooks,
        );

        assert_eq!(result.failed, 2, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_artifact_commands_and_failures() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-artifact-error-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            "load \"model.ab\"\nshow artifact missing\n",
            None,
            false,
        );

        assert_eq!(result.failed, 1, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);
        assert!(result
            .output
            .iter()
            .any(|line| line.contains("unknown artifact selector `missing`")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_query_errors_and_assertions() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-json-counts-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let ask_result = run_qa_source(
            &script_path,
            "load \"model.ab\"\nask terminal Ticket.status\n",
            None,
            true,
        );
        assert_eq!(ask_result.passed, 0, "{:?}", ask_result.output);
        assert_eq!(ask_result.failed, 0, "{:?}", ask_result.output);
        assert_eq!(ask_result.executed, 1, "{:?}", ask_result.output);
        for json in [true, false] {
            let invalid = run_qa_source(
                &script_path,
                "load \"model.ab\"\nask { for e, f, s not statte(e, f, s) select s }\n",
                None,
                json,
            );
            assert_eq!(invalid.failed, 1, "{:?}", invalid.output);
        }

        let assert_pass = run_qa_source(
            &script_path,
            "load \"model.ab\"\nassert terminal Ticket.status == { @Open, @Closed }\n",
            None,
            true,
        );
        assert_eq!(assert_pass.passed, 1, "{:?}", assert_pass.output);
        assert_eq!(assert_pass.failed, 0, "{:?}", assert_pass.output);
        assert_eq!(assert_pass.executed, 1, "{:?}", assert_pass.output);

        let assert_result = run_qa_source(
            &script_path,
            "load \"model.ab\"\nassert reachable Ticket.status -> @Closed\n",
            None,
            true,
        );
        assert_eq!(assert_result.passed, 0, "{:?}", assert_result.output);
        assert_eq!(assert_result.failed, 1, "{:?}", assert_result.output);
        assert_eq!(assert_result.executed, 1, "{:?}", assert_result.output);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_counts_non_json_assert_results() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-assert-counts-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        write_basic_runner_spec(&dir);

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            "load \"model.ab\"\n\
             assert terminal Ticket.status == { @Open, @Closed }\n\
             assert reachable Ticket.status -> @Closed\n\
             assert reachable Missing.status -> @Closed\n",
            None,
            false,
        );

        assert_eq!(result.passed, 1, "{:?}", result.output);
        assert_eq!(result.failed, 2, "{:?}", result.output);
        assert_eq!(result.executed, 3, "{:?}", result.output);
        assert!(result.output.iter().any(|line| line.starts_with("  PASS:")));
        assert!(result.output.iter().any(|line| line.starts_with("  FAIL:")));
        assert!(result
            .output
            .iter()
            .any(|line| line.starts_with("  ERROR:")));
        assert!(!result
            .output
            .iter()
            .any(|line| line.contains("stored 0 temporal artifact")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_reports_stored_temporal_artifacts_for_non_json_asserts() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-temporal-assert-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("spec.ab"),
            r"
enum OrderStatus = Pending | Shipped;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
}

system Commerce(orders: Store<Order>) {
  command ship(order: Order) when order.status == @Pending = {
    order.status' = @Shipped;
  }
}
",
        )
        .expect("write spec");

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            "load \"spec.ab\"\nassert always --slots 1 on Commerce false\n",
            None,
            false,
        );

        assert_eq!(result.passed, 0, "{:?}", result.output);
        assert_eq!(result.failed, 1, "{:?}", result.output);
        assert_eq!(result.executed, 1, "{:?}", result.output);
        assert!(
            result
                .output
                .iter()
                .any(|line| line == "  OK: stored 1 temporal artifact(s)"),
            "{:?}",
            result.output
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_qa_source_reports_stored_temporal_artifacts_for_non_assert_queries() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-temporal-ask-{unique}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("spec.ab"),
            r"
enum OrderStatus = Pending | Shipped;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
}

system Commerce(orders: Store<Order>) {
  command ship(order: Order) when order.status == @Pending = {
    order.status' = @Shipped;
  }
}
",
        )
        .expect("write spec");

        let script_path = dir.join("query.qa");
        let result = run_qa_source(
            &script_path,
            "load \"spec.ab\"\n\
             ask always --slots 1 on Commerce false\n\
             ask terminal Order.status\n",
            None,
            false,
        );

        assert_eq!(result.failed, 0, "{:?}", result.output);
        assert_eq!(result.executed, 2, "{:?}", result.output);
        assert!(
            result
                .output
                .iter()
                .any(|line| line == "stored 1 artifact(s)"),
            "{:?}",
            result.output
        );
        assert!(!result
            .output
            .iter()
            .any(|line| line.contains("stored 0 artifact")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn temporal_artifact_names_are_only_generated_for_temporal_queries() {
        let statements =
            parse::parse_qa("ask always --slots 1 on Commerce false\nartifacts\n").unwrap();
        let name = temporal_artifact_name(&statements[0]).expect("temporal name");

        assert_eq!(name, "qa_temporal_always_slots_1_on_commerce_false");
        assert_eq!(temporal_artifact_name(&statements[1]), None);
    }

    #[test]
    fn simulation_summary_renders_core_execution_details() {
        let behavior = abide_witness::op::Behavior::builder()
            .state(abide_witness::op::State::builder().build())
            .build()
            .expect("valid behavior");
        let summary = render_simulation_summary(&SimulationArtifact {
            systems: vec!["Commerce".to_owned()],
            seed: 42,
            steps_requested: 7,
            steps_executed: 3,
            termination: SimulationTermination::StepLimit,
            behavior,
        });

        assert!(summary.contains("Simulation"));
        assert!(summary.contains("systems: Commerce"));
        assert!(summary.contains("seed: 42"));
        assert!(summary.contains("steps: 3/7"));
        assert!(summary.contains("termination: step limit reached"));
    }

    #[test]
    fn state_space_scope_helpers_use_specific_overrides_and_stable_names() {
        let request = StateSpaceRequest {
            depth: Some(2),
            slots: 4,
            scopes: vec![
                ("Order".to_owned(), 2),
                ("Ticket".to_owned(), 3),
                ("Order".to_owned(), 5),
            ],
            system: None,
        };

        assert_eq!(slots_for_entity(&request, "Order"), 5);
        assert_eq!(slots_for_entity(&request, "Ticket"), 3);
        assert_eq!(slots_for_entity(&request, "Missing"), 4);
        assert_eq!(
            sanitize_artifact_name("Billing::Checkout / Main"),
            "billing_checkout_main"
        );
        assert_eq!(sanitize_artifact_name("---"), "state_space");
    }

    #[test]
    fn artifact_statement_handler_supports_state_diff_and_export_formats() {
        let mut store = ArtifactStore::default();
        let transition = abide_witness::op::Transition::builder()
            .build()
            .expect("valid transition");
        let behavior = abide_witness::op::Behavior::builder()
            .state(abide_witness::op::State::builder().build())
            .transition(transition)
            .state(abide_witness::op::State::builder().build())
            .build()
            .expect("valid behavior");
        store.record_simulation_result(
            "Commerce".to_owned(),
            SimulationArtifact {
                systems: vec!["Commerce".to_owned()],
                seed: 1,
                steps_requested: 1,
                steps_executed: 1,
                termination: SimulationTermination::StepLimit,
                behavior,
            },
        );

        let state = handle_artifact_statement(
            &QAStatement::StateArtifact {
                selector: "simulation:Commerce".to_owned(),
                index: 0,
            },
            &store,
            false,
        )
        .expect("state statement")
        .expect("state render");
        assert!(!state.is_empty());

        let diff = handle_artifact_statement(
            &QAStatement::DiffArtifact {
                selector: "simulation:Commerce".to_owned(),
                from: 0,
                to: 1,
            },
            &store,
            false,
        )
        .expect("diff statement")
        .expect("diff render");
        assert!(!diff.is_empty());

        let exported = handle_artifact_statement(
            &QAStatement::ExportArtifact {
                selector: "simulation:Commerce".to_owned(),
                format: "json".to_owned(),
            },
            &store,
            false,
        )
        .expect("export statement")
        .expect("json export");
        assert!(exported.contains("\"systems\""));

        let unsupported = handle_artifact_statement(
            &QAStatement::ExportArtifact {
                selector: "simulation:Commerce".to_owned(),
                format: "text".to_owned(),
            },
            &store,
            false,
        )
        .expect("export statement")
        .unwrap_err();
        assert_eq!(unsupported, "unsupported export format `text`");
    }

    #[test]
    fn root_module_is_cleared_only_when_multiple_paths_are_loaded() {
        assert!(!should_clear_root_module(0));
        assert!(!should_clear_root_module(1));
        assert!(should_clear_root_module(2));
    }

    #[test]
    fn load_blocking_severity_ignores_warnings_only() {
        assert!(!is_load_blocking_severity(
            &crate::elab::error::Severity::Warning
        ));
        assert!(is_load_blocking_severity(
            &crate::elab::error::Severity::Error
        ));
    }

    #[test]
    fn collect_abide_files_recurses_and_filters_abide_extensions() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("abide-qa-collect-{unique}"));
        let nested = dir.join("nested");
        fs::create_dir_all(&nested).expect("create temp dir");
        fs::write(dir.join("a.ab"), "").expect("write ab");
        fs::write(dir.join("b.qa"), "").expect("write qa");
        fs::write(nested.join("c.abi"), "").expect("write abi");
        fs::write(nested.join("d.abp"), "").expect("write abp");

        let mut paths = Vec::new();
        collect_abide_files(&dir, &mut paths);
        let names = paths
            .iter()
            .map(|path| path.file_name().unwrap().to_string_lossy().to_string())
            .collect::<Vec<_>>();

        assert_eq!(names, vec!["a.ab", "c.abi", "d.abp"]);

        let _ = fs::remove_dir_all(&dir);
    }
}

fn render_simulation_summary(simulation: &SimulationArtifact) -> String {
    let mut out = String::new();
    out.push_str("Simulation\n");
    out.push_str(&format!("  systems: {}\n", simulation.systems.join(", ")));
    out.push_str(&format!("  seed: {}\n", simulation.seed));
    out.push_str(&format!(
        "  steps: {}/{}\n",
        simulation.steps_executed, simulation.steps_requested
    ));
    match &simulation.termination {
        super::artifacts::SimulationTermination::StepLimit => {
            out.push_str("  termination: step limit reached\n");
        }
        super::artifacts::SimulationTermination::Deadlock { reasons } => {
            out.push_str("  termination: deadlock\n");
            for reason in reasons {
                out.push_str(&format!("    - {reason}\n"));
            }
        }
    }
    out.trim_end().to_owned()
}

pub fn explore_state_space(
    ir_program: &ir::types::IRProgram,
    request: &StateSpaceRequest,
) -> Result<StateSpaceArtifact, String> {
    let selected_systems = select_exploration_systems(ir_program, request.system.as_deref())?;
    validate_state_space_scopes(&selected_systems, request)?;
    let verify_block = build_state_space_verify(ir_program, &selected_systems, request);
    explore_verify_state_space(ir_program, &verify_block, &VerifyConfig::default())?
        .ok_or_else(|| {
            "state-space exploration is not supported for this program fragment by the explicit-state backend"
                .to_owned()
        })
}

fn validate_state_space_scopes(
    systems: &[&ir::types::IRSystem],
    request: &StateSpaceRequest,
) -> Result<(), String> {
    let scoped_entities = systems
        .iter()
        .flat_map(|system| system.store_params.iter())
        .map(|store| store.entity_type.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    for (entity, _) in &request.scopes {
        if !scoped_entities.contains(entity.as_str()) {
            return Err(format!(
                "explore scope override names unknown or unused entity `{entity}` for this state-space query"
            ));
        }
    }
    Ok(())
}

fn select_exploration_systems<'a>(
    ir_program: &'a ir::types::IRProgram,
    system: Option<&str>,
) -> Result<Vec<&'a ir::types::IRSystem>, String> {
    if let Some(system_name) = system {
        let system = ir_program
            .systems
            .iter()
            .find(|candidate| candidate.name == system_name)
            .ok_or_else(|| format!("no system named `{system_name}`"))?;
        return Ok(vec![system]);
    }
    if ir_program.systems.is_empty() {
        return Err("program contains no systems to explore".to_owned());
    }
    Ok(ir_program.systems.iter().collect())
}

fn build_state_space_verify(
    ir_program: &ir::types::IRProgram,
    systems: &[&ir::types::IRSystem],
    request: &StateSpaceRequest,
) -> IRVerify {
    let systems_bound = systems
        .iter()
        .map(|system| IRVerifySystem {
            instance: None,
            name: system.name.clone(),
            lo: request.slots as i64,
            hi: request.slots as i64,
        })
        .collect();
    let stores = systems
        .iter()
        .flat_map(|system| {
            system.store_params.iter().map(|store| IRStoreDecl {
                name: format!("__qa_explore_store_{}_{}", system.name, store.name),
                entity_type: store.entity_type.clone(),
                lo: slots_for_entity(request, &store.entity_type) as i64,
                hi: slots_for_entity(request, &store.entity_type) as i64,
            })
        })
        .collect();

    let _ = ir_program;
    IRVerify {
        name: "__qa_state_space".to_owned(),
        depth: request.depth,
        systems: systems_bound,
        stores,
        assumption_set: IRAssumptionSet::default_for_verify(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: vec![IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        }],
        span: None,
        file: None,
        returns: Vec::new(),
    }
}

fn slots_for_entity(request: &StateSpaceRequest, entity_type: &str) -> usize {
    request
        .scopes
        .iter()
        .rev()
        .find_map(|(entity, slots)| (entity == entity_type).then_some(*slots))
        .unwrap_or(request.slots)
}

fn state_space_artifact_name(
    state_space: &ExplicitStateSpace,
    request: &StateSpaceRequest,
) -> String {
    if let Some(system) = &request.system {
        return format!("state_space_{}", sanitize_artifact_name(system));
    }
    if state_space.systems.is_empty() {
        return "state_space".to_owned();
    }
    format!(
        "state_space_{}",
        state_space
            .systems
            .iter()
            .map(|name| sanitize_artifact_name(name))
            .collect::<Vec<_>>()
            .join("_")
    )
}

fn sanitize_artifact_name(name: &str) -> String {
    let mut out = String::new();
    let mut last_was_sep = false;
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_was_sep = false;
        } else if !last_was_sep {
            out.push('_');
            last_was_sep = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() {
        "state_space".to_owned()
    } else {
        out
    }
}

pub fn render_state_space_summary(state_space: &StateSpaceArtifact) -> String {
    let mut out = String::new();
    out.push_str("State space\n");
    out.push_str(&format!("  systems: {}\n", state_space.systems.join(", ")));
    out.push_str(&format!("  stutter: {}\n", state_space.stutter));
    match state_space.depth_bound {
        Some(depth) => out.push_str(&format!("  depth: {depth}\n")),
        None => out.push_str("  depth: exhaustive\n"),
    }
    if state_space.store_bounds.is_empty() {
        out.push_str("  store bounds: (none)\n");
    } else {
        out.push_str("  store bounds:\n");
        for store in &state_space.store_bounds {
            out.push_str(&format!(
                "    - {}: Store<{}>[{}]\n",
                store.name, store.entity_type, store.slots
            ));
        }
    }
    out.push_str(&format!(
        "  states: {}  transitions: {}  initial: {}\n",
        state_space.states.len(),
        state_space.transitions.len(),
        state_space.initial_state
    ));
    out
}

fn handle_artifact_statement(
    stmt: &QAStatement,
    artifacts: &ArtifactStore,
    json_mode: bool,
) -> Option<Result<String, String>> {
    match stmt {
        QAStatement::ShowArtifact(selector) => Some(
            artifacts
                .resolve(selector)
                .map(|artifact| artifact.render_show())
                .ok_or_else(|| format!("unknown artifact selector `{selector}`")),
        ),
        QAStatement::DrawArtifact(selector) => Some(
            artifacts
                .resolve(selector)
                .ok_or_else(|| format!("unknown artifact selector `{selector}`"))
                .and_then(|artifact| artifact.render_draw()),
        ),
        QAStatement::StateArtifact { selector, index } => Some(
            artifacts
                .resolve(selector)
                .ok_or_else(|| format!("unknown artifact selector `{selector}`"))
                .and_then(|artifact| artifact.render_state(*index)),
        ),
        QAStatement::DiffArtifact { selector, from, to } => Some(
            artifacts
                .resolve(selector)
                .ok_or_else(|| format!("unknown artifact selector `{selector}`"))
                .and_then(|artifact| artifact.render_diff(*from, *to)),
        ),
        QAStatement::ExportArtifact { selector, format } => Some(
            artifacts
                .resolve(selector)
                .ok_or_else(|| format!("unknown artifact selector `{selector}`"))
                .and_then(|artifact| {
                    if format == "json" {
                        artifact.render_json(json_mode)
                    } else {
                        Err(format!("unsupported export format `{format}`"))
                    }
                }),
        ),
        _ => None,
    }
}

/// Load `.ab` files, elaborate, and build a `FlowModel`.
/// Returns the loaded `Env` (for hypothetical extension) and the `FlowModel`.
fn load_and_build_model(
    paths: &[PathBuf],
) -> Result<(crate::elab::env::Env, FlowModel), Vec<String>> {
    if paths.is_empty() {
        return Err(vec![
            "error: no spec files loaded — add 'load' statements to your .qa script".to_owned(),
        ]);
    }

    let (mut env, load_errors, _all_paths) = loader::load_files(paths);

    if !load_errors.is_empty() {
        let errors: Vec<String> = load_errors.iter().map(|e| format!("error: {e}")).collect();
        return Err(errors);
    }

    // Include-level load errors (lex/parse/IO in transitively included files)
    // are non-fatal for the loader but must block QA/REPL — a partial model
    // gives incorrect query results.
    if !env.include_load_errors.is_empty() {
        let errors: Vec<String> = env
            .include_load_errors
            .iter()
            .map(|e| format!("error: {e}"))
            .collect();
        return Err(errors);
    }

    // When multiple top-level files were loaded (e.g., directory load or
    // multiple load statements), don't privilege any single file's module
    // as root. Clear module_name so build_working_namespace includes all
    // modules — otherwise only the first file's module is visible.
    if should_clear_root_module(paths.len()) {
        env.module_name = None;
    }

    let base_env = env.clone();
    let (result, elab_errors) = crate::elab::elaborate_env_for_verification(env);

    let has_errors = elab_errors
        .iter()
        .any(|e| is_load_blocking_severity(&e.severity));
    if has_errors {
        let errors: Vec<String> = elab_errors
            .iter()
            .filter(|e| is_load_blocking_severity(&e.severity))
            .map(|e| format!("error: {e}"))
            .collect();
        return Err(errors);
    }

    let (ir_program, _lower_diag) = ir::lower::lower_for_verification(&result);
    Ok((base_env, extract::extract(&ir_program)))
}

fn is_load_blocking_severity(severity: &crate::elab::error::Severity) -> bool {
    !matches!(severity, crate::elab::error::Severity::Warning)
}

fn should_clear_root_module(path_count: usize) -> bool {
    path_count > 1
}

/// Merge overlay declarations into an env. Entity actions are merged (added to
/// existing entities); other declarations are inserted (overwriting if duplicate).
/// This is the QA-specific overlay for hypothetical entity extension.
///
/// The overlay must declare `module X` so its entities get the correct
/// qualified key (e.g., `Commerce::Order`) matching the base env.
pub(crate) fn merge_env_overlay(dst: &mut crate::elab::env::Env, src: &crate::elab::env::Env) {
    // Module-level metadata: known_modules, use_decls, decls registry.
    // These feed build_working_namespace() and resolve_use_declarations().
    dst.known_modules.extend(src.known_modules.iter().cloned());
    dst.use_decls.extend(src.use_decls.iter().cloned());
    for (key, info) in &src.decls {
        dst.decls.insert(key.clone(), info.clone());
    }

    for (name, ty) in &src.types {
        dst.types.insert(name.clone(), ty.clone());
    }
    for (name, entity) in &src.entities {
        if let Some(existing) = dst.entities.get_mut(name) {
            // Merge: add new actions from the overlay
            for action in &entity.actions {
                if !existing.actions.iter().any(|a| a.name == action.name) {
                    existing.actions.push(action.clone());
                }
            }
            // Merge: add new fields from the overlay
            for field in &entity.fields {
                if !existing.fields.iter().any(|f| f.name == field.name) {
                    existing.fields.push(field.clone());
                }
            }
        } else {
            dst.entities.insert(name.clone(), entity.clone());
        }
    }
    for (name, system) in &src.systems {
        dst.systems.insert(name.clone(), system.clone());
    }
    for (name, pred) in &src.preds {
        dst.preds.insert(name.clone(), pred.clone());
    }
    for (name, prop) in &src.props {
        dst.props.insert(name.clone(), prop.clone());
    }
    for (name, f) in &src.fns {
        dst.fns.insert(name.clone(), f.clone());
    }
    for (name, c) in &src.consts {
        dst.consts.insert(name.clone(), c.clone());
    }
    // Verification/proof declarations (Vec-backed, not map-backed).
    // These are appended — multiple verify/scene/theorem blocks with different
    // names can coexist.
    dst.verifies.extend(src.verifies.iter().cloned());
    dst.scenes.extend(src.scenes.iter().cloned());
    dst.theorems.extend(src.theorems.iter().cloned());
    dst.axioms.extend(src.axioms.iter().cloned());
    dst.lemmas.extend(src.lemmas.iter().cloned());
}

/// Rebuild a `FlowModel` from an env (re-elaborate and lower).
fn rebuild_model(env: &crate::elab::env::Env) -> Result<FlowModel, Vec<String>> {
    let ir_program = rebuild_ir_program(env)?;
    Ok(extract::extract(&ir_program))
}

fn rebuild_ir_program(env: &crate::elab::env::Env) -> Result<ir::types::IRProgram, Vec<String>> {
    let (result, elab_errors) = crate::elab::elaborate_env_for_verification(env.clone());
    let has_errors = elab_errors
        .iter()
        .any(|e| !matches!(e.severity, crate::elab::error::Severity::Warning));
    if has_errors {
        return Err(elab_errors
            .iter()
            .filter(|e| !matches!(e.severity, crate::elab::error::Severity::Warning))
            .map(|e| format!("{e}"))
            .collect());
    }
    let (ir_program, _lower_diag) = ir::lower::lower_for_verification(&result);
    Ok(ir_program)
}

/// Resolve a load path relative to the script directory.
fn resolve_load_path(script_dir: &Path, path_str: &str) -> PathBuf {
    let path = Path::new(path_str);
    if path.is_absolute() {
        path.to_owned()
    } else {
        script_dir.join(path)
    }
}

/// Collect all `.ab` files from a directory recursively, sorted
/// alphabetically for deterministic load order.
fn collect_abide_files(dir: &Path, paths: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = match std::fs::read_dir(dir) {
        Ok(rd) => rd.filter_map(|e| e.ok().map(|e| e.path())).collect(),
        Err(_) => return,
    };
    entries.sort();
    for path in entries {
        if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("ab" | "abi" | "abp")
        ) {
            paths.push(path);
        } else if path.is_dir() {
            collect_abide_files(&path, paths);
        }
    }
}

// Display impls for QAStatement and Query are in ast.rs — used directly via {}.
