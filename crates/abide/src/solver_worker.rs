use crate::verify::VerificationResult;
use serde::{Deserialize, Serialize};
use std::process::Command;
use std::time::Duration;

#[derive(Serialize, Deserialize)]
#[serde(tag = "message", rename_all = "snake_case")]
enum WorkerMessage {
    Result { result: VerificationResult },
    Complete { count: usize },
}

#[derive(Debug, PartialEq)]
enum FailureKind {
    Internal,
    Timeout,
}

#[derive(Debug)]
struct WorkerFailure {
    kind: FailureKind,
    reason: String,
}

struct WorkerOutput {
    results: Vec<VerificationResult>,
    failure: Option<WorkerFailure>,
}

#[cfg(test)]
fn run_worker(command: Command, request: Vec<u8>, timeout: Duration) -> WorkerOutput {
    run_worker_with_results(command, request, timeout, &mut |_| {})
}

#[derive(Default)]
struct WorkerState {
    results: Vec<VerificationResult>,
    complete: Option<usize>,
    failure: Option<WorkerFailure>,
}

impl WorkerState {
    fn accept(
        &mut self,
        line: std::io::Result<String>,
        on_result: &mut dyn FnMut(&VerificationResult),
    ) {
        if self.failure.is_some() {
            return;
        }
        let message = line.map_err(|e| e.to_string()).and_then(|line| {
            serde_json::from_str::<WorkerMessage>(&line).map_err(|e| e.to_string())
        });
        match message {
            Ok(WorkerMessage::Result { result }) if self.complete.is_none() => {
                on_result(&result);
                self.results.push(result);
            }
            Ok(WorkerMessage::Complete { count })
                if self.complete.is_none() && count == self.results.len() =>
            {
                self.complete = Some(count);
            }
            other => {
                self.failure = Some(WorkerFailure {
                    kind: FailureKind::Internal,
                    reason: match other {
                        Err(error) => format!("invalid solver worker output: {error}"),
                        _ => "inconsistent solver worker completion protocol".to_owned(),
                    },
                });
            }
        }
    }

    fn finish(
        mut self,
        status: Option<std::process::ExitStatus>,
        input_ok: bool,
        diagnostic: &str,
    ) -> WorkerOutput {
        if self.failure.is_none() {
            if let Some(status) = status.filter(|status| !status.success()) {
                self.failure = Some(WorkerFailure {
                    kind: FailureKind::Internal,
                    reason: format!("solver worker exited with {status}"),
                });
            } else if self.complete.is_none() || !input_ok {
                self.failure = Some(WorkerFailure {
                    kind: FailureKind::Internal,
                    reason: "solver worker exited without a complete response".to_owned(),
                });
            }
        }
        if let Some(error) = &mut self.failure {
            if !diagnostic.is_empty() {
                error.reason.push_str(": ");
                error.reason.push_str(diagnostic.trim());
            }
        }
        WorkerOutput {
            results: self.results,
            failure: self.failure,
        }
    }
}

fn run_worker_with_results(
    mut command: Command,
    request: Vec<u8>,
    timeout: Duration,
    on_result: &mut dyn FnMut(&VerificationResult),
) -> WorkerOutput {
    use std::io::{BufRead, Read, Write};
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::Instant;

    let started = Instant::now();
    let mut child = match command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(error) => {
            return WorkerOutput {
                results: Vec::new(),
                failure: Some(WorkerFailure {
                    kind: FailureKind::Internal,
                    reason: format!("cannot start solver worker: {error}"),
                }),
            }
        }
    };
    let mut stdin = child.stdin.take().expect("piped worker input");
    let stdout = child.stdout.take().expect("piped worker output");
    let mut stderr = child.stderr.take().expect("piped worker diagnostics");
    let writer = std::thread::spawn(move || stdin.write_all(&request));
    let (send, receive) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in std::io::BufReader::new(stdout).lines() {
            if send.send(line).is_err() {
                break;
            }
        }
    });
    let diagnostics = std::thread::spawn(move || {
        let mut retained = Vec::new();
        let mut buffer = [0; 4096];
        while let Ok(count) = stderr.read(&mut buffer) {
            if count == 0 {
                break;
            }
            let keep = count.min(65_536usize.saturating_sub(retained.len()));
            retained.extend_from_slice(&buffer[..keep]);
        }
        String::from_utf8_lossy(&retained).into_owned()
    });
    let mut state = WorkerState::default();
    let mut status = None;
    let mut closed = false;
    loop {
        if state.failure.is_none() && !timeout.is_zero() && started.elapsed() >= timeout {
            state.failure = Some(WorkerFailure {
                kind: FailureKind::Timeout,
                reason: "solver worker exceeded the command deadline".to_owned(),
            });
        }
        if state.failure.is_some() && status.is_none() {
            let _ = child.kill();
        }
        if status.is_none() {
            match child.try_wait() {
                Ok(value) => status = value,
                Err(error) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    state.failure = Some(WorkerFailure {
                        kind: FailureKind::Internal,
                        reason: format!("cannot wait for solver worker: {error}"),
                    });
                    break;
                }
            }
        }
        match receive.recv_timeout(Duration::from_millis(10)) {
            Ok(line) => state.accept(line, on_result),
            Err(mpsc::RecvTimeoutError::Disconnected) => closed = true,
            Err(mpsc::RecvTimeoutError::Timeout) => {}
        }
        if status.is_some() && closed {
            break;
        }
        if closed {
            std::thread::sleep(Duration::from_millis(2));
        }
    }
    let _ = reader.join();
    let input_result = writer.join();
    let diagnostic = diagnostics
        .join()
        .unwrap_or_else(|_| "worker diagnostics reader panicked".to_owned());
    state.finish(status, matches!(input_result, Ok(Ok(()))), &diagnostic)
}

#[derive(Serialize, Deserialize)]
struct WorkerRequest {
    ir: crate::ir::types::IRProgram,
    config: crate::verify::VerifyConfig,
}

fn encode_request(request: &WorkerRequest) -> Result<Vec<u8>, serde_json::Error> {
    crate::ir::types::with_transport_encoding(|| serde_json::to_vec(request))
}

pub(crate) fn run_entry() -> miette::Result<()> {
    use miette::IntoDiagnostic;
    use std::io::Write;
    let request: WorkerRequest =
        serde_json::from_reader(std::io::stdin().lock()).into_diagnostic()?;
    let mut output = std::io::stdout().lock();
    let mut write_message = |message: &WorkerMessage| {
        if serde_json::to_writer(&mut output, message).is_err()
            || output.write_all(b"\n").is_err()
            || output.flush().is_err()
        {
            std::process::exit(1);
        }
    };
    let results = crate::verify::verify_all_with_events(&request.ir, &request.config, |event| {
        if let crate::verify::VerificationStreamEvent::ResultReady { result } = event {
            write_message(&WorkerMessage::Result {
                result: (**result).clone(),
            });
        }
    });
    write_message(&WorkerMessage::Complete {
        count: results.len(),
    });
    Ok(())
}

pub(crate) fn verify(
    ir: &crate::ir::types::IRProgram,
    config: &crate::verify::VerifyConfig,
    on_result: &mut dyn FnMut(&VerificationResult),
) -> Vec<VerificationResult> {
    use crate::verify::{solver::SolverFamily, SolverSelection};
    let start = std::time::Instant::now();
    let selections = if config.solver_selection == SolverSelection::Both
        && !crate::verify::program_uses_float(ir)
    {
        vec![SolverSelection::Z3, SolverSelection::Cvc5]
    } else {
        vec![config.solver_selection]
    };
    let mut runs = Vec::new();
    for selection in selections {
        let mut leg = config.clone();
        leg.solver_selection = selection;
        let timeout = if config.overall_timeout_ms == 0 {
            Duration::ZERO
        } else {
            Duration::from_millis(config.overall_timeout_ms).saturating_sub(start.elapsed())
        };
        let backend = match selection {
            SolverSelection::Z3 => "z3",
            SolverSelection::Cvc5 => "cvc5",
            SolverSelection::Auto => "auto",
            SolverSelection::Both => "both",
        };
        let output = if config.overall_timeout_ms != 0 && timeout.is_zero() {
            WorkerOutput {
                results: Vec::new(),
                failure: Some(WorkerFailure {
                    kind: FailureKind::Timeout,
                    reason: "command deadline reached before starting solver worker".to_owned(),
                }),
            }
        } else {
            launch(ir, &leg, timeout, on_result)
        };
        runs.push(complete_failed_run(ir, &leg, backend, output, on_result));
    }
    if runs.len() == 1 {
        return runs.pop().expect("one solver run");
    }
    let right = runs.pop().expect("cvc5 run");
    let left = runs.pop().expect("z3 run");
    if !left.iter().chain(&right).any(|r| {
        matches!(
            r,
            VerificationResult::VerificationError {
                phase: crate::verify::VerificationPhase::Worker,
                ..
            }
        )
    }) {
        return crate::verify::reconcile_solver_results(
            SolverFamily::Z3,
            left,
            SolverFamily::Cvc5,
            right,
        );
    }
    retain_backend_results(left, right)
}

fn launch(
    ir: &crate::ir::types::IRProgram,
    config: &crate::verify::VerifyConfig,
    timeout: Duration,
    on_result: &mut dyn FnMut(&VerificationResult),
) -> WorkerOutput {
    let request = WorkerRequest {
        ir: ir.clone(),
        config: config.clone(),
    };
    let setup = std::env::current_exe()
        .map_err(|e| e.to_string())
        .and_then(|executable| {
            let bytes = encode_request(&request).map_err(|e| e.to_string())?;
            let mut command = Command::new(executable);
            command.arg("__solver-worker");
            Ok((command, bytes))
        });
    match setup {
        Ok((command, bytes)) => run_worker_with_results(command, bytes, timeout, on_result),
        Err(reason) => WorkerOutput {
            results: Vec::new(),
            failure: Some(WorkerFailure {
                kind: FailureKind::Internal,
                reason,
            }),
        },
    }
}

fn target_source(
    ir: &crate::ir::types::IRProgram,
    target: &crate::verify::VerifyTargetEntry,
) -> (Option<crate::span::Span>, Option<String>) {
    use crate::verify::VerifyTargetKind;
    match target.kind {
        VerifyTargetKind::Fn | VerifyTargetKind::Prop => ir
            .functions
            .iter()
            .find(|f| f.name == target.name)
            .map(|f| (f.span, f.file.clone())),
        VerifyTargetKind::Verify => ir
            .verifies
            .iter()
            .find(|b| b.name == target.name)
            .map(|b| (b.span, b.file.clone())),
        VerifyTargetKind::Scene => ir
            .scenes
            .iter()
            .find(|b| b.name == target.name)
            .map(|b| (b.span, b.file.clone())),
        VerifyTargetKind::Theorem => ir
            .theorems
            .iter()
            .find(|b| b.name == target.name)
            .map(|b| (b.span, b.file.clone())),
        VerifyTargetKind::Lemma => ir
            .lemmas
            .iter()
            .find(|b| b.name == target.name)
            .map(|b| (b.span, b.file.clone())),
    }
    .unwrap_or((None, None))
}

fn complete_failed_run(
    ir: &crate::ir::types::IRProgram,
    config: &crate::verify::VerifyConfig,
    backend: &str,
    output: WorkerOutput,
    on_result: &mut dyn FnMut(&VerificationResult),
) -> Vec<VerificationResult> {
    use crate::verify::{VerificationErrorCategory, VerificationPhase, VerifyTargetKind};
    let WorkerOutput {
        mut results,
        failure,
    } = output;
    let Some(failure) = failure else {
        return results;
    };
    let targets = crate::verify::available_verify_targets(ir);
    let selected_fn = config.target.as_ref().is_some_and(|selector| {
        targets
            .iter()
            .any(|t| t.kind == VerifyTargetKind::Fn && selector.matches(t.kind, &t.name))
    });
    let missing: Vec<_> = targets
        .iter()
        .filter(|target| {
            let enabled = match target.kind {
                VerifyTargetKind::Fn => {
                    !config.no_fn_verify
                        && (!selected_fn
                            || config
                                .target
                                .as_ref()
                                .is_none_or(|s| s.matches(target.kind, &target.name)))
                }
                VerifyTargetKind::Prop if config.no_prop_verify => false,
                _ => config
                    .target
                    .as_ref()
                    .is_none_or(|s| s.matches(target.kind, &target.name)),
            };
            enabled
                && !results.iter().any(|r| {
                    r.name() == target.name
                        || r.name() == format!("fn_{}", target.name)
                        || r.name() == format!("prop_{}", target.name)
                })
        })
        .collect();
    let mut append_error = |name: String, span, file| {
        let error = VerificationResult::VerificationError {
            name,
            category: match failure.kind {
                FailureKind::Internal => VerificationErrorCategory::Internal,
                FailureKind::Timeout => VerificationErrorCategory::Timeout,
            },
            phase: VerificationPhase::Worker,
            backend: backend.to_owned(),
            reason: failure.reason.clone(),
            completed_results: Vec::new(),
            span,
            file,
        };
        on_result(&error);
        results.push(error);
    };
    if missing.is_empty() {
        append_error("solver_worker".to_owned(), None, None);
    } else {
        for target in missing {
            let (span, file) = target_source(ir, target);
            append_error(target.name.clone(), span, file);
        }
    }
    results
}

fn retain_backend_results(
    left: Vec<VerificationResult>,
    mut right: Vec<VerificationResult>,
) -> Vec<VerificationResult> {
    use crate::verify::{solver::SolverFamily, CompletedBackendResult};
    let mut results = Vec::new();
    for lhs in left {
        let Some(index) = right.iter().position(|rhs| rhs.name() == lhs.name()) else {
            results.push(lhs);
            continue;
        };
        let rhs = right.remove(index);
        let (mut error, completed, backend) =
            if matches!(rhs, VerificationResult::VerificationError { .. }) {
                (rhs, lhs, "z3")
            } else if matches!(lhs, VerificationResult::VerificationError { .. }) {
                (lhs, rhs, "cvc5")
            } else {
                results.extend(crate::verify::reconcile_solver_results(
                    SolverFamily::Z3,
                    vec![lhs],
                    SolverFamily::Cvc5,
                    vec![rhs],
                ));
                continue;
            };
        if let VerificationResult::VerificationError {
            completed_results,
            reason,
            ..
        } = &mut error
        {
            reason.push_str(&format!("; completed {backend} verdict: {completed}"));
            completed_results.push(CompletedBackendResult {
                backend: backend.to_owned(),
                result: Box::new(completed),
            });
        }
        results.push(error);
    }
    results.extend(right);
    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_transport_preserves_every_binary64_bit() {
        use crate::ir::types::{with_transport_encoding, LitVal};
        for value in [
            0.1,
            -0.0,
            f64::MIN_POSITIVE,
            f64::INFINITY,
            f64::from_bits(0x7ff8_0000_0000_0042),
        ] {
            let bytes =
                with_transport_encoding(|| serde_json::to_vec(&LitVal::Float { value })).unwrap();
            let decoded: LitVal = serde_json::from_slice(&bytes).unwrap();
            let LitVal::Float { value: actual } = decoded else {
                panic!("float changed kind")
            };
            assert_eq!(actual.to_bits(), value.to_bits());
        }
    }

    #[test]
    fn worker_transport_preserves_ir_values_defaults_and_source_locations() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("transport.ab");
        std::fs::write(
            &path,
            r"
entity Numbers {
  exact: int = 18446744073709551616;
  rational: real = 0.1234567890123456789;
  empty: Seq<int> = Seq();
}
fn identity_value(x: int): int ensures result == x { x }
",
        )
        .unwrap();
        let lowered = crate::driver::lower_files(&[path]).unwrap();
        assert!(
            lowered.diagnostics.iter().all(|d| !d.is_error()),
            "{:?}",
            lowered.diagnostics
        );
        let request = WorkerRequest {
            ir: lowered.ir_program,
            config: crate::verify::VerifyConfig::default(),
        };
        let bytes = encode_request(&request).unwrap();
        let decoded: WorkerRequest = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(decoded.ir, request.ir);
        let public_export = serde_json::to_value(&request.ir).unwrap();
        assert!(public_export["functions"][0].get("span").is_none());
        assert!(public_export["functions"][0].get("file").is_none());
    }

    fn shell(script: &str) -> Command {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", script]);
        command
    }

    fn result_line() -> String {
        serde_json::to_string(&WorkerMessage::Result {
            result: VerificationResult::FnContractProved {
                name: "completed".to_owned(),
                time_ms: 1,
                span: None,
                file: None,
            },
        })
        .unwrap()
    }

    #[test]
    fn supervisor_preserves_results_before_native_exit() {
        let command = shell(&format!(
            "printf '%s\\n' '{}'; printf 'native fatal' >&2; exit 7",
            result_line()
        ));
        let output = run_worker(command, Vec::new(), Duration::from_secs(2));
        assert_eq!(output.results.len(), 1);
        let failure = output.failure.unwrap();
        assert_eq!(failure.kind, FailureKind::Internal);
        assert!(failure.reason.contains("native fatal") && failure.reason.contains('7'));
    }

    #[test]
    fn supervisor_requires_complete_valid_protocol() {
        for script in ["printf 'not-json\\n'", "exit 0"] {
            let output = run_worker(shell(script), Vec::new(), Duration::from_secs(2));
            assert_eq!(output.failure.unwrap().kind, FailureKind::Internal);
        }
    }

    #[test]
    fn supervisor_accepts_a_completed_successful_run() {
        let command = shell(&format!(
            "printf '%s\\n' '{}' '{{\"message\":\"complete\",\"count\":1}}'",
            result_line()
        ));
        let output = run_worker(command, Vec::new(), Duration::from_secs(2));
        assert_eq!(output.results.len(), 1);
        assert!(output.failure.is_none());
    }

    #[test]
    fn supervisor_enforces_deadline_even_without_solver_cancellation() {
        let output = run_worker(shell("exec sleep 1"), Vec::new(), Duration::from_millis(10));
        assert_eq!(output.failure.unwrap().kind, FailureKind::Timeout);
    }
}
