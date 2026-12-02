//! QA output formatting — human-readable and machine-readable output.

use super::exec::{QueryResult, TransitionInfo, Verb};

/// Format a QA result for human-readable terminal output.
pub fn format_result(verb: Verb, result: &QueryResult) -> String {
    match result {
        QueryResult::Bool(b) => {
            if verb == Verb::Assert {
                if *b {
                    "PASS".to_owned()
                } else {
                    "FAIL".to_owned()
                }
            } else {
                b.to_string()
            }
        }
        QueryResult::BoolWithMode { value, mode } => {
            if verb == Verb::Assert {
                if *value {
                    format!("PASS [{mode}]")
                } else {
                    format!("FAIL [{mode}]")
                }
            } else {
                format!("{value} [{mode}]")
            }
        }
        QueryResult::StateSet(states) => {
            if states.is_empty() {
                "(none)".to_owned()
            } else {
                states
                    .iter()
                    .map(|s| format!("@{s}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        }
        QueryResult::Path(steps) => {
            if steps.is_empty() {
                "(no path)".to_owned()
            } else if verb == Verb::Explain
                && steps
                    .iter()
                    .any(|(action, _)| action.contains("(interleavable,"))
            {
                format!(
                    "{}\nnote: structural summary. Interleavable operations appear once per statement boundary; other invocations may interleave between boundaries and are not modeled here. `abide verify` checks the exact interleavings.",
                    format_path(steps)
                )
            } else {
                format_path(steps)
            }
        }
        QueryResult::NameList(names) => {
            if names.is_empty() {
                "(none)".to_owned()
            } else {
                names.join(", ")
            }
        }
        QueryResult::Transitions(transitions) => {
            if transitions.is_empty() {
                "(none)".to_owned()
            } else {
                format_transitions(transitions)
            }
        }
        QueryResult::Table { columns, rows } => format_table(columns, rows),
        QueryResult::Error(msg) => format!("error: {msg}"),
    }
}

/// Format a path as `@From -> action -> @To -> action -> @Final`
fn format_path(steps: &[(String, String)]) -> String {
    let mut parts = Vec::new();
    if let Some((action, target)) = steps.first() {
        // We don't have the starting state in the path, so start from the first action
        parts.push(format!("{action} -> @{target}"));
    }
    for (action, target) in steps.iter().skip(1) {
        parts.push(format!("{action} -> @{target}"));
    }
    parts.join(" -> ")
}

/// Format transition edges.
fn format_transitions(transitions: &[TransitionInfo]) -> String {
    transitions
        .iter()
        .map(|t| format!("@{} -> {} -> @{}", t.from, t.action, t.to))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Format a table with aligned columns.
fn format_table(columns: &[String], rows: &[Vec<String>]) -> String {
    if rows.is_empty() {
        return "(no results)".to_owned();
    }

    // Calculate column widths
    let mut widths: Vec<usize> = columns.iter().map(String::len).collect();
    for row in rows {
        for (width, cell) in widths.iter_mut().zip(row) {
            *width = (*width).max(cell.len());
        }
    }

    let mut output = String::new();

    // Header
    let header: Vec<String> = columns
        .iter()
        .enumerate()
        .map(|(i, col)| format!("{:width$}", col, width = widths[i]))
        .collect();
    output.push_str(&header.join("  "));
    output.push('\n');

    // Separator
    let sep: Vec<String> = widths.iter().map(|w| "-".repeat(*w)).collect();
    output.push_str(&sep.join("  "));
    output.push('\n');

    // Rows
    for row in rows {
        let cells: Vec<String> = row
            .iter()
            .enumerate()
            .map(|(i, cell)| {
                let w = widths.get(i).copied().unwrap_or(cell.len());
                format!("{cell:w$}")
            })
            .collect();
        output.push_str(&cells.join("  "));
        output.push('\n');
    }

    output
}

/// Format a result as JSON (for `--format json`).
pub fn format_result_json(verb: Verb, result: &QueryResult) -> String {
    let verb_str = match verb {
        Verb::Ask => "ask",
        Verb::Explain => "explain",
        Verb::Assert => "assert",
    };

    #[derive(serde::Serialize)]
    struct Envelope<'a> {
        verb: &'a str,
        status: &'a str,
        #[serde(flatten)]
        payload: Payload<'a>,
    }
    #[derive(serde::Serialize)]
    #[serde(untagged)]
    enum Payload<'a> {
        Bool {
            value: bool,
        },
        BoolWithMode {
            value: bool,
            mode: &'a str,
        },
        States {
            states: &'a [String],
        },
        Names {
            names: &'a [String],
        },
        Path {
            path: Vec<Step<'a>>,
        },
        Transitions {
            transitions: Vec<Transition<'a>>,
        },
        Table {
            columns: &'a [String],
            rows: &'a [Vec<String>],
        },
        Error {
            message: &'a str,
        },
    }
    #[derive(serde::Serialize)]
    struct Step<'a> {
        action: &'a str,
        state: &'a str,
    }
    #[derive(serde::Serialize)]
    struct Transition<'a> {
        action: &'a str,
        from: &'a str,
        to: &'a str,
    }

    let status = match result {
        QueryResult::Error(_) => "error",
        QueryResult::Bool(value) | QueryResult::BoolWithMode { value, .. }
            if verb == Verb::Assert =>
        {
            if *value {
                "pass"
            } else {
                "fail"
            }
        }
        _ => "ok",
    };
    let payload = match result {
        QueryResult::Bool(value) => Payload::Bool { value: *value },
        QueryResult::BoolWithMode { value, mode } => Payload::BoolWithMode {
            value: *value,
            mode,
        },
        QueryResult::StateSet(states) => Payload::States { states },
        QueryResult::NameList(names) => Payload::Names { names },
        QueryResult::Path(steps) => Payload::Path {
            path: steps
                .iter()
                .map(|(action, state)| Step { action, state })
                .collect(),
        },
        QueryResult::Transitions(transitions) => Payload::Transitions {
            transitions: transitions
                .iter()
                .map(|t| Transition {
                    action: &t.action,
                    from: &t.from,
                    to: &t.to,
                })
                .collect(),
        },
        QueryResult::Table { columns, rows } => Payload::Table { columns, rows },
        QueryResult::Error(message) => Payload::Error { message },
    };
    serde_json::to_string(&Envelope {
        verb: verb_str,
        status,
        payload,
    })
    .expect("QA result strings and arrays are JSON serializable")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qa_reporting_json_round_trips_all_text_fields() {
        let text = "quoted \"value\" \\ newline\n tab\t control\u{0001} λ";
        let cases = [
            (QueryResult::Error(text.into()), "message"),
            (QueryResult::NameList(vec![text.into()]), "names"),
            (QueryResult::StateSet(vec![text.into()]), "states"),
            (
                QueryResult::BoolWithMode {
                    value: true,
                    mode: text.into(),
                },
                "mode",
            ),
        ];
        for (result, key) in cases {
            let encoded = format_result_json(Verb::Ask, &result);
            let decoded: serde_json::Value = serde_json::from_str(&encoded).expect("valid JSON");
            let actual = if decoded[key].is_array() {
                &decoded[key][0]
            } else {
                &decoded[key]
            };
            assert_eq!(actual, text);
        }
        let decoded: serde_json::Value = serde_json::from_str(&format_result_json(
            Verb::Ask,
            &QueryResult::Path(vec![(text.into(), text.into())]),
        ))
        .unwrap();
        assert_eq!(decoded["path"][0]["action"], text);
        assert_eq!(decoded["path"][0]["state"], text);
    }

    #[test]
    fn qa_reporting_json_retains_table_and_transition_payloads() {
        let table = QueryResult::Table {
            columns: vec!["a\"b".into()],
            rows: vec![vec!["c\nd".into()]],
        };
        let decoded: serde_json::Value =
            serde_json::from_str(&format_result_json(Verb::Explain, &table)).unwrap();
        assert_eq!(decoded["columns"], serde_json::json!(["a\"b"]));
        assert_eq!(decoded["rows"], serde_json::json!([["c\nd"]]));
        let transitions = QueryResult::Transitions(vec![TransitionInfo {
            action: "go\"".into(),
            from: "A".into(),
            to: "B".into(),
        }]);
        let decoded: serde_json::Value =
            serde_json::from_str(&format_result_json(Verb::Ask, &transitions)).unwrap();
        assert_eq!(
            decoded["transitions"],
            serde_json::json!([{ "action": "go\"", "from": "A", "to": "B" }])
        );
    }

    #[test]
    fn fmt_bool_ask() {
        assert_eq!(format_result(Verb::Ask, &QueryResult::Bool(true)), "true");
        assert_eq!(format_result(Verb::Ask, &QueryResult::Bool(false)), "false");
    }

    #[test]
    fn fmt_bool_assert() {
        assert_eq!(
            format_result(Verb::Assert, &QueryResult::Bool(true)),
            "PASS"
        );
        assert_eq!(
            format_result(Verb::Assert, &QueryResult::Bool(false)),
            "FAIL"
        );
    }

    #[test]
    fn fmt_state_set() {
        let result = QueryResult::StateSet(vec!["Shipped".into(), "Cancelled".into()]);
        let output = format_result(Verb::Ask, &result);
        assert!(output.contains("@Shipped"));
        assert!(output.contains("@Cancelled"));
    }

    #[test]
    fn fmt_path() {
        let result = QueryResult::Path(vec![
            ("submit".into(), "Confirmed".into()),
            ("ship".into(), "Shipped".into()),
        ]);
        let output = format_result(Verb::Ask, &result);
        assert!(output.contains("submit"));
        assert!(output.contains("@Confirmed"));
        assert!(output.contains("ship"));
        assert!(output.contains("@Shipped"));
    }

    #[test]
    fn fmt_empty_path() {
        let output = format_result(Verb::Ask, &QueryResult::Path(vec![]));
        assert_eq!(output, "(no path)");
    }

    #[test]
    fn fmt_name_list() {
        let result = QueryResult::NameList(vec!["Order".into(), "Payment".into()]);
        let output = format_result(Verb::Ask, &result);
        assert!(output.contains("Order"));
        assert!(output.contains("Payment"));
    }

    #[test]
    fn fmt_table() {
        let result = QueryResult::Table {
            columns: vec!["entity".into(), "field".into(), "state".into()],
            rows: vec![
                vec!["Order".into(), "status".into(), "Shipped".into()],
                vec!["Order".into(), "status".into(), "Cancelled".into()],
            ],
        };
        let output = format_result(Verb::Ask, &result);
        assert!(output.contains("entity"));
        assert!(output.contains("Shipped"));
        assert!(output.contains("Cancelled"));
    }

    #[test]
    fn fmt_assert_bool_with_mode_uses_pass_fail_and_mode() {
        let pass = QueryResult::BoolWithMode {
            value: true,
            mode: "bounded".into(),
        };
        let fail = QueryResult::BoolWithMode {
            value: false,
            mode: "bounded".into(),
        };

        assert_eq!(format_result(Verb::Assert, &pass), "PASS [bounded]");
        assert_eq!(format_result(Verb::Assert, &fail), "FAIL [bounded]");
        assert_eq!(format_result(Verb::Ask, &pass), "true [bounded]");
    }

    #[test]
    fn fmt_transitions_prints_one_edge_per_line() {
        let result = QueryResult::Transitions(vec![
            TransitionInfo {
                from: "Draft".into(),
                action: "submit".into(),
                to: "Submitted".into(),
            },
            TransitionInfo {
                from: "Submitted".into(),
                action: "approve".into(),
                to: "Approved".into(),
            },
        ]);

        assert_eq!(
            format_result(Verb::Ask, &result),
            "@Draft -> submit -> @Submitted\n@Submitted -> approve -> @Approved"
        );
    }

    #[test]
    fn fmt_table_aligns_columns_to_widest_cell() {
        let result = QueryResult::Table {
            columns: vec!["name".into(), "state".into()],
            rows: vec![
                vec!["Order".into(), "Paid".into()],
                vec!["CustomerAccount".into(), "Suspended".into()],
            ],
        };

        assert_eq!(
            format_result(Verb::Ask, &result),
            "name             state    \n---------------  ---------\nOrder            Paid     \nCustomerAccount  Suspended\n"
        );
    }

    #[test]
    fn fmt_json_bool() {
        let json = format_result_json(Verb::Assert, &QueryResult::Bool(true));
        assert!(json.contains("\"status\":\"pass\""));
        assert!(json.contains("\"value\":true"));
    }

    #[test]
    fn fmt_json_bool_with_mode_uses_assert_status_and_mode_payload() {
        let result = QueryResult::BoolWithMode {
            value: false,
            mode: "unbounded".into(),
        };

        assert_eq!(
            format_result_json(Verb::Assert, &result),
            "{\"verb\":\"assert\",\"status\":\"fail\",\"value\":false,\"mode\":\"unbounded\"}"
        );
        assert_eq!(
            format_result_json(Verb::Ask, &result),
            "{\"verb\":\"ask\",\"status\":\"ok\",\"value\":false,\"mode\":\"unbounded\"}"
        );
    }

    #[test]
    fn fmt_json_structured_results_include_payloads() {
        assert_eq!(
            format_result_json(
                Verb::Ask,
                &QueryResult::StateSet(vec!["Open".into(), "Closed".into()])
            ),
            "{\"verb\":\"ask\",\"status\":\"ok\",\"states\":[\"Open\",\"Closed\"]}"
        );
        assert_eq!(
            format_result_json(
                Verb::Ask,
                &QueryResult::NameList(vec!["Order".into(), "Ticket".into()])
            ),
            "{\"verb\":\"ask\",\"status\":\"ok\",\"names\":[\"Order\",\"Ticket\"]}"
        );
        assert_eq!(
            format_result_json(
                Verb::Ask,
                &QueryResult::Path(vec![("submit".into(), "Submitted".into())])
            ),
            "{\"verb\":\"ask\",\"status\":\"ok\",\"path\":[{\"action\":\"submit\",\"state\":\"Submitted\"}]}"
        );
    }

    #[test]
    fn fmt_json_error() {
        let json = format_result_json(Verb::Ask, &QueryResult::Error("not found".into()));
        assert!(json.contains("\"status\":\"error\""));
        assert!(json.contains("not found"));
    }
}
