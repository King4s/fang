use std::collections::HashMap;

use crate::ast::{Diagnostic, Type};
use crate::interp::{eval_call, Value};
use crate::json::JsonValue;
use crate::prover::{ProofOutcome, SolverMode};
use crate::{check_source, verify_program};

#[derive(Debug, Clone)]
pub struct WitnessEntry {
    pub function: String,
    pub vc_kind: String,
    pub description: String,
    pub inputs: Vec<(String, String)>,
    pub confirmed_runtime_bug: bool,
    pub runtime_error: Option<String>,
    pub repro_test: Option<String>,
}

/// Replay prover counterexamples directly in the checked interpreter to confirm real runtime
/// crashes and emit copy-pasteable `#[test]` regression functions for AI agents.
pub fn generate_witnesses(
    source: &str,
    solver: SolverMode,
) -> Result<Vec<WitnessEntry>, Vec<Diagnostic>> {
    let checked = check_source(source)?;
    let report = verify_program(&checked, solver);
    let mut out = Vec::new();

    for failed in &report.failures {
        let ProofOutcome::Refuted { counterexample } = &failed.outcome else {
            continue;
        };
        let vc = &failed.vc;
        let Some(func) = checked.fn_map.get(&vc.function) else {
            continue;
        };

        let model: HashMap<&str, &str> = counterexample
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();

        let mut args: Vec<Value> = Vec::new();
        let mut arg_lits: Vec<String> = Vec::new();
        let mut inputs: Vec<(String, String)> = Vec::new();
        let mut can_build = true;
        let mut can_emit_test = true;

        for p in &func.params {
            let raw = model.get(p.name.as_str()).copied();
            match build_arg(&p.ty, &p.name, raw, &model) {
                Some((val, lit, disp, test_ok)) => {
                    args.push(val);
                    arg_lits.push(lit);
                    inputs.push((p.name.clone(), disp));
                    if !test_ok {
                        can_emit_test = false;
                    }
                }
                None => {
                    can_build = false;
                    break;
                }
            }
        }

        let (confirmed_runtime_bug, runtime_error) = if can_build {
            match eval_call(&checked, &func.name, args.clone()) {
                Ok(_) => {
                    if let Some((probed_args, msg)) = probe_f64_witness(&checked, &func.name, &func.params, &args) {
                        inputs.clear();
                        arg_lits.clear();
                        for (p, v) in func.params.iter().zip(probed_args.iter()) {
                            let disp = format_witness_val(v);
                            inputs.push((p.name.clone(), disp.clone()));
                            arg_lits.push(disp);
                            if let Value::Float(fv) = v {
                                if !fv.is_finite() {
                                    can_emit_test = false;
                                }
                            }
                        }
                        (true, Some(msg))
                    } else {
                        (false, None)
                    }
                }
                Err(msg) => (true, Some(msg)),
            }
        } else {
            (false, None)
        };

        let repro_test = if can_build && can_emit_test {
            let safe_fn = func.name.replace(|c: char| !c.is_alphanumeric(), "_");
            Some(format!(
                "#[test]\nfn repro_{}_{}() {{\n    let _ = {}({});\n}}",
                safe_fn,
                vc.id,
                func.name,
                arg_lits.join(", ")
            ))
        } else {
            None
        };

        out.push(WitnessEntry {
            function: vc.function.clone(),
            vc_kind: vc.kind.to_string(),
            description: vc.description.clone(),
            inputs,
            confirmed_runtime_bug,
            runtime_error,
            repro_test,
        });
    }

    Ok(out)
}

fn build_arg(
    ty: &Type,
    name: &str,
    raw: Option<&str>,
    model: &HashMap<&str, &str>,
) -> Option<(Value, String, String, bool)> {
    match ty {
        Type::I64 | Type::U64 | Type::I32 | Type::U32 | Type::U8 | Type::Usize => {
            let (lo, hi) = ty.int_bounds().unwrap();
            let parsed = raw
                .and_then(|s| s.parse::<i128>().ok())
                .unwrap_or(0)
                .clamp(lo, hi);
            let s = parsed.to_string();
            Some((Value::Int(parsed), s.clone(), s, true))
        }
        Type::F64 => {
            let parsed = raw.and_then(|s| s.parse::<f64>().ok()).unwrap_or(0.0);
            let lit = if parsed.fract() == 0.0 {
                format!("{:.1}", parsed)
            } else {
                parsed.to_string()
            };
            Some((Value::Float(parsed), lit.clone(), lit, true))
        }
        Type::Bool => {
            let b = matches!(raw, Some("true") | Some("1"));
            let s = b.to_string();
            Some((Value::Bool(b), s.clone(), s, true))
        }
        Type::Str | Type::String => {
            Some((Value::Str(String::new()), "\"\"".into(), "\"\"".into(), true))
        }
        Type::Slice(elem) | Type::MutSlice(elem) | Type::Vec(elem) => {
            let len_key = format!("len({})", name);
            let n = model
                .get(len_key.as_str())
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(0)
                .min(8);
            let zero = default_elem(elem)?;
            let elems = vec![zero.0; n];
            let lits = vec![zero.1; n];
            let disp = format!("[{}]", lits.join(", "));
            let test_ok = matches!(ty, Type::Slice(_) | Type::MutSlice(_));
            Some((Value::Array(elems), disp.clone(), disp, test_ok))
        }
        Type::Array(elem, n) if *n <= 16 => {
            let zero = default_elem(elem)?;
            let elems = vec![zero.0; *n];
            let lits = vec![zero.1; *n];
            let disp = format!("[{}]", lits.join(", "));
            Some((Value::Array(elems), disp.clone(), disp, true))
        }
        _ => None,
    }
}

fn default_elem(ty: &Type) -> Option<(Value, String)> {
    match ty {
        Type::I64 | Type::U64 | Type::I32 | Type::U32 | Type::U8 | Type::Usize => {
            Some((Value::Int(0), "0".into()))
        }
        Type::F64 => Some((Value::Float(0.0), "0.0".into())),
        Type::Bool => Some((Value::Bool(false), "false".into())),
        _ => None,
    }
}

pub fn witnesses_to_json(entries: &[WitnessEntry]) -> JsonValue {
    let items: Vec<JsonValue> = entries
        .iter()
        .map(|w| {
            let inputs = w
                .inputs
                .iter()
                .map(|(k, v)| (k.as_str(), JsonValue::Str(v.clone())))
                .collect();
            JsonValue::obj(vec![
                ("function", JsonValue::Str(w.function.clone())),
                ("vc_kind", JsonValue::Str(w.vc_kind.clone())),
                ("description", JsonValue::Str(w.description.clone())),
                ("inputs", JsonValue::obj(inputs)),
                ("confirmed_runtime_bug", JsonValue::Bool(w.confirmed_runtime_bug)),
                (
                    "runtime_error",
                    w.runtime_error
                        .clone()
                        .map(JsonValue::Str)
                        .unwrap_or(JsonValue::Null),
                ),
                (
                    "repro_test",
                    w.repro_test
                        .clone()
                        .map(JsonValue::Str)
                        .unwrap_or(JsonValue::Null),
                ),
            ])
        })
        .collect();
    JsonValue::obj(vec![
        ("witness_count", JsonValue::Int(entries.len() as i64)),
        (
            "confirmed_bugs",
            JsonValue::Int(entries.iter().filter(|w| w.confirmed_runtime_bug).count() as i64),
        ),
        ("witnesses", JsonValue::Array(items)),
    ])
}

const F64_PROBES: &[f64] = &[
    -1.0,
    0.0,
    0.5,
    1.0,
    2.0,
    -0.5,
    1e20,
    0.1,
    0.2,
    0.3,
    f64::NAN,
    f64::INFINITY,
    f64::NEG_INFINITY,
];

fn format_witness_val(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Float(f) => {
            if f.is_nan() {
                "NaN".into()
            } else if f.is_infinite() {
                if f.is_sign_positive() { "inf".into() } else { "-inf".into() }
            } else if f.fract() == 0.0 && f.abs() < 1e15 {
                format!("{:.1}", f)
            } else {
                format!("{}", f)
            }
        }
        Value::Bool(b) => b.to_string(),
        Value::Str(s) => format!("{:?}", s),
        Value::Array(elems) => {
            let parts: Vec<String> = elems.iter().map(format_witness_val).collect();
            format!("[{}]", parts.join(", "))
        }
        _ => "?".into(),
    }
}

fn probe_f64_witness(
    checked: &crate::ast::CheckedProgram,
    fn_name: &str,
    params: &[crate::ast::Param],
    base_args: &[Value],
) -> Option<(Vec<Value>, String)> {
    let f64_idxs: Vec<usize> = params
        .iter()
        .enumerate()
        .filter(|(_, p)| p.ty == Type::F64)
        .map(|(i, _)| i)
        .collect();
    if f64_idxs.is_empty() {
        return None;
    }
    let mut attempts = 0usize;
    let max_attempts = 64usize;

    // First vary each f64 parameter independently.
    for &idx in &f64_idxs {
        for &pv in F64_PROBES {
            if attempts >= max_attempts {
                return None;
            }
            let mut trial = base_args.to_vec();
            trial[idx] = Value::Float(pv);
            attempts += 1;
            if let Err(msg) = eval_call(checked, fn_name, trial.clone()) {
                return Some((trial, msg));
            }
        }
    }

    // If multiple f64 params exist, also try uniform probe vectors.
    if f64_idxs.len() > 1 {
        for &pv in F64_PROBES {
            if attempts >= max_attempts {
                return None;
            }
            let mut trial = base_args.to_vec();
            for &idx in &f64_idxs {
                trial[idx] = Value::Float(pv);
            }
            attempts += 1;
            if let Err(msg) = eval_call(checked, fn_name, trial.clone()) {
                return Some((trial, msg));
            }
        }
    }
    None
}
