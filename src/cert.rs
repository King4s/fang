use std::fs;
use std::path::Path;

use crate::ast::CheckedProgram;
use crate::json::{parse_json, JsonValue};
use crate::prover::SolverMode;
use crate::stdlib;
use crate::{FnStatus, VerificationReport};

const CERT_SCHEMA: &str = "fang.proof-certificate/v1";

/// Pure-Rust zero-dependency SHA-256 (FIPS 180-4) returning lowercase hex.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in msg.chunks(64) {
        for (i, word) in w[..16].iter_mut().enumerate() {
            let j = i * 4;
            *word = u32::from_be_bytes([chunk[j], chunk[j + 1], chunk[j + 2], chunk[j + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{:08x}", word));
    }
    out
}

fn solver_label(mode: SolverMode) -> &'static str {
    match mode {
        SolverMode::Builtin => "builtin",
        SolverMode::Z3 => "z3",
        SolverMode::Auto => "auto",
    }
}

#[allow(clippy::too_many_arguments)]
fn canonical_bundle_input(
    version: &str,
    solver: &str,
    verified: bool,
    proved: i64,
    failed: i64,
    unknown: i64,
    entry: &str,
    files: &[(String, String)],
    fns: &[(String, String, i64, i64)],
) -> String {
    let mut s = format!(
        "schema={}\nversion={}\nsolver={}\nverified={}\nproved={}\nfailed={}\nunknown={}\nentry={}\n",
        CERT_SCHEMA, version, solver, verified, proved, failed, unknown, entry
    );
    for (path, hash) in files {
        s.push_str(&format!("file={}={}\n", path, hash));
    }
    for (name, status, reqs, ens) in fns {
        s.push_str(&format!("fn={}={}={}:{}\n", name, status, reqs, ens));
    }
    s
}

/// Generate a tamper-evident SHA-256 proof certificate for a verified Fang module bundle.
pub fn generate_certificate(
    entry: &str,
    files: &[(String, String)],
    checked: &CheckedProgram,
    report: &VerificationReport,
    solver: SolverMode,
) -> JsonValue {
    let version = env!("CARGO_PKG_VERSION");
    let solver_s = solver_label(solver);
    let verified = report.is_ok();
    let proved = report.proved as i64;
    let failed = report.failed as i64;
    let unknown = report.unknown as i64;

    let file_hashes: Vec<(String, String)> = files
        .iter()
        .map(|(p, content)| (p.clone(), sha256_hex(content.as_bytes())))
        .collect();

    let fn_meta: Vec<(String, String, i64, i64)> = checked
        .program
        .functions
        .iter()
        .map(|f| {
            let status = report
                .functions
                .iter()
                .find(|fr| fr.name == f.name)
                .map(|fr| match fr.status {
                    FnStatus::Verified => "verified",
                    FnStatus::Failed => "failed",
                    FnStatus::Trusted => "trusted",
                    FnStatus::Unproved => "unproved",
                })
                .unwrap_or("unknown")
                .to_string();
            (f.name.clone(), status, f.requires.len() as i64, f.ensures.len() as i64)
        })
        .collect();

    let canonical = canonical_bundle_input(
        version,
        solver_s,
        verified,
        proved,
        failed,
        unknown,
        entry,
        &file_hashes,
        &fn_meta,
    );
    let bundle_sha256 = sha256_hex(canonical.as_bytes());

    let files_json = file_hashes
        .into_iter()
        .map(|(p, h)| JsonValue::obj(vec![("path", JsonValue::Str(p)), ("sha256", JsonValue::Str(h))]))
        .collect();
    let fns_json = fn_meta
        .into_iter()
        .map(|(name, status, reqs, ens)| {
            JsonValue::obj(vec![
                ("name", JsonValue::Str(name)),
                ("status", JsonValue::Str(status)),
                ("requires", JsonValue::Int(reqs)),
                ("ensures", JsonValue::Int(ens)),
            ])
        })
        .collect();

    JsonValue::obj(vec![
        ("schema", JsonValue::Str(CERT_SCHEMA.into())),
        ("compiler_version", JsonValue::Str(version.into())),
        ("solver", JsonValue::Str(solver_s.into())),
        ("verified", JsonValue::Bool(verified)),
        ("proved_vcs", JsonValue::Int(proved)),
        ("failed_vcs", JsonValue::Int(failed)),
        ("unknown_vcs", JsonValue::Int(unknown)),
        ("entry", JsonValue::Str(entry.into())),
        ("files", JsonValue::Array(files_json)),
        ("functions", JsonValue::Array(fns_json)),
        ("bundle_sha256", JsonValue::Str(bundle_sha256)),
    ])
}

/// Verify a proof certificate and optionally re-run the verifier (`reprove = true`).
pub fn verify_certificate_with_reprove(
    cert_json: &str,
    reprove: bool,
    solver: SolverMode,
) -> Result<JsonValue, String> {
    let res = verify_certificate(cert_json)?;
    if !reprove {
        return Ok(res);
    }
    let mut valid = res.get("valid").and_then(|v| v.as_bool()).unwrap_or(false);
    let mut mismatches: Vec<String> = match res.get("mismatches") {
        Some(JsonValue::Array(arr)) => arr
            .iter()
            .filter_map(|v| v.as_str().map(|s| s.to_string()))
            .collect(),
        _ => Vec::new(),
    };
    let entry = res.get("entry").and_then(|v| v.as_str()).unwrap_or("").to_string();
    let mut proved_vcs = get_i64(&res, "proved_vcs").unwrap_or(0);
    if valid {
        match crate::check_file(Path::new(&entry)) {
            Ok((_, checked)) => {
                let rep = crate::verify_program(&checked, solver);
                proved_vcs = rep.proved as i64;
                if !rep.is_ok() {
                    valid = false;
                    mismatches.push(format!(
                        "reprove failed: {} failed, {} unknown out of {} VCs",
                        rep.failed, rep.unknown, rep.total_vcs
                    ));
                }
            }
            Err((_, diags)) => {
                valid = false;
                let first = diags
                    .first()
                    .map(|d| format!("{}: {}", d.code, d.message))
                    .unwrap_or_else(|| "typecheck failed".into());
                mismatches.push(format!("reprove failed to check '{}': {}", entry, first));
            }
        }
    }
    Ok(JsonValue::obj(vec![
        ("valid", JsonValue::Bool(valid)),
        ("entry", JsonValue::Str(entry)),
        ("proved_vcs", JsonValue::Int(proved_vcs)),
        ("reproved", JsonValue::Bool(true)),
        (
            "mismatches",
            JsonValue::Array(mismatches.into_iter().map(JsonValue::Str).collect()),
        ),
    ]))
}

/// Normalize a file path relative to the current working directory using forward slashes.
pub fn normalize_cert_path(p: &str) -> String {
    if stdlib::lookup(p).is_some() {
        return p.replace('\\', "/");
    }
    if let Ok(base) = std::env::current_dir() {
        if let Ok(rel) = Path::new(p).strip_prefix(&base) {
            return rel.to_string_lossy().replace('\\', "/");
        }
    }
    p.replace('\\', "/")
}

/// Verify a serialized proof certificate against current files on disk (and embedded stdlib).
pub fn verify_certificate(cert_json: &str) -> Result<JsonValue, String> {
    let cert = parse_json(cert_json).map_err(|e| format!("invalid certificate JSON: {}", e))?;
    let mut mismatches: Vec<String> = Vec::new();

    let schema = cert.get("schema").and_then(|v| v.as_str()).unwrap_or("");
    if schema != CERT_SCHEMA {
        mismatches.push(format!("invalid schema '{}'; expected '{}'", schema, CERT_SCHEMA));
    }
    let version = cert.get("compiler_version").and_then(|v| v.as_str()).unwrap_or("");
    let solver = cert.get("solver").and_then(|v| v.as_str()).unwrap_or("");
    let verified = cert.get("verified").and_then(|v| v.as_bool()).unwrap_or(false);
    if !verified {
        mismatches.push("certificate records verified=false".into());
    }
    let proved = get_i64(&cert, "proved_vcs").unwrap_or(-1);
    let failed = get_i64(&cert, "failed_vcs").unwrap_or(-1);
    let unknown = get_i64(&cert, "unknown_vcs").unwrap_or(-1);
    let entry = cert.get("entry").and_then(|v| v.as_str()).unwrap_or("");
    let recorded_bundle = cert.get("bundle_sha256").and_then(|v| v.as_str()).unwrap_or("");

    let mut file_pairs: Vec<(String, String)> = Vec::new();
    if let Some(JsonValue::Array(files)) = cert.get("files") {
        for item in files {
            let p = item.get("path").and_then(|v| v.as_str()).unwrap_or("");
            let expected = item.get("sha256").and_then(|v| v.as_str()).unwrap_or("");
            file_pairs.push((p.to_string(), expected.to_string()));
            let actual_bytes = if let Some(embedded) = stdlib::lookup(p) {
                Some(embedded.as_bytes().to_vec())
            } else {
                fs::read(Path::new(p)).ok()
            };
            match actual_bytes {
                Some(bytes) => {
                    let actual = sha256_hex(&bytes);
                    if actual != expected {
                        mismatches.push(format!("sha256 mismatch for '{}'", p));
                    }
                }
                None => mismatches.push(format!("missing file '{}'", p)),
            }
        }
    } else {
        mismatches.push("certificate missing 'files' array".into());
    }

    let mut fn_meta: Vec<(String, String, i64, i64)> = Vec::new();
    if let Some(JsonValue::Array(fns)) = cert.get("functions") {
        for item in fns {
            let name = item.get("name").and_then(|v| v.as_str()).unwrap_or("").to_string();
            let status = item.get("status").and_then(|v| v.as_str()).unwrap_or("").to_string();
            let reqs = get_i64(item, "requires").unwrap_or(-1);
            let ens = get_i64(item, "ensures").unwrap_or(-1);
            fn_meta.push((name, status, reqs, ens));
        }
    } else {
        mismatches.push("certificate missing 'functions' array".into());
    }

    let canonical = canonical_bundle_input(
        version,
        solver,
        verified,
        proved,
        failed,
        unknown,
        entry,
        &file_pairs,
        &fn_meta,
    );
    let expected_bundle = sha256_hex(canonical.as_bytes());
    if expected_bundle != recorded_bundle {
        mismatches.push("bundle_sha256 mismatch (certificate tampered)".into());
    }

    Ok(JsonValue::obj(vec![
        ("valid", JsonValue::Bool(mismatches.is_empty())),
        ("entry", JsonValue::Str(entry.into())),
        ("proved_vcs", JsonValue::Int(proved)),
        (
            "mismatches",
            JsonValue::Array(mismatches.into_iter().map(JsonValue::Str).collect()),
        ),
    ]))
}

fn get_i64(obj: &JsonValue, key: &str) -> Option<i64> {
    match obj.get(key) {
        Some(JsonValue::Int(n)) => Some(*n),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_matches_nist_abc() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
