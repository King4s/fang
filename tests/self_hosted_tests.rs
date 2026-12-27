use std::fs;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use fang::audit::audit_program;
use fang::audit_extra::{check_uniqueness, run_contract_mutations, UniquenessStatus};
use fang::bindgen::generate_bindings;
use fang::cert::verify_certificate;
use fang::prover::SolverMode;
use fang::self_hosted::{
    calver_is_newer, clamp_notifier_interval, is_valid_sha256_hex, sleb128_size_i64,
    uleb128_size_u32, wasm_align_up_16,
};
use fang::{check_file, interp, verify_program};

#[test]
fn self_hosted_fang_kernels_verify_match_rust_and_cert() {
    let fg_path = Path::new("fang_core/self_hosted.fg");
    let (_, checked) = check_file(fg_path).expect("self_hosted.fg should typecheck");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "self_hosted.fg should prove 100%, got {:?}", report.failures);
    assert_eq!(report.total_vcs, 65);

    let audit = audit_program(&checked, SolverMode::Builtin);
    assert!(audit.is_strict_clean(), "self_hosted.fg must pass strict audit");
    let uniq = check_uniqueness(&checked, SolverMode::Builtin);
    assert_eq!(uniq.len(), 7);
    for u in &uniq {
        assert!(
            matches!(u.status, UniquenessStatus::OneLiner),
            "expected OneLiner for '{}', got {:?}",
            u.function,
            u.status
        );
    }
    let muts = run_contract_mutations(&checked, SolverMode::Builtin);
    assert!(
        muts.survived.is_empty(),
        "expected 0 surviving mutants on self_hosted.fg, got {:?}",
        muts.survived
    );

    let test_results = interp::run_tests(&checked);
    assert_eq!(test_results.len(), 4);
    for (name, res) in test_results {
        assert!(res.is_ok(), "self_hosted test '{}' failed: {:?}", name, res);
    }

    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let out_dir = std::env::temp_dir().join(format!("fang_self_bindgen_{}", nanos));
    let files = generate_bindings(&checked, fg_path, "rust", &out_dir).expect("bindgen rust");
    let regen = fs::read_to_string(&files[0]).expect("read regenerated rs");
    let committed = fs::read_to_string("src/self_hosted.rs").expect("read src/self_hosted.rs");
    let _ = fs::remove_dir_all(&out_dir);
    assert_eq!(
        regen.replace("\r\n", "\n"),
        committed.replace("\r\n", "\n"),
        "src/self_hosted.rs must match `fang bindgen fang_core/self_hosted.fg --lang rust`"
    );
    assert!(
        !committed.contains("unsafe {"),
        "default Rust bindgen output src/self_hosted.rs must contain 0 unsafe blocks"
    );

    let cert_json = fs::read_to_string("fang_core/self_hosted.cert.json").expect("read cert file");
    let cert_res = verify_certificate(&cert_json).expect("verify cert");
    assert_eq!(
        cert_res.get("valid").and_then(|v| v.as_bool()),
        Some(true),
        "self_hosted.cert.json invalid: {}",
        cert_res.to_json()
    );

    // Exercise the live Rust functions compiled from Fang
    assert!(calver_is_newer(2026, 12, 22, 1244, 2026, 12, 23, 2000));
    assert!(!calver_is_newer(2026, 12, 23, 2000, 2026, 12, 22, 1244));
    assert_eq!(clamp_notifier_interval(0), 5);
    assert_eq!(clamp_notifier_interval(99999), 1440);
    assert!(is_valid_sha256_hex(b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    assert!(!is_valid_sha256_hex(b"bad"));
    assert_eq!(uleb128_size_u32(128), 2);
    assert_eq!(sleb128_size_i64(-65), 2);
    assert_eq!(wasm_align_up_16(17), 32);
}
