use std::fs;
use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::cert::{generate_certificate, verify_certificate};
use fang::prover::SolverMode;
use fang::{check_file, run_interpreted, verify_program};

#[test]
fn ai_broker_policy_verifies_certifies_and_exports_all_targets() {
    let entry = Path::new("examples/ai_broker_policy.fg");
    let src = fs::read_to_string(entry).expect("examples/ai_broker_policy.fg must exist");

    let (files, checked) =
        check_file(entry).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "ai_broker_policy verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );

    // 1. Interpreter runtime checks across all policy functions & edge cases
    let out = run_interpreted(&src).unwrap();
    assert_eq!(
        out,
        vec![
            "0",     // ok_key ("key-000123")
            "1",     // short_key ("abc")
            "3",     // bad_key (space byte 32)
            "0",     // valid envelope
            "1",     // self-send rejected
            "2",     // empty body rejected
            "3",     // TTL < 60 rejected
            "4",     // max_reply_depth > 4 rejected
            "5",     // reply_depth > max_reply_depth rejected
            "1",     // clamp_list_limit(0)
            "20",    // clamp_list_limit(20)
            "50",    // clamp_list_limit(200)
            "1",     // next_reply_depth(0, 4)
            "255",   // next_reply_depth(4, 4)
            "true",  // Accepted -> Dispatched
            "true",  // Dispatched -> Acknowledged
            "false", // Acknowledged -> Dispatched (terminal)
            "false", // Cancelled -> Accepted (terminal)
            "true",  // autonomous + !interactive + valid token
            "false", // interactive target never auto-woken
            "38411", // broker_frame_checksum("ABCD")
        ]
    );

    // 2. Tamper-evident SHA-256 proof certificate
    let cert_json = generate_certificate(
        "examples/ai_broker_policy.fg",
        &files,
        &checked,
        &rep,
        SolverMode::Builtin,
    )
    .to_json();
    let verified = verify_certificate(&cert_json);
    assert!(
        verified.is_ok(),
        "proof certificate verification failed: {:?}",
        verified.err()
    );

    let base_dir = std::env::temp_dir().join(format!("fang_ai_broker_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base_dir);
    fs::create_dir_all(&base_dir).unwrap();

    // 3. Drop-in Rust compiles with ZERO warnings under `-D warnings`
    let rs_dir = base_dir.join("rust");
    let rs_files = generate_bindings(&checked, entry, "rust", &rs_dir).unwrap();
    let rs_path = &rs_files[0];
    let rlib = rs_dir.join("libai_broker_policy.rlib");
    let rc = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-D", "warnings", "-o"])
        .arg(&rlib)
        .arg(rs_path)
        .output()
        .unwrap();
    assert!(
        rc.status.success(),
        "drop-in Rust failed `-D warnings`:\n{}\n{}",
        String::from_utf8_lossy(&rc.stderr),
        fs::read_to_string(rs_path).unwrap()
    );

    // 4. C11 header exposes byte-slice parameters
    let c_dir = base_dir.join("c");
    let c_files = generate_bindings(&checked, entry, "c", &c_dir).unwrap();
    let h_src = fs::read_to_string(&c_files[0]).unwrap();
    assert!(h_src.contains("uint8_t validate_idempotency_key(const uint8_t* key, size_t key_len);"));
    assert!(h_src.contains("uint16_t broker_frame_checksum(const uint8_t* payload, size_t payload_len);"));

    // 5. Go cgo wrapper accepts []byte and passes gofmt -e
    let go_dir = base_dir.join("go");
    let go_files = generate_bindings(&checked, entry, "go", &go_dir).unwrap();
    let go_path = go_files
        .iter()
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("go"))
        .unwrap();
    let go_src = fs::read_to_string(go_path).unwrap();
    assert!(go_src.contains("func Validate_idempotency_key(key []byte) uint8"));
    assert!(go_src.contains("func Broker_frame_checksum(payload []byte) uint16"));
    if Command::new("gofmt").arg("-e").arg(go_path).output().is_ok() {
        let gf = Command::new("gofmt").arg("-e").arg(go_path).output().unwrap();
        assert!(gf.status.success(), "gofmt failed:\n{}", String::from_utf8_lossy(&gf.stderr));
    }

    // 6. Python ctypes DLL executes live byte-slice & state-machine calls
    let py_dir = base_dir.join("python");
    let _py_files = generate_bindings(&checked, entry, "python", &py_dir).unwrap();
    if let Some(py) = ["python3", "python"].iter().copied().find(|p| {
        Command::new(p)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    }) {
        let py_out = Command::new(py)
            .args([
                "-c",
                &format!(
                    "import sys; sys.path.insert(0, r'{}'); import ai_broker_policy as p;\n\
                     assert p.validate_idempotency_key(b'key-000123') == 0\n\
                     assert p.validate_idempotency_key(b'abc') == 1\n\
                     assert p.validate_idempotency_key(b'a' * 129) == 2\n\
                     assert p.validate_idempotency_key(b'bad key!') == 3\n\
                     assert p.validate_send_envelope(1, 2, 100, 300, 0, 4) == 0\n\
                     assert p.validate_send_envelope(1, 1, 100, 300, 0, 4) == 1\n\
                     assert p.clamp_list_limit(0) == 1\n\
                     assert p.clamp_list_limit(999) == 50\n\
                     assert p.next_reply_depth(4, 4) == 255\n\
                     assert p.can_transition_state(0, 1) is True\n\
                     assert p.can_transition_state(2, 1) is False\n\
                     assert p.is_safe_push_target(True, False, True) is True\n\
                     assert p.is_safe_push_target(True, True, True) is False\n\
                     assert p.broker_frame_checksum(b'ABCD') == 38411\n\
                     assert p.broker_frame_checksum(b'') == 0\n\
                     print('PY_BROKER_OK')",
                    py_dir.display()
                ),
            ])
            .output()
            .unwrap();
        assert!(
            py_out.status.success(),
            "Python AI-broker FFI test failed:\n{}",
            String::from_utf8_lossy(&py_out.stderr)
        );
        assert!(String::from_utf8_lossy(&py_out.stdout).contains("PY_BROKER_OK"));
    }

    let _ = fs::remove_dir_all(&base_dir);
}
