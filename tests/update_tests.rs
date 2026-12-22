use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use fang::cert::sha256_hex;
use fang::update::{
    install_from_files, is_newer_version, parse_release_json, parse_version_tuple,
    verify_archive_sha256,
};

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("fang-upd-test-{}-{}-{}", tag, std::process::id(), nanos));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn calver_and_semver_version_comparison() {
    assert_eq!(parse_version_tuple("2026.12.22+1244"), Some((2026, 12, 22, 1244)));
    assert_eq!(parse_version_tuple("2026.12.22-1244"), Some((2026, 12, 22, 1244)));
    assert_eq!(parse_version_tuple("v1.1.0"), Some((1, 1, 0, 0)));
    assert_eq!(parse_version_tuple("not-a-version"), None);

    assert!(!is_newer_version("2026.12.22+1244", "2026.12.22-1244"));
    assert!(is_newer_version("2026.12.22+1244", "2026.12.22-2030"));
    assert!(!is_newer_version("2026.12.22+2030", "2026.12.22-1244"));
    assert!(is_newer_version("2026.12.21+2359", "2026.12.22-0001"));
    assert!(is_newer_version("v1.1.0", "2026.12.22-1244"));
}

#[test]
fn parse_github_release_json_with_utf8_and_floats() {
    let payload = r#"{
        "tag_name": "2026.12.22-1244",
        "html_url": "https://github.com/King4s/fang/releases/tag/2026.12.22-1244",
        "published_at": "2026-12-22T18:58:05Z",
        "body": "Forbedringer: æøå — → \u00e6\u00f8\u00e5 🚀",
        "score": 99.5,
        "ratio": 1.2e3,
        "draft": false,
        "assets": [
            {
                "name": "fang-windows-x64.zip",
                "size": 123456,
                "browser_download_url": "https://example.invalid/fang-windows-x64.zip"
            },
            {
                "name": "fang-windows-x64.zip.sha256",
                "browser_download_url": "https://example.invalid/fang-windows-x64.zip.sha256"
            }
        ]
    }"#;
    let info = parse_release_json(payload).expect("parse release JSON");
    assert_eq!(info.tag_name, "2026.12.22-1244");
    assert_eq!(info.published_at, "2026-12-22T18:58:05Z");
    assert_eq!(info.assets.len(), 2);
    assert_eq!(info.assets[0].name, "fang-windows-x64.zip");
    assert_eq!(
        info.assets[1].download_url,
        "https://example.invalid/fang-windows-x64.zip.sha256"
    );
}

#[test]
fn verify_sha256_accepts_match_and_rejects_tampering() {
    let data = b"fang-release-payload-bytes";
    let digest = sha256_hex(data);
    let upper_file = format!("{}  fang-windows-x64.zip\n", digest.to_ascii_uppercase());
    assert_eq!(
        verify_archive_sha256(data, &upper_file).expect("valid uppercase sha256"),
        digest
    );

    let tampered = b"fang-release-payload-byteZ";
    assert!(verify_archive_sha256(tampered, &upper_file).is_err());
    assert!(verify_archive_sha256(data, "not-a-hash  file.zip").is_err());
}

#[test]
fn offline_install_from_archive_swaps_binary_and_syncs_skill() {
    let root = unique_tmp_dir("offline");
    let stage = root.join("stage");
    let skill_stage = stage.join("skills").join("fang");
    fs::create_dir_all(&skill_stage).expect("create skill stage");

    let bin_name = if cfg!(target_os = "windows") {
        "fang.exe"
    } else {
        "fang"
    };
    let new_bin_src = stage.join(bin_name);
    fs::write(&new_bin_src, b"NEW_FANG_BINARY_V2").expect("write dummy new binary");
    fs::write(skill_stage.join("SKILL.md"), "# Updated Fang Skill v2\n").expect("write skill");

    let archive_path = if cfg!(target_os = "windows") {
        let p = root.join("fang-windows-x64.zip");
        let ps = format!(
            "Compress-Archive -Path '{}','{}' -DestinationPath '{}' -Force",
            new_bin_src.display(),
            stage.join("skills").display(),
            p.display()
        );
        let status = Command::new("powershell.exe")
            .args(["-NoProfile", "-NonInteractive", "-Command", &ps])
            .status()
            .expect("invoke Compress-Archive");
        assert!(status.success(), "Compress-Archive failed");
        p
    } else {
        let p = root.join("fang-unix.tar.gz");
        let status = Command::new("tar")
            .args([
                "-czf",
                &p.to_string_lossy(),
                "-C",
                &stage.to_string_lossy(),
                bin_name,
                "skills",
            ])
            .status()
            .expect("invoke tar");
        assert!(status.success(), "tar failed");
        p
    };

    let archive_bytes = fs::read(&archive_path).expect("read archive");
    let sha_text = format!("{}  archive\n", sha256_hex(&archive_bytes));

    let install_dir = root.join("bin");
    fs::create_dir_all(&install_dir).expect("create install dir");
    let target_exe = install_dir.join(bin_name);
    fs::write(&target_exe, b"OLD_FANG_BINARY_V1").expect("write old binary");

    let skill_dir = root.join("agent-skill");
    fs::create_dir_all(&skill_dir).expect("create skill target dir");
    let skill_target = skill_dir.join("SKILL.md");
    fs::write(&skill_target, "# Old Skill\n").expect("write old skill");

    let missing_target = root.join("nonexistent-dir").join("SKILL.md");

    let res = install_from_files(
        &archive_path,
        &sha_text,
        &target_exe,
        &[skill_target.clone(), missing_target.clone()],
        "2026.12.22+1244",
        "2026.12.22-2030",
    )
    .expect("install_from_files should succeed");

    assert_eq!(fs::read(&target_exe).expect("read installed"), b"NEW_FANG_BINARY_V2");
    #[cfg(target_os = "windows")]
    {
        let old_exe = target_exe.with_extension("exe.old");
        assert!(old_exe.exists(), ".exe.old backup should exist on Windows");
        assert_eq!(fs::read(old_exe).expect("read backup"), b"OLD_FANG_BINARY_V1");
    }
    assert_eq!(
        fs::read_to_string(&skill_target).expect("read synced skill"),
        "# Updated Fang Skill v2\n"
    );
    assert!(!missing_target.exists(), "should not create nonexistent skill dirs");
    assert_eq!(res.synced_skills.len(), 1);
    assert_eq!(res.new_version, "2026.12.22-2030");

    let _ = fs::remove_dir_all(&root);
}
