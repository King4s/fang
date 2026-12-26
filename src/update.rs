use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::cert::sha256_hex;
use crate::json::{parse_json, JsonValue};

pub const DEFAULT_REPO: &str = "King4s/fang";
pub const WINDOWS_NOTIFIER_PS1: &str = include_str!("../scripts/fang-update-notifier.ps1");
#[cfg(target_os = "windows")]
const WINDOWS_TASK_NAME: &str = "FangAutoUpdateCheck";

#[derive(Debug, Clone)]
pub struct ReleaseAsset {
    pub name: String,
    pub download_url: String,
}

#[derive(Debug, Clone)]
pub struct ReleaseInfo {
    pub tag_name: String,
    pub html_url: String,
    pub published_at: String,
    pub assets: Vec<ReleaseAsset>,
}

#[derive(Debug, Clone)]
pub struct UpdateCheck {
    pub current_version: String,
    pub latest_version: String,
    pub update_available: bool,
    pub asset_available: bool,
    pub asset_name: String,
    pub release_url: String,
    pub release: ReleaseInfo,
}

impl UpdateCheck {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(true)),
            ("current_version", JsonValue::Str(self.current_version.clone())),
            ("latest_version", JsonValue::Str(self.latest_version.clone())),
            ("update_available", JsonValue::Bool(self.update_available)),
            ("asset_available", JsonValue::Bool(self.asset_available)),
            ("asset_name", JsonValue::Str(self.asset_name.clone())),
            ("release_url", JsonValue::Str(self.release_url.clone())),
        ])
    }
}

#[derive(Debug, Clone)]
pub struct UpdateResult {
    pub previous_version: String,
    pub new_version: String,
    pub binary_path: String,
    pub synced_skills: Vec<String>,
    pub sha256: String,
}

impl UpdateResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(true)),
            ("previous_version", JsonValue::Str(self.previous_version.clone())),
            ("new_version", JsonValue::Str(self.new_version.clone())),
            ("binary_path", JsonValue::Str(self.binary_path.clone())),
            (
                "synced_skills",
                JsonValue::Array(
                    self.synced_skills
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            ("sha256", JsonValue::Str(self.sha256.clone())),
        ])
    }
}

/// Parse CalVer (`YYYY.M.D+HHMM` or `YYYY.M.D-HHMM`) or SemVer (`v1.2.3`) into a comparable tuple.
pub fn parse_version_tuple(v: &str) -> Option<(u64, u64, u64, u64)> {
    let trimmed = v.trim();
    let no_prefix = trimmed
        .strip_prefix('v')
        .or_else(|| trimmed.strip_prefix('V'))
        .unwrap_or(trimmed);
    let (core, build) = if let Some((c, b)) = no_prefix.split_once('+') {
        (c, Some(b))
    } else if let Some((c, b)) = no_prefix.split_once('-') {
        (c, Some(b))
    } else {
        (no_prefix, None)
    };
    let mut parts = core.split('.');
    let major = parts.next()?.parse::<u64>().ok()?;
    let minor = parts.next()?.parse::<u64>().ok()?;
    let patch = parts.next()?.parse::<u64>().ok()?;
    if parts.next().is_some() {
        return None;
    }
    let suffix = match build {
        Some(s) => s.trim().parse::<u64>().ok()?,
        None => 0,
    };
    Some((major, minor, patch, suffix))
}

/// Return true if `latest` represents a newer release than `current`.
pub fn is_newer_version(current: &str, latest: &str) -> bool {
    match (parse_version_tuple(current), parse_version_tuple(latest)) {
        (Some((cm, cn, cp, cb)), Some((lm, ln, lp, lb))) => {
            crate::self_hosted::calver_is_newer(cm, cn, cp, cb, lm, ln, lp, lb)
        }
        _ => latest.trim() != current.trim(),
    }
}

/// Expected GitHub Release archive name for the current OS and CPU architecture.
pub fn platform_archive_name() -> Option<&'static str> {
    if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        Some("fang-windows-x64.zip")
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        Some("fang-linux-x64.tar.gz")
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some("fang-macos-arm64.tar.gz")
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        Some("fang-macos-x64.tar.gz")
    } else {
        None
    }
}

/// Parse the JSON payload returned by GitHub's `/releases/latest` endpoint.
pub fn parse_release_json(body: &str) -> Result<ReleaseInfo, String> {
    let val = parse_json(body).map_err(|e| format!("invalid release JSON: {}", e))?;
    let tag_name = val
        .get("tag_name")
        .and_then(|v| v.as_str())
        .ok_or_else(|| "release JSON missing 'tag_name'".to_string())?
        .to_string();
    let html_url = val
        .get("html_url")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let published_at = val
        .get("published_at")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let mut assets = Vec::new();
    if let Some(JsonValue::Array(items)) = val.get("assets") {
        for item in items {
            if let (Some(name), Some(url)) = (
                item.get("name").and_then(|v| v.as_str()),
                item.get("browser_download_url").and_then(|v| v.as_str()),
            ) {
                assets.push(ReleaseAsset {
                    name: name.to_string(),
                    download_url: url.to_string(),
                });
            }
        }
    }
    Ok(ReleaseInfo {
        tag_name,
        html_url,
        published_at,
        assets,
    })
}

/// Fetch latest release metadata via `curl` (zero Rust network dependencies).
pub fn fetch_latest_release(repo: &str) -> Result<ReleaseInfo, String> {
    let url = std::env::var("FANG_UPDATE_API_URL")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| format!("https://api.github.com/repos/{}/releases/latest", repo));
    let out = Command::new("curl")
        .args([
            "-fsSL",
            "--max-time",
            "15",
            "-H",
            "Accept: application/vnd.github+json",
            "-H",
            "User-Agent: fang-updater",
            &url,
        ])
        .output()
        .map_err(|e| format!("failed to invoke curl: {}", e))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        return Err(if stderr.is_empty() {
            format!("failed to fetch {}", url)
        } else {
            format!("failed to fetch {}: {}", url, stderr)
        });
    }
    let body = String::from_utf8(out.stdout)
        .map_err(|_| "release response was not valid UTF-8".to_string())?;
    parse_release_json(&body)
}

/// Check GitHub Releases for a newer Fang release matching the current platform.
pub fn check_for_update(current_version: &str, repo: &str) -> Result<UpdateCheck, String> {
    let release = fetch_latest_release(repo)?;
    let asset_name = platform_archive_name().unwrap_or("").to_string();
    let checksum_name = format!("{}.sha256", asset_name);
    let asset_available = !asset_name.is_empty()
        && release.assets.iter().any(|a| a.name == asset_name)
        && release.assets.iter().any(|a| a.name == checksum_name);
    let update_available = is_newer_version(current_version, &release.tag_name);
    let release_url = release.html_url.clone();
    Ok(UpdateCheck {
        current_version: current_version.to_string(),
        latest_version: release.tag_name.clone(),
        update_available,
        asset_available,
        asset_name,
        release_url,
        release,
    })
}

/// Verify archive bytes against the contents of a `.sha256` checksum file.
pub fn verify_archive_sha256(archive_bytes: &[u8], sha256_file_text: &str) -> Result<String, String> {
    let expected = sha256_file_text
        .split_whitespace()
        .next()
        .ok_or_else(|| "empty sha256 checksum file".to_string())?
        .trim()
        .to_ascii_lowercase();
    if !crate::self_hosted::is_valid_sha256_hex(expected.as_bytes()) {
        return Err(format!("invalid sha256 checksum format: '{}'", expected));
    }
    let actual = sha256_hex(archive_bytes);
    if actual != expected {
        return Err(format!(
            "sha256 mismatch: expected {}, got {}",
            expected, actual
        ));
    }
    Ok(actual)
}

/// Extract a `.zip` or `.tar.gz` archive into `dest_dir` using OS tools (`tar`, PowerShell fallback on Windows).
pub fn extract_archive(archive_path: &Path, dest_dir: &Path) -> Result<(), String> {
    fs::create_dir_all(dest_dir)
        .map_err(|e| format!("failed to create extract dir '{}': {}", dest_dir.display(), e))?;
    let name = archive_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    if name.ends_with(".zip") {
        let tar_ok = Command::new("tar")
            .args([
                "-xf",
                &archive_path.to_string_lossy(),
                "-C",
                &dest_dir.to_string_lossy(),
            ])
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false);
        if tar_ok {
            return Ok(());
        }
        #[cfg(target_os = "windows")]
        {
            let ps_cmd = format!(
                "Expand-Archive -LiteralPath '{}' -DestinationPath '{}' -Force",
                archive_path.to_string_lossy().replace('\'', "''"),
                dest_dir.to_string_lossy().replace('\'', "''")
            );
            let out = Command::new("powershell.exe")
                .args(["-NoProfile", "-NonInteractive", "-Command", &ps_cmd])
                .output()
                .map_err(|e| format!("failed to run PowerShell Expand-Archive: {}", e))?;
            if out.status.success() {
                return Ok(());
            }
            return Err(format!(
                "failed to extract zip: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
        }
        #[cfg(not(target_os = "windows"))]
        return Err("failed to extract zip archive with tar".into());
    }
    let out = Command::new("tar")
        .args([
            "-xzf",
            &archive_path.to_string_lossy(),
            "-C",
            &dest_dir.to_string_lossy(),
        ])
        .output()
        .map_err(|e| format!("failed to invoke tar: {}", e))?;
    if !out.status.success() {
        return Err(format!(
            "failed to extract archive: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(())
}

/// Replace `target_exe` safely, supporting live self-replacement on Windows via `.old` rename.
pub fn replace_binary(target_exe: &Path, new_exe: &Path) -> Result<(), String> {
    if !new_exe.exists() {
        return Err(format!("extracted binary not found: '{}'", new_exe.display()));
    }
    if let Some(parent) = target_exe.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create binary dir '{}': {}", parent.display(), e))?;
    }
    #[cfg(target_os = "windows")]
    {
        let old_path = target_exe.with_extension("exe.old");
        let _ = fs::remove_file(&old_path);
        let had_existing = target_exe.exists();
        if had_existing {
            fs::rename(target_exe, &old_path)
                .map_err(|e| format!("failed to rename current binary to .old: {}", e))?;
        }
        if let Err(e) = fs::copy(new_exe, target_exe) {
            if had_existing {
                let _ = fs::rename(&old_path, target_exe);
            }
            return Err(format!("failed to copy new binary to '{}': {}", target_exe.display(), e));
        }
        Ok(())
    }
    #[cfg(not(target_os = "windows"))]
    {
        use std::os::unix::fs::PermissionsExt;
        let staged = target_exe.with_extension("new");
        fs::copy(new_exe, &staged)
            .map_err(|e| format!("failed to stage new binary '{}': {}", staged.display(), e))?;
        let mut perms = fs::metadata(&staged)
            .map_err(|e| format!("failed to stat staged binary: {}", e))?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&staged, perms)
            .map_err(|e| format!("failed to chmod staged binary: {}", e))?;
        fs::rename(&staged, target_exe)
            .map_err(|e| format!("failed to install new binary '{}': {}", target_exe.display(), e))?;
        Ok(())
    }
}

/// Best-effort cleanup of `<current_exe>.old` left behind by a previous Windows self-update.
pub fn cleanup_stale_old_binary() {
    #[cfg(target_os = "windows")]
    if let Ok(exe) = std::env::current_exe() {
        let old_path = exe.with_extension("exe.old");
        if old_path.exists() {
            let _ = fs::remove_file(old_path);
        }
    }
}

/// Default `SKILL.md` installation targets for Antigravity and Hermes (only existing non-symlink dirs are updated).
pub fn default_skill_targets() -> Vec<PathBuf> {
    let mut targets = Vec::new();
    #[cfg(target_os = "windows")]
    {
        if let Ok(profile) = std::env::var("USERPROFILE") {
            targets.push(PathBuf::from(profile).join(".agents").join("skills").join("fang").join("SKILL.md"));
        }
        if let Ok(local) = std::env::var("LOCALAPPDATA") {
            targets.push(PathBuf::from(local).join("hermes").join("skills").join("fang").join("SKILL.md"));
        }
    }
    #[cfg(not(target_os = "windows"))]
    {
        if let Ok(home) = std::env::var("HOME") {
            let h = PathBuf::from(home);
            targets.push(h.join(".agents").join("skills").join("fang").join("SKILL.md"));
            targets.push(h.join(".hermes").join("skills").join("fang").join("SKILL.md"));
        }
    }
    targets
}

/// Update `SKILL.md` in each target whose parent directory already exists and is not a symlink.
pub fn sync_skill_files(skill_content: &str, targets: &[PathBuf]) -> Vec<String> {
    let mut updated = Vec::new();
    for target in targets {
        let Some(parent) = target.parent() else {
            continue;
        };
        if !parent.is_dir() {
            continue;
        }
        let parent_is_symlink = fs::symlink_metadata(parent)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false);
        let file_is_symlink = fs::symlink_metadata(target)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false);
        if parent_is_symlink || file_is_symlink {
            continue;
        }
        if fs::write(target, skill_content).is_ok() {
            updated.push(target.display().to_string());
        }
    }
    updated
}

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("{}-{}-{}", prefix, std::process::id(), nanos))
}

fn find_file_named(dir: &Path, target_names: &[&str]) -> Option<PathBuf> {
    let entries = fs::read_dir(dir).ok()?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() {
            let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if target_names.iter().any(|n| fname == *n) {
                return Some(path);
            }
        }
    }
    for entry in fs::read_dir(dir).ok()?.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if let Some(found) = find_file_named(&path, target_names) {
                return Some(found);
            }
        }
    }
    None
}

/// Core testable installer: verifies SHA-256, extracts archive, swaps binary, and syncs `SKILL.md`.
pub fn install_from_files(
    archive_path: &Path,
    sha256_text: &str,
    target_exe: &Path,
    skill_targets: &[PathBuf],
    current_version: &str,
    new_version: &str,
) -> Result<UpdateResult, String> {
    let bytes = fs::read(archive_path)
        .map_err(|e| format!("failed to read archive '{}': {}", archive_path.display(), e))?;
    let verified_hash = verify_archive_sha256(&bytes, sha256_text)?;

    let extract_dir = unique_temp_dir("fang-update-extract");
    let result = (|| {
        extract_archive(archive_path, &extract_dir)?;
        let bin_names: &[&str] = if cfg!(target_os = "windows") {
            &["fang.exe", "fang"]
        } else {
            &["fang", "fang.exe"]
        };
        let new_exe = find_file_named(&extract_dir, bin_names)
            .ok_or_else(|| "archive did not contain fang binary".to_string())?;
        replace_binary(target_exe, &new_exe)?;

        let synced_skills = if let Some(skill_path) = find_file_named(&extract_dir, &["SKILL.md"]) {
            match fs::read_to_string(&skill_path) {
                Ok(content) => sync_skill_files(&content, skill_targets),
                Err(_) => Vec::new(),
            }
        } else {
            Vec::new()
        };

        Ok(UpdateResult {
            previous_version: current_version.to_string(),
            new_version: new_version.to_string(),
            binary_path: target_exe.display().to_string(),
            synced_skills,
            sha256: verified_hash,
        })
    })();
    let _ = fs::remove_dir_all(&extract_dir);
    result
}

fn download_to_file(url: &str, out_path: &Path) -> Result<(), String> {
    let out = Command::new("curl")
        .args([
            "-fsSL",
            "--max-time",
            "60",
            "-H",
            "User-Agent: fang-updater",
            "-o",
            &out_path.to_string_lossy(),
            url,
        ])
        .output()
        .map_err(|e| format!("failed to invoke curl: {}", e))?;
    if !out.status.success() {
        return Err(format!(
            "download failed for {}: {}",
            url,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(())
}

/// Download the verified release archive + `.sha256` and install it over `target_exe`.
pub fn install_release(check: &UpdateCheck, target_exe: &Path) -> Result<UpdateResult, String> {
    if !check.asset_available {
        return Err(format!(
            "release '{}' does not contain asset '{}' (or its .sha256)",
            check.latest_version, check.asset_name
        ));
    }
    let checksum_name = format!("{}.sha256", check.asset_name);
    let archive_url = check
        .release
        .assets
        .iter()
        .find(|a| a.name == check.asset_name)
        .map(|a| a.download_url.as_str())
        .ok_or_else(|| format!("missing asset '{}'", check.asset_name))?;
    let checksum_url = check
        .release
        .assets
        .iter()
        .find(|a| a.name == checksum_name)
        .map(|a| a.download_url.as_str())
        .ok_or_else(|| format!("missing checksum '{}'", checksum_name))?;

    let tmp_dir = unique_temp_dir("fang-update-dl");
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("failed to create temp dir '{}': {}", tmp_dir.display(), e))?;
    let res = (|| {
        let archive_path = tmp_dir.join(&check.asset_name);
        let checksum_path = tmp_dir.join(&checksum_name);
        download_to_file(archive_url, &archive_path)?;
        download_to_file(checksum_url, &checksum_path)?;
        let sha_text = fs::read_to_string(&checksum_path)
            .map_err(|e| format!("failed to read checksum file: {}", e))?;
        let skill_targets = default_skill_targets();
        install_from_files(
            &archive_path,
            &sha_text,
            target_exe,
            &skill_targets,
            &check.current_version,
            &check.latest_version,
        )
    })();
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

#[cfg(target_os = "windows")]
fn windows_notifier_dir() -> Result<PathBuf, String> {
    let local = std::env::var("LOCALAPPDATA")
        .map_err(|_| "LOCALAPPDATA environment variable is not set".to_string())?;
    Ok(PathBuf::from(local).join("fang"))
}

/// Install the hidden Windows popup update checker as a user-level Scheduled Task (no admin needed).
pub fn install_windows_notifier(interval_mins: u32, fang_exe: &Path) -> Result<String, String> {
    #[cfg(not(target_os = "windows"))]
    {
        let _ = (interval_mins, fang_exe);
        return Err("the native popup notifier is currently Windows-only (use cron with `fang update` on Unix)".into());
    }
    #[cfg(target_os = "windows")]
    {
        let clamped = crate::self_hosted::clamp_notifier_interval(interval_mins);
        let dir = windows_notifier_dir()?;
        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed to create '{}': {}", dir.display(), e))?;
        let script_path = dir.join("fang-update-notifier.ps1");
        let vbs_path = dir.join("fang-update-notifier.vbs");
        let exe_hint_path = dir.join("fang_exe.txt");
        let vbs = format!(
            "CreateObject(\"WScript.Shell\").Run \"powershell.exe -NoProfile -NonInteractive -WindowStyle Hidden -ExecutionPolicy Bypass -File \"\"{}\"\"\", 0, False\r\n",
            script_path.display()
        );
        fs::write(&script_path, WINDOWS_NOTIFIER_PS1)
            .map_err(|e| format!("failed to write notifier script '{}': {}", script_path.display(), e))?;
        fs::write(&vbs_path, vbs)
            .map_err(|e| format!("failed to write notifier launcher '{}': {}", vbs_path.display(), e))?;
        fs::write(&exe_hint_path, fang_exe.to_string_lossy().as_bytes())
            .map_err(|e| format!("failed to write exe path hint: {}", e))?;

        let tr = format!(
            "wscript.exe //B //Nologo \"{}\"",
            vbs_path.display()
        );
        let interval_str = clamped.to_string();
        let out = Command::new("schtasks")
            .args([
                "/Create",
                "/F",
                "/TN",
                WINDOWS_TASK_NAME,
                "/SC",
                "MINUTE",
                "/MO",
                &interval_str,
                "/TR",
                &tr,
            ])
            .output()
            .map_err(|e| format!("failed to run schtasks: {}", e))?;
        if !out.status.success() {
            return Err(format!(
                "schtasks /Create failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
        }
        Ok(format!(
            "Installed Windows popup update notifier '{}' (every {} min) -> {}",
            WINDOWS_TASK_NAME,
            clamped,
            script_path.display()
        ))
    }
}

/// Remove the Windows Scheduled Task and local notifier state files.
pub fn uninstall_windows_notifier() -> Result<String, String> {
    #[cfg(not(target_os = "windows"))]
    {
        return Err("the native popup notifier is currently Windows-only".into());
    }
    #[cfg(target_os = "windows")]
    {
        let _ = Command::new("schtasks")
            .args(["/Delete", "/F", "/TN", WINDOWS_TASK_NAME])
            .output();
        let dir = windows_notifier_dir()?;
        let _ = fs::remove_file(dir.join("fang-update-notifier.ps1"));
        let _ = fs::remove_file(dir.join("fang-update-notifier.vbs"));
        let _ = fs::remove_file(dir.join("dismissed_version.txt"));
        let _ = fs::remove_file(dir.join("fang_exe.txt"));
        Ok(format!("Uninstalled Windows popup update notifier '{}'", WINDOWS_TASK_NAME))
    }
}

/// Launch the Windows popup update checker immediately (optionally in `-TestPopup` preview mode).
pub fn run_windows_notifier_now(test_popup: bool, fang_exe: &Path) -> Result<(), String> {
    #[cfg(not(target_os = "windows"))]
    {
        let _ = (test_popup, fang_exe);
        return Err("the native popup notifier is currently Windows-only".into());
    }
    #[cfg(target_os = "windows")]
    {
        let dir = windows_notifier_dir()?;
        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed to create '{}': {}", dir.display(), e))?;
        let script_path = dir.join("fang-update-notifier.ps1");
        fs::write(&script_path, WINDOWS_NOTIFIER_PS1)
            .map_err(|e| format!("failed to write notifier script: {}", e))?;
        use std::os::windows::process::CommandExt;
        const CREATE_NO_WINDOW: u32 = 0x08000000;
        let mut cmd = Command::new("powershell.exe");
        cmd.creation_flags(CREATE_NO_WINDOW);
        cmd.args([
            "-NoProfile",
            "-NonInteractive",
            "-WindowStyle",
            "Hidden",
            "-ExecutionPolicy",
            "Bypass",
            "-File",
            &script_path.to_string_lossy(),
            "-FangExe",
            &fang_exe.to_string_lossy(),
        ]);
        if test_popup {
            cmd.arg("-TestPopup");
        }
        cmd.spawn()
            .map_err(|e| format!("failed to launch notifier popup: {}", e))?;
        Ok(())
    }
}
