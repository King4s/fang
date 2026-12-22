param(
    [switch]$TestPopup,
    [string]$FangExe = ""
)

$ErrorActionPreference = "SilentlyContinue"
$ae = [char]0x00E6
$oe = [char]0x00F8
$aa = [char]0x00E5

$stateDir = Join-Path $env:LOCALAPPDATA "fang"
$dismissedFile = Join-Path $stateDir "dismissed_version.txt"
$exeHintFile = Join-Path $stateDir "fang_exe.txt"

if ([string]::IsNullOrWhiteSpace($FangExe)) {
    if (Test-Path $exeHintFile) {
        $candidate = (Get-Content $exeHintFile -Raw).Trim()
        if ($candidate -and (Test-Path $candidate)) {
            $FangExe = $candidate
        }
    }
    if ([string]::IsNullOrWhiteSpace($FangExe)) {
        $FangExe = "fang"
    }
}

$raw = (& $FangExe update --check --format json 2>$null | Out-String).Trim()
$info = $null
if ($raw) {
    try {
        $info = $raw | ConvertFrom-Json
    } catch {
        $info = $null
    }
}

if (-not $TestPopup) {
    if ($null -eq $info -or -not $info.ok -or -not $info.update_available -or -not $info.asset_available) {
        exit 0
    }
    if (Test-Path $dismissedFile) {
        $dismissed = (Get-Content $dismissedFile -Raw).Trim()
        if ($dismissed -eq $info.latest_version) {
            exit 0
        }
    }
}

Add-Type -AssemblyName System.Windows.Forms
$buttons = [System.Windows.Forms.MessageBoxButtons]::YesNo
$iconQ = [System.Windows.Forms.MessageBoxIcon]::Question
$iconInfo = [System.Windows.Forms.MessageBoxIcon]::Information
$iconErr = [System.Windows.Forms.MessageBoxIcon]::Error
$defBtn = [System.Windows.Forms.MessageBoxDefaultButton]::Button1
$opts = [System.Windows.Forms.MessageBoxOptions]::DefaultDesktopOnly

if ($TestPopup) {
    $curVer = if ($info -and $info.current_version) { $info.current_version } else { (& $FangExe --version 2>$null | Out-String).Trim() }
    $newVer = if ($info -and $info.latest_version) { $info.latest_version } else { "2099.1.1-0000" }
    $hasReal = ($info -and $info.ok -and $info.update_available -and $info.asset_available)
    $title = "[Test] Fang Opdatering Tilg${ae}ngelig"
    $msg = "Der er en ny version af Fang klar!`r`n`r`n" +
           "Installeret: $curVer`r`n" +
           "Ny version:  $newVer`r`n`r`n" +
           "Vil du opdatere Fang nu? (Opdaterer b${aa}de fang.exe og SKILL.md automatisk)"
    $ans = [System.Windows.Forms.MessageBox]::Show($msg, $title, $buttons, $iconQ, $defBtn, $opts)
    if ($ans -eq [System.Windows.Forms.DialogResult]::Yes) {
        if ($hasReal) {
            $resRaw = (& $FangExe update --yes --format json 2>$null | Out-String).Trim()
            try {
                $res = $resRaw | ConvertFrom-Json
                if ($res.ok) {
                    if (Test-Path $dismissedFile) { Remove-Item $dismissedFile -Force }
                    [System.Windows.Forms.MessageBox]::Show("Fang er opdateret til $($res.new_version)!", "Fang Opdateret", [System.Windows.Forms.MessageBoxButtons]::OK, $iconInfo, $defBtn, $opts) | Out-Null
                } else {
                    [System.Windows.Forms.MessageBox]::Show("Opdatering fejlede: $($res.error)", "Fang Opdateringsfejl", [System.Windows.Forms.MessageBoxButtons]::OK, $iconErr, $defBtn, $opts) | Out-Null
                }
            } catch {
                [System.Windows.Forms.MessageBox]::Show("Opdatering fejlede: $resRaw", "Fang Opdateringsfejl", [System.Windows.Forms.MessageBoxButtons]::OK, $iconErr, $defBtn, $opts) | Out-Null
            }
        } else {
            [System.Windows.Forms.MessageBox]::Show("Test OK! Ingen ny opdatering er tilg${ae}ngelig lige nu, s${aa} intet blev ${ae}ndret.", "Fang Test-popup", [System.Windows.Forms.MessageBoxButtons]::OK, $iconInfo, $defBtn, $opts) | Out-Null
        }
    }
    exit 0
}

$title = "Fang Opdatering Tilg${ae}ngelig"
$msg = "Der er en ny version af Fang klar!`r`n`r`n" +
       "Installeret: $($info.current_version)`r`n" +
       "Ny version:  $($info.latest_version)`r`n`r`n" +
       "Vil du opdatere Fang nu? (Opdaterer b${aa}de fang.exe og SKILL.md automatisk)"

$ans = [System.Windows.Forms.MessageBox]::Show($msg, $title, $buttons, $iconQ, $defBtn, $opts)
if ($ans -eq [System.Windows.Forms.DialogResult]::Yes) {
    $resRaw = (& $FangExe update --yes --format json 2>$null | Out-String).Trim()
    try {
        $res = $resRaw | ConvertFrom-Json
        if ($res.ok) {
            if (Test-Path $dismissedFile) { Remove-Item $dismissedFile -Force }
            [System.Windows.Forms.MessageBox]::Show("Fang er opdateret til $($res.new_version)!", "Fang Opdateret", [System.Windows.Forms.MessageBoxButtons]::OK, $iconInfo, $defBtn, $opts) | Out-Null
        } else {
            [System.Windows.Forms.MessageBox]::Show("Opdatering fejlede: $($res.error)", "Fang Opdateringsfejl", [System.Windows.Forms.MessageBoxButtons]::OK, $iconErr, $defBtn, $opts) | Out-Null
        }
    } catch {
        [System.Windows.Forms.MessageBox]::Show("Opdatering fejlede: $resRaw", "Fang Opdateringsfejl", [System.Windows.Forms.MessageBoxButtons]::OK, $iconErr, $defBtn, $opts) | Out-Null
    }
} elseif ($ans -eq [System.Windows.Forms.DialogResult]::No) {
    if (-not (Test-Path $stateDir)) { New-Item -ItemType Directory -Path $stateDir -Force | Out-Null }
    Set-Content -Path $dismissedFile -Value $info.latest_version -Encoding ascii -NoNewline
}
