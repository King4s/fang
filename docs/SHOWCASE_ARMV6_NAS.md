# Bare-Metal Showcase: Optimizing a 2012 128 MB ARMv6 NAS with Fang

This case study shows how **Fang** (`2026.12.23+2144`) was used to formally verify, prove, certify, and cross-compile real-world Linux daemons for a fanless 2012 **MitraStar STG-212** NAS (**PLX/Oxford OX820** dual-core ARMv6K, **128 MB RAM**, **no VFP / no NEON**) running Debian 12 (`armel`, Linux `5.15.189`).

Every replacement passed full end-to-end functional verification with **zero feature loss** — SMB2/3 file sharing, Tailscale mesh VPN, Windows Explorer WSD/mDNS discovery, SSH/SFTP/rsync backups, SMART monitoring, adaptive fanless thermal control, LED status indicators, and SNTP clock sync all stayed intact.

---

## Original Debian → Rust+Fang → C11+Fang → Zero-Libc Static ARMv6K (`svc #0`) + Fang

### Binary Size & Memory Footprint

| Component | Original Debian | Rust+Fang (static musl) | C11+Fang (glibc 2.36) | **Zero-Libc ARMv6K `svc #0` + Fang** |
|---|---:|---:|---:|---:|
| **`nas-guard` binary** | `smartd`+`cron`+scripts | `426,428 B` (417 KB) | `18,008 B` (17.6 KB) | **`12,464 B` (12.2 KB) static** |
| **`nas-discover` binary** | Python 3 `wsdd`+`avahi`+`dbus`+`nmbd` | `359,484 B` (352 KB) | `18,076 B` (17.7 KB) | **`10,972 B` (10.7 KB) static** |
| **`nas-verify` binary** | — | `387,052 B` (378 KB) | `9,712 B` (9.5 KB) | **`17,928 B` (17.5 KB)** *(+SHA-256 + S8 + dual-core)* |
| **`nas-guard` VmRSS / VmSize** | `1,684 KB` (RSS+Swap) | `392 KB` / `592 KB` | `648 KB` / `2,008 KB`* | **`4 KB` / `148 KB` (`0 KB` Data, `0 KB` Swap)** |
| **`nas-discover` VmRSS / VmSize** | `16,688 KB` (RSS+Swap) | `252 KB` / `520 KB` | `680 KB` / `1,876 KB`* | **`4 KB` / `148 KB` (`0 KB` Data, `0 KB` Swap)** |

*\*Dynamic glibc binaries map shared `libc.so.6` / `ld-linux.so.3` pages (shared with `init`, `smbd`, `dropbear`). The zero-libc static binaries have **no dynamic section** (`ldd`: `not a dynamic executable`), zero heap, zero `libc`, and zero VFP/NEON (`Tag_CPU_arch: v6K`, `VmExe: 12 kB`, `VmStk: 132 kB`, `VmRSS: 4 kB`).*

**Headline drops vs. original Debian:**
- **`nas-discover` (Python 3 `wsdd` + `avahi` + `dbus` + `nmbd`):** `16,688 KB` → **`4 KB` VmRSS / `10.7 KB` static ELF** (**-99.98%** RSS!)
- **`nas-guard` (`smartd` + `cron` + shell scripts):** `1,684 KB` → **`4 KB` VmRSS / `12.2 KB` static ELF** (**-99.76%** RSS!)
- **Full replaced daemon stack (incl. `tailscaled` slim & `dropbear`):** `56,760 KB` (55.4 MB) → **`20.8 MB`** (-62.4%), Swap **`28.8 MB` → `0 KB`**.

### Supporting System Optimizations (Zero Feature Loss)

- **`tailscaled` (`GOARM=5` + 66 `ts_omit_*` tags):** Binary **37 MB → 14 MB (-61.6%)**, memory **26.9 MB → 18.1 MB (-32.7%)**, `--no-logs-no-support`, `GOGC=10 GOMEMLIMIT=18MiB`.
- **`sshd` → `dropbear`:** Listener **2.6 MB → 1.4 MB (-44%)**, active session **8.0 MB → 1.1 MB (-86.7%)** with converted ED25519 host keys.
- **Static IP:** Removed `dhclient` (**-832 KB** RAM+Swap and eliminated periodic DHCP lease disk writes).
- **Zero-write LAN-only design:** `nas-discover` binds strictly to `eth0` (`SO_BINDTODEVICE`) and LAN TCP `:5357` (closing `:5357` on `tailscale0`). `nas-guard` speaks direct `SG_IO` SAT-16 (`0xE5` check power, `0xB0` SMART read, `0xE3` IDLE spindown timer) and raw UDP 123 SNTP without DNS/NSS/libc.

---

## Credit Where It's Due: Zero-Libc C/ASM vs. Fang

Plenty of engineers have stripped embedded Linux down to the last kilobyte — this showcase is explicit about which win comes from where:

| Win | Real Source |
|---|---|
| **`10.7 KB` / `12.2 KB` static ELF & `4 KB` VmRSS** | Architecture + freestanding `-nostdlib` C + raw ARMv6K `svc #0` syscalls (removing Python 3, D-Bus, Avahi, `nmbd`, `smartd`, `cron`, `libc.so.6`, and `ld-linux.so.3`) |
| **`104.8` / `174.3 MiB/s` CRC32 & `25.5 MiB/s` SHA-256** | Hand-written ARMv6K assembly (`.S`) + dual-core `pthread` (`nas-verify`) |
| **`tailscaled` 37→14 MB, `dropbear` 8→1.1 MB, static IP** | Standard Go `ts_omit_*` build tags and Linux system tuning (0% Fang) |
| **Formal safety at zero runtime cost (`393/393 VCs` in 48 ms)** | **Fang** — bounds safety, overflow freedom, DNS compression-loop termination, thermal state-machine invariants, and verified CRC32/SHA-256 reference oracles exported as freestanding C11/Rust with **zero `malloc`, zero runtime, and zero `libc`** |

> **Why Fang matters here:** Raw `-nostdlib` C + `svc #0` assembly can hit **10.7 KB static ELF / 4 KB VmRSS**, *but* normally forces you to parse untrusted LAN packets (mDNS/WSD) and raw 512-byte ATA SMART buffers in unverified C with classic buffer-overread/UB risk. Fang closes that gap: you can optimize down to the very last bit **without giving up formal safety**.

---

## Hardware OX820 ARMv6K Benchmark (`nas-verify --bench`)

All engines verified bit-for-bit against Fang's formally verified reference kernels (`std/crc.fg` and `sha256_ref.fg`):

| Engine / Test | Throughput | Ratio / Status |
|---|---:|---|
| CRC32 IEEE vector (`"123456789"`) | — | `0xcbf43926` (MATCH Fang, S4, S8) |
| CRC32 16 MiB parity | — | `0xf89e248a` (S4 == S8 BIT-FOR-BIT) |
| CRC32 Fang C11 scalar (`gcc -O3 -mcpu=mpcorenovfp`) | `16.51 MiB/s` | Baseline |
| **CRC32 ARMv6K Slicing-by-4 ASM (`.S`, 4 KB table)** | **`104.82 MiB/s`** | **6.35× faster** |
| CRC32 ARMv6K Slicing-by-8 ASM (`.S`, 8 KB table) | `83.35 MiB/s` | 5.05× faster *(extra addr math >4 KB imm limit)* |
| **CRC32 ARMv6K Dual-Core Parallel (`2 × 8 MiB`)** | **`174.33 MiB/s`** | **10.56× faster** |
| SHA-256 NIST `"abc"` vs Fang & ARMv6K ASM | — | `ba7816bf8f01cfea...` (**8/8 words MATCH**) |
| SHA-256 C11 scalar (`gcc -O3 -mcpu=mpcorenovfp`) | `14.99 MiB/s` | Baseline *(GCC unrolled & register-scheduled)* |
| SHA-256 ARMv6K ASM 1-core (`rev` + `ror`, loop spills `lr`) | `12.60 MiB/s` | 0.84× *(honest measurement!)* |
| **SHA-256 ARMv6K ASM Dual-Core (`2 × 8 MiB`)** | **`25.52 MiB/s`** | **1.70× faster** |

> **Real-world ARM11 takeaway:** On OX820 ARMv6K, **Slicing-by-4 beat Slicing-by-8** (`104.82` vs `83.35 MiB/s`) because ARMv6 `ldr` immediate offsets cap at 4,095 bytes (requiring extra base-pointer arithmetic for tables 4–7), and GCC `-O3` edged out a non-unrolled SHA-256 assembly loop on 1 core because our loop spilled `lr` for the round counter. Always measure on the real silicon!

---

## Formally Verified Fang Kernels (`393/393 VCs` in 48 ms)

All safety-critical logic lives in four self-contained, SHA-256-certified Fang modules under [`examples/nas_stg212/`](../examples/nas_stg212/):

| Module | Proof Status | Certificate | What Fang Proves |
|---|---:|---|---|
| [`thermal_smart.fg`](../examples/nas_stg212/thermal_smart.fg) | **89 / 89 VCs** (9 ms) | [`thermal_smart.cert.json`](../examples/nas_stg212/thermal_smart.cert.json) | Thermal hysteresis state machine (`0..=3`), spindown code range (`36..=240`), 512-byte SMART checksum loop & bounds, 30-slot attribute unpacking, health bitmask (`0..=63`), overflow-safe NTP offset math |
| [`discovery.fg`](../examples/nas_stg212/discovery.fg) | **174 / 174 VCs** (31 ms) | [`discovery.cert.json`](../examples/nas_stg212/discovery.cert.json) | Bounds-proved RFC 6762 mDNS QNAME label walker (rejects compression pointer loops), WS-Discovery UDP Probe/Resolve classifier, HTTP `POST ` prefix validator on untrusted LAN packets |
| [`crc_ref.fg`](../examples/nas_stg212/crc_ref.fg) | **47 / 47 VCs** (1 ms) | [`crc_ref.cert.json`](../examples/nas_stg212/crc_ref.cert.json) | Reuses embedded `std/crc.fg` (`crc32_ieee_step`, `crc32_ieee`, `fletcher16`, `crc8_slice`) for bounds- and overflow-free streaming IEEE 802.3 CRC32 verification |
| [`sha256_ref.fg`](../examples/nas_stg212/sha256_ref.fg) | **83 / 83 VCs** (7 ms) | [`sha256_ref.cert.json`](../examples/nas_stg212/sha256_ref.cert.json) | Overflow-free SHA-256 single-block compression reference (`rotr32`, `ch32`, `maj32`, message schedule, 64 rounds), exact 8/8 NIST `"abc"` match |

### Verify Locally

```bash
for m in thermal_smart discovery crc_ref sha256_ref; do
  fang check "examples/nas_stg212/$m.fg" --format json
  fang cert --verify "examples/nas_stg212/$m.cert.json"
done
```
