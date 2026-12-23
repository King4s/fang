# Bare-Metal Showcase: Optimizing a 2012 128 MB ARMv6 NAS with Fang

This case study shows how **Fang** (`2026.12.23+2144`) was used to formally verify, prove, certify, and cross-compile real-world Linux daemons for a fanless 2012 **MitraStar STG-212** NAS (**PLX/Oxford OX820** dual-core ARMv6K, **128 MB RAM**, **no VFP / no NEON**) running Debian 12 (`armel`, Linux `5.15.189`).

Every replacement passed full end-to-end functional verification with **zero feature loss** — SMB2/3 file sharing, Tailscale mesh VPN, Windows Explorer WSD/mDNS discovery, SSH/SFTP/rsync backups, SMART monitoring, adaptive fanless thermal control, LED status indicators, and SNTP clock sync all stayed intact.

---

## Original Debian vs. Rust+Fang vs. C11+Fang (`-mcpu=mpcorenovfp`)

### Binary Size & Memory Footprint

| Component | Original Debian | Rust+Fang (static musl) | C11+Fang+ASM (glibc 2.36) | Change |
|---|---:|---:|---:|---:|
| **`nas-guard` binary** | `smartd` + `cron` + shell scripts | `426,428 B` (417 KB) | **`18,008 B` (17.6 KB)** | **-95.8%** (C11 vs Rust) |
| **`nas-discover` binary** | Python 3 `wsdd` + `avahi` + `dbus` + `nmbd` | `359,484 B` (352 KB) | **`18,076 B` (17.7 KB)** | **-95.0%** (C11 vs Rust) |
| **`nas-verify` binary** | — | `387,052 B` (378 KB) | **`9,712 B` (9.5 KB)** | **-97.5%** (C11 vs Rust) |
| **Combined binary size** | >10 MB (interpreter + daemons) | `1,172,964 B` (1.12 MB) | **`45,796 B` (44.7 KB)** | **-96.1%** (C11 vs Rust) |
| **`nas-guard` RSS / Swap** | `1,684 KB` (`smartd` + `cron`) | **`392 KB`** / `0 KB` (`592 KB` VSZ) | `648 KB` / `0 KB` (`2,008 KB` VSZ)* | **-76.7%** (Rust vs orig) |
| **`nas-discover` RSS / Swap** | `16,688 KB` (`wsdd`+`nmbd`+`avahi`+`dbus`) | **`252 KB`** / `0 KB` (`520 KB` VSZ) | `680 KB` / `0 KB` (`1,876 KB` VSZ)* | **-98.5%** (Rust vs orig) |
| **Replaced stack total (RSS+Swap)** | `56,760 KB` (55.4 MB) | **`21,316 KB` (20.8 MB)** | — | **-62.4%** (34.6 MB saved) |
| **System Swap used** | `28,768 KB` (28.1 MB) | **`0 KB`** | `4,392 KB` (after 44h uptime) | **-100%** (initial reset) |

*\*Note on shared glibc pages:* C11+Fang binaries dynamically link against Debian's already-loaded `libc.so.6` and `ld-linux.so.3`, which appear in each process's `VmRSS`/`VmSize` even though the physical pages are shared with `init`, `smbd`, and `dropbear`. Static Rust musl ships zero shared-library mappings (`520–592 KB` total `VmSize`), while C11+Fang slashes on-disk footprint by **-96.1%** (`44.7 KB` total across all three tools!).

### Full System Optimizations (Zero Feature Loss)

- **`tailscaled` (`GOARM=5` + 66 `ts_omit_*` tags):** Binary dropped from **37 MB → 14 MB (-61.6%)**, memory from **26.9 MB → 18.1 MB (-32.7%)**, with `--no-logs-no-support` and `GOGC=10 GOMEMLIMIT=18MiB`.
- **`sshd` → `dropbear`:** Listener dropped from **2.6 MB → 1.4 MB (-44%)**, active session from **8.0 MB → 1.1 MB (-86.7%)** with converted ED25519 host keys (zero client warnings).
- **Static IP:** Removed `dhclient` (**-832 KB** RAM+Swap and eliminated periodic DHCP lease disk writes).
- **Zero-write tuning:** `nas-discover` binds strictly to `eth0` (`SO_BINDTODEVICE`) and LAN TCP `:5357` (closing port `5357` on `tailscale0`), while `nas-guard` queries `/dev/sda` directly via `SG_IO` SAT-16 (`0xE5` check power mode, `0xB0` SMART read, `0xE3` IDLE spindown timer) without waking a sleeping disk or writing logs.
- **Result on a fanless enclosure:** HDD stays cool in standby (~38–40 °C under normal idle, automatically throttled/warned during a brief 54 °C spike under load).

---

## Hardware ARMv6K Assembly Benchmark (`nas-verify --bench`)

`nas-verify` pairs Fang's formally verified IEEE 802.3 CRC32 reference engine (`std/crc.fg`) with a hand-written **ARMv6K Slicing-by-4** assembly kernel (`pld [r1, #64]` cache prefetch, zero VFP/NEON/ARMv8 instructions), verifying bit-for-bit equality at runtime:

| Test / Engine | Throughput | Result |
|---|---:|---|
| IEEE 802.3 vector (`"123456789"`) | — | `0xcbf43926` (EXACT MATCH) |
| 1 MiB parity check | — | `0xe6568d53` (EXACT BIT-FOR-BIT MATCH) |
| 16 MiB parity check | — | `0xf89e248a` |
| Fang C11 scalar (`gcc -O3 -mcpu=mpcorenovfp`) | `15.53 MiB/s` (`0.0644s` / 1 MiB) | Baseline |
| **Standalone ARMv6K Slicing-by-4 ASM (`.S`)** | **`96.66 MiB/s`** (`0.1655s` / 16 MiB) | **6.23× faster** |
| **Rust inline ARMv6 Slicing-by-4 ASM** | **`108.11 MiB/s`** (`0.1480s` / 16 MiB) | **1.91× faster** vs Rust+Fang scalar (`56.53 MiB/s`) |

---

## Formally Verified Fang Kernels (`310/310 VCs`)

All safety-critical logic lives in three self-contained, SHA-256-certified Fang modules under [`examples/nas_stg212/`](../examples/nas_stg212/):

| Module | Proof Status | Certificate | What Fang Proves |
|---|---:|---|---|
| [`thermal_smart.fg`](../examples/nas_stg212/thermal_smart.fg) | **89 / 89 VCs** (11 ms) | [`thermal_smart.cert.json`](../examples/nas_stg212/thermal_smart.cert.json) | Thermal hysteresis state machine bounds (`0..=3`), spindown code range (`36..=240`), 512-byte SMART checksum loop & bounds, 30-slot attribute unpacking, health bitmask (`0..=63`), overflow-safe NTP 1900→1970 offset math |
| [`discovery.fg`](../examples/nas_stg212/discovery.fg) | **174 / 174 VCs** (30 ms) | [`discovery.cert.json`](../examples/nas_stg212/discovery.cert.json) | Bounds-proved RFC 6762 mDNS QNAME label walker (rejects DNS compression pointer loops), WS-Discovery UDP Probe/Resolve classifier, HTTP `POST ` prefix validator on untrusted LAN packets |
| [`crc_ref.fg`](../examples/nas_stg212/crc_ref.fg) | **47 / 47 VCs** (1 ms) | [`crc_ref.cert.json`](../examples/nas_stg212/crc_ref.cert.json) | Reuses embedded `std/crc.fg` (`crc32_ieee_step`, `crc32_ieee`, `fletcher16`, `crc8_slice`) for bounds- and overflow-free streaming IEEE 802.3 CRC32 verification |

When exported with `fang bindgen --lang rust`, Fang automatically eliminates proved bounds and overflow checks (`get_unchecked`, `unchecked_add`, `unchecked_mul`). When exported with `fang bindgen --lang c`, it emits portable C11 `.h`/`.c` files that compile cleanly under `arm-linux-gnueabi-gcc -std=gnu11 -Os -mcpu=mpcorenovfp -mfloat-abi=soft -flto -Wl,--gc-sections -s` with only `GLIBC_2.4` and `GLIBC_2.34` dependencies (`Tag_CPU_arch: v6K`, zero VFP/NEON).

### Verify Locally

```bash
fang check examples/nas_stg212/thermal_smart.fg --format json
fang cert --verify examples/nas_stg212/thermal_smart.cert.json
fang bindgen examples/nas_stg212/thermal_smart.fg --lang c -o dist/nas-guard-c

fang check examples/nas_stg212/discovery.fg --format json
fang cert --verify examples/nas_stg212/discovery.cert.json

fang check examples/nas_stg212/crc_ref.fg --format json
fang cert --verify examples/nas_stg212/crc_ref.cert.json
```

> **Note:** Real-world C11 backend findings discovered during this build (such as forwarding `*_len` on nested `&[u8]` calls and lowering `b"..."` literals in `--lang c`) were documented while writing the self-contained showcase kernels above so every `.fg` file in this directory generates unmodified, compiling C11 directly from `fang bindgen --lang c`.
