# Changelog

All notable changes to the `vouchd` Lean 4 proof engine (`SorriSystems/vouchd`) are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project follows semantic versioning.

## [Unreleased]

### Added
- Enforced an issue-only contribution policy in `CONTRIBUTING.md` and added `.github/PULL_REQUEST_TEMPLATE.md` (`e08a005`).
- Added structured GitHub Bug Report and Soundness Issue templates, disclosure SLAs in `SECURITY.md`, and enabled GitHub Private Vulnerability Reporting (`d301ae8`).
- Linked `https://sorri.world` documentation in `README.md` (`5fff783`).

### Fixed
- Moved JSON CLI fixtures into `fixtures/` to avoid NTFS/Linux case collision with Lean's `Examples/` directory (`334a76e`).
- Set POSIX executable mode on `scripts/build-and-test.sh`, enforced LF endings via `.gitattributes`, and added macOS `shasum -a 256` fallback for cross-OS CI (`7085cc0`).

## [0.3.0] - 2026-12-09

### Added
- Initial Apache-2.0 open-source release of the `vouchd` Lean 4 proof engine on Lean `v4.36.0` with zero external Lake dependencies (`add2182`, `99eb60e`).
- 146 kernel-checked theorems (`132` core in `Vouch/` + `14` examples in `Examples/`), `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`.
- Compile-time `Vouch/HygieneCheck.lean` gate enforcing zero `sorry`/`partial`/`unsafe`/`native_decide`, exact proof linkage across `ReportMetrics` and `ProvedEnglishReport`, and `6/6` FIPS 180-4 NIST SHA-256 vectors.
- Native `vouchd` CLI (`--version`, `verify`) and warm NDJSON `--serve` daemon with `O(N)` `Std.HashMap` OS disk reconciliation, Policy IR optimizer, and injective plain-English ledger renderer.
- Cross-OS GitHub Actions verification (`.github/workflows/ci.yml`) and release binary packaging (`.github/workflows/release.yml`) for Ubuntu, macOS, and Windows (`0eb7615`).
