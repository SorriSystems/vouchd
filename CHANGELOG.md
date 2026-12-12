# Changelog

All notable changes to the `vouchd` Lean 4 proof engine (`SorriSystems/vouchd`) are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project follows semantic versioning.

## [Unreleased]

### Added
- **Stage 0 Disprove-Hardening (Multi-Suite Freshness & Engine TCB):** Tightened `testsFreshAfterEdits` and single-pass `digestTestsFresh` (`Vouch/Types.lean`, `Vouch/Contract.lean`, `Vouch/Engine.lean`, `Vouch/Narrative.lean`, `Examples/StaleTests.lean`) with proved universal theorems (`allSuitesAfterIdx_eq_true_iff`, `testsFreshAfterEdits_implies_allSuitesPassing`, `testsFreshAfterEdits_implies_allSuitesAfterMut`, `digest_suiteLastIdx_eq`) closing both multi-suite stale-test bypasses (unfixed failing suite masked by an unrelated passing suite; stale pre-edit suite left un-retested after code edits). Hardened `Main.lean` to reject protected policy files (`.vouchd.json`, `.vouchdignore`, `.gitignore`) in `ignoredPrefixes`, validate `parseClaim` path prefixes, and reject vacuous empty `claims: []` requests with no chain/disk check. Total repository proofs increased from `182` to `189` (`167` core + `22` examples, `0 sorry`).
- Proved universal `vd-v2` cryptographic preimage injectivity (`canonicalEventPayload_injective`, `computeEntryPreimage_injective`, `computeEntryPreimage_ne_of_ne`) and zero-copy string-append equivalence (`lenPrefixed_eq_ofList`, `canonicalEventPayload_eq_ofList`, `computeEntryPreimage_eq_ofList`) in `Vouch/Chain.lean`, mathematically ruling out domain, delimiter, and cross-constructor serialization collisions across all `(prevHash, seq, ActionEvent)` triples with zero runtime overhead.
- Added proved incremental `O(|delta|)` chain suffix verification (`verifyChainSuffix`, `verifyChain_append`, `verifyChain_append_sound`, `chainHead_append`, `findChainTamper_append_of_valid_prefix`) and wired a bounded verified-prefix cache into warm `vouchd --serve` sessions (`Main.lean`, `2.53x` speedup on 1,000 -> 1,005 `+5` record appends) plus `Examples/ChainSecurity.lean`. Total repository proofs increased from `155` to `182` (`162` core + `20` examples, `0 sorry`).
- Upgraded `allTestsPassed` / `assertTestsPassed` to proved per-suite latest status (`allSuitesLatestGreen_eq_true_iff`, `allSuitesPassing_tdd_fix`, `allTestsPassed_rejects_trailing_failure`, `allTestsPassed_rejects_unfixed_suite`) so real TDD red -> fix -> green re-runs verify cleanly while unfixed failing suites can never be masked by passing suites (`8f228de`).
- Extended filesystem transition continuity proofs in `Vouch/World.lean` with `createOfExistingFile` (`create_existing_file_detected`) and `deleteOfMissingFile` (`delete_missing_file_detected`). Total repository proofs increased from `146` to `155` (`138` core + `17` examples, `0 sorry`).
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
