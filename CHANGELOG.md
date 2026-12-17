# Changelog

All notable changes to the `vouchd` Lean 4 proof engine (`SorriSystems/vouchd`) are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project follows semantic versioning.

## [Unreleased]

## [0.4.2] - 2026-12-17

### Added
- **Lean `v4.37.0` GA Toolchain Upgrade & Independent `.olean` Kernel Replayer (`Vouch/ReplayCheck.lean`):**
  - Upgraded `lean-toolchain` to `leanprover/lean4:v4.37.0`, bumped `lakefile.toml` and `Main.lean` `--version` to `vouchd v0.4.2 (Lean 4.37.0)`.
  - Added `Vouch/ReplayCheck.lean` (`lake exe replaycheck`) and wired it into `scripts/build-and-test.sh` and cross-OS CI to replay all compiled `.olean` constants (`Vouch`, `Examples`) through a fresh empty Lean `Kernel.Environment` via `Lean.Kernel.Environment.replay`.
  - Updated `Vouch/Hygiene.lean` to filter Lean `v4.37.0`'s new auto-generated boilerplate suffixes (`.congr_eq_<N>`, `.ofNat_ctorIdx`) so theorem counts remain strictly honest.
- **Lean Proof-Build Freshness Policy Clause (`PolicyOp.assertCleanProofBuild`):**
  - Added `requireCleanProofBuild : Bool` to `TaskContract` and `PolicyOp.assertCleanProofBuild` across `Vouch/Types.lean`, `Vouch/Contract.lean`, `Vouch/Engine.lean`, `Vouch/Narrative.lean`, and `Main.lean`.
  - Proved `cleanProofBuild_requires_build`, `cleanProofBuild_rejects_stale_lean_edit`, `cleanProofBuild_rejects_pass_then_fail`, and `digest_cleanProofBuild_eq` ensuring a genuine `lake build` (not `--dry-run`, `-n`, or `--help`) exited `0` strictly after the last `.lean` / `lakefile.toml` / `lean-toolchain` edit and any failed `lake build`.
  - Added 3 kernel-checked examples in `Examples/PolicyScope.lean` (`clean_proof_build_proved`, `stale_proof_build_rejected`, `dry_run_proof_build_rejected`).
  - Total repository proofs raised from `253` to `262` (`221` genuine hand-authored core + `41` public examples, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`).

## [0.4.1] - 2026-12-16

### Added
- **Bounty E4 (Richer Policy IR & Proved Optimizer Subsumption Passes):**
  - Added `assertMultiDirScope` (`allowedDirs`), `assertForbiddenPaths` (`forbiddenPaths`), and `assertForbiddenCommands` (`forbiddenCommands`) to `PolicyOp`, `TaskContract`, `compileContract`, `evalPolicyOp`, `fastEvalOp` (with O(1) zero-mutation short-circuits proved equivalent via `digest_mutationCount_zero_eq` and `fastEvalOp_eq_evalPolicyOp`), and `Vouch/Narrative.lean` (`renderPolicyOp` + `VIOLATION:` witnesses).
  - Hardened `pathMatchesForbidden` fail-closed against traversal/absolute/NUL paths whenever `forbiddenPaths` is active (even without `allowedDir`), and added canonical ASCII-lowercased + whitespace-collapsed command matching (`normalizeCommandText`, `commandMatchesPattern`) to block case and whitespace evasions (`GIT   COMMIT\t--NO-VERIFY`).
  - Added three new kernel-proved Policy IR optimizer passes to `optimizeIR` (`evalIR_optimize_eq`): `normalizeOpLists` (`evalIR_normalizeOpLists_eq`, deduplicating list-valued clauses prior to op dedup), `pruneSubsumedMultiDir` (`evalIR_pruneSubsumedMultiDir_eq`, pruning wider `assertMultiDirScope` when subsumed by a narrower `assertDirScope`), and `pruneSubsumedZeroMutations` (`evalIR_pruneSubsumedZeroMutations_eq`, pruning redundant file-mutation scope ops when `assertMaxMutations 0` enforces a read-only contract).
  - Wired fail-closed JSON validation in `Main.lean`, bumped `--version` to `vouchd v0.4.1 (Lean 4.36.0)`, added `Examples/PolicyScope.lean` (11 kernel-checked examples) and `fixtures/policy-scope-violation.json` to `scripts/build-and-test.sh`.
  - Total repository proofs raised from `218` to `253` (`215` genuine hand-authored core + `38` public examples, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`).

## [0.4.0] - 2026-12-16

### Added
- **First Prebuilt Cross-OS Binary Release (`v0.4.0`):** Published zero-compile native binaries (`vouchd-linux-x64`, `vouchd-macos-arm64`, `vouchd-windows-x64.exe`) and `SHA256SUMS.txt` via GitHub Releases (`release.yml`), bumping CLI `--version` to `vouchd v0.4.0 (Lean 4.36.0)`.
- **Bounty E3 (Pre-Canonicalized `O(N)` Reconciliation, Single-Pass Secret Scanner & Ignore-File Parity):**
  - Pre-canonicalized `ignoredPrefixes` once per reconciliation pass (`CompiledPrefix`, `compilePrefixes`, `isIgnoredPathCompiled`, `reconcileSnapshotsCompiled`) in `Vouch/World.lean` and `Vouch/Narrative.lean` with machine-checked equivalence theorems (`isIgnoredPathCompiled_eq`, `reconcileSnapshotsCompiled_eq`), delivering a `6.24x` speedup on 5,000-file disk diffs with 13 default ignored prefixes (`527.2 ms` -> `84.5 ms`).
  - Rewrote `Vouch/Secrets.lean` as a single-pass head-character-dispatched scanner (`hasSecretMarkerAux`, `hasSecretMarkerAt`) with static pre-parsed `List Char` patterns proved bit-for-bit equivalent to the declarative multi-rule specification (`hasSecretMarker_eq_spec`, `hasSecretMarkerAux_eq_spec`), and added proved detectors + anti-false-positive theorems for Stripe (`sk_live_`/`rk_live_`), Slack (`xoxb-`/`xoxp-`), Google (`AIza`), and Hugging Face (`hf_`) alongside executable regressions in `Examples/SecretLeak.lean`.
  - Expanded `Main.lean` protected policy/ignore list to also reject `.cursorignore` and `.geminiignore` in `ignoredPrefixes` (Apiiro late-2026 ignore-tampering parity).
  - Total repository proofs raised from `189` to `218` (`191` genuine hand-authored core + `27` public examples, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`).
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
