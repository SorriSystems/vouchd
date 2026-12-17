# vouchd Engine Security Model & Trusted Computing Base (TCB)

This document draws the exact boundary between what is **mathematically proved inside the Lean 4 kernel** and what remains in the **Trusted Computing Base (TCB)**.

## 1. Mathematically Proved in the Lean 4 Kernel (Removed from TCB)

Enforced on every build via [Vouch/HygieneCheck.lean](./Vouch/HygieneCheck.lean) and independently replayed from compiled `.olean` artifacts via [Vouch/ReplayCheck.lean](./Vouch/ReplayCheck.lean) (`221` genuine hand-authored core theorems + `41` example theorems = `262` total, `0 sorry`, `0 native_decide`, `0` panicking `!` indexing, `0` opaque/partial/unsafe defs, `0` custom axioms, `0` user `extern`/`implemented_by` overrides, exact-index proof linkage on all `9/9` `ReportMetrics` and `9/9` `ProvedEnglishReport` fields, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Certified Contract Compiler & Optimizer (`Vouch/Contract.lean`):**
   - `evalIR_optimize_eq`: all five Policy IR optimizer passes (`normalizeOpLists`, `dedupOps`, `pruneSubsumedHosts`, `pruneSubsumedMultiDir`, and `pruneSubsumedZeroMutations`) preserve exact verification semantics over every `(preFs, trace, ir)` via `evalIR_normalizeOpLists_eq`, `evalIR_dedupOps_eq`, `evalIR_pruneSubsumedHosts_eq`, `evalIR_pruneSubsumedMultiDir_eq`, and `evalIR_pruneSubsumedZeroMutations_eq`.
   - `claimToOp_sound_all`: universal zero spec-drift across all 10 `Claim` constructors (`Claim.createdFile` requires both session creation and final WorldState presence; `assertCommandOk` checks the final execution exit code; `assertTestsPassed` proves per-suite latest green status via `allSuitesLatestGreen_eq_true_iff`, `allSuitesPassing_tdd_fix`, `allTestsPassed_rejects_trailing_failure`, and `allTestsPassed_rejects_unfixed_suite`; `assertTestsFresh` requires a clean passing test strictly after both the final file edit and any failing test).
   - E4 Policy IR scope, command, and proof-build enforcement (`assertMultiDirScope`, `assertForbiddenPaths`, `assertForbiddenCommands`, `assertCleanProofBuild`): proved via `zeroMutations_implies_multiDirScope`, `zeroMutations_implies_forbiddenPaths`, `multiDirScope_singleton_eq_dirScope`, `multiDirScope_rejects_escape`, `forbiddenPaths_rejects_touch`, fail-closed traversal guards `forbiddenPaths_rejects_traversal_edit`/`_create`/`_delete`, canonicalized command blocking `forbiddenCommands_rejects_match`, and fresh Lean proof-build gating (`cleanProofBuild_requires_build`, `cleanProofBuild_rejects_stale_lean_edit`, `cleanProofBuild_rejects_pass_then_fail`).
2. **Single-Pass O(N) Reflective Proof Engine (`Vouch/Engine.lean`):**
   - `fastEvalIR_optimize_eq_evalIR`: the single-pass `TraceDigest` evaluator produces the exact same boolean verdict as the unoptimized declarative specification on every trace and contract.
   - `digest_editDiffs_eq`, `digest_testsFresh_eq`, and `digest_cleanProofBuild_eq`: pre-edit transition continuity, test freshness, and Lean proof-build freshness match their pure mathematical specs identically.
3. **Persistent World State & O(N) Disk Reconciliation (`Vouch/World.lean`):**
   - `runAssocWorld_equiv`: `O(1)` `Std.HashMap` execution matches pure `FsMap` operational semantics at every canonical path.
   - `create_then_delete_absent` and `double_slash_delete_erases_canonical_key`: canonical path keys collapse `\\`, `//`, and `./` so key-splitting cannot evade reconciliation or final-deliverable checks.
   - `edit_oldHash_mismatch_detected`, `edit_missing_file_detected`, `create_existing_file_detected`, and `delete_missing_file_detected`: pre-edit hash mismatches, edits of missing files, duplicate creates over existing files, and deletes of missing files are guaranteed detected when OS snapshots are provided.
   - `isIgnoredPathCompiled_eq`, `reconcileSnapshotsCompiled_eq`, `reconcileWorldIgnoring_empty_iff_eq`, `reconcileWorld_empty_iff_eq`, and `shell_bypass_always_detected`: pre-canonicalized `O(N)` reconciliation returns `[]` iff the real OS post-snapshot matches `runWorld preFs trace` at every non-ignored path.
4. **Tamper-Evident SHA-256 Hash Chain (`Vouch/Sha256.lean`, `Vouch/Chain.lean`):**
   - `padMessage_size_mod_64`, `sha256Bytes_size = 32`, `sha256Hex_length = 64` (zero panicking `!` indexing; 6 single-block and multi-block FIPS 180-4 NIST vectors verified at build time).
   - Universal `vd-v2` cryptographic preimage injectivity (`canonicalEventPayload_injective`, `computeEntryPreimage_injective`, `computeEntryPreimage_ne_of_ne`, `prevHash_delimiter_collision_blocked`) plus zero-copy string-append equivalence (`lenPrefixed_eq_ofList`, `canonicalEventPayload_eq_ofList`, `computeEntryPreimage_eq_ofList`).
   - Exact soundness, completeness, tamper-locator agreement, and `O(|delta|)` incremental suffix verification (`verifyChainAux_iff_valid`, `findChainTamper_none_iff_verifyChain`, `verifyChain_append`, `verifyChain_append_sound`, `chainHead_append`, `findChainTamper_append_of_valid_prefix`).
5. **Hardened Canonical Path Containment & Pure-Lean Secret Scanning (`Vouch/Path.lean`, `Vouch/Secrets.lean`):**
   - `isStrictlyWithin_distinct_root`, `null_byte_always_rejected`, `dotdot_always_rejected`, `absolute_always_rejected`: defeats prefix confusion (`game-evil/` vs `game`), POSIX/Windows `..` traversal, Windows trailing-space/dot segments (`.. `, `...`), NTFS alternate data streams (`:`), control chars, and `.`-only prefixes.
   - Single-pass head-char-dispatched pure-Lean token-shaped secret scanning across commands, hosts, paths, and test suites (`hasSecretMarker_eq_spec`, `anthropic_key_always_detected`, `github_pat_always_detected`, `real_npm_token_detected`, `real_aws_key_detected`, `real_stripe_live_key_detected`, `real_slack_bot_token_detected`, `real_google_api_key_detected`, `real_huggingface_token_detected`, `npm_config_env_not_flagged`, `hf_env_var_not_flagged`).
6. **Total Anti-Spoofing Plain-English Compiler (`Vouch/English.lean`, `Vouch/Narrative.lean`):**
   - `escapeChars_no_control`, `parseRenderedEvent_renderEvent`, `renderEvent_injective`, `renderTraceReceipt_injective`: no two distinct execution histories can render to the same plain-English ledger, and zero control chars (`\n`, `\r`, ANSI `\x1b`) can spoof terminal lines.
   - `narrative_verdict_sound`, `narrative_metrics_sound`, `narrative_report_flags_sound`, `provePolicyOpLine_proved_iff`, `narrative_ledger_complete`: `PROVED_COMPLIANT` is emitted only when the SHA-256 chain is intact, pre-edit transitions and post-disk snapshot reconcile with zero non-ignored diffs, every contract clause holds, all 9 summary metrics equal ground truth, and zero actions are omitted.

## 2. Explicit Trusted Computing Base (TCB)

These components are NOT formally proved inside the Lean 4 kernel and remain explicit trust assumptions:

1. **Lean 4 Kernel & Native Compiler:** The Lean 4 (`v4.37.0`) type-checker, C code generator, and C compiler producing `vouchd`. Independent `.olean` kernel replay (`lake exe replaycheck`) re-validates every compiled constant in `Vouch` and `Examples` inside a fresh empty `Kernel.Environment` on every CI build.
2. **JSON Parser & CLI / Daemon I/O (`Main.lean`):** `Lean.Data.Json.parse`, strict fail-closed request/contract decoding, and stdio NDJSON framing.
3. **Host Capture Harness & OS Isolation:** Any host runtime, plugin, CI runner, or container harness that feeds `preFs`, `postFs`, and `chainedTrace` into `vouchd`. For hostile/untrusted shell-capable agents, execute the agent inside an isolated container and capture filesystem snapshots + invoke `vouchd` from the trusted host outside the container.
4. **Cryptographic Assumption:** Preimage and collision resistance of SHA-256 (FIPS 180-4).
5. **Subjective Quality & Contract Review:** Lean 4 proves objective execution and contract compliance, not subjective taste. Because natural-language prompts can be ambiguous, `vouchd` echoes every compiled contract clause in plain English so the human confirms the exact contract that was proved.

## 3. Reporting Vulnerabilities & Triage SLA

- **Private Disclosure:** Report exploitable verification bypasses, SHA-256 chain flaws, path-containment escapes, or soundness gaps privately via GitHub **Private Vulnerability Reporting** (`Security -> Advisories -> Report a vulnerability`). Do not open public issues for unpatched security flaws.
- **Triage Cadence:**
  - **P0 (Soundness flaw, chain/disk bypass, parser crash):** Acknowledged within 48 hours; regression theorem/fixture required before merge; same-day patch release (`v0.x.y`).
  - **P1 (False-positive rejection on valid workflow, OS-specific failure):** Targeted fix within 48 to 72 hours with regression test.
  - **P2 (Non-security enhancements and new fixtures):** Batched into regular minor releases.
