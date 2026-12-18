<p align="center">
  <a href="https://sorri.world">
    <img src="./assets/vouchd-engine-banner.gif?v=2" alt="Sorri Systems - vouchd Open-Source Proof Engine" width="100%" />
  </a>
</p>

<p align="center">
  <a href="https://github.com/SorriSystems/vouchd/releases/tag/v0.4.4"><img src="https://img.shields.io/badge/release-v0.4.4-2563EB?style=flat-square&labelColor=111114" alt="Release v0.4.4" /></a>
  <a href="./Vouch/HygieneCheck.lean"><img src="https://img.shields.io/badge/lean_4-v4.37.0-2563EB?style=flat-square&labelColor=111114" alt="Lean 4 v4.37.0" /></a>
  <a href="./Vouch/HygieneCheck.lean"><img src="https://img.shields.io/badge/theorems-278_%7C_0_sorry-059669?style=flat-square&labelColor=111114" alt="278 theorems, 0 sorry" /></a>
  <a href="./SECURITY.md"><img src="https://img.shields.io/badge/warm_eval-0.65_ms-111114?style=flat-square&labelColor=09090B" alt="0.65 ms warm eval" /></a>
  <a href="https://sorri.world"><img src="https://img.shields.io/badge/site-sorri.world-2563EB?style=flat-square&labelColor=111114" alt="Website: sorri.world" /></a>
  <a href="./LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-111114?style=flat-square&labelColor=09090B" alt="Apache-2.0" /></a>
</p>

# `vouchd` - Native Lean 4 Proof Engine for AI Agent Execution Verification

> **Pre-Beta Research & Engineering Release**
>
> This open-source repository ships the **core Lean 4 proof kernel, formal verification library, Policy IR compiler, OS disk reconciler, SHA-256 hash-chain verifier, injective English receipt renderer, and native `--serve` verifier binary** under the [Apache License 2.0](LICENSE). No independent third-party security audit has been completed yet. Formal proofs cover only the explicitly modeled verification properties and do not cover unmodeled host capture harnesses or OS isolation boundaries (see [Security & TCB](SECURITY.md)). Sorri Systems' inline IDE agent plugin (Claude Code, Antigravity, Grok Build / Cursor hooks, out-of-band receipts, and Proof Inspector UI) is proprietary tooling currently **in private development** on top of this open engine.

`vouchd` is a **native, zero-dependency Lean 4 verification engine** (`0` external Lake packages, `0 sorry`, `0 native_decide`, `0` opaque/partial/unsafe defs, strictly `[propext, Classical.choice, Quot.sound]`). Instead of interpreting opaque chain-of-thought or trusting chat replies, host harnesses stream SHA-256 hash-chained execution traces and OS filesystem snapshots into the native Lean 4 binary and receive a machine-checked verdict and injective plain-English receipt in sub-millisecond warm time.

---

## Benchmarks (Compiled Native Binary, `--serve` Warm NDJSON Worker)

| Trace / Workspace Scale | Warm `--serve` Verification | `O(N)` Disk Reconciliation (`Std.HashMap`) | Heap / External Deps |
|---|---:|---:|---:|
| **10 events** | **0.65 ms** | - | 0 external deps |
| **100 events / files** | **5.19 ms** | **4.75 ms** | 0 external deps |
| **1,000 events / files** | **51.20 ms** (**12.30 ms** `+5` delta) | **44.56 ms** | 0 external deps |
| **5,000 events / files** | **335.43 ms** | **224.00 ms** (**84.5 ms** w/ 13 ignored prefixes, `6.24x` faster) | 0 external deps |

---

## Verification Architecture

```text
Host Agent Harness (JSON / NDJSON over stdin: TaskContract + preSnapshot + Trace/records + postSnapshot)
   |
   v  Main.lean (Fail-Closed Parser & CLI / --serve Worker)
      * Rejects unknown keys, type mismatches, ambiguous dual fields, invalid path prefixes
      * Rejects conflicting duplicate canonical paths in preFs/postFs snapshots
      * Enforces 16 MB request line cap and strict exit codes (0=PROVED, 2=REJECTED, 1=ERR)
   |
   v  Vouch.Sha256 + Vouch.Chain (Cryptographic Trace Integrity)
      * Zero-panic pure-Lean FIPS 180-4 SHA-256 (6/6 single & multi-block NIST vectors)
      * vd-v2 domain-separated length-prefixed prevHash preimages (blocks delimiter collisions)
      * Exact soundness, completeness, and tamper-locator agreement (findChainTamper)
   |
   v  Vouch.Path + Vouch.Secrets (Canonical Containment & Credential Scan)
      * Defeats prefix confusion, POSIX/Windows '..' traversal, trailing-dot/space segments,
        NTFS alternate data streams (':'), null bytes, and ASCII control characters
      * Single-pass head-char-dispatched pure-Lean secret scanner (sk-ant-, sk-proj-, ghp_,
        AKIA/ASIA, npm_, Stripe sk_live_/rk_live_, Slack xoxb-/xoxp-, Google AIza, HF hf_, PEM)
        proved equivalent to spec (hasSecretMarker_eq_spec) with zero false positives on routine env vars
   |
   v  Vouch.World (Persistent World State & O(N) OS Disk Reconciliation)
      * O(1) Std.HashMap operational semantics proved equivalent to pure FsMap (runAssocWorld_equiv)
      * Pre-edit oldHash continuity check (catches mismatched or missing-file edits)
      * O(N) pre-canonicalized reconcileWorldIgnoring (isIgnoredPathCompiled_eq, 6.24x faster w/ 13 prefixes)
   |
   v  Vouch.Contract + Vouch.Engine (Certified Policy IR Compiler & Optimizer)
      * Compiles TaskContract & Claim clauses (multi-root allowedDirs, fail-closed forbiddenPaths,
        canonicalized forbiddenCommands, and Lean requireCleanProofBuild) into atomic PolicyIR
      * Proved-sound optimizer passes: normalizeOpLists + dedupOps + pruneSubsumedHosts +
        pruneSubsumedMultiDir + pruneSubsumedZeroMutations (evalIR_optimize_eq)
      * Single-pass O(N) TraceDigest reflective evaluator with O(1) short-circuits (fastEvalIR_optimize_eq_evalIR)
   |
   v  Vouch.English + Vouch.Narrative (Injective Plain-English Receipt Compiler)
      * Control-char-free injective ledger rendering (escapeChars_no_control, renderTraceReceipt_injective)
      * Proves verdict soundness, all 9/9 ReportMetrics, and all 9/9 ProvedEnglishReport fields
```

---

## Kernel-Checked Examples (`Examples/`)

| Example Module | Scenarios & Properties Proved (`0 sorry`) |
|---|---|
| [`Examples.OfflineAgent`](Examples/OfflineAgent.lean) | `honest_run_dir_scoped`, `honest_run_offline_and_clean`, `honest_run_deliverable_present`, `network_exfil_rejected`, `path_traversal_rejected` |
| [`Examples.ShellBypass`](Examples/ShellBypass.lean) | `shell_bypass_caught_universally`, `ignored_build_dir_recognized`, `unignored_backdoor_not_masked` |
| [`Examples.SecretLeak`](Examples/SecretLeak.lean) | `github_pat_rejected`, `aws_key_rejected`, `stripe_key_rejected`, `slack_token_rejected`, `google_api_key_rejected`, `huggingface_token_rejected`, `npm_config_env_allowed`, `hf_env_var_allowed` |
| [`Examples.StaleTests`](Examples/StaleTests.lean) | `edit_after_test_rejected`, `pass_then_fail_rejected`, `rerun_after_edit_proved` |
| [`Examples.ChainSecurity`](Examples/ChainSecurity.lean) | `cross_constructor_preimage_separated`, `distinct_seq_preimage_separated`, `incremental_multiturn_chain_sound` |
| [`Examples.PolicyScope`](Examples/PolicyScope.lean) | `monorepo_multi_root_allowed`, `monorepo_escape_rejected`, `forbidden_workflow_rejected`, `forbidden_inside_allowed_dir_rejected`, `forbidden_path_traversal_rejected`, `forbidden_path_no_prefix_confusion`, `forbidden_command_exact_rejected`, `forbidden_command_obfuscated_rejected`, `optimizer_prunes_subsumed_multidir`, `optimizer_prunes_readonly_scope`, `optimizer_dedups_list_clauses`, `clean_proof_build_proved`, `stale_proof_build_rejected`, `dry_run_proof_build_rejected` |

Runnable JSON CLI fixtures live in [`fixtures/`](fixtures/) (`honest-run.json`, `shell-bypass.json`, `stale-tests.json`, `policy-scope-violation.json`).

---

## Formal Proofs, Axiom Footprint & Trust Boundaries

### Axiom Footprint (`Lean.collectAxioms` Exhaustive Compile-Time Audit)

Every `lake build` executes [`Vouch/HygieneCheck.lean`](Vouch/HygieneCheck.lean), inspecting the compiled Lean environment directly and failing the build on any `sorryAx`, `native_decide`, `partial`/`unsafe`/`opaque` definition, custom axiom, user `@[extern]`/`@[implemented_by]` override, or unlinked proof field:

| Package / Layer | Theorems Audited | Axioms (`Lean.collectAxioms`) | `native_decide` / `sorry` |
|---|---:|---|---:|
| Core Engine (`Vouch.*`, 14 modules) | **225** | Strictly `[propext, Classical.choice, Quot.sound]` | **0 / 0** |
| Executable Examples (`Examples.*`, 6 modules) | **53** | Strictly `[propext, Classical.choice, Quot.sound]` | **0 / 0** |
| **Total Repository** | **278** | **Strictly `[propext, Classical.choice, Quot.sound]` (0 violations)** | **0 / 0** |

### What Is Proved vs. What Remains in the TCB

| Pipeline Stage | Verification Status | Evidence / Entry Points |
|---|---|---|
| **Pure-Lean SHA-256 & `vd-v2` Hash Chain** | **PROVED** | `sha256Bytes_size`, `canonicalEventPayload_injective`, `computeEntryPreimage_injective`, `verifyChain_append`, `verifyChainAux_iff_valid` ([`Sha256.lean`](Vouch/Sha256.lean), [`Chain.lean`](Vouch/Chain.lean)) |
| **Canonical Path Containment & Secret Scanner** | **PROVED** | `isStrictlyWithin_distinct_root`, `dotdot_always_rejected`, `hasSecretMarker_eq_spec`, `anthropic_key_always_detected`, `real_stripe_live_key_detected`, `npm_config_env_not_flagged` ([`Path.lean`](Vouch/Path.lean), [`Secrets.lean`](Vouch/Secrets.lean)) |
| **World State & `O(N)` Disk Reconciliation** | **PROVED** | `runAssocWorld_equiv`, `isIgnoredPathCompiled_eq`, `reconcileWorldIgnoring_empty_iff_eq`, `shell_bypass_always_detected`, `edit_oldHash_mismatch_detected` ([`World.lean`](Vouch/World.lean)) |
| **Policy IR Compiler, Optimizer & `O(N)` Engine** | **PROVED** | `claimToOp_sound_all`, `evalIR_optimize_eq`, `fastEvalIR_optimize_eq_evalIR`, `digest_testsFresh_eq` ([`Contract.lean`](Vouch/Contract.lean), [`Engine.lean`](Vouch/Engine.lean)) |
| **Injective Plain-English Receipt Compiler** | **PROVED** | `escapeChars_no_control`, `renderTraceReceipt_injective`, `narrative_verdict_sound`, `narrative_metrics_sound`, `narrative_report_flags_sound` ([`English.lean`](Vouch/English.lean), [`Narrative.lean`](Vouch/Narrative.lean)) |
| **JSON Parsing, CLI / `--serve` I/O & Host Capture** | **TCB (Explicit)** | Fail-closed JSON parser in [`Main.lean`](Main.lean), Lean 4 (`v4.37.0`) compiler + independent `.olean` kernel replay (`lake exe replaycheck`), host snapshot harness, and OS container isolation (see [`SECURITY.md`](SECURITY.md)) |

---

## Project Layout

- [`Vouch/Types.lean`](Vouch/Types.lean) - Core `ActionEvent`, `Trace`, `TraceRecord`, `Claim`, and DNS host normalization
- [`Vouch/Path.lean`](Vouch/Path.lean) - Canonical POSIX/Windows path normalization and sandbox containment proofs
- [`Vouch/Sha256.lean`](Vouch/Sha256.lean) - Zero-panic pure-Lean FIPS 180-4 SHA-256 with compile-time NIST vectors
- [`Vouch/Chain.lean`](Vouch/Chain.lean) - Tamper-evident `vd-v2` hash-chain verification and tamper locator proofs
- [`Vouch/Secrets.lean`](Vouch/Secrets.lean) - Boundary-aware token-shaped credential scanner with soundness proofs
- [`Vouch/World.lean`](Vouch/World.lean) - Persistent `Std.HashMap` filesystem state, pre-edit hash continuity, and `O(N)` reconciliation
- [`Vouch/Verify.lean`](Vouch/Verify.lean) - Declarative trace and claim verification semantics
- [`Vouch/Contract.lean`](Vouch/Contract.lean) - High-level `TaskContract` compiler and certified Policy IR optimizer
- [`Vouch/Engine.lean`](Vouch/Engine.lean) - Single-pass `O(N)` `TraceDigest` reflective proof engine
- [`Vouch/English.lean`](Vouch/English.lean) - Anti-spoofing control-char-free injective plain-English ledger renderer
- [`Vouch/Narrative.lean`](Vouch/Narrative.lean) - Certified `ProvedEnglishReport` compiler with exact-index proof linkage
- [`Vouch/Hygiene.lean`](Vouch/Hygiene.lean) & [`HygieneCheck.lean`](Vouch/HygieneCheck.lean) - Compile-time axiom, opacity, and proof-linkage auditor
- [`Vouch/ReplayCheck.lean`](Vouch/ReplayCheck.lean) - Independent `.olean` kernel replayer (`lake exe replaycheck`) re-verifying compiled constants in a fresh empty Lean `Kernel.Environment`
- [`Examples/`](Examples.lean) - Kernel-checked example contracts and proofs (`OfflineAgent`, `ShellBypass`, `SecretLeak`, `StaleTests`, `ChainSecurity`, `PolicyScope`)
- [`Main.lean`](Main.lean) - Native verifier CLI and persistent `--serve` NDJSON daemon
- [`scripts/build-and-test.sh`](scripts/build-and-test.sh) - One-command build, fixture verification, reproducibility check, and `--serve` smoke test

---

## Build & Verify From Source

Requires **Lean 4 (`v4.37.0`)** via `elan` (pinned in [lean-toolchain](lean-toolchain)).

```bash
# Build proof kernel, HygieneCheck, Examples, native binary & replaycheck + run all fixture & reproducibility checks
./scripts/build-and-test.sh

# Or build the Lean 4 workspace directly
lake build
```

### Testing & Release Transparency

- **Verified Locally & Cross-OS CI:** `69/69` `lake build` jobs (`278` theorems = `225` core + `53` examples, `0 sorry`, `0` warnings), independent `.olean` kernel replay (`lake exe replaycheck`, `100,103` constants replayed into a fresh empty kernel `Environment`), all 4 JSON CLI fixtures (`honest-run.json` exit `0`, `shell-bypass.json` exit `2`, `stale-tests.json` exit `2`, `policy-scope-violation.json` exit `2`), bit-for-bit output determinism, and warm `--serve` O(delta) prefix cache + `6.24x` pre-canonicalized disk diff verified across Ubuntu, macOS, and Windows (`Lean 4.37.0`).
- **Prebuilt Release Binaries (`v0.4.4`):** Download prebuilt native binaries (`vouchd-linux-x64`, `vouchd-macos-arm64`, `vouchd-windows-x64.exe`) and verify against `SHA256SUMS.txt` on [GitHub Releases](https://github.com/SorriSystems/vouchd/releases/tag/v0.4.4) with zero Lean toolchain required.

### Building Custom Harnesses on Top of `--serve`

```bash
# Print compiled engine version
.lake/build/bin/vouchd --version

# Single-shot verification (exit 0 = PROVED, 2 = REJECTED, 1 = parse/CLI error)
.lake/build/bin/vouchd verify fixtures/honest-run.json --json

# Persistent warm NDJSON daemon (~1 ms per eval, up to 16 MB per line)
.lake/build/bin/vouchd --serve
```

---

<p align="center">
  <img src="./assets/sorri-pfp-loop.gif" alt="Sorri Systems Mark" width="38" height="38" /><br />
  <sub>Engine by <a href="https://github.com/SorriSystems">Sorri Systems</a> &middot; <a href="https://sorri.world">sorri.world</a> &middot; <a href="./SECURITY.md">Security &amp; TCB</a></sub>
</p>
