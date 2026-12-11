# Contributing to `vouchd`

`SorriSystems/vouchd` is Apache-2.0 open source so anyone can audit the Lean 4 proofs, verify builds, and build harnesses on top.

## Issue-Only Policy (No External PR Merges)

**Please do not open pull requests.** Report bugs, soundness gaps, performance findings, and feature proposals by opening a GitHub Issue instead.

To preserve a strict Lean 4 formal proof kernel, zero-`sorry` hygiene, and a minimal axiom footprint (`[propext, Classical.choice, Quot.sound]`), the Sorri Systems maintainers do not merge external pull requests directly. All code, proof, and CLI changes are implemented cleanly in-house.

### How Your Issue Gets Resolved
1. Open an issue using the [Bug Report](.github/ISSUE_TEMPLATE/bug_report.yml) or [Soundness / Formal Spec](.github/ISSUE_TEMPLATE/soundness_issue.yml) template with a minimal reproducing JSON fixture, CLI command, or counterexample.
2. We reproduce the report and implement the fix alongside a regression theorem or CLI test ourselves.
3. Once verified and pushed to `main`, we close the issue with a comment linking the exact resolving commit SHA, summary of the change, and verification result.

Unsolicited external pull requests will be closed without merging and redirected to the issue tracker.

## Scope & Single Source of Truth

- All Lean 4 verification modules (`Vouch/`), formal examples (`Examples/`), native CLI/daemon (`Main.lean`), and JSON fixtures (`fixtures/`) live in this repository.
- Proprietary IDE plugin hooks, skills, and UI wrappers live separately in the private plugin repository and consume tagged `vouchd` engine binaries.

## Local Build & Verification Gate

Before filing an engine or soundness issue, you can run the full compile-time verification gate and fixture suite locally:

```bash
./scripts/build-and-test.sh
```

`Vouch/HygieneCheck.lean` enforces on every `lake build`:
1. **Zero `sorry` / `sorryAx`** across all modules.
2. **Zero `native_decide`, `partial`, `unsafe`, or `opaque` definitions** inside `Vouch.*`.
3. **Zero custom axioms** and zero user `@[extern]` / `@[implemented_by]` overrides.
4. **Strict axiom footprint:** `[propext, Classical.choice, Quot.sound]` only.
5. **NIST SHA-256 parity:** all `6/6` single-block and multi-block FIPS 180-4 vectors pass at build time.
6. **Exact-index proof linkage** across all `9/9` `ReportMetrics` and `9/9` `ProvedEnglishReport` fields.

## Security Disclosures

Do not open public GitHub issues for exploitable verification bypasses or hash-chain/path vulnerabilities. Use GitHub **Private Vulnerability Reporting** under the Security tab (see [SECURITY.md](SECURITY.md)).
