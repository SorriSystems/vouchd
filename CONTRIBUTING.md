# Contributing to `vouchd`

`SorriSystems/vouchd` is the open-source Lean 4 proof engine and native verification binary (`Apache-2.0`).

## Scope & Single Source of Truth

- All Lean 4 verification modules (`Vouch/`), formal examples (`Examples/`), native CLI/daemon (`Main.lean`), and JSON CLI fixtures (`fixtures/`) live in this repository.
- Proprietary IDE plugin hooks, skills, and UI wrappers live separately in the private plugin repo and consume tagged `vouchd` engine binaries.

## Proof & Build Requirements

Every pull request must pass the full compile-time verification gate and fixture suite with zero warnings:

```bash
./scripts/build-and-test.sh
```

Specifically, `Vouch/HygieneCheck.lean` enforces on every `lake build`:
1. **Zero `sorry` / `sorryAx`** across all modules.
2. **Zero `native_decide`, `partial`, `unsafe`, or `opaque` definitions** inside `Vouch.*`.
3. **Zero custom axioms** and zero user `@[extern]` / `@[implemented_by]` overrides.
4. **Strict axiom footprint:** `[propext, Classical.choice, Quot.sound]` only.
5. **NIST SHA-256 parity:** all `6/6` single-block and multi-block FIPS 180-4 vectors pass at build time.
6. **Exact-index proof linkage** across all `9/9` `ReportMetrics` and `9/9` `ProvedEnglishReport` fields.

## Bug Fix & Regression Policy

- **Engine or parser bugs:** Include a minimal reproducing JSON fixture or CLI check before merging.
- **Soundness or specification bugs:** Include a failing Lean theorem or regression proof first, then patch.
- **Commit style:** Concise lowercase prefixes (`feat:`, `fix:`, `security:`, `optimize:`, `ci:`, `docs:`).

## Security Disclosures

Do not open public GitHub issues for exploitable verification bypasses or hash-chain/path vulnerabilities. Use GitHub **Private Vulnerability Reporting** under the Security tab (see [SECURITY.md](SECURITY.md)).
