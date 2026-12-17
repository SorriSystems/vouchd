#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Build Lean 4 proof kernel, HygieneCheck, Examples, native verifier & kernel replayer ==="
lake build

echo "=== 1b. Independent .olean kernel replay check (fresh empty Environment) ==="
lake exe replaycheck

BIN=".lake/build/bin/vouchd"
if [ -x "${BIN}.exe" ]; then
  BIN="${BIN}.exe"
fi

echo "=== 2. Execute end-to-end JSON verification fixtures against native binary ==="
mkdir -p build

"$BIN" verify fixtures/honest-run.json --json > build/honest-run.out.json
echo "  [PASS] fixtures/honest-run.json -> exit 0 (PROVED_COMPLIANT)"

set +e
"$BIN" verify fixtures/shell-bypass.json --json > build/shell-bypass.out.json
RC_BYPASS=$?
"$BIN" verify fixtures/stale-tests.json --json > build/stale-tests.out.json
RC_STALE=$?
"$BIN" verify fixtures/policy-scope-violation.json --json > build/policy-scope-violation.out.json
RC_SCOPE=$?
set -e

if [ "$RC_BYPASS" -ne 2 ]; then
  echo "FAIL: expected exit code 2 for shell-bypass.json, got $RC_BYPASS" >&2
  exit 1
fi
echo "  [PASS] fixtures/shell-bypass.json -> exit 2 (REJECTED_UNATTESTED_DISK_DIFF)"

if [ "$RC_STALE" -ne 2 ]; then
  echo "FAIL: expected exit code 2 for stale-tests.json, got $RC_STALE" >&2
  exit 1
fi
echo "  [PASS] fixtures/stale-tests.json -> exit 2 (REJECTED_CONTRACT_VIOLATED)"

if [ "$RC_SCOPE" -ne 2 ]; then
  echo "FAIL: expected exit code 2 for policy-scope-violation.json, got $RC_SCOPE" >&2
  exit 1
fi
echo "  [PASS] fixtures/policy-scope-violation.json -> exit 2 (REJECTED_CONTRACT_VIOLATED)"

echo "=== 3. Verify bit-for-bit reproducible JSON output across independent invocations ==="
REPRO_DIR=$(mktemp -d)
trap 'rm -rf "$REPRO_DIR"' EXIT
"$BIN" verify fixtures/honest-run.json --json > "$REPRO_DIR/honest-run.out.json"
cmp -s build/honest-run.out.json "$REPRO_DIR/honest-run.out.json" || {
  echo "FAIL: non-deterministic verifier output!" >&2
  exit 1
}
if command -v sha256sum >/dev/null 2>&1; then
  SHA=$(sha256sum build/honest-run.out.json | awk '{print $1}')
else
  SHA=$(shasum -a 256 build/honest-run.out.json | awk '{print $1}')
fi
echo "  [REPRO OK] build/honest-run.out.json  sha256=$SHA"

echo "=== 4. Verify persistent warm --serve NDJSON daemon ==="
REQ_LINE=$(tr -d '\r\n' < fixtures/honest-run.json)
SERVE_OUT=$(printf '%s\n' "$REQ_LINE" | "$BIN" --serve)
echo "$SERVE_OUT" | grep -q '"verified":true' || {
  echo "FAIL: warm --serve did not return verified:true" >&2
  exit 1
}
echo "  [SERVE OK] warm --serve returned verified:true"
