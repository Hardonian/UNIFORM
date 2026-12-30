#!/usr/bin/env bash
# Deterministic standalone JSON verifier oracle for UNIFORM.
#
# Modes:
#   1. Certificate mode (standalone, zero Lean dependency):
#        ./scripts/verify_oracle.sh <cert1.json> [cert2.json ...]
#      Runs tools.uniform_cert.cli verify --json on every passed uniform-cert-v1 file.
#   2. Full repository oracle mode (no args or --lean-all):
#      Runs lake build (0 errors, 0 warnings), lake lint, scripts/check_lean_axioms.py,
#      scripts/check_examples_gates.sh, scripts/export_witnesses.py --check, and
#      verifies all certificates/*.cert.json via tools.uniform_cert.
#
# Portable temp directory: never hardcodes /tmp (uses ${TMPDIR:-${HOME}/.cache/ai-standards/tmp}).
set -Euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

if [[ -d "${HOME:-}/.elan/bin" ]]; then
  export PATH="${HOME}/.elan/bin:$PATH"
fi

if [[ -x "$ROOT/.venv/bin/python" ]]; then
  PYTHON="$ROOT/.venv/bin/python"
elif [[ -x "$ROOT/.venv/Scripts/python.exe" ]]; then
  PYTHON="$ROOT/.venv/Scripts/python.exe"
elif command -v python3 >/dev/null 2>&1; then
  PYTHON="python3"
else
  PYTHON="python"
fi

to_py_path() {
  if command -v cygpath >/dev/null 2>&1; then
    cygpath -w "$1"
  else
    printf '%s' "$1"
  fi
}

# Mode 1: Standalone certificate verification when certificate path(s) are passed.
if [[ "$#" -gt 0 && "${1:-}" != "--lean-all" ]]; then
  PY_FILES=()
  for arg in "$@"; do
    PY_FILES+=("$(to_py_path "$arg")")
  done
  PYTHONPATH="$(to_py_path "$ROOT")" "$PYTHON" -m tools.uniform_cert verify --json "${PY_FILES[@]}"
  exit $?
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$LEAN_DIR/lean-toolchain")"

TMP_BASE="${TMPDIR:-${HOME:-.}/.cache/ai-standards/tmp}"
mkdir -p "$TMP_BASE"
TMPDIR_ORACLE="$(mktemp -d "$TMP_BASE/uniform-oracle.XXXXXX")"
trap 'rm -rf "$TMPDIR_ORACLE"' EXIT

# 1. lake build (zero errors, zero warnings)
(cd "$LEAN_DIR" && lake build) > "$TMPDIR_ORACLE/build.log" 2>&1
BUILD_RC=$?
BUILD_WARNINGS="$(grep -cE '^warning:' "$TMPDIR_ORACLE/build.log" || true)"
if [[ "$BUILD_RC" -eq 0 && "$BUILD_WARNINGS" -eq 0 ]]; then
  BUILD_OK=true
else
  BUILD_OK=false
fi

# 2. lake lint
(cd "$LEAN_DIR" && lake lint) > "$TMPDIR_ORACLE/lint.log" 2>&1
LINT_RC=$?
if [[ "$LINT_RC" -eq 0 ]]; then
  LINT_OK=true
else
  LINT_OK=false
fi

# 3. scripts/check_lean_axioms.py --json
"$PYTHON" "$(to_py_path "$ROOT/scripts/check_lean_axioms.py")" --json > "$TMPDIR_ORACLE/axioms.log" 2>&1
AXIOMS_RC=$?
if [[ "$AXIOMS_RC" -eq 0 ]]; then
  AXIOMS_OK=true
else
  AXIOMS_OK=false
fi

# 4. scripts/check_examples_gates.sh
bash "$ROOT/scripts/check_examples_gates.sh" > "$TMPDIR_ORACLE/examples.log" 2>&1
EXAMPLES_RC=$?
if [[ "$EXAMPLES_RC" -eq 0 ]]; then
  EXAMPLES_OK=true
else
  EXAMPLES_OK=false
fi

# 5. scripts/export_witnesses.py --check
"$PYTHON" "$(to_py_path "$ROOT/scripts/export_witnesses.py")" --check > "$TMPDIR_ORACLE/witnesses.log" 2>&1
WITNESS_RC=$?
if [[ "$WITNESS_RC" -eq 0 ]]; then
  WITNESS_OK=true
else
  WITNESS_OK=false
fi

# 6. Verify exported uniform-cert-v1 certificates if present
CERT_FILES=()
if [[ -d "$ROOT/certificates" ]]; then
  for f in "$ROOT"/certificates/*.cert.json; do
    [[ -f "$f" ]] && CERT_FILES+=("$(to_py_path "$f")")
  done
fi
if [[ "${#CERT_FILES[@]}" -gt 0 ]]; then
  PYTHONPATH="$(to_py_path "$ROOT")" "$PYTHON" -m tools.uniform_cert verify --json "${CERT_FILES[@]}" > "$TMPDIR_ORACLE/certs.log" 2>&1
  CERTS_RC=$?
else
  printf '{"count": 0, "ok": true, "status": "PASS"}\n' > "$TMPDIR_ORACLE/certs.log"
  CERTS_RC=0
fi
if [[ "$CERTS_RC" -eq 0 ]]; then
  CERTS_OK=true
else
  CERTS_OK=false
fi

# Emit canonical JSON verdict
"$PYTHON" - "$TOOLCHAIN" \
  "$BUILD_OK" "$BUILD_RC" "$BUILD_WARNINGS" \
  "$LINT_OK" "$LINT_RC" \
  "$AXIOMS_OK" "$AXIOMS_RC" "$(to_py_path "$TMPDIR_ORACLE/axioms.log")" \
  "$EXAMPLES_OK" "$EXAMPLES_RC" "$(to_py_path "$TMPDIR_ORACLE/examples.log")" \
  "$WITNESS_OK" "$WITNESS_RC" "$(to_py_path "$TMPDIR_ORACLE/witnesses.log")" \
  "$CERTS_OK" "$CERTS_RC" "$(to_py_path "$TMPDIR_ORACLE/certs.log")" <<'PY'
import json
import pathlib
import re
import sys

(
    toolchain,
    build_ok_s, build_rc_s, build_warn_s,
    lint_ok_s, lint_rc_s,
    axioms_ok_s, axioms_rc_s, axioms_log_path,
    examples_ok_s, examples_rc_s, examples_log_path,
    witness_ok_s, witness_rc_s, witness_log_path,
    certs_ok_s, certs_rc_s, certs_log_path,
) = sys.argv[1:]

def to_bool(val: str) -> bool:
    return val == "true"

def read_text(path: str) -> str:
    return pathlib.Path(path).read_text(encoding="utf-8", errors="replace")

build_ok = to_bool(build_ok_s)
lint_ok = to_bool(lint_ok_s)
axioms_ok = to_bool(axioms_ok_s)
examples_ok = to_bool(examples_ok_s)
witness_ok = to_bool(witness_ok_s)
certs_ok = to_bool(certs_ok_s)

axioms_out = read_text(axioms_log_path)
examples_out = read_text(examples_log_path)
witness_out = read_text(witness_log_path)
certs_out = read_text(certs_log_path)

root_theorem_count = 0
try:
    axioms_data = json.loads(axioms_out)
    root_theorem_count = int(axioms_data.get("theorem_count", 0))
except Exception:
    root_theorem_count = 0

examples_theorem_count = 0
match = re.search(r"PASS:\s+(\d+)\s+audited theorems", examples_out)
if match:
    examples_theorem_count = int(match.group(1))

witness_count = 0
try:
    witness_data = json.loads(witness_out)
    witness_count = int(witness_data.get("witness_count", 0))
except Exception:
    witness_count = 0

cert_count = 0
try:
    certs_data = json.loads(certs_out)
    cert_count = int(certs_data.get("count", 0))
except Exception:
    cert_count = 0

all_ok = build_ok and lint_ok and axioms_ok and examples_ok and witness_ok and certs_ok
payload = {
    "checks": {
        "check_examples_gates": {
            "audited_theorems": examples_theorem_count,
            "exit_code": int(examples_rc_s),
            "status": "PASS" if examples_ok else "FAIL",
        },
        "check_lean_axioms": {
            "exit_code": int(axioms_rc_s),
            "root_theorems": root_theorem_count,
            "status": "PASS" if axioms_ok else "FAIL",
        },
        "export_witnesses_check": {
            "exit_code": int(witness_rc_s),
            "status": "PASS" if witness_ok else "FAIL",
            "witness_count": witness_count,
        },
        "lake_build": {
            "exit_code": int(build_rc_s),
            "status": "PASS" if build_ok else "FAIL",
            "warnings": int(build_warn_s),
        },
        "lake_lint": {
            "exit_code": int(lint_rc_s),
            "status": "PASS" if lint_ok else "FAIL",
        },
        "uniform_cert_verify": {
            "certificate_count": cert_count,
            "exit_code": int(certs_rc_s),
            "status": "PASS" if certs_ok else "FAIL",
        },
    },
    "exit_code": 0 if all_ok else 1,
    "lean_toolchain": toolchain,
    "schema": "uniform.verify_oracle.v1",
    "status": "PASS" if all_ok else "FAIL",
}
print(json.dumps(payload, indent=2, sort_keys=True))
sys.exit(0 if all_ok else 1)
PY
