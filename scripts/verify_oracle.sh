#!/usr/bin/env bash
# Deterministic JSON verifier oracle for UNIFORM (EPYC Wave-7 / trajectory_collector.py).
# Runs:
#   1. lake build (requires 0 errors AND 0 warnings across the root Uniform library)
#   2. lake lint
#   3. scripts/check_lean_axioms.py
#   4. scripts/check_examples_gates.sh
#   5. scripts/export_witnesses.py --check
# Emits a single deterministic machine-readable JSON document on stdout and exits 0 (PASS) or 1 (FAIL).
set -Euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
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

TOOLCHAIN="$(tr -d '[:space:]' < "$LEAN_DIR/lean-toolchain")"

TMPDIR_ORACLE="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_ORACLE"' EXIT

to_py_path() {
  if command -v cygpath >/dev/null 2>&1; then
    cygpath -w "$1"
  else
    printf '%s' "$1"
  fi
}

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
"$PYTHON" "$ROOT/scripts/check_lean_axioms.py" --json > "$TMPDIR_ORACLE/axioms.log" 2>&1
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
"$PYTHON" "$ROOT/scripts/export_witnesses.py" --check > "$TMPDIR_ORACLE/witnesses.log" 2>&1
WITNESS_RC=$?
if [[ "$WITNESS_RC" -eq 0 ]]; then
  WITNESS_OK=true
else
  WITNESS_OK=false
fi

# Extract deterministic theorem counts from temp logs via Python and emit canonical JSON.
"$PYTHON" - "$TOOLCHAIN" \
  "$BUILD_OK" "$BUILD_RC" "$BUILD_WARNINGS" \
  "$LINT_OK" "$LINT_RC" \
  "$AXIOMS_OK" "$AXIOMS_RC" "$(to_py_path "$TMPDIR_ORACLE/axioms.log")" \
  "$EXAMPLES_OK" "$EXAMPLES_RC" "$(to_py_path "$TMPDIR_ORACLE/examples.log")" \
  "$WITNESS_OK" "$WITNESS_RC" "$(to_py_path "$TMPDIR_ORACLE/witnesses.log")" <<'PY'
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

axioms_out = read_text(axioms_log_path)
examples_out = read_text(examples_log_path)
witness_out = read_text(witness_log_path)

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

all_ok = build_ok and lint_ok and axioms_ok and examples_ok and witness_ok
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
    },
    "exit_code": 0 if all_ok else 1,
    "lean_toolchain": toolchain,
    "schema": "uniform.verify_oracle.v1",
    "status": "PASS" if all_ok else "FAIL",
}
print(json.dumps(payload, indent=2, sort_keys=True))
sys.exit(0 if all_ok else 1)
PY
