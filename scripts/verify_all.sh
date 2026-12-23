#!/usr/bin/env bash
# One-command reproducibility gate for UNIFORM.
# Runs every local gate with per-step wall-clock timings and fails fast.
set -Eeuo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

TOTAL_MS=0

run_step() {
  local label="$1"
  shift
  local start_ns end_ns elapsed_ms
  start_ns="$(date +%s%N)"
  printf '\n=== %s ===\n' "$label"
  "$@"
  end_ns="$(date +%s%N)"
  elapsed_ms=$(( (end_ns - start_ns) / 1000000 ))
  TOTAL_MS=$(( TOTAL_MS + elapsed_ms ))
  printf 'PASS %s (%d.%03ds)\n' "$label" $(( elapsed_ms / 1000 )) $(( elapsed_ms % 1000 ))
}

if [[ -x "$ROOT/.venv/bin/pytest" && -x "$ROOT/.venv/bin/ruff" && -x "$ROOT/.venv/bin/mypy" ]]; then
  PYTEST=("$ROOT/.venv/bin/pytest" -q)
  RUFF=("$ROOT/.venv/bin/ruff" check .)
  MYPY=("$ROOT/.venv/bin/mypy")
  PYTHON=("$ROOT/.venv/bin/python")
elif command -v uv >/dev/null 2>&1; then
  PYTEST=(uv run --no-sync pytest -q)
  RUFF=(uv run --no-sync ruff check .)
  MYPY=(uv run --no-sync mypy)
  PYTHON=(uv run --no-sync python)
else
  PYTEST=(python3 -m pytest -q)
  RUFF=(ruff check .)
  MYPY=(mypy)
  PYTHON=(python3)
fi

run_step "lake build" bash -c 'cd lean && lake build'
run_step "lake lint" bash -c 'cd lean && lake lint'
run_step "lean axiom gate" "${PYTHON[@]}" scripts/check_lean_axioms.py
run_step "pytest" "${PYTEST[@]}"
run_step "ruff" "${RUFF[@]}"
run_step "mypy" "${MYPY[@]}"
run_step "secret scan" "${PYTHON[@]}" scripts/check_secrets.py

printf '\nALL GATES PASSED in %d.%03ds\n' $(( TOTAL_MS / 1000 )) $(( TOTAL_MS % 1000 ))
