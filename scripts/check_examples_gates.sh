#!/usr/bin/env bash
# Hard gate for Uniform/Examples/, UniformTest/, and Uniform/Frontier/ isolation.
# Fails if:
#   1. sorry|sorryAx|admit|native_decide|ofReduceBool appear in Uniform/Examples/ or UniformTest/
#   2. Root library (Uniform.lean), lakefile.toml, Uniform/Examples/, or UniformTest/
#      import or reference Uniform.Frontier
#   3. Any file under Uniform/Frontier/ other than CardozoQuittingSPE2026.lean uses sorry,
#      or CardozoQuittingSPE2026.lean omits its explicit UNPROVED marker
#   4. UniformTest/ExamplesAudit.lean fails to compile, misses a Cardozo result or a public
#      example theorem, or reports any axiom outside {propext, Classical.choice, Quot.sound}
set -Eeuo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "=== Gate 1: Forbidden proof-escape scan in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/ ==="
FORBIDDEN_REGEX='\b(sorry|sorryAx|admit|native_decide|Lean\.ofReduceBool|ofReduceBool)\b'
SCAN_FAIL=0
while IFS= read -r -d '' f; do
  if grep -nE "$FORBIDDEN_REGEX" "$f"; then
    echo "FAIL: forbidden token found in $f" >&2
    SCAN_FAIL=1
  fi
done < <(find "$LEAN_DIR/Uniform" "$LEAN_DIR/UniformTest" -type f -name '*.lean' \
  ! -path "$LEAN_DIR/Uniform/Frontier/*" -print0)

if [[ "$SCAN_FAIL" -ne 0 ]]; then
  exit 1
fi
echo "PASS: zero sorry/admit/native_decide/ofReduceBool in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/"

echo "=== Gate 2: Uniform/Frontier/ isolation from root library and default build ==="
FRONTIER_IMPORT_FAIL=0
if grep -nE 'Uniform\.Frontier|Uniform/Frontier' "$LEAN_DIR/Uniform.lean" "$LEAN_DIR/lakefile.toml"; then
  echo "FAIL: root library or lakefile references Uniform.Frontier" >&2
  FRONTIER_IMPORT_FAIL=1
fi
while IFS= read -r -d '' f; do
  if grep -nE 'import[[:space:]]+Uniform\.Frontier' "$f"; then
    echo "FAIL: $f imports Uniform.Frontier" >&2
    FRONTIER_IMPORT_FAIL=1
  fi
done < <(find "$LEAN_DIR/Uniform" "$LEAN_DIR/UniformTest" -maxdepth 2 -type f -name '*.lean' \
  ! -path "$LEAN_DIR/Uniform/Frontier/*" -print0)

if [[ "$FRONTIER_IMPORT_FAIL" -ne 0 ]]; then
  exit 1
fi
echo "PASS: Uniform/Frontier/ is unimported by root library and default build target"

echo "=== Gate 3: Frontier stub marker & single-file sorry allowance ==="
CARD_STUB="$LEAN_DIR/Uniform/Frontier/CardozoQuittingSPE2026.lean"
if [[ ! -f "$CARD_STUB" ]]; then
  echo "FAIL: missing frontier stub $CARD_STUB" >&2
  exit 1
fi
if ! grep -q "UNPROVED" "$CARD_STUB"; then
  echo "FAIL: $CARD_STUB must be clearly marked UNPROVED" >&2
  exit 1
fi
while IFS= read -r -d '' f; do
  if [[ "$f" != "$CARD_STUB" ]]; then
    if grep -nE "$FORBIDDEN_REGEX" "$f"; then
      echo "FAIL: sorry/escape only allowed in CardozoQuittingSPE2026.lean, found in $f" >&2
      exit 1
    fi
  fi
done < <(find "$LEAN_DIR/Uniform/Frontier" -type f -name '*.lean' -print0)
echo "PASS: sorry stub confined strictly to UNPROVED CardozoQuittingSPE2026.lean"

echo "=== Gate 4: Compile UniformTest/ExamplesAudit.lean and audit #print axioms ==="
if ! command -v lake >/dev/null 2>&1; then
  echo "FAIL: lake not found on PATH" >&2
  exit 1
fi

set +e
AUDIT_OUT="$(cd "$LEAN_DIR" && lake env lean UniformTest/ExamplesAudit.lean 2>&1)"
AUDIT_RC=$?
set -e
echo "$AUDIT_OUT"
if [[ "$AUDIT_RC" -ne 0 ]]; then
  echo "FAIL: lake env lean UniformTest/ExamplesAudit.lean exited with status $AUDIT_RC" >&2
  exit "$AUDIT_RC"
fi

if printf '%s\n' "$AUDIT_OUT" | grep -qE '\b(sorryAx|ofReduceBool|native_decide|admit)\b'; then
  echo "FAIL: forbidden axiom or token in ExamplesAudit output" >&2
  exit 1
fi

# Collapse multiline Lean pretty-printed `#print axioms` entries onto one line each.
AXIOM_LINES="$(printf '%s\n' "$AUDIT_OUT" | awk '
  /^'\''[^'\'']+'\'' does not depend on any axioms$/ { print; next }
  /^'\''[^'\'']+'\'' depends on axioms: \[/ {
    buf = $0
    while (buf !~ /\]$/) {
      if ((getline nxt) <= 0) break
      gsub(/^[[:space:]]+/, " ", nxt)
      buf = buf nxt
    }
    print buf
  }
')"
if [[ -z "$AXIOM_LINES" ]]; then
  echo "FAIL: no #print axioms output captured from UniformTest/ExamplesAudit.lean" >&2
  exit 1
fi

AXIOM_FAIL=0
COUNT=0
while IFS= read -r line; do
  COUNT=$((COUNT + 1))
  if printf '%s\n' "$line" | grep -q "does not depend on any axioms"; then
    continue
  fi
  inner="$(printf '%s\n' "$line" | sed -E 's/.*\[(.*)\].*/\1/')"
  IFS=',' read -ra axioms <<< "$inner"
  for raw_ax in "${axioms[@]}"; do
    ax="$(printf '%s' "$raw_ax" | tr -d '[:space:]')"
    case "$ax" in
      ""|"propext"|"Classical.choice"|"Quot.sound") ;;
      *)
        echo "FAIL: disallowed axiom '$ax' in: $line" >&2
        AXIOM_FAIL=1
        ;;
    esac
  done
done <<< "$AXIOM_LINES"

if [[ "$AXIOM_FAIL" -ne 0 ]]; then
  exit 1
fi

# Check both promoted results even if their audit lines are accidentally removed.
MISSING_THMS=0
for game in absorbing quitting; do
  fq="Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_${game}_finite"
  if ! grep -qF "'${fq}'" <<< "$AXIOM_LINES"; then
    echo "FAIL: missing #print axioms entry for $fq" >&2
    MISSING_THMS=1
  fi
done

# Verify every public `theorem` declared in lean/Uniform/Examples/*.lean was printed
for f in "$LEAN_DIR"/Uniform/Examples/*.lean; do
  ns="$(grep -E '^namespace[[:space:]]+' "$f" | head -n 1 | awk '{print $2}')"
  while IFS= read -r thm; do
    fq="${ns}.${thm}"
    if ! printf '%s\n' "$AXIOM_LINES" | grep -qF "'${fq}'"; then
      echo "FAIL: missing #print axioms entry for public theorem $fq" >&2
      MISSING_THMS=1
    fi
  done < <(grep -E '^[[:space:]]*theorem[[:space:]]+' "$f" | awk '{print $2}')
done

if [[ "$MISSING_THMS" -ne 0 ]]; then
  exit 1
fi

echo "PASS: $COUNT audited theorems satisfy #print axioms <= {propext, Classical.choice, Quot.sound}"
echo "ALL EXAMPLES GATES PASSED"
