#!/usr/bin/env bash
# Hard gate for Uniform/Examples/, UniformTest/, and Uniform/Frontier/ isolation.
# Fails if:
#   1. sorry|sorryAx|admit|native_decide|ofReduceBool appear in Uniform/Examples/ or UniformTest/
#   2. Root library (Uniform.lean), lakefile.toml, Uniform/Examples/, or UniformTest/
#      import or reference Uniform.Frontier
#   3. Frontier or the promoted quitting-game proofs contain proof escapes,
#      or the promoted root import is absent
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

echo "=== Gate 3: Closed Frontier and promoted quitting-game proofs ==="
SPE="$LEAN_DIR/Uniform/CardozoQuittingSPE2026.lean"
if [[ ! -f "$SPE" || ! -d "$LEAN_DIR/Uniform/CardozoSPE" ]] ||
   ! grep -qxF "public import Uniform.CardozoQuittingSPE2026" "$LEAN_DIR/Uniform.lean"; then
  echo "FAIL: missing promoted quitting-game library or root import" >&2
  exit 1
fi
while IFS= read -r -d '' f; do
  if grep -nE "$FORBIDDEN_REGEX|\bunsafe\b" "$f"; then
    echo "FAIL: forbidden token in $f" >&2
    exit 1
  fi
done < <(find "$LEAN_DIR/Uniform/Frontier" "$LEAN_DIR/Uniform/CardozoSPE" "$SPE" \
  -type f -name '*.lean' -print0)
echo "PASS: no proof escapes in Frontier or the promoted quitting-game proofs"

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

if grep -qE '\b(sorryAx|ofReduceBool|native_decide|admit)\b' <<< "$AUDIT_OUT"; then
  echo "FAIL: forbidden axiom or token in ExamplesAudit output" >&2
  exit 1
fi

# Join wrapped Lean output. An apostrophe can also be part of the declaration name.
AXIOM_LINES="$(printf '%s\n' "$AUDIT_OUT" | awk '
  /^\047.*\047 does not depend on any axioms$/ { print; next }
  /^\047.*\047 depends on axioms: \[/ {
    buf = $0
    while (buf !~ /\]$/) {
      if ((getline nxt) <= 0) exit 1
      gsub(/^[[:space:]]+/, " ", nxt)
      buf = buf nxt
    }
    print buf
  }
')"

# Validate the entire allowlist in one pass. Derive expected SPE names directly
# from namespace blocks, including lemmas declared in nested namespaces.
COUNT="$(awk '
  FILENAME == "-" {
    name = $0
    sub(/^\047/, "", name)
    sub(/\047 (does not depend on any axioms|depends on axioms: .*)$/, "", name)
    audited[name] = 1
    count++
    if ($0 ~ / does not depend on any axioms$/) next
    sub(/^.* depends on axioms: \[/, "")
    sub(/\]$/, "")
    n = split($0, items, ",")
    for (i = 1; i <= n; i++) {
      gsub(/[[:space:]]/, "", items[i])
      if (items[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) {
        print "FAIL: disallowed axiom " items[i] " in " name > "/dev/stderr"
        failed = 1
      }
    }
    next
  }
  FNR == 1 { depth = 0 }
  /^namespace[[:space:]]+/ { ns[++depth] = $2 }
  /^end[[:space:]]+/ && depth > 0 { depth-- }
  /^(theorem|lemma)[[:space:]]+/ {
    name = ""
    for (i = 1; i <= depth; i++) name = name ns[i] "."
    name = name $2
    if (!(name in audited)) {
      print "FAIL: missing #print axioms entry for " name > "/dev/stderr"
      failed = 1
    }
  }
  END {
    if (!count) print "FAIL: no axiom output captured" > "/dev/stderr"
    if (!count || failed) exit 1
    print count
  }
' - "$SPE" "$LEAN_DIR"/Uniform/CardozoSPE/*.lean <<< "$AXIOM_LINES")"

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
    if ! grep -qF "'${fq}'" <<< "$AXIOM_LINES"; then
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
