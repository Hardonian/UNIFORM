# Pull request checklist

## Verification

- [ ] `./scripts/verify_all.sh` passes end to end (or the exact relevant per-step outputs
      are quoted with any skipped step explained).
- [ ] Lean changes compile with `cd lean && lake build` and `lake lint`.
- [ ] Axiom gate: `python3 scripts/check_lean_axioms.py` reports every public theorem strictly
      inside `{propext, Classical.choice, Quot.sound}`.
- [ ] Zero `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `unsafe`,
      `implemented_by`, or custom `axiom` declarations.
- [ ] Python gates: `pytest -q`, `ruff check .`, `mypy`, and
      `python3 scripts/check_secrets.py` are clean.

## Security and citations

- [ ] No secrets, tokens, credentials, private keys, or customer data committed; secret scan
      clean.
- [ ] New or changed claims state their exact finite/period/discount/grid scope and trust
      boundary; do not overstate finite evidence as a global theorem.
- [ ] Bibliographic citations use the verified venue/year/pages (see `docs/SOURCES.md` and
      `docs/MATHECONLIB_991_ALIGNMENT.md`); no invented citations.
- [ ] If touching Lean theorem names/types/proofs, explain why; maintenance PRs must not alter
      them.

## Scope hygiene

- [ ] Unrelated changes are kept separate.
- [ ] `CHANGELOG.md` updated for user-visible changes.
- [ ] `docs/ARCHITECTURE.md` remains accurate (including the one-step `Tree.weighted` caveat).
