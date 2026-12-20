# Good First Issues (Ready-to-Open Contributor Tasks)

Four bounded, self-contained issue drafts ready to open on GitHub (`https://github.com/Hardonian/UNIFORM/issues`). Each draft states exact scope, acceptance criteria, and verification commands.

---

## Issue 1: Add Solan (1999) 3-Player Absorbing Game JSON Fixture & Verified Citation

**Labels:** `good first issue`, `worked-example`, `exact-arithmetic`

### Summary
Add a machine-readable JSON fixture, exact-arithmetic sanity script, and primary-source bibliographic citation for a canonical three-player absorbing game from Eilon Solan (1999), matching the conventions established by [big_match_1968.json](../examples/worked_examples/big_match_1968.json).

### Primary Source
- Eilon Solan, *"Three-player absorbing games"*, *Mathematics of Operations Research* 24(3), pp. 669–698, 1999. DOI: `10.1287/moor.24.3.669`.

### Scope & Deliverables
1. Transcribe a concrete 3-player absorbing game example from Solan (1999) into `examples/worked_examples/solan_1999_three_player.json` conforming to [stochastic-game-v1.schema.json](../schemas/stochastic-game-v1.schema.json) (or [quitting-game-v1.schema.json](../schemas/quitting-game-v1.schema.json) if binary quitting), recording the exact page/figure/table number and payoff scaling in metadata.
2. Add a short reproducible analysis script under `scripts/worked_examples/` using exact `fractions.Fraction` arithmetic (no floating-point claims) and a brief companion note under `docs/worked_examples/`.
3. Add a regression test verifying schema validation and exact discounted/periodic evaluation, and link the fixture from [docs/SOURCES.md](SOURCES.md) and [docs/WORKED_EXAMPLES.md](WORKED_EXAMPLES.md).

### Acceptance Criteria
- `uv run uniform validate-game` (or schema validation test) passes on the new fixture.
- `uv run pytest -q` and `uv run ruff check .` pass with zero warnings.
- Citation includes exact volume, issue, pages, and figure/example reference; no claims beyond finite-scope exact evaluation.

---

## Issue 2: Period-3 (`k = 3`) Quitting-Game Worked Example & Hardcoded-`2` Audit

**Labels:** `good first issue`, `worked-example`, `testing`

### Summary
Construct and verify a small period-3 (`k = 3`) quitting-game worked example to exercise the periodic evaluation, differential oracle, and Lean export pipelines at `period = 3` and catch any latent hardcoded `period == 2` assumptions.

### Scope & Deliverables
1. Add a small period-3 quitting-game fixture and rational period-3 profile (conforming to [quitting-game-v1.schema.json](../schemas/quitting-game-v1.schema.json) and [periodic-profile-v1.schema.json](../schemas/periodic-profile-v1.schema.json)) under `examples/worked_examples/` (or reuse an existing small game such as [three_player_mesh.json](../examples/three_player_mesh.json) with a verified period-3 profile).
2. Verify exact phase values, best pure period-3 deviations ($2^3 = 8$ pure policies per player), and maximum unilateral period-3 regret via `uniform periodic` and an independent Gaussian-elimination check (following the pattern in `tests/test_differential_oracle.py`).
3. Export a Lean 4 arithmetic certificate via `uniform export-lean` and verify that it compiles under `lake env lean` with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` and zero `sorry`/`admit`/`native_decide`.
4. Document any hardcoded `2` assumptions discovered (or confirm none exist) in the PR summary.

### Acceptance Criteria
- Exact `Fraction` regret matches the independent Gaussian-elimination oracle for all 3 phases.
- `uv run pytest -m lean` compiles and axiom-audits the exported period-3 Lean module cleanly.
- `uv run pytest -q`, `uv run ruff check .`, and `uv run mypy` pass.

---

## Issue 3: EPYC / Linux `carcara` & `drat-trim` Semantic UNSAT Verification Report

**Labels:** `good first issue`, `verification`, `smt`

### Summary
Run [scripts/check_smt_proofs.py](../scripts/check_smt_proofs.py) on a Linux host (e.g., EPYC workstation or Linux container) with `carcara` (Alethe/cvc5) and/or `drat-trim` (DRAT/LRAT) installed on `PATH`, and publish a dated verification record documenting the observed semantic UNSAT check results.

### Background
In the Windows verification snapshot ([docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md](VERIFICATION_SOLAN_VIEILLE_2026-12-18.md)), neither `carcara` nor `drat-trim` was installed, so semantic UNSAT proof checking was honestly `SKIP`ped. Running those external checkers on Linux closes that operational gap for bounded SMT formulas.

### Scope & Deliverables
1. On a Linux host with `uv`, `cvc5`/`z3`, and `carcara` and/or `drat-trim` installed, generate bounded UNSAT SMT campaigns (e.g., via `uniform solve-campaign` / `uniform stochastic-solve-campaign`) and run `uv run python scripts/check_smt_proofs.py`.
2. Add a dated verification report under `docs/` recording:
   - Exact OS/CPU summary, commit SHA, Python/cvc5/Z3/`carcara`/`drat-trim` versions.
   - Exact commands executed, exit codes, and summary of checked UNSAT formulas.
   - Explicit trust-boundary statement: semantic UNSAT verification certifies only the emitted bounded formula, not arbitrary nonperiodic or history-dependent strategies.

### Acceptance Criteria
- Report contains verbatim tool versions and command outputs (no fabricated metrics or local absolute paths).
- Any tool still unavailable or formula unsupported by `carcara`/`drat-trim` is reported explicitly as `SKIP` or unsupported rather than silently omitted.
- `uv run ruff check .` passes if any helper script adjustments are included.

---

## Issue 4: Phase 1 `MathEconLibExamples/SolanVieille2002.lean` Export Adapter *(Blocked on `matheconlib#254` / Design Issue #1)*

**Labels:** `blocked`, `lean4`, `matheconlib`

> **Status: BLOCKED** — Do not implement until upstream `matheconlib#254` / Design Issue #1 finalizes the `QuittingGame` core interface (in particular, fixed `[-1, 1]` payoffs vs. parameterized bound `B : ℝ`).

### Summary
Implement the Phase 1 Lean 4 export adapter targeting `MathEconLibExamples/SolanVieille2002.lean` as specified in [docs/matheconlib_prep/PHASE1_SOLAN_VIEILLE_SPEC.md](matheconlib_prep/PHASE1_SOLAN_VIEILLE_SPEC.md).

### Scope & Deliverables (Once Unblocked)
1. Encode the Solan & Vieille (*IJGT* 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370) four-player quitting game from [examples/solan_vieille_2002.json](../examples/solan_vieille_2002.json):
   - Raw payoff table (`{-1, 0, 1, 4}`, $B = 4$) and `1/4`-rescaled payoff table (`{-1/4, 0, 1/4, 1} ⊆ [-1, 1]`, $B = 1$).
   - Exact rational period-2 canary witness `(x, z) = (1/4, 1/4)` with max unilateral period-2 regret `128/6475` (raw) and `32/6475` (rescaled).
2. Follow the MathEconLib PR hygiene checklist in [PHASE1_SOLAN_VIEILLE_SPEC.md](matheconlib_prep/PHASE1_SOLAN_VIEILLE_SPEC.md):
   - 5-line Apache-2.0 header, LF line endings, `autoImplicit = false`, `longLine ≤ 100`, `docBlame`-clean docstrings, `module` / `public import` / `@[expose] public section`.
   - Zero `sorry`, `sorryAx`, `admit`, `native_decide`, or `Lean.ofReduceBool`; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.

### Unblock Condition
Upstream `matheconlib#254` / Design Issue #1 merges or freezes the target `QuittingGame` API signature and payoff-bound convention.
