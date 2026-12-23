# MathEconLib #991 Readiness Audit

**Date:** 2026-12-23
**Branch:** `feat/uniform-lean-phase4` (stacked on `feat/uniform-lean-phase3-core`, PR #20, on `main` after PR #19 merge `edd423a`)
**Base:** local `main` (`ddbc638`) merged with `origin/main` (`9b465b6`) and the unmerged
Codex branch `origin/feat/matheconlib-companion-foundation` (`ac3231e`).

## Before / after timings and gates

| Gate | Baseline (M0, before adapter work) | After implementation (M5) |
| :--- | :--- | :--- |
| `lake build` (in `lean/`) | 1748 jobs, 1m16.3s | 3792 jobs (`Degree` + `Detection` + `Minmax` added) |
| `pytest -q` | 126 passed in 47.9s | 171 passed in 24.3s (warm caches) |
| `ruff check .` | not re-measured at M0 | All checks passed (0 issues) |
| `mypy` (strict, 30 source files) | not re-measured at M0 | Success: no issues found |
| `python scripts/check_lean_axioms.py` | n/a | PASS: 174 public theorems depend only on `{Classical.choice, Quot.sound, propext}` |
| `python scripts/check_secrets.py` | n/a | PASS: secret scan clean (regex-fallback, 0 findings, 0.2s) |
| Lean export compile gate | passed in baseline pytest | included in 171 passing tests |

Notes: baseline and after timings were measured on the EPYC host (64 threads, Lean
`v4.36.0`, Lake 5.0.0). The post-change `lake build` was an incremental build after the first
compile of the new Solan--Vieille kernel-checked arithmetic theorem; the full new-module
compile time is 55s for that module. `pytest` counts include the 13 new hardening tests and the
unchanged export/compile gates.

## `#print axioms` gate

Command:

```bash
python3 scripts/check_lean_axioms.py
```

Result: `PASS: 129 public theorem(s) depend only on ['Classical.choice', 'Quot.sound', 'propext']`.
Representative output (from `lake env lean` inside `lean/`; long names wrap in raw output):

```text
'Uniform.MathEconLib991.deviation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.beta_eq_one_sub_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.lambda_eq_gamma_div_one_add_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.Game.payoffBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.Game.delivers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.Game.periodTwoProfile_cons_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.SolanVieille2002.rawPayoff_abs_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMaxRescaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.abel_avg_to_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.MathEconLib991.Game.Floor.le_target' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The gate scans all checked-in `lean/Uniform/*.lean` sources for `sorry`, `sorryAx`, `admit`,
`native_decide`, `Lean.ofReduceBool`, `implemented_by`, `unsafe`, and custom `axiom`
declarations, and fails on any theorem whose `#print axioms` list is outside
`{propext, Classical.choice, Quot.sound}`.

## Python / CI / citation hardening

* **Exact arithmetic:** all regret/profile/scratch arithmetic remains `fractions.Fraction`;
  float inputs remain rejected. The Solan--Vieille canary is tested at both raw `128/6475` and
  `1/4`-rescaled `32/6475` (`tests/test_exporter_hardening.py`), with a scaling-invariance
  cross-check.
* **Input validation:** strict JSON loader rejects malformed JSON, duplicate keys, and
  `NaN`/`Infinity` (`load_json` in `src/uniform_lab/io.py`), and the new tests cover
  negative/out-of-range probabilities, `1/0`, float inputs, wrong dimensions, and boundary
  probabilities `0` and `1`.
* **Deterministic witness schema:** `rational_object` / `parse_rational_object` in
  `src/uniform_lab/rational.py` define the sorted-key `{"num": ..., "den": ...}` witness form;
  the bundle writer includes `parameters_num_den`, `profile_num_den`,
  `maximum_regret_num_den`, and `rescaled_maximum_regret_num_den`; all JSON writes use
  `sort_keys=True`.
* **Atomic writes and process safety:** `atomic_write_text` / `atomic_write_bytes` use
  same-directory temp files plus `os.replace`; CLI, grid CSV, solver artifacts, bundle, and
  release-certificate writes use them. Subprocess calls use explicit argument lists (zero
  `shell=True`) and bounded timeouts; the bundle writer refuses output paths outside `dist/`.
* **Secret scan:** `scripts/check_secrets.py` provides a deterministic regex fallback
  (gitleaks optional via `--backend gitleaks`); repo scan is clean.
* **CI:** `.github/workflows/ci.yml` pins actions to commit SHAs with version comments, keeps
  `permissions: contents: read`, runs the secret scan, Python lint/typecheck/pytest, `lake
  build`, and the `#print axioms` gate. Release and MathEconLib drift workflows pin actions
  too.
* **Citations:** corrected the Solan--Vieille year/venue mapping: *Quitting Games* (2001,
  MOR 26(2):265--285), *Quitting Games -- An Example* (2003, IJGT 31:365--381), and
  *Correlated Equilibrium in Stochastic Games* (2002, GEB 38(2):362--399), alongside
  Shapley (1953), Mertens & Neyman (1981), Solan (1999), Neyman (2002 DP 295 / 2003), and
  Alon et al. (2024).

## Phase 4 foundations

* `Uniform.MathEconLib991Detection`: finite one-step decision tree with owner/Nature,
  transition `FinDist`, marked leaves, explicit zero-probability/max-factor blame rule,
  weighted potential `c^2 * pi / Lambda_i + sum_{j != i} Lambda_j`, one-step supermartingale
  expectation (a), root value (b), marked-leaf AM-GM lower bound (c), and the optimized
  `sqrt((n - 1) * p)` detection bound (d), including the `p = 0` and `n = 1` cases.
* `Uniform.MathEconLib991Degree`: minimal three-rule `DegreeInterface` on `Fin n → ℝ`
  (normalization, disjoint-open additivity, homotopy invariance/zero-free vanishing), plus
  `deg_empty`, `exists_zero_of_deg_ne_zero`, and `nonempty_of_deg_ne_zero`.
* `Uniform.MathEconLib991Minmax`: discounted minmax operator `Tgamma` with
  `1 / (1 + γ)` contraction in the sup metric, `exists_unique_fixedPoint` via Mathlib's
  `ContractingWith.exists_fixedPoint`, `wGamma`, and `abs_Tgamma_le`/`abs_wGamma_le` bounds.

Scope note: the detection module currently formalizes the one-step finite tree layer
(root -> marked/unmarked leaf layer); arbitrary-depth recursion is not yet included.

## Phase 2+ roadmap

1. **Phase 2 statement:** prove `uniform_equilibrium (G : Game A)` giving
   `∃ v, G.IsUniformEquilibriumPayoff v` under finite action sets only, matching #991's
   dropped `Nonempty I`/`Nonempty S` assumptions.
2. **Phase 3 analytic core:** derive `Game.payoffBound`-based stage/stream bounds, the
   discounted/Abel bridge from Cesàro averages, and the two-step contraction / supermartingale
   reduction (including the noted `Tree.weighted` vs `no_max`/`Sound.top` distinction).
3. **Phase 4/5 glue:** port the one-plan/target-gluing argument and compatibility with
   stationary #578 profiles; keep all new work in the additive adapter namespace until
   MathEconLib Phase 1 interfaces land.
4. **Upstream sync:** run the weekly MathEconLib toolchain drift check, then mirror the
   adapter declarations into the `MathEconLib.GameTheory.Stochastic` module sequence
   (UG1--UG4) and add the adjacent `MathEconLibTest` API-stability pins.

## Key changed files

* `lean/Uniform/MathEconLib991.lean`, `lean/Uniform/MathEconLib991Phase3.lean`,
  `lean/Uniform/MathEconLib991Core.lean`, `lean/Uniform/MathEconLib991PeriodTwo.lean`,
  `lean/Uniform/MathEconLib991Detection.lean`, `lean/Uniform/MathEconLib991Degree.lean`,
  `lean/Uniform/MathEconLib991Minmax.lean`, `lean/Uniform/MathEconLib991SolanVieille.lean`,
  `lean/Uniform.lean`, `lean/README.md`
* `scripts/check_lean_axioms.py`, `scripts/check_secrets.py`,
  `scripts/build_solan_vieille_bundle.py`, `scripts/reproduce_all.py`,
  `scripts/check_smt_proofs.py`
* `src/uniform_lab/io.py`, `src/uniform_lab/rational.py`, `src/uniform_lab/grid.py`,
  `src/uniform_lab/cli.py`, `src/uniform_lab/solver.py`
* `.github/workflows/ci.yml`, `.github/workflows/release.yml`,
  `.github/workflows/matheconlib-drift-check.yml`
* `docs/MATHECONLIB_991_ALIGNMENT.md`, `docs/READINESS_AUDIT.md`,
  `docs/SAFE_OPTIMIZATION_ROADMAP.md`, `docs/SOURCES.md` and
  citation corrections in touched docs
* `tests/test_exporter_hardening.py`, `pyproject.toml` pytest `pythonpath`, and merged
  Codex companion schema/benchmark tests
