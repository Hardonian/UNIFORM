# Verification Record: Solan–Vieille (2003) & Additive Rigor Suite

**Date:** 2026-12-18
**Branch:** `feat/additive-rigor-suite`
**Verified Commit:** `c531c5320eded04761e8bbbc4f7d4c31df974a53`

## Snapshot & Scope

This record documents the machine-checked verification of the additive rigor suite added on branch `feat/additive-rigor-suite` at commit `c531c5320eded04761e8bbbc4f7d4c31df974a53`. The changes are strictly additive (tests, standalone verification/bundle scripts, and a Lean CI gate step). Zero frozen core proof or solver modules were modified:

- Unchanged Lean files: `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`, and all existing checked-in `lean/Uniform/*.lean` modules.
- Unchanged Python core modules: `src/uniform_lab/quitting.py`, `src/uniform_lab/algebraic.py`, `src/uniform_lab/lean_exporter.py`, and `src/uniform_lab/cli.py`.
- Unchanged lockfile: `uv.lock`.

## Toolchain Matrix

| Component | Verified Version |
| :--- | :--- |
| Python | `3.13.9` |
| Lean 4 | `4.36.0` (`x86_64-w64-windows-gnu`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release) |
| Lake | `5.0.0-src+611c117` |
| Rust (`rustc`) | `1.98.1` (`48a229cea 2026-09-01`) |
| Cargo (`cargo`) | `1.98.1` (`797e8a9bc 2026-08-05`) |
| Z3 (`z3-solver`) | `5.3.1.0` |
| cvc5 (`cvc5`) | `1.4.2` |

## Trust Boundary

- **Exact Python `Fraction` & Sturm Bisection (Periodic-Strategy Scope):** Expected payoffs, stage survival probabilities, cycle absorption, best deterministic unilateral periodic deviations, and unilateral regrets are evaluated in exact rational arithmetic (`fractions.Fraction`) and independently cross-checked by a standalone textbook Gaussian-elimination oracle (`tests/test_differential_oracle.py`) and 120 seeded property-invariant tests (`tests/test_property_invariants.py`). Algebraic equilibrium roots are certified via Sturm root-count isolation and 40-step exact rational bisection. All certificates apply strictly to the stated bounded-period unilateral deviation class and do not constitute a proof or disproof of the general uniform-equilibrium conjecture over arbitrary history-dependent strategies.
- **Lean 4 Kernel Arithmetic Audit (`#print axioms`):** Freshly exported `.lean` certificate modules are compiled with `lake env lean` inside `lean/` (`tests/test_lean_export_compile.py`). The Lean 4 kernel checks that reported phase regrets equal `best_deviation - value` and that every regret is bounded by and attains `maximumRegret` via `norm_num`. Every exported theorem is audited via `#print axioms` to depend exclusively on `{propext, Classical.choice, Quot.sound}`. As documented in `src/uniform_lab/lean_exporter.py`, exported files are arithmetic certificates and do not derive phase or deviation values from game/profile semantics inside Lean.
- **Optional External SMT Semantic Checkers (`SKIP`):** `scripts/check_smt_proofs.py` checks for `carcara` (Alethe/cvc5) and `drat-trim` (DRAT/LRAT) on `PATH`. Neither optional tool is installed in this environment, so semantic UNSAT proof checking was honestly `SKIP`ped (exit code `0`) and is not claimed to have passed.

## Solan–Vieille (2003) Witnesses

### 1. Exact Rational Witness (`x = 1/4, z = 1/4`)

- **Profile:** Period-2 strategy `[(1/4, 0, 1/4, 0), (0, 1/4, 0, 1/4)]` on `examples/solan_vieille_2002.json`.
- **Phase-0 Expected Payoffs:** `(181/175, 244/175, 172/175, 228/175)`.
- **Phase-1 Expected Payoffs:** `(244/175, 181/175, 228/175, 172/175)` (symmetric player-pair swap).
- **Phase-0 Best Pure Periodic Deviations:** `(39/37, 52/37, 1, 21/16)`.
- **Maximum Unilateral Periodic Regret:** `128/6475` (exact; independently verified by the standalone Gaussian-elimination oracle).

### 2. Schiffner Bounded-Payoff Rescaling

- **Original Payoff Bound:** `payoff_bound: 4` (payoffs lie in `{-1, 0, 1, 4}`).
- **Scale Factor:** `schiffner_scale_factor: "1/4"`.
- **Effect:** Multiplying all payoffs by `1/4` maps every payoff strictly into `[-1, 1]` (matching bounded-payoff assumptions) and scales the `(1/4, 1/4)` exact rational regret cleanly to `(1/4) * (128/6475) = 32/6475`.

### 3. Exact Algebraic Period-2 Equilibrium Root

- **Defining Polynomial:** `27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0`.
- **Isolating Interval:** Unique real root `z ∈ (26547470883022/10^14, 26547470883024/10^14)`, certified via Sturm sequence isolation in `uniform_lab.algebraic` and independently verified via 40 steps of exact `Fraction` bisection confirming strict endpoint sign changes and shrinking width `< 10^-24`.

## Verbatim `#print axioms` Output

Executed via `lake env lean` against freshly exported modules in `lean/`:

```text
=== one_player_zero (Uniform.OnePlayerZero) ===
'Uniform.OnePlayerZero.phase0_regrets_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.OnePlayerZero.certificate_regret_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.OnePlayerZero.maximum_regret_attained' depends on axioms: [propext, Classical.choice, Quot.sound]

=== solan_vieille_2002 (Uniform.SolanVieille2002) ===
'Uniform.SolanVieille2002.phase0_regrets_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.SolanVieille2002.phase1_regrets_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.SolanVieille2002.certificate_regret_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.SolanVieille2002.maximum_regret_attained' depends on axioms: [propext, Classical.choice, Quot.sound]

=== 2026_digit_leading_fixture (Uniform._2026DigitLeadingFixture) ===
'Uniform._2026DigitLeadingFixture.phase0_regrets_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform._2026DigitLeadingFixture.phase1_regrets_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform._2026DigitLeadingFixture.certificate_regret_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform._2026DigitLeadingFixture.maximum_regret_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every theorem depends strictly on axioms `⊆ {propext, Classical.choice, Quot.sound}` with zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, or `Lean.ofReduceBool`.

## Reproducibility Commands & SHA-256 Checksums

To reproduce the Lean export compile gate and the gitignored handoff bundle under `dist/solan_vieille_bundle/`:

```bash
uv run pytest -m lean -v tests/test_lean_export_compile.py
uv run python scripts/build_solan_vieille_bundle.py
```

Verified SHA-256 checksums for the bundle generated at commit `c531c5320eded04761e8bbbc4f7d4c31df974a53`:

| Bundle File (`dist/solan_vieille_bundle/`) | SHA-256 |
| :--- | :--- |
| `bundle_manifest.json` | `f5c406c5c7aa9879c9e97e50270e44c48d7ad523f9dbcdb4d793351a2ffb74e0` |
| `SolanVieille2002Witness.lean` | `ca3003835e356e7de393b91f4a9e8784b888034b257ea6053c353ee0856dfc8f` |
| `solan_vieille_2002.json` | `06897127b215daf3b86fbf7b186148fb2b90c0ffcedb66e66565d32b49398fa4` |
| `solan_vieille_algebraic_witness.json` | `cea5d2e171822cd2ab65b4626cfab35fa1f13e8780f2432e1c66da9fd854327b` |
| `solan_vieille_rational_witness.json` | `abab6654ea196c9a55d7775fd7258a2a123a021fdf1fb96e0f4e9acd18619de0` |
