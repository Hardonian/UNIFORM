# Worked Geopolitical & Strategic Examples (`Uniform/Examples/`)

This directory demonstrates how UNIFORM's machine-checked Lean 4 stochastic-game engine
(`Uniform.MathEconLib991`, `MathEconLib991BellmanBridge`, `MathEconLib991Core`, and
`MathEconLib991UG2Bridge`) models and proves strategic theorems across seven geopolitical and
game-theoretic benchmarks beyond the four-player Solan–Vieille (2002/2003) quitting game.

Every module compiles with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero
`Lean.ofReduceBool`**, and **zero compiler warnings**, using exact `ℚ`/`ℝ` arithmetic only. Every
public theorem satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (verified in
[`UniformTest/ExamplesAudit.lean`](../../UniformTest/ExamplesAudit.lean), gated by
[`scripts/check_examples_gates.sh`](../../../scripts/check_examples_gates.sh), and exported as
exact-rational JSON witnesses in [`artifacts/witnesses/`](../../../artifacts/witnesses/manifest.json)).

## Examples at a Glance

| Module | Game & Primary Reference | UNIFORM Engine Primitives Used | Exact `ℚ` Witness / Threshold | What Is Proved (Zero `sorry`) |
| :--- | :--- | :--- | :--- | :--- |
| [`FearonPreventiveWar.lean`](FearonPreventiveWar.lean) | **2-State Shifting-Power Preventive War** — Fearon (1995), *IO* 49(3); Powell (2006) | `Game.ofRat`, `Profile`, `jointLaw`, `deviation_iff`, `Function.update`, `discounted`, `betaOfLambda`, `StochasticBellman.discounted_eq_one_step` | `p0 = 4/5`, `p1 = 1/5`, `c0 = c1 = 1/10`, `l = 1/5` (`β = 4/5`); threshold `l < 4/7` (`β > 3/7`) | Feasible peace `(4/5, 1/5)` strictly Pareto-dominates absorbing war `(7/10, 1/10)` at all `0 < l < 1`, yet **no peaceful SPE exists** for any `0 < l < 4/7` and any finite offer menu in `[0, 1]` (at `l = 1/5`, ceiling `11/25 < 7/10`, gap `13/50`). |
| [`SchellingEscalation.lean`](SchellingEscalation.lean) | **Absorbing Brinkmanship** — Schelling (1960), Ch. 8; Powell (1987/1990) | `Game.ofRat`, `StochasticBellman.Model`, `Game.onePlayerMDP`, `Game.discounted_le_of_bellman_superharmonic`, `deviation_iff`, `Function.update`, `h.length % 2` (`periodTwoTest`) | `D = 3`, `l = 1/4` (`β = 3/4`); deterrence iff `q ≥ 1/9`; test-credible iff `q ≤ 1/4`; witnesses `q = 1/6`, `1/12`, `1` | Exact `↔` deterrence threshold `q ≥ l / ((1 - l) * D)` over all history-dependent strategies; exact credibility window `q ∈ [1/9, 1/4]` (`q = 1/6` deters & earns defender `1/4 > 0`; `q = 1/12` fails by `+1/16`; `q = 1` earns `-9/4 < 0`). |
| [`Blotto3Front.lean`](Blotto3Front.lean) | **Symmetric 3-Front Colonel Blotto** — Borel (1921); Hart (2008) | `StrategicGame.nashProblem`, `EquilibriumProblem.IsEquilibriumWith`, `Game.ofRat`, `Game.delivers_iff`, `Game.hasUniformPayoffs_iff_joint`, `Game.IsUniformEquilibriumPayoff` | Budget `B = 4` across `3` fronts (15 allocations); uniform `1/3` on `{(2,2,0), (2,0,2), (0,2,2)}`; value `(0, 0)` | No pure Nash equilibrium (`counterAlloc` scores `+1`); exact zero-regret mixed Nash equilibrium (sum-of-fronts and majority-of-fronts); repeated `IsUniformEquilibriumPayoff (fun _ _ => 0)`. |
| [`RubinsteinSanctions.lean`](RubinsteinSanctions.lean) | **Alternating-Offers Bargaining with Trade Sanctions** — Rubinstein (1982); Binmore–Shaked–Sutton (1989) | `Game.ofRat`, `betaOfLambda`, `Game.onePlayerMDP`, `Game.discounted_le_of_bellman_superharmonic`, `deviation_iff`, `Function.update` | `l = 1/3` (`δ = 2/3`), offers `{1/3, 2/5, 1/2, 3/5}`; outside option binds iff `wB > 2/5`; witnesses `wB = 1/3` `(3/5, 2/5)`, `wB = 1/2` `(1/2, 1/2)` | Shaked–Sutton contraction uniqueness `V_A* = 1 - max(δ/(1+δ), wB)`; exact outside-option binding threshold `δ/(1+δ) < wB`; full Bellman-verified Nash equilibria in both non-binding and binding regimes. |
| [`AllianceDeterrence.lean`](AllianceDeterrence.lean) | **3-Player NATO Extended Deterrence** — Schelling (1966); Huth (1988); Fearon (1994) | 3-player `Game.ofRat`, `shiftStrategy`, `Game.onePlayerMDP`, `Game.discounted_le_of_bellman_superharmonic`, `deviation_iff`, `Function.update` | `cA = 1/2`, `l = 1/4` (`β = 3/4`); NATO SPE iff `R ≥ 1/2`; witnesses `R = 3/4` (credible, `(0,1,1)`) vs `R = 1/4` (cheap talk, collapse `(3/4, -3/4, -3/16)`) | Exact `↔` SPE credibility threshold `cA ≤ R` over all history-dependent strategies; proves NATO commitment deters invasion when `R ≥ cA` and collapses to conquest SPE when `R < cA`. |
| [`TariffWarMonitoring.lean`](TariffWarMonitoring.lean) | **Repeated Tariff War with Imperfect Public Monitoring** — Green & Porter (1984); Bagwell & Staiger (1990) | `Game.ofRat`, `StochasticBellman.discounted_eq_one_step`, `Game.onePlayerMDP`, `Game.discounted_le_of_bellman_superharmonic`, `deviation_iff` | `α = 1/10`, `π = 9/10`; grim-trigger SPE iff `l ≤ 3/5` (`β ≥ 2/5`); witnesses `l = 1/2` (`V = 31/11`) vs `l = 3/4` (`oneShotDefect` gains `+45/124`) | Exact cooperative discounted value `1 + 2l/(l + (1-l)α)` and exact `↔` patience threshold `l ≤ (1-l)(2π - 3α)` over all history-dependent deviations. |
| [`BlottoAsymmetric.lean`](BlottoAsymmetric.lean) | **Asymmetric 3-Front Colonel Blotto** — Borel (1921); Roberson (2006); Hart (2008) | `StrategicGame.nashProblem`, `Game.ofRat`, `Game.delivers_iff`, `Game.hasUniformPayoffs_iff_joint`, `Game.IsUniformEquilibriumPayoff` | `B₁ = 5` (21 allocs) vs `B₂ = 3` (10 allocs); 6-point uniform `1/6` mixtures; exact value `(7/6, -7/6)` | Strong commander guarantees win-margin floor `≥ 7/6`; weak commander caps margin `≤ 7/6` (via linear single-front bound `g(k) ≤ k/3 - 1/6`); no pure Nash exists (`7/6 ∉ ℤ`); repeated `IsUniformEquilibriumPayoff (7/6, -7/6)`. |

## Cross-Stack Exports, Timing Pins, and Oracle

* **Audit & Mixed-Row Timing Pins (`lean/UniformTest/ExamplesAudit.lean`):**
  Locks theorem signatures across all 7 examples, runs `#print axioms` on all 82 public example
  theorems plus 5 timing-pin theorems (1-player `UG2Pins.machine`, 2-player `SchellingEscalation`,
  and 3-player `AllianceDeterrence` mixed-row timing pins verifying `(p, 0, p)` to catch off-by-one
  reward timing).
* **Exact Rational JSON Witnesses (`scripts/export_witnesses.py` → `artifacts/witnesses/`):**
  Exports exact `{"num", "den", "str"}` rational witnesses (zero floats) for all 7 examples plus
  SHA-256 `manifest.json`, cross-checked via Python `fractions.Fraction`.
* **Deterministic Verifier Oracle (`scripts/verify_oracle.sh`):**
  Runs `lake build` (0 errors, 0 warnings), `lake lint`, `scripts/check_lean_axioms.py`,
  `scripts/check_examples_gates.sh`, and `scripts/export_witnesses.py --check`, returning a single
  deterministic machine-readable JSON PASS/FAIL payload (`exit 0/1`).
* **Unimported Frontier Stub (`lean/Uniform/Frontier/CardozoAbsorbing2026.lean`):**
  Statement-only `UNPROVED` stub for finite `n`-player absorbing uniform equilibrium
  (arXiv:2612.27766v1), strictly unimported by `Uniform.lean` and the default build target.

## Reproduce & Verify

```bash
cd lean && lake build && lake build UniformTest && lake lint && cd ..
bash scripts/check_examples_gates.sh
python3 scripts/check_lean_axioms.py
python3 scripts/export_witnesses.py --check
bash scripts/verify_oracle.sh
```
