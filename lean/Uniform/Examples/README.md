# Worked Geopolitical & Strategic Examples (`Uniform/Examples/`)

This directory demonstrates how UNIFORM's machine-checked Lean 4 stochastic-game engine
(`Uniform.MathEconLib991`, `MathEconLib991BellmanBridge`, `MathEconLib991Core`, and
`MathEconLib991UG2Bridge`) models and proves strategic theorems beyond the four-player
Solan–Vieille (2002/2003) quitting-game benchmark.

Every module in this directory compiles with **zero `sorry`**, **zero `admit`**, **zero
`native_decide`**, and **zero `Lean.ofReduceBool`**, using exact `ℚ`/`ℝ` arithmetic only, and
every public theorem satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (verified
in [`UniformTest/ExamplesAudit.lean`](../../UniformTest/ExamplesAudit.lean) and gated by
[`scripts/check_examples_gates.sh`](../../../scripts/check_examples_gates.sh)).

## Examples at a Glance

| Module | Game & Primary Reference | UNIFORM Engine Primitives Used | Exact `ℚ` Witness / Threshold | What Is Proved (Zero `sorry`) |
| :--- | :--- | :--- | :--- | :--- |
| [`FearonPreventiveWar.lean`](FearonPreventiveWar.lean) | **2-State Shifting-Power Preventive War** — Fearon (1995), *IO* 49(3); Powell (2006) | `Game.ofRat`, `Profile`, `jointLaw`, `deviation_iff`, `Function.update`, `discounted`, `betaOfLambda`, `StochasticBellman.discounted_eq_one_step` | `p0 = 4/5`, `p1 = 1/5`, `c0 = c1 = 1/10`, `l = 1/5` (`β = 4/5`); exact threshold `l < 4/7` (`β > 3/7`) | Feasible peace `(4/5, 1/5)` strictly Pareto-dominates absorbing war `(7/10, 1/10)` at all `0 < l < 1`, yet **no peaceful SPE exists** for any `0 < l < 4/7` and any finite offer menu in `[0, 1]` (at `l = 1/5`, decliner's peaceful ceiling is `11/25 < 7/10`, gap `13/50`). |
| [`SchellingEscalation.lean`](SchellingEscalation.lean) | **Absorbing Brinkmanship** — Schelling (1960), Ch. 8; Powell (1987/1990) | `Game.ofRat`, `StochasticBellman.Model`, `Game.onePlayerMDP`, `Game.discounted_le_of_bellman_superharmonic`, `deviation_iff`, `Function.update`, `h.length % 2` (`periodTwoTest`) | `D = 3`, `l = 1/4` (`β = 3/4`); deterrence iff `q ≥ 1/9`; defender credible against 1-round test iff `q ≤ 1/4`; witnesses `q = 1/6 ∈ [1/9, 1/4]`, `q = 1/12`, `q = 1` | Exact `↔` deterrence threshold `q ≥ l / ((1 - l) * D)` over *all* arbitrary history-dependent behavioral strategies via Bellman superharmonicity; exact credibility window `q ∈ [1/9, 1/4]` where `q = 1/6` deters & earns defender `1/4 > 0` against `periodTwoTest`, `q = 1/12` fails deterrence (`+1/16`), and `q = 1` is suicidal (`-9/4 < 0`). |
| [`Blotto3Front.lean`](Blotto3Front.lean) | **Minimal Discrete 3-Front Colonel Blotto** — Borel (1921); Hart (2008) | `StrategicGame`, `StrategicGame.nashProblem`, `EquilibriumProblem.IsEquilibriumWith`, `Game.ofRat`, `Game.delivers_iff`, `Game.hasUniformPayoffs_iff_joint`, `Game.IsUniformEquilibriumPayoff` | Budget `B = 4` across `3` fronts (15 allocations); uniform `1/3` on `{(2,2,0), (2,0,2), (0,2,2)}`; value `(0, 0)` | (1) **No pure Nash equilibrium** exists (explicit `counterAlloc` beats every pure allocation by `+1`); (2) the 3-point `1/3` mixture is an exact zero-regret mixed Nash equilibrium (under both sum-of-fronts and majority-of-fronts scoring); (3) lifted to a 1-state repeated `Game`, it yields `IsUniformEquilibriumPayoff (fun _ _ => 0)` over all history-dependent deviations. |

## Audit, Timing Pin, and Unimported Frontier Stub

* **Audit & Mixed-Row Timing Pin (`lean/UniformTest/ExamplesAudit.lean`):**
  Locks the theorem signatures of all three examples, runs `#print axioms` on every public example
  theorem, and verifies a parametric mixed-row timing pin (`mixed_row_timing_pin`: probability `p`
  on starting/escalating produces probability `p` of reaching the active state, `0` immediate
  stage-0 reward, and `p` next-stage expected reward, plus `schelling_mixed_row_timing_pin`) to
  guard against off-by-one reward-timing bugs.
* **Frontier Stub (`lean/Uniform/Frontier/CardozoAbsorbing2026.lean`):**
  Statement-only `UNPROVED` stub for finite `n`-player absorbing uniform equilibrium
  (arXiv:2612.27766v1). Intentionally **not imported** by `Uniform.lean` or the default build
  target so `lake build` stays 100% `sorry`-free.

## Reproduce & Verify

```bash
cd lean && lake build && cd ..
bash scripts/check_examples_gates.sh
```
