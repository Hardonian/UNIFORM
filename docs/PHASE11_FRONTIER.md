# Phase 11 proof boundaries

The three `certificates/phase11_*.receipt.json` files identify Lean propositions.
The axiom audit checks the theorem names against the compiled library. The bundle
checks inventory membership and hashes the files. These receipts do not contain
solver inputs and are counted separately from the seven oracle certificates.

* **Gap** uses the private device at stage zero. The all-stage half payoff is for
  the coalition strategy. A public response can attain at least three quarters.
* **DAG** has a strict edge from true to false, with false absorbing. Its
  equilibrium follows from rank descent outside self-loops, with empty core.
* **Cycle** alternates states under every action. Mertens–Neyman gives a unique
  uniform value. The receipt makes no numerical value claim.

## Remaining bridge lemmas

* **#4**. `discountedRemainder` bounds the centered coordinate by
  `C λ^(1/k)`. To construct a convergent expansion, prove that for each bounded
  semialgebraic branch there are a positive integer q, radius r and a real
  analytic function f at zero such that `v(t^q) = f(t)` for all `0 < t < r`.
  The bound alone does not identify a leading nonzero coefficient.
* **#5**. `rankedZeroCore` allows arbitrary dynamics in a zero-reward closed
  core. For general positive recursive games, replace the single-state
  insertion step by a theorem for a communicating block with exits into a
  solved closed set. Construct one profile per tolerance controlling deviations
  before exit and preserving the continuation guarantee at every exit history.
* **#2**. `reachableBottom` is graph reachability, with no probability-one
  hitting assertion. `rankedZeroSumCore` solves general-sum predecessors of a
  zero-sum core for players indexed by Fin 2. An arbitrary two-player block
  needs feasible continuation payoffs above both punishment levels and a
  strategy maintaining those bounds after every unilateral deviation,
  including deviations that keep the play inside the block indefinitely.
* **#1**. For each tolerance construct a finite device and a common horizon
  threshold. For all later horizons, states and players, show target accuracy
  and bound each signal's unnormalized gain as in `signalRegret` with budgets
  summing to at most the tolerance. This requires statistical tests controlling
  false alarms and missed deviations on recurrent components. Then
  `privateUniformOfAverage` supplies both evaluation families. Keep the
  existing inverse-discount normalization and `sigmaFiberEquiv` adapter.

## Phase 12 results and open targets

All eight items are **Advanced (exact lemmas)**. Each link points to the proof.
The displayed targets below are open propositions in the usual finite game
context with nonempty actions. They are specifications, outside the Lean build.

### #4 · Ramification

[Series.lean](../lean/Uniform/Phase12/Series.lean) (`a230cbd`, verified 2027-01-01) proves:
- `rootSeries`: absolute convergence for `|aₙ| ≤ C Rⁿ` and `R |t| < 1` with `0 ≤ R`.
- `analyticAt_tsum_of_geom_bound` & `ramifiedBranch_analyticAt_of_geom_bound`: lifts any geometrically bounded ramified power series directly to `AnalyticAt ℝ f 0` satisfying `t ^ q < d ∧ v (t ^ q) = f t` on `(0, r)`.
- `analyticAt_evalBiv`, `hasFDerivAt_evalBiv`, `analyticBranch_of_simple_root`, and `analyticRamifiedBranch_of_simple_root`: full Real-Analytic Implicit Function Theorem for bivariate polynomials `P ∈ ℝ[λ][Y]` via Mathlib's `OpenPartialHomeomorph.hasFPowerSeriesAt_symm`, proving that any curve `v` satisfying `P(t, v(t^q)) = 0` with `P(0, y₀) = 0` and simple root `∂_Y P(0, y₀) ≠ 0` is identically equal to a real-analytic function `f` at `0` on `(0, r)`.

Remaining for arbitrary singular branches (`∂_Y P(0, y₀) = 0`): Newton–Puiseux polygon blow-up reducing higher multiplicity at `(0, y₀)` to a simple root `∂_Y P'(0, y₀') ≠ 0` in a ramified coordinate `t = λ^(1/q)`. For a general bounded branch `v` on `(0, d)` with semialgebraic graph and `d > 0`, the full open target remains:

```lean
∃ (q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
  ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t
```

### #5 · Three-player block insertion

[blockDecay](../lean/Uniform/Phase12/Block.lean) bounds the absolute expected
stage reward by w(s) rⁿ under every profile and history. For a closed zero
core take w equal to zero there and a reward bound elsewhere. A uniform
one-step exit probability ≥ 1 − r suffices even on cycles. Decay requires
r < 1. General positive recursive insertion must also handle strategic
non-exit. For three players with zero rewards outside C and nonnegative
continuation vC, the target is

```lean
∀ (hC : IsClosedSet G C) (vC : ↥C → Fin 3 → ℝ),
  (∀ s ∉ C, ∀ t ∉ C, Communicates G s t) →
  (∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0) →
  (∀ s i, 0 ≤ vC s i) →
  (restrictGame G C hC).IsUniformEquilibriumPayoff vC →
  ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s
```

### #2 · Two-player punishment

[Punishment.lean](../lean/Uniform/Phase12/Punishment.lean) (`e650c5e`, verified 2027-01-01) proves:
- `punishment` & `superharmonic_of_pure_responses` & `punishment_of_pure`: reduces mixed-response superharmonic ceilings to pure-action response inequalities `b : A s i` and lifts them to every future stage under arbitrary behavioral deviations `τ` (including non-exiting deviations on cyclic graphs).
- `punishment_average` & `punishment_discounted`: lifts pure-action superharmonic punishment directly to finite-horizon Cesàro averages (`n ≥ 1`) and normalized `l`-discounted payoffs (`0 < l < 1`).
- `harmonic_stage`, `equilibrium_of_superharmonic_delivery`, `equilibrium_of_harmonic_superharmonic`, and `twoPlayer_equilibrium_of_pure_superharmonic`: proves `G.IsUniformEquilibriumPayoff v` (both Cesàro and discounted) from behavioral Cesàro delivery plus pure-action superharmonic ceilings on arbitrary finite cyclic state graphs.

Remaining for unrestricted two-player existence (Vieille 2000): constructing jointly feasible play and punishment strategies on arbitrary communicating blocks without one-step superharmonicity. For `I = Fin 2` the full open target remains:

```lean
∃ v : S → Fin 2 → ℝ, G.IsUniformEquilibriumPayoff v
```

### #1 · Private monitoring

[Monitor.lean](../lean/Uniform/Phase12/Monitor.lean) (`94416b2`, verified 2027-01-01) proves:
- `monitorBudget` & `monitorBudgetWithMargin`: unnormalized fiber second-moment budget with tolerance margin `η` on the non-alarm event `z m ^ 2 < d ^ 2`.
- `productD_expect_coord`, `productD_expect_mul_coords`, `productEmpiricalMeanVariance`, and `productMeanMonitoringBudget`: exact `1 / K` variance decay for `K`-sample empirical mean tests over `FinDist.productD` and resulting monitoring budget `η + σ² B / (K d²)`.
- `fiberRegretOfScore`, `privateDevRegretOfScores`, and `privateUniformOfFiberScores`: connects per-signal second-moment scores with the game's intrinsic `2 * G.payoffBound` cap through `signalRegret` and `privateUniformOfAverage` directly to `IsUniformPrivateCorrelatedEquilibriumPayoff G v`.

Remaining for unrestricted multiplayer private correlated equilibrium existence (Solan–Vieille 2002): constructing the game-specific recurrent-component statistical test scores and private-signal schedules supplying the hypotheses of `privateUniformOfFiberScores`. The full open target remains:

```lean
∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
  ∃ (D : PrivateCorrelationDevice A) (N : ℕ), 1 ≤ N ∧
    ∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D
```

### Sprint Continuation Verification Log (2027-01-01)

| Item | Track | Status | Commit | Summary |
| --- | --- | --- | --- | --- |
| `#31` | PyO3 / Maturin Bindings | Closed | `5402f35` | Feature-gated `extension-module`/`abi3-py311` in `uniform-rs/Cargo.toml` + `pyproject.toml`, replaced FFI `.unwrap()` with `PyResult`, added Rust unit tests and Python smoke/parity tests. |
| `#50` | External SMT Solver Deps | Closed | `7798623` | Added deterministic `Z3_BIN`/`CVC5_BIN`/`CARCARA_BIN`/`DRAT_TRIM_BIN`/`CADICAL_BIN` > `PATH` > local toolchain resolution, pre-flight diagnostics, and explicit failure gating without silent skips. |
| `#1` | Wave 3 Lean 4 (Private Monitoring) | Advanced (Bridge Closed) | `94416b2` | Proved `monitorBudgetWithMargin`, `FinDist.productD` `1/K` empirical-mean variance decay, fiber regret aggregation, and `privateUniformOfFiberScores` (`0 sorry`, standard axioms). |
| `#2` | Wave 3 Lean 4 (Two-Player Punishment) | Advanced (Bridge Closed) | `e650c5e` | Proved pure-response reduction, Cesàro & discounted punishment lifting, harmonic recursion, and `twoPlayer_equilibrium_of_pure_superharmonic` (`0 sorry`, standard axioms). |
| `#4` | Wave 3 Lean 4 (Analytic Ramification) | Advanced (Simple-Root IFT Closed) | `a230cbd` | Proved `analyticAt_tsum_of_geom_bound`, `ramifiedBranch_analyticAt_of_geom_bound`, `analyticBranch_of_simple_root`, and `analyticRamifiedBranch_of_simple_root` (`0 sorry`, standard axioms). |

### Further foundations

| Item | Proved | Remaining |
| --- | --- | --- |
| #7 | [filterStep](../lean/Uniform/Phase12/Belief.lean) normalizes predicted mass times likelihood for positive evidence. | Construct observation-dependent strategies and prove filtering agrees with the history law. |
| #8 | [empiricalInfluence](../lean/Uniform/Phase12/Population.lean) bounds one replacement by 1/N for every test valued in [0,1]. | Prove convergence of population dynamics and equilibrium payoffs. |
| #9 | [clockBellman](../lean/Uniform/Phase12/Clock.lean) equates fixed-action generator and discrete equations at weight β/(β+q). | Construct the Poisson path law and transfer expected returns and deviations. |
| #10 | [survivesIteration](../lean/Uniform/Phase12/Essential.lean) proves W ⊆ Bⁿ(U) whenever W ⊆ B(W) and W ⊆ U. | Verify the clipping implementation and realize promises with incentive-compatible strategies in a repeated principal-agent model. |

For #10, [polytopes.py](../src/uniform_lab/polytopes.py) takes the hull
of a quit row and one convex component at a time. A point in that hull
mixes the row with one continuation in that component. The Lean operator
uses this representation, the successor restriction, zero own coordinate,
nonnegative section and separate feasible quit row. It takes the graph as input.
