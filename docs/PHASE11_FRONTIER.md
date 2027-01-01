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

[rootSeries](../lean/Uniform/Phase12/Series.lean) proves absolute
convergence for |aₙ| ≤ C Rⁿ and R |t| < 1 with R nonnegative. Substitute
t = λ^(1/q) for a fractional series. The polynomial branch still has to
supply the coefficients and identify their sum. For a bounded branch v on
(0,d) with semialgebraic graph and d > 0 the missing conclusion is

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

[punishment](../lean/Uniform/Phase12/Punishment.lean) lifts one-step tests
on each mixed response to every future stage under arbitrary behavioral
deviations. The expected reward and next ceiling must each be bounded by
the current ceiling. Constructing jointly feasible play and punishments
without these restrictive tests remains open. For I = Fin 2 the target is

```lean
∃ v : S → Fin 2 → ℝ, G.IsUniformEquilibriumPayoff v
```

### #1 · Private monitoring

[monitorBudget](../lean/Uniform/Phase12/Monitor.lean) gives a fibre budget
V B / d² for gain capped by B and nonpositive inside the threshold, with
unnormalized second moment ≤ V. Applying it under each law still requires
constructing scores, proving separation and summing the budgets. The exact
input still needed for privateUniformOfAverage on arbitrary graphs is

```lean
∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
  ∃ (D : PrivateCorrelationDevice A) (N : ℕ), 1 ≤ N ∧
    ∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D
```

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
