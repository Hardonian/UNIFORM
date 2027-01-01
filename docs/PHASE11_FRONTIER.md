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
