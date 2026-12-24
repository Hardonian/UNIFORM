# Lean 4 layer

## Claim → Artifact → Limits

| Claim | Artifact | What it does NOT establish |
| --- | --- | --- |
| Exported regret certificates satisfy the reported `ℚ` regret bound | `uniform export-lean` output, compiled by `lake build`; kernel `norm_num` on exact rationals (no `native_decide`) | Does not derive values from a game tensor, does not cover arbitrary (e.g. history-dependent) deviations beyond the enumerated list, and does not formalize external enumeration of profiles or deviations. Standalone `ℚ` arithmetic only. |
| General rational-arithmetic identities used in regret/convexity reasoning | `Uniform.Certificate` | Helper arithmetic lemmas only; not a theorem about a finite game model. |
| Binary rational mixtures are affine; equality at two mixing probabilities forces a zero coefficient | `Uniform.Indifference` | Not yet connected to a formal finite-game model. |
| `AdversarialCandidate46876` has no pure equilibrium among its 16 profiles | `Uniform.AdversarialCandidate46876` (decision procedure over a concrete payoff table) | Grid constants are data declarations; the comparison theorems do not formalize the external enumeration. |
| Checked-in Lean sources are `sorry`-free | Source scan (CI), `lake build` | Absence of `sorry` does not imply absence of imported axioms or completeness of the broader game-theory formalization. |

The library pins Lean 4 and Mathlib 4.36.0. `lake build` compiles the theorem statements checked into this directory. Build-job counts are environment-dependent and are not used as theorem counts.

## Modules

- `Uniform.Certificate` proves general rational-arithmetic identities used when reasoning about regret, convex combinations, a one-phase recurrence, and simple bounds.
- `Uniform.Indifference` proves that a binary rational mixture is affine and that equality at two distinct mixing probabilities forces a zero coefficient. It is not yet connected to a formal finite-game model.
- `Uniform.AdversarialCandidate46876` encodes a concrete payoff table and proves by decision procedure that none of its 16 pure profiles is a pure equilibrium. Its reported grid constants are data declarations; the comparison theorems do not formalize the external enumeration.
- `Uniform.OnePlayerZero`, `Uniform.TwoPlayerCycle`, `Uniform.ThreePlayerMesh`, and
  `Uniform.FourPlayerCandidate` contain small concrete arithmetic facts.
- `Uniform.MathEconLib991` is the additive adapter for MathEconLib design issue #991
  (UG1--UG4): `JointAction`, `Game`, `History`, `Strategy`, `Profile`, `jointLaw`,
  `deviation_iff`, `average`, `discounted`, `betaOfLambda` / `lambdaOfRate`, `Game.stage`,
  `Game.stream`, `Game.evaluated`, `Game.Delivers`, `Game.IsUniformEquilibriumPayoff`,
  `Game.delivers_iff`, `Game.periodTwoProfile`, and `QuittingGame.toStochasticGame`.
- `Uniform.MathEconLib991Detection` adds the one-step finite-tree weighted supermartingale
  deviator-identification proof (`supermartingale_expectation`, `detection_bound`).
- `Uniform.MathEconLib991Degree` adds the minimal three-rule degree interface and
  `exists_zero_of_deg_ne_zero`.
- `Uniform.MathEconLib991Minmax` adds the discounted minmax operator `Tgamma`, its
  `1 / (1 + γ)` contraction, fixed point `wGamma`, and uniform `B`-bounds.
- `Uniform.MathEconLib991BellmanBridge` aligns the Phase 3 one-player reduction with
  `StochasticBellman.Model` (MathEconLib #856): minimal `Model`/`score`/`bellman` shim
  and one-player `Game` embedding, explicit `1 / λ` discount-scaling conversions
  (`0 < λ ≤ 1`, `β = 1 - λ`), action-subtype `Equiv` adapters (`menuUnivEquiv`,
  `menuMapEquiv`, `sigmaFiberEquiv`, `onePlayerMDPMenuEquiv`), the `(S × Φ)` one-player
  MDP conditional-law bridge for arbitrary history-dependent deviators, one-step Bellman
  bounds, and the infinite-horizon Bellman superharmonic verification theorem.
- `Uniform.MathEconLib991Core` adds average-to-discounted uniform payoff transfer
  (`IsUniformEquilibriumPayoff.of_average`, `hasUniformPayoffs_iff_joint`), one-plan /
  continuation assembly (`OnePlan.of_statewise`, `Continuation.assemble`,
  `Continuation.assemble_stage_succ`), and the compactness limit-point reduction
  (`fixed_target`).
- `Uniform.MathEconLib991PeriodTwo` adds the Solan--Vieille period-2 phase profiles,
  zero/successor/two-step stream recurrences, payoff-bound / `1/4`-scaling checks, and
  `StochasticBellman.Model` bridge regressions on `(QuittingState Player × Fin 2)`
  (conditional reward and next-state kernel agreement, active-state `27/64` two-step
  survival product, and discounted Bellman bounds for history-dependent deviators).
- `Uniform.MathEconLib991Phase3` adds boundedness (`average_abs_le`, `discounted_abs_le`,
  `Game.abs_average_stream_le_payoffBound`, `Game.abs_discounted_stream_le_payoffBound`),
  positive payoff scaling (`Game.scale`, `stage_scale`, `stream_scale`,
  `Delivers.scale`, `IsUniformEquilibriumPayoff.scale`), sequence-only Abel/Cesaro
  summation-by-parts (`abel_avg_to_disc`), uniform cap/floor bounds (`Cap`, `Floor`,
  `Floor.le_target`), and continuation/truncation helpers (`Game.stage_succ`, `tail`,
  `abs_average_succ_sub_average_tail_le`, period-2 parity helpers).
- `Uniform.MathEconLib991SolanVieille` instantiates the adapter with the four-player
  Solan--Vieille (2003) example and kernel-checks the raw payoff bound `4`, the `1/4`
  rescaling into `[-1, 1]`, and exact period-2 regrets `128/6475` (raw) and `32/6475`
  (rescaled).

The Python Lean exporter produces files that recompute reported rational regrets as `bestDeviation - value` and prove via kernel `norm_num` (zero `native_decide`) that every listed regret is bounded by the reported maximum. Generated files do not derive values from a game tensor or formalize arbitrary deviations.

## Build

```bash
cd lean
lake build
```

The release audit also scans checked-in Lean sources for `sorry`, but the authoritative check is the Lake build. Absence of `sorry` does not imply absence of imported axioms or completion of the broader game-theory formalization.
