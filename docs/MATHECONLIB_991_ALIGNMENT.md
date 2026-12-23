# MathEconLib #991 Phase 1 Alignment (UG1--UG4)

**Adapter namespace:** `Uniform.MathEconLib991` (`lean/Uniform/MathEconLib991.lean`), with the
Solan--Vieille canary in `Uniform.MathEconLib991.SolanVieille2002`
(`lean/Uniform/MathEconLib991SolanVieille.lean`).
**Compatibility boundary:** the adapter is purely additive. `Uniform.Certificate`, the Python
Lean exporter (`src/uniform_lab/lean_exporter.py`), and existing `Uniform.*` modules are
unchanged. The adapter mirrors the compiled MathEconLib #991 Phase 1 signatures checked by
Yannik Ole Schiffner against the MathEconLib definitions in the #991 discussion, using local
minimal `FinDist`, `StrategicGame`, and `EquilibriumProblem` shims with the MathEconLib API
surface.

## UG1--UG4 parity

| Work item | MathEconLib #991 signature | UNIFORM adapter declaration | Status |
| :--- | :--- | :--- | :--- |
| UG1 | `JointAction A s := ∀ i, A s i` | `abbrev JointAction (s : S) := ∀ i, A s i` | Exact |
| UG1 | `Game A` with `transition : ∀ s, JointAction A s → FinDist S` and `stageGame : ∀ s, StrategicGame I (A s) ℝ`, no manual bound field | `structure Game` with the same two fields; `Game.payoffBound := ∑ i, ∑ s, ∑ a, |r_i(s, a)|`; `abs_payoff_le_payoffBound` | Exact + derived bound |
| UG2 | `History A := List (Σ s, JointAction A s)` (unrestricted finite lists, newest stage prepended `⟨s, a⟩ :: h`) | `abbrev History := List (Σ s, JointAction A s)`; `Game.stage` recurses on `⟨s, a⟩ :: h` | Exact |
| UG2 | `Strategy A i := History A → (s : S) → FinDist (A s i)`; `Profile A := ∀ i, Strategy A i` | Same two abbrevs | Exact |
| UG2 | `jointLaw σ h s := FinDist.productD fun i => σ i h s` | `def jointLaw ... := FinDist.productD fun i => σ i h s` | Exact |
| UG2 | `(∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ` | `theorem deviation_iff` | Exact |
| UG3 | `average x n := (∑ t ∈ range n, x t) / n` | `def average` | Exact |
| UG3 | `discounted x l := ∑' t : ℕ, l * (1 - l) ^ t * x t` (`l` first-stage weight) | `def discounted` | Exact |
| UG3 | Discounting bridge: `β = 1 - l` and `l = γ / (1 + γ)` | `betaOfLambda`, `rateOfLambda`, `lambdaOfRate`, `beta_eq_one_sub_lambda`, `lambda_eq_gamma_div_one_add_gamma`, `lambda_of_rate_of_lambda`, `lambda_eq_gamma_div_one_add_gamma_of_beta` | Exact |
| UG3 | `Game.stage` / `Game.stream s σ i t := G.stage σ i t [] s` | `Game.stage`, `Game.stream` | Exact |
| UG4 | `Game.evaluated`, `Game.Delivers`, `Game.IsUniformEquilibriumPayoff` | Same definitions; no `Nonempty I`/`Nonempty S` assumptions (only finite action spaces) | Exact |
| UG4 | `Game.delivers_iff` explicit inequality form | `theorem delivers_iff` | Exact |
| Extra | Period-2 profile constructor without dependent casts | `Game.periodTwoStrategy`, `Game.periodTwoProfile` using `h.length % 2 = 0` directly; `periodTwoProfile_cons_length` | Complete |
| Extra | Thin constructors | `Game.ofRat` (`ℚ → ℝ`, no mandatory `[-1, 1]` rescaling); `QuittingGame.toStochasticGame` with absorbing self-loops (`quittingTransition_absorbing`, `quittingPayoff_absorbing`) | Complete |

### Period-2 constructor note

`Game.periodTwoStrategy` selects the phase-0 profile on histories with `h.length % 2 = 0` and
the phase-1 profile otherwise. Because `History A` is an unrestricted `List`, no dependent
history-length cast or `Fin 2` index coercion is needed. Prepending a completed stage changes
the parity through `List.length_cons`; the lemma `periodTwoProfile_cons_length` states the
resulting one-step flip directly.

### Discounting convention note

In the #991 normalized-discounted convention, `l` is the first-stage weight. Bo Cowgill's
#991 agreement records the continuation-discount bridge as **`β = 1 - l`**. Introducing the
rate `γ = l / (1 - l)` gives the inverse relation **`l = γ / (1 + γ)`**. Both directions are
machine-checked in the adapter.

### Solan--Vieille (2003) canary

`Uniform.MathEconLib991.SolanVieille2002` defines the four-player Figure 2 payoff table of
Solan & Vieille (2003), the exact rational period-2 profile
`(1/4, 0, 1/4, 0), (0, 1/4, 0, 1/4)`, and the #991 stochastic-game instance
`solan_vieille_2002 := solanVieilleQuittingGame.toStochasticGame` with absorbing payoff states
as constant self-loops. Kernel-checked theorems:

* `rawPayoff_abs_le_four` and `rawPayoff_attains_four`: raw payoff bound is exactly `4`.
* `rescaledPayoff_abs_le_one`: the `1/4`-rescaled table lies in `[-1, 1]`.
* `solan_vieille_2002_regret_max`: maximum raw unilateral period-2 regret is
  `128/6475`.
* `solan_vieille_2002_regret_max_rescaled`: maximum `1/4`-rescaled regret is `32/6475`
  (via positive-scaling lemmas `stageReward_scale`, `value0_scale`, `value1_scale`,
  `max_scale_of_pos`, `bestDeviationValue0_scale`, `bestDeviationValue1_scale`,
  `regret0_scale`, `regret1_scale`, `maxPlayerRegret_scale`, `maxRegret_scale`).
* Every public theorem in `Uniform` passes the `#print axioms` gate with dependencies
  strictly inside `{propext, Classical.choice, Quot.sound}`. Boundedness lemmas
  `FinDist.abs_expect_le`, `Game.abs_stage_le_payoffBound`, and
  `Game.abs_stream_le_payoffBound` propagate the derived payoff bound through finite
  expectations.
* The additive Phase 3 analysis module `Uniform.MathEconLib991Phase3` adds the
  sequence-only Abel/Cesaro transfer `abel_avg_to_disc`, uniform cap/floor bounds
  (`Game.Cap`, `Game.Floor`, `Game.Floor.le_target`), positive payoff-scaling
  equivariance (`Game.scale`, `Delivers.scale`, `IsUniformEquilibriumPayoff.scale`),
  and period-2 parity/continuation helpers.

### Upstream porting note (Phase 2/3)

Per the #991 review context, when the Phase 2/3 upstream proof stack is ported, keep the
following distinction explicit: Elazar's `Tree.weighted` supermartingale proof is tied to the
weighted tree representation, while `no_max`/`Sound.top` drop the product formula rather than
reusing that weighted formula. Do not fold either into the UG1--UG4 interface definitions; they
belong with the downstream convergence/gluing proofs.

## Citations

* E. Solan and N. Vieille (2001), *Quitting Games*, Mathematics of Operations Research
  26(2), 265--285. DOI: 10.1287/moor.26.2.265.10549.
* E. Solan and N. Vieille (2003), *Quitting Games -- An Example*, International Journal of
  Game Theory 31(3), 365--381. DOI: 10.1007/s001820200125.
* E. Solan and N. Vieille (2002), *Correlated Equilibrium in Stochastic Games*, Games and
  Economic Behavior 38(2), 362--399. DOI: 10.1006/game.2001.0887.
* L. S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
  39(10), 1095--1100. DOI: 10.1073/pnas.39.10.1095.
* J.-F. Mertens and A. Neyman (1981), *Stochastic Games*, International Journal of Game
  Theory 10, 53--66. DOI: 10.1007/BF01769255.
* E. Solan (1999), *Three-Player Absorbing Games*, Mathematics of Operations Research
  24(3), 669--698. DOI: 10.1287/moor.24.3.669.
* A. Neyman (2002), *Stochastic Games: Existence of the MinMax*, Discussion Paper Series
  dp295, Center for the Study of Rationality, Hebrew University of Jerusalem; published in
  *Stochastic Games and Applications*, NATO Science Series C 570, Springer, 2003,
  pp. 173--193. DOI: 10.1007/978-94-010-0189-2_11.
* N. Alon, B. Gunby, X. He, E. Shmaya, and E. Solan (2024), *Identifying the Deviator*,
  The Annals of Applied Probability 34(5), 4694--4708. DOI: 10.1214/24-AAP2077.
