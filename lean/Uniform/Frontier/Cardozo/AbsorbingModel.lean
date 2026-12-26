/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991Phase3
public import Uniform.MathEconLib991UG2Bridge

/-!
# Absorbing Stochastic Game Model Alignment (Cardozo 2026, Section 1--3)

Exact alignment of finite `n`-player absorbing stochastic games (`arXiv:2612.27766v1`) with
UNIFORM's `Uniform.MathEconLib991` UG1--UG4 interface (`Game`, `FinDist`, `JointAction`,
`Strategy`, `Profile`, `jointLaw`, `deviation_iff`, and `Game.IsUniformEquilibriumPayoff`).

## Main Definitions & Results

* `IsAbsorbingState`, `IsAbsorbingGame`, `quittingGame_isAbsorbingGame`: canonical absorbing-game
  predicates shared with `Uniform.Frontier.CardozoAbsorbing2026`.
* `absorbingPayoff`: action-independent terminal payoff at every absorbing state `s ≠ s₀`, with
  `stage`, `stream`, `average`, and `discounted` invariance and automatic `Delivers` at `s ≠ s₀`.
* `stayProb`, `exitProb`, `exitReward`: one-step survival probability, absorption hazard `p(a)`,
  and hazard-weighted post-absorption payoff `(p · r_i)(a)` at the unique non-absorbing state `s₀`.
* `MixedRow`, `stationaryProfile`, `liveMean`, `hazard`, `soloHazard`, `soloScore`, `oneStepAux`,
  `IsSafeProduct`, `bestSoloReceiptLe`, `bestSoloReceiptLt`, `ProtectsPlayer`, `IsProtectedSafe`:
  Cardozo's multilinear live-state product operators and protection predicates.
* `extendPayoff`, `LiveDeliversAverage`, `isUniformEquilibriumPayoff_extend_iff`: exact equivalence
  reducing full statewise `Game.IsUniformEquilibriumPayoff` (joint Cesàro and discounted across
  all initial states `s : S`) to Cesàro delivery from the single live state `s₀`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Frontier.CardozoAbsorbing2026

/-- A state `s` of a stochastic game is absorbing if every joint action loops deterministically
back to `s` with probability `1`. -/
def IsAbsorbingState {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s : S) : Prop :=
  ∀ a : JointAction A s, G.transition s a = FinDist.pure s

/-- A finite `n`-player stochastic game is an absorbing game (with unique non-absorbing state
`s₀`) if every state `s ≠ s₀` is absorbing and assigns action-independent stage payoffs. -/
structure IsAbsorbingGame {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s₀ : S) : Prop where
  /-- Every state other than `s₀` self-loops deterministically under every joint action. -/
  absorbing_of_ne : ∀ s, s ≠ s₀ → IsAbsorbingState G s
  /-- Stage payoffs in every absorbing state `s ≠ s₀` are independent of the joint action. -/
  payoff_const_of_ne : ∀ s, s ≠ s₀ → ∀ (i : I) (a b : JointAction A s),
    (G.stageGame s).payoff i a = (G.stageGame s).payoff i b

/-- Every finite `QuittingGame` embedded via `QuittingGame.toStochasticGame` satisfies
`IsAbsorbingGame` with unique non-absorbing state `none`. -/
theorem quittingGame_isAbsorbingGame {I : Type} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) :
    IsAbsorbingGame Q.toStochasticGame none where
  absorbing_of_ne s hs a := by
    cases s with
    | none => exact absurd rfl hs
    | some b =>
      ext s'
      change (quittingTransition (some b) a).pmf s' = (FinDist.pure (some b)).pmf s'
      classical
      simp [quittingTransition, FinDist.pure]
  payoff_const_of_ne s hs i a b := by
    cases s with
    | none => exact absurd rfl hs
    | some _ => rfl

end Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

open Uniform.Frontier.CardozoAbsorbing2026

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section Model

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Canonical choice of joint action at state `s` when each player's action set is nonempty. -/
def defaultJointAction [∀ s i, Nonempty (A s i)] (s : S) : JointAction A s :=
  fun i => Classical.arbitrary (A s i)

/-- Action-independent terminal stage payoff at state `s` (meaningful for absorbing `s ≠ s₀`). -/
def absorbingPayoff [∀ s i, Nonempty (A s i)] (G : Game A) (s : S) (i : I) : ℝ :=
  (G.stageGame s).payoff i (defaultJointAction (A := A) s)

/-- At any absorbing state `s ≠ s₀`, every joint action yields `absorbingPayoff G s i`. -/
theorem payoff_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {s : S} (hs : s ≠ s₀) (i : I) (a : JointAction A s) :
    (G.stageGame s).payoff i a = absorbingPayoff G s i :=
  hAbs.payoff_const_of_ne s hs i a (defaultJointAction s)

omit [DecidableEq S] in
/-- Every absorbing terminal payoff is bounded in absolute value by `G.payoffBound`. -/
theorem abs_absorbingPayoff_le_payoffBound [∀ s i, Nonempty (A s i)]
    (G : Game A) (s : S) (i : I) :
    |absorbingPayoff G s i| ≤ G.payoffBound :=
  G.abs_payoff_le_payoffBound i s (defaultJointAction s)

/-- At any absorbing state `s ≠ s₀`, expected stage payoff at every date `t` and history `h`
is identically `absorbingPayoff G s i` for every behavioral profile `σ`. -/
theorem stage_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (t : ℕ) (h : History A) {s : S} (hs : s ≠ s₀) :
    G.stage σ i t h s = absorbingPayoff G s i := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction A s,
        (G.stageGame s).payoff i a = absorbingPayoff G s i :=
      payoff_eq_absorbingPayoff_of_ne hAbs hs i
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction A s,
        (G.transition s a).expect (fun s' => G.stage σ i n (⟨s, a⟩ :: h) s') =
          absorbingPayoff G s i := by
      intro a
      rw [hAbs.absorbing_of_ne s hs a, FinDist.expect_pure]
      exact ih (⟨s, a⟩ :: h)
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- At any absorbing state `s ≠ s₀`, the empty-history payoff stream is constant. -/
theorem stream_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {s : S} (hs : s ≠ s₀) (σ : Profile A) (i : I) (t : ℕ) :
    G.stream s σ i t = absorbingPayoff G s i :=
  stage_eq_absorbingPayoff_of_ne hAbs σ i t [] hs

/-- Cesàro average of the payoff stream at an absorbing state `s ≠ s₀` equals
`absorbingPayoff G s i` for every `n ≥ 1` and every behavioral profile `σ`. -/
theorem average_stream_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {s : S} (hs : s ≠ s₀) (σ : Profile A) (i : I) {n : ℕ} (hn : 1 ≤ n) :
    average (G.stream s σ i) n = absorbingPayoff G s i := by
  have hfn : G.stream s σ i = fun _ => absorbingPayoff G s i :=
    funext fun t => stream_eq_absorbingPayoff_of_ne hAbs hs σ i t
  rw [hfn]
  exact average_const (absorbingPayoff G s i) hn

/-- Normalized discounted payoff at an absorbing state `s ≠ s₀` equals `absorbingPayoff G s i`
for every `0 < l < 1` and every behavioral profile `σ`. -/
theorem discounted_stream_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {s : S} (hs : s ≠ s₀) (σ : Profile A) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (G.stream s σ i) l = absorbingPayoff G s i := by
  have hfn : G.stream s σ i = fun _ => absorbingPayoff G s i :=
    funext fun t => stream_eq_absorbingPayoff_of_ne hAbs hs σ i t
  rw [hfn]
  exact discounted_const (absorbingPayoff G s i) l hl0 hl1

/-! ## Exit Probabilities and Post-Absorption Terminal Rewards at `s₀` -/

/-- Probability of remaining in the non-absorbing live state `s₀` under joint action `a`. -/
def stayProb (G : Game A) (s₀ : S) (a : JointAction A s₀) : ℝ :=
  (G.transition s₀ a).pmf s₀

/-- One-step absorption probability `p(a) = 1 - P(s₀ | s₀, a)` under joint action `a`. -/
def exitProb (G : Game A) (s₀ : S) (a : JointAction A s₀) : ℝ :=
  1 - stayProb G s₀ a

/-- Hazard-weighted post-absorption reward `(p · r_i)(a) = ∑_{s ≠ s₀} P(s | s₀, a) · r_i(s)`. -/
def exitReward [∀ s i, Nonempty (A s i)] (G : Game A) (s₀ : S) (i : I)
    (a : JointAction A s₀) : ℝ :=
  ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s * absorbingPayoff G s i

omit [Fintype I] [DecidableEq I] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- `stayProb` is nonnegative. -/
theorem stayProb_nonneg (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    0 ≤ stayProb G s₀ a :=
  (G.transition s₀ a).nonneg s₀

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- Decomposition of `1` into `stayProb` plus the sum of transition masses on `s ≠ s₀`. -/
theorem stayProb_add_sum_erase (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    stayProb G s₀ a + ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s = 1 := by
  unfold stayProb
  rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  exact (G.transition s₀ a).sum_one

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- `exitProb` equals the total transition probability into absorbing states `s ≠ s₀`. -/
theorem exitProb_eq_sum_erase (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    exitProb G s₀ a = ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s := by
  have h := stayProb_add_sum_erase G s₀ a
  unfold exitProb
  linarith

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- `stayProb` is at most `1`. -/
theorem stayProb_le_one (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    stayProb G s₀ a ≤ 1 := by
  have h := stayProb_add_sum_erase G s₀ a
  have hsum : 0 ≤ ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s :=
    Finset.sum_nonneg fun s _ => (G.transition s₀ a).nonneg s
  linarith

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- `exitProb` is nonnegative. -/
theorem exitProb_nonneg (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    0 ≤ exitProb G s₀ a := by
  rw [exitProb_eq_sum_erase]
  exact Finset.sum_nonneg fun s _ => (G.transition s₀ a).nonneg s

omit [Fintype I] [DecidableEq I] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- `exitProb` is at most `1`. -/
theorem exitProb_le_one (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    exitProb G s₀ a ≤ 1 := by
  unfold exitProb
  linarith [stayProb_nonneg G s₀ a]

omit [Fintype I] [DecidableEq I] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- `stayProb` and `exitProb` sum to `1`. -/
@[simp]
theorem stayProb_add_exitProb (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    stayProb G s₀ a + exitProb G s₀ a = 1 := by
  unfold exitProb
  ring

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- Zero exit probability is equivalent to a deterministic self-loop at `s₀`. -/
theorem exitProb_eq_zero_iff_pure (G : Game A) (s₀ : S) (a : JointAction A s₀) :
    exitProb G s₀ a = 0 ↔ G.transition s₀ a = FinDist.pure s₀ := by
  constructor
  · intro h0
    have hsum0 : ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s = 0 := by
      rw [← exitProb_eq_sum_erase]
      exact h0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => (G.transition s₀ a).nonneg s)).mp hsum0
    have hstay1 : (G.transition s₀ a).pmf s₀ = 1 := by
      have h := stayProb_add_sum_erase G s₀ a
      unfold stayProb at h
      linarith
    ext s
    unfold FinDist.pure
    dsimp only
    by_cases hs : s₀ = s
    · subst hs
      simp [hstay1]
    · have hne : s ≠ s₀ := fun h => hs h.symm
      have hmem : s ∈ Finset.univ.erase s₀ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩
      simp [hs, hall0 s hmem]
  · intro hpure
    unfold exitProb stayProb
    rw [hpure]
    simp [FinDist.pure]

/-- `|exitReward|` is bounded by `exitProb * G.payoffBound`. -/
theorem abs_exitReward_le_exitProb_mul_payoffBound [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (i : I) (a : JointAction A s₀) :
    |exitReward G s₀ i a| ≤ exitProb G s₀ a * G.payoffBound := by
  unfold exitReward
  rw [exitProb_eq_sum_erase, Finset.sum_mul]
  calc |∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s * absorbingPayoff G s i|
      ≤ ∑ s ∈ Finset.univ.erase s₀, |(G.transition s₀ a).pmf s * absorbingPayoff G s i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.univ.erase s₀, (G.transition s₀ a).pmf s * G.payoffBound := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_nonneg ((G.transition s₀ a).nonneg s)]
        exact mul_le_mul_of_nonneg_left (abs_absorbingPayoff_le_payoffBound G s i)
          ((G.transition s₀ a).nonneg s)

/-- Zero exit probability forces zero `exitReward`. -/
theorem exitReward_eq_zero_of_exitProb_eq_zero [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} {a : JointAction A s₀} (h0 : exitProb G s₀ a = 0) (i : I) :
    exitReward G s₀ i a = 0 := by
  have h := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a
  rw [h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

/-! ## Cardozo Live-State Product Operators (`MixedRow`) -/

/-- Independent one-stage mixed action profile `x ∈ ∏_i Δ(A s₀ i)` at the live state `s₀`. -/
abbrev MixedRow (A : S → I → Type) [∀ s i, Fintype (A s i)] (s₀ : S) :=
  ∀ i : I, FinDist (A s₀ i)

/-- Lift a live-state `MixedRow` to a stationary total `Profile A` across all states. -/
def stationaryProfile [∀ s i, Nonempty (A s i)] (s₀ : S) (x : MixedRow A s₀) : Profile A :=
  fun i _ s =>
    if hs : s = s₀ then
      hs ▸ x i
    else
      by classical exact FinDist.pure (Classical.arbitrary (A s i))

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- At the live state `s₀`, `stationaryProfile s₀ x` evaluates to `x i` at every history `h`. -/
@[simp]
theorem stationaryProfile_live [∀ s i, Nonempty (A s i)]
    (s₀ : S) (x : MixedRow A s₀) (i : I) (h : History A) :
    stationaryProfile s₀ x i h s₀ = x i := by
  simp [stationaryProfile]

omit [Fintype S] in
/-- At the live state `s₀`, `jointLaw (stationaryProfile s₀ x)` equals `FinDist.productD x`. -/
@[simp]
theorem jointLaw_stationaryProfile_live [∀ s i, Nonempty (A s i)]
    (s₀ : S) (x : MixedRow A s₀) (h : History A) :
    jointLaw (stationaryProfile s₀ x) h s₀ = FinDist.productD x := by
  unfold jointLaw
  congr 1
  funext i
  exact stationaryProfile_live s₀ x i h

/-- Expected live stage payoff `E_x[g_i]` at `s₀`. -/
def liveMean (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) : ℝ :=
  (FinDist.productD x).expect ((G.stageGame s₀).payoff i)

/-- Expected one-step absorption probability `q(x) = E_x[p]` at `s₀`. -/
def hazard (G : Game A) (s₀ : S) (x : MixedRow A s₀) : ℝ :=
  (FinDist.productD x).expect (exitProb G s₀)

/-- Expected hazard-weighted terminal reward `E_x[p · r_i]` at `s₀`. -/
def expectedExitReward [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) : ℝ :=
  (FinDist.productD x).expect (exitReward G s₀ i)

/-- Replace player `i`'s mixed distribution in `x` by pure action `a : A s₀ i` (`x^{ia}`). -/
def soloRow {s₀ : S} (x : MixedRow A s₀) (i : I) (a : A s₀ i) : MixedRow A s₀ := by
  classical
  exact Function.update x i (FinDist.pure a)

/-- Conditional live stage payoff `f_i(a) = E_{a, x_{-i}}[g_i]` when player `i` plays `a`. -/
def soloLiveMean (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  liveMean G s₀ (soloRow x i a) i

/-- Conditional absorption hazard `P_{ia}(x) = E_{a, x_{-i}}[p]` when player `i` plays `a`. -/
def soloHazard (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  hazard G s₀ (soloRow x i a)

/-- Conditional hazard-weighted exit reward `E_{a, x_{-i}}[p · r_i]`. -/
def soloExitReward [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  expectedExitReward G s₀ (soloRow x i a) i

/-- Cardozo's unilateral absorption score `H_i(a, x, z) = E_{a, x_{-i}}[p(r_i - z)]`. -/
def soloScore [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) (z : ℝ) : ℝ :=
  (FinDist.productD (soloRow x i a)).expect
    (fun b => exitReward G s₀ i b - exitProb G s₀ b * z)

/-- Cardozo's one-step continuation map `G_x(D)_i = D_i + E_x[p(r_i - D_i)]`. -/
def oneStepAux [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (D : I → ℝ) (i : I) : ℝ :=
  D i + (FinDist.productD x).expect
    (fun b => exitReward G s₀ i b - exitProb G s₀ b * D i)

/-- A product distribution `x` is safe if it assigns zero probability to absorption (`q(x) = 0`). -/
def IsSafeProduct (G : Game A) (s₀ : S) (x : MixedRow A s₀) : Prop :=
  hazard G s₀ x = 0

/-- Division-free form of `v_i(x) ≤ z` (handles `v_i(x) = -∞` cleanly when all `P_{ia}(x) = 0`). -/
def bestSoloReceiptLe [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (z : ℝ) : Prop :=
  ∀ a : A s₀ i, 0 < soloHazard G s₀ x i a → soloScore G s₀ x i a z ≤ 0

/-- Division-free form of strict solo bound `v_i(x) < z`. -/
def bestSoloReceiptLt [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (z : ℝ) : Prop :=
  ∀ a : A s₀ i, 0 < soloHazard G s₀ x i a → soloScore G s₀ x i a z < 0

/-- Cardozo Section 3.2: `x` protects player `i` at level `zStar i` if player `i`'s live mean is
at least `zStar i` and every single opposing replacement gives nonnegative absorption score
at `zStar i` (which entails conditional receipt `≥ zStar i` whenever hazard is positive). -/
def ProtectsPlayer [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (zStar : I → ℝ) (i : I) : Prop :=
  zStar i ≤ liveMean G s₀ x i ∧
    ∀ (j : I), j ≠ i → ∀ (c : A s₀ j),
      0 ≤ (FinDist.productD (soloRow x j c)).expect
        (fun b => exitReward G s₀ i b - exitProb G s₀ b * zStar i)

/-- Cardozo Section 3.2: `x` is a protected safe product at threshold vector `zStar` if `x` is
safe and protects every player `i` with `v_i(x) < zStar i`. -/
def IsProtectedSafe [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (zStar : I → ℝ) : Prop :=
  IsSafeProduct G s₀ x ∧
    ∀ i : I, bestSoloReceiptLt G s₀ x i (zStar i) → ProtectsPlayer G s₀ x zStar i

/-! ## Basic Bounds and Multilinear Disintegration Lemmas -/

omit [DecidableEq S] in
/-- `|liveMean|` is bounded by `G.payoffBound`. -/
theorem abs_liveMean_le_payoffBound (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) :
    |liveMean G s₀ x i| ≤ G.payoffBound :=
  (FinDist.productD x).abs_expect_le fun a => G.abs_payoff_le_payoffBound i s₀ a

/-- `hazard` lies in `[0, 1]`. -/
theorem hazard_nonneg (G : Game A) (s₀ : S) (x : MixedRow A s₀) :
    0 ≤ hazard G s₀ x :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg ((FinDist.productD x).nonneg a) (exitProb_nonneg G s₀ a)

omit [DecidableEq S] in
/-- `hazard` is at most `1`. -/
theorem hazard_le_one (G : Game A) (s₀ : S) (x : MixedRow A s₀) :
    hazard G s₀ x ≤ 1 :=
  (FinDist.productD x).expect_le_const fun a => exitProb_le_one G s₀ a

/-- `|expectedExitReward|` is bounded by `hazard * G.payoffBound`. -/
theorem abs_expectedExitReward_le_hazard_mul_payoffBound [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) :
    |expectedExitReward G s₀ x i| ≤ hazard G s₀ x * G.payoffBound := by
  unfold expectedExitReward hazard FinDist.expect
  rw [Finset.sum_mul]
  calc |∑ a, (FinDist.productD x).pmf a * exitReward G s₀ i a|
      ≤ ∑ a, |(FinDist.productD x).pmf a * exitReward G s₀ i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (FinDist.productD x).pmf a * (exitProb G s₀ a * G.payoffBound) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg ((FinDist.productD x).nonneg a)]
        exact mul_le_mul_of_nonneg_left
          (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a)
          ((FinDist.productD x).nonneg a)
    _ = ∑ a, (FinDist.productD x).pmf a * exitProb G s₀ a * G.payoffBound := by
        refine Finset.sum_congr rfl fun a _ => by ring

/-- Safe products have zero `expectedExitReward`. -/
theorem expectedExitReward_eq_zero_of_isSafeProduct [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} {x : MixedRow A s₀} (hSafe : IsSafeProduct G s₀ x) (i : I) :
    expectedExitReward G s₀ x i = 0 := by
  have h := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ x i
  rw [hSafe, zero_mul] at h
  exact abs_nonpos_iff.mp h

/-- `soloHazard` is nonnegative. -/
theorem soloHazard_nonneg (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) :
    0 ≤ soloHazard G s₀ x i a :=
  hazard_nonneg G s₀ (soloRow x i a)

omit [DecidableEq S] in
/-- `soloHazard` is at most `1`. -/
theorem soloHazard_le_one (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) :
    soloHazard G s₀ x i a ≤ 1 :=
  hazard_le_one G s₀ (soloRow x i a)

/-- `soloScore` splits linearly into `soloExitReward - soloHazard * z`. -/
theorem soloScore_eq_sub [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i) (z : ℝ) :
    soloScore G s₀ x i a z = soloExitReward G s₀ x i a - soloHazard G s₀ x i a * z := by
  unfold soloScore soloExitReward soloHazard expectedExitReward hazard
  have hrewrite :
      (fun b : JointAction A s₀ => exitReward G s₀ i b - exitProb G s₀ b * z) =
        fun b => exitReward G s₀ i b + (-z) * exitProb G s₀ b := by
    funext b
    ring
  rw [hrewrite, FinDist.expect_add, FinDist.expect_mul_const]
  ring

/-- `soloScore` is antitone in the benchmark `z`. -/
theorem soloScore_anti_z [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    soloScore G s₀ x i a z₂ ≤ soloScore G s₀ x i a z₁ := by
  rw [soloScore_eq_sub, soloScore_eq_sub]
  have hmul : soloHazard G s₀ x i a * z₁ ≤ soloHazard G s₀ x i a * z₂ :=
    mul_le_mul_of_nonneg_left hz (soloHazard_nonneg G s₀ x i a)
  linarith

omit [DecidableEq S] in
/-- Averaging `soloLiveMean` over `x i` recovers `liveMean`. -/
theorem expect_soloLiveMean_eq_liveMean (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) :
    (x i).expect (soloLiveMean G s₀ x i) = liveMean G s₀ x i := by
  have h := FinDist.expect_productD_update x i (x i) ((G.stageGame s₀).payoff i)
  rw [Function.update_eq_self] at h
  unfold liveMean
  rw [h]
  refine FinDist.expect_congr (x i) fun a => ?_
  unfold soloLiveMean liveMean
  refine FinDist.expect_eq_of_pmf_eq (fun b => ?_) _
  unfold FinDist.productD soloRow
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [DecidableEq S] in
/-- Averaging `soloHazard` over `x i` recovers `hazard`. -/
theorem expect_soloHazard_eq_hazard (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) :
    (x i).expect (soloHazard G s₀ x i) = hazard G s₀ x := by
  have h := FinDist.expect_productD_update x i (x i) (exitProb G s₀)
  rw [Function.update_eq_self] at h
  unfold hazard
  rw [h]
  refine FinDist.expect_congr (x i) fun a => ?_
  unfold soloHazard hazard
  refine FinDist.expect_eq_of_pmf_eq (fun b => ?_) _
  unfold FinDist.productD soloRow
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- If `x` is a safe product, every action `a` in the support of `x i` has `soloHazard = 0`. -/
theorem soloHazard_eq_zero_of_isSafeProduct_of_pos
    {G : Game A} {s₀ : S} {x : MixedRow A s₀} (hSafe : IsSafeProduct G s₀ x)
    {i : I} {a : A s₀ i} (ha : 0 < (x i).pmf a) :
    soloHazard G s₀ x i a = 0 := by
  have hsum : ∑ b : A s₀ i, (x i).pmf b * soloHazard G s₀ x i b = 0 := by
    rw [← FinDist.expect, expect_soloHazard_eq_hazard]
    exact hSafe
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => mul_nonneg ((x i).nonneg b) (soloHazard_nonneg G s₀ x i b))).mp hsum
  have hterm := hall0 a (Finset.mem_univ a)
  rcases mul_eq_zero.mp hterm with hpmf | hhaz
  · linarith
  · exact hhaz

/-! ## Live-State Uniform-Equilibrium Reduction (`extendPayoff`) -/

/-- Extend a live-state target payoff `w : I → ℝ` by `absorbingPayoff` on all `s ≠ s₀`. -/
def extendPayoff [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (w : I → ℝ) : S → I → ℝ :=
  fun s i => if s = s₀ then w i else absorbingPayoff G s i

/-- Cesàro `Delivers` obligation restricted solely to the initial live state `s₀`. -/
def LiveDeliversAverage (G : Game A) (s₀ : S) (w : I → ℝ) (ε : ℝ)
    (σ : Profile A) (n : ℕ) : Prop :=
  ∀ i : I,
    |average (G.stream s₀ σ i) n - w i| ≤ ε ∧
      ∀ τ : Strategy A i,
        average (G.stream s₀ (Function.update σ i τ) i) n ≤
          average (G.stream s₀ σ i) n + ε

/-- Live-state Cesàro delivery at `s₀` automatically implies full statewise `Game.Delivers`
across all `s : S` in an absorbing game. -/
theorem delivers_average_of_live [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {w : I → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {σ : Profile A} {n : ℕ} (hn : 1 ≤ n)
    (hLive : LiveDeliversAverage G s₀ w ε σ n) :
    G.Delivers (fun x => average x n) (extendPayoff G s₀ w) ε σ := by
  rw [Game.delivers_iff]
  intro s i
  by_cases hs : s = s₀
  · subst hs
    simpa [extendPayoff] using hLive i
  · simp only [extendPayoff, hs, ↓reduceIte]
    have hbase := average_stream_eq_absorbingPayoff_of_ne hAbs hs σ i hn
    constructor
    · rw [hbase, sub_self, abs_zero]
      exact hε
    · intro τ
      have hdev := average_stream_eq_absorbingPayoff_of_ne hAbs hs
        (Function.update σ i τ) i hn
      rw [hdev, hbase]
      linarith

/-- **Initial-State & Abel/Cesàro Uniform-Equilibrium Reduction:**
In an absorbing game `(G, s₀)`, `extendPayoff G s₀ w` is a joint Cesàro-and-discounted
`Game.IsUniformEquilibriumPayoff` across all initial states `s : S` if and only if for every
`ε > 0`, some profile `σ` and horizon `N > 0` satisfy `LiveDeliversAverage G s₀ w ε σ n` for
all `n ≥ N`. -/
theorem isUniformEquilibriumPayoff_extend_iff [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀) (w : I → ℝ) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w) ↔
      ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ), 0 < N ∧
        ∀ n ≥ N, LiveDeliversAverage G s₀ w ε σ n := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  constructor
  · intro hAll ε hε
    obtain ⟨σ, N, hN, hdel⟩ := hAll ε hε
    refine ⟨σ, N, hN, fun n hn i => ?_⟩
    have h := (Game.delivers_iff G (fun x => average x n)
      (extendPayoff G s₀ w) ε σ).mp (hdel n hn) s₀ i
    simpa [extendPayoff] using h
  · intro hLive ε hε
    obtain ⟨σ, N, hN, hdel⟩ := hLive ε hε
    refine ⟨σ, N, hN, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    exact delivers_average_of_live hAbs (le_of_lt hε) hn1 (hdel n hn)

/-- Any uniform equilibrium payoff `v` of an absorbing game `(G, s₀)` necessarily agrees with
`absorbingPayoff G s i` at every absorbing state `s ≠ s₀`. -/
theorem eq_absorbingPayoff_of_isUniformEquilibriumPayoff [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {v : S → I → ℝ} (hv : G.IsUniformEquilibriumPayoff v)
    {s : S} (hs : s ≠ s₀) (i : I) :
    v s i = absorbingPayoff G s i := by
  by_contra hne
  have hpos : 0 < |absorbingPayoff G s i - v s i| / 2 :=
    half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  obtain ⟨σ, N, _, hNpos, _, _, havg, _⟩ := hv _ hpos
  have hN1 : 1 ≤ N := by omega
  have hdel := (Game.delivers_iff G (fun x => average x N) v _ σ).mp (havg N le_rfl) s i
  have hconst := average_stream_eq_absorbingPayoff_of_ne hAbs hs σ i hN1
  rw [hconst] at hdel
  linarith [hdel.1]

end Model

end Uniform.Frontier.Cardozo
