/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.GeneralNPlayer
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.MathEconLib991SolanVieille
public import Uniform.MathEconLib991UG2Bridge
public import Mathlib.Tactic.LinearCombination

/-!
# Small-player absorbing and quitting games + Solan--Vieille Check

Complete, placeholder-free proofs of stepping-stone existence theorems and benchmark sanity
checks in UNIFORM's `Game.IsUniformEquilibriumPayoff` / `Game.Delivers` semantics:

1. **Complete 0-Player and 1-Player General Absorbing Games
   (`exists_uniform_equilibrium_absorbing_card_le_one`):**
   Every finite absorbing game `(G, s₀)` with `Fintype.card I ≤ 1` (arbitrary finite state
   space `S`, arbitrary finite nonempty action sets `A s i`, arbitrary real payoffs) admits a
   uniform equilibrium payoff `v : S → I → ℝ`.
2. **Complete 2-Player Quitting Games (`exists_uniform_equilibrium_quitting_card_le_two`):**
   Every finite quitting game `Q : QuittingGame I` with `Fintype.card I ≤ 2` admits a uniform
   equilibrium payoff selected from `{continuation, r({1}), r({2}), r({1,2})}`, covering all
   four pure regimes, the Solan--Vieille stationary 1-mixer indifference regime `(p₁*, 0)`, and
   the cyclic Hawk--Dove stage-0 `(C, Q)` + post-deviation `δ`-punishment threat regime.
3. **Three-player L-shaped absorption and general quitting subcases**
   * `threePlayer_lShape_isUniformEquilibrium` handles two safe switches with a risky joint
     switch and a third player with an immediate exit option.
   * `quitting_allContinue_isUniformEquilibrium`: stationary all-continue equilibrium,
   * `quitting_multiQuit_isUniformEquilibrium`: multi-quitter pure absorbing equilibrium,
   * `quitting_singleMixer_isUniformEquilibrium`: Solan (1999) single-controller mixed-line
     equilibrium (valid for any `n` players, including `n = 3`).
4. **Sanity Check Against UNIFORM's 4-Player Solan--Vieille (2002/2003) Witness
   (`solanVieille2002_isAbsorbingGame`, `solanVieille2002_delivers_discounted_of_gt_regret`):**
   Connects `SolanVieille2002.solanVieille2002` to `IsAbsorbingGame` and proves full statewise
   `Game.Delivers (fun x => discounted x l)` across all 17 states `QuittingState Player` for
   every tolerance `ε > 128 / 6475`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991 Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Complete 0-Player and 1-Player General Absorbing Games (`Fintype.card I ≤ 1`) -/

section SubsingletonPlayers

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Cast a single action `a : A s₀ i₀` into a `JointAction A s₀` when `∀ j, j = i₀`. -/
def uniqueJointAction {s₀ : S} {i₀ : I} (hU : ∀ j : I, j = i₀) (a : A s₀ i₀) :
    JointAction A s₀ :=
  fun j => (hU j).symm ▸ a

/-- Point-mass `MixedRow A s₀` concentrating on `uniqueJointAction hU a`. -/
def uniquePureRow {s₀ : S} {i₀ : I} (hU : ∀ j : I, j = i₀) (a : A s₀ i₀) :
    MixedRow A s₀ := by
  classical
  exact fun j => FinDist.pure (uniqueJointAction hU a j)

lemma soloRow_uniquePureRow {s₀ : S} {i₀ : I} (hU : ∀ j : I, j = i₀)
    (a b : A s₀ i₀) :
    soloRow (uniquePureRow (A := A) hU a) i₀ b = uniquePureRow (A := A) hU b := by
  classical
  funext j
  rcases hU j with rfl
  ext x
  simp only [soloRow, Function.update_self, uniquePureRow, uniqueJointAction]

/-- **Complete 0-Player and 1-Player Absorbing Uniform-Equilibrium Theorem:**
Every finite absorbing stochastic game with `Fintype.card I ≤ 1` admits a uniform equilibrium
payoff vector `v : S → I → ℝ`. -/
theorem exists_uniform_equilibrium_absorbing_card_le_one
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (hCard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCard with h0 | h1
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    let w : I → ℝ := fun i => hEmpty.elim i
    refine ⟨extendPayoff G s₀ w, (isUniformEquilibriumPayoff_extend_iff hAbs w).mpr ?_⟩
    intro _ _
    refine ⟨stationaryProfile s₀ (fun i => hEmpty.elim i), 1, Nat.zero_lt_one, ?_⟩
    intro _ _ i
    exact hEmpty.elim i
  · obtain ⟨i₀, hU⟩ := Fintype.card_eq_one_iff.mp h1
    let score : A s₀ i₀ → ℝ := fun a =>
      let ja := uniqueJointAction (A := A) hU a
      if exitProb G s₀ ja = 0 then
        (G.stageGame s₀).payoff i₀ ja
      else
        exitReward G s₀ i₀ ja / exitProb G s₀ ja
    obtain ⟨aStar, _, hMax⟩ :=
      Finset.exists_max_image Finset.univ score Finset.univ_nonempty
    let xStar : MixedRow A s₀ := uniquePureRow hU aStar
    let jaStar : JointAction A s₀ := uniqueJointAction hU aStar
    have hprod : ∀ a : A s₀ i₀, ∀ f : JointAction A s₀ → ℝ,
        (FinDist.productD (uniquePureRow (A := A) hU a)).expect f =
          f (uniqueJointAction hU a) := by
      intro a f
      classical
      have hp : FinDist.productD (uniquePureRow (A := A) hU a) =
          FinDist.pure (uniqueJointAction hU a) := by
        unfold uniquePureRow
        convert FinDist.productD_pure (uniqueJointAction (A := A) hU a)
      rw [hp, FinDist.expect_pure]
    have hhaz : ∀ a : A s₀ i₀,
        hazard G s₀ (uniquePureRow hU a) = exitProb G s₀ (uniqueJointAction hU a) :=
      fun a => hprod a (exitProb G s₀)
    have hlive : ∀ a : A s₀ i₀,
        liveMean G s₀ (uniquePureRow hU a) i₀ =
          (G.stageGame s₀).payoff i₀ (uniqueJointAction hU a) :=
      fun a => hprod a ((G.stageGame s₀).payoff i₀)
    have hexit : ∀ a : A s₀ i₀,
        expectedExitReward G s₀ (uniquePureRow hU a) i₀ =
          exitReward G s₀ i₀ (uniqueJointAction hU a) :=
      fun a => hprod a (exitReward G s₀ i₀)
    by_cases hSafeStar : exitProb G s₀ jaStar = 0
    · refine ⟨extendPayoff G s₀ (liveMean G s₀ xStar),
        isUniformEquilibrium_of_stationary_safe hAbs xStar ?_ ?_ ?_⟩
      · change hazard G s₀ (uniquePureRow hU aStar) = 0
        rw [hhaz]
        exact hSafeStar
      · intro j
        have hj : j = i₀ := hU j
        subst hj
        intro b hb_pos
        rw [soloScore_eq_sub]
        unfold soloHazard at hb_pos
        unfold soloExitReward soloHazard
        dsimp only [xStar] at hb_pos ⊢
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb_pos
        rw [soloRow_uniquePureRow hU aStar b, hexit b, hhaz b, hlive aStar]
        have hne : exitProb G s₀ (uniqueJointAction hU b) ≠ 0 := ne_of_gt hb_pos
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score, jaStar] at hle
        have hSafeStar' : exitProb G s₀ (uniqueJointAction hU aStar) = 0 := hSafeStar
        simp only [hne, hSafeStar', ↓reduceIte] at hle
        have hmul := (div_le_iff₀ hb_pos).mp hle
        linarith
      · intro j
        have hj : j = i₀ := hU j
        subst hj
        intro b hb0
        unfold soloHazard at hb0
        dsimp only [xStar] at hb0 ⊢
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb0
        unfold soloLiveMean
        rw [soloRow_uniquePureRow hU aStar b, hlive b, hlive aStar]
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score] at hle
        have hSafeStar' : exitProb G s₀ (uniqueJointAction hU aStar) = 0 := hSafeStar
        simp only [hb0, hSafeStar', ↓reduceIte] at hle
        exact hle
    · have hPosStar : 0 < exitProb G s₀ jaStar :=
        lt_of_le_of_ne (exitProb_nonneg G s₀ jaStar) (Ne.symm hSafeStar)
      have hPosHaz : 0 < hazard G s₀ xStar := by
        change 0 < hazard G s₀ (uniquePureRow hU aStar)
        rw [hhaz]
        exact hPosStar
      refine ⟨_, isUniformEquilibrium_of_stationary_pos_hazard hAbs xStar hPosHaz ?_ ?_⟩
      · intro j
        have hj : j = i₀ := hU j
        subst hj
        intro b hb_pos
        rw [soloScore_eq_sub]
        unfold soloHazard at hb_pos
        unfold soloExitReward soloHazard
        dsimp only [xStar] at hb_pos ⊢
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb_pos
        rw [soloRow_uniquePureRow hU aStar b, hexit b, hhaz b, hexit aStar, hhaz aStar]
        have hne : exitProb G s₀ (uniqueJointAction hU b) ≠ 0 := ne_of_gt hb_pos
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score] at hle
        have hSafeStar' : exitProb G s₀ (uniqueJointAction hU aStar) ≠ 0 := hSafeStar
        simp only [hne, hSafeStar', ↓reduceIte] at hle
        have hmul := (div_le_iff₀ hb_pos).mp hle
        linarith
      · intro j
        have hj : j = i₀ := hU j
        subst hj
        intro b hb0
        unfold soloHazard at hb0
        dsimp only [xStar] at hb0 ⊢
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb0
        unfold soloLiveMean
        rw [soloRow_uniquePureRow hU aStar b, hlive b, hexit aStar, hhaz aStar]
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score] at hle
        have hSafeStar' : exitProb G s₀ (uniqueJointAction hU aStar) ≠ 0 := hSafeStar
        simp only [hb0, hSafeStar', ↓reduceIte] at hle
        exact hle

end SubsingletonPlayers

/-! ## 2. General `n`-Player Quitting Helpers and 3-Player Non-Rectangular Subcases -/

section QuittingSubcases



/-- Equality for state-dependent quitting actions. -/
instance instDecidableEqQuittingAction {I : Type} (s : QuittingState I) (i : I) :
    DecidableEq (quittingAction s i) := by
  cases s with
  | none => exact (inferInstance : DecidableEq Bool)
  | some _ => exact (inferInstance : DecidableEq Unit)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Type-aligned active joint action `JointAction (@quittingAction I) none` from `b : I → Bool`. -/
def qJoint (b : I → Bool) : JointAction (@quittingAction I) none :=
  fun i => (b i : quittingAction none i)

/-- Pure `MixedRow` at `none` concentrating on `b : I → Bool`. -/
def pureQuittingRow (b : I → Bool) : MixedRow (@quittingAction I) none :=
  fun i => FinDist.pure (b i : quittingAction none i)

lemma productD_pureQuittingRow (b : I → Bool) :
    FinDist.productD (pureQuittingRow b) = FinDist.pure (qJoint b) :=
  FinDist.productD_pure (qJoint b)

lemma soloRow_pureQuittingRow (b : I → Bool) (i : I) (a : quittingAction none i) :
    soloRow (pureQuittingRow b) i a = pureQuittingRow (Function.update b i (a : Bool)) := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj
    ext x
    simp only [soloRow, Function.update_self, pureQuittingRow]
    have he : Function.update b j (a : Bool) j = (a : Bool) := Function.update_self ..
    rw [he]
    unfold FinDist.pure
    dsimp only
    by_cases hax : a = x <;> simp [hax]
  · ext x
    simp only [soloRow, Function.update_of_ne hj, pureQuittingRow]
    rw [show Function.update b i (a : Bool) j = b j from Function.update_of_ne hj _ _]

/-- Active-state (`none`) mixed row for a quitting game given per-player quitting probabilities. -/
def quittingMixedRow (q : I → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    MixedRow (@quittingAction I) none :=
  fun i => boolFinDist (q i) (hq i).1 (hq i).2

lemma expect_quittingMixedRow_coord (q : I → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (i : I) (f : quittingAction none i → ℝ) :
    (quittingMixedRow q hq i).expect f =
      (1 - q i) * f (false : quittingAction none i) +
        q i * f (true : quittingAction none i) := by
  change (boolFinDist (q i) (hq i).1 (hq i).2).expect f = _
  unfold FinDist.expect
  rw [Fintype.sum_bool]
  simp only [boolFinDist, ↓reduceIte, Bool.false_eq_true]
  ring

/-- At the active state `none`, `exitProb Q.toStochasticGame none a` is `0` if all players
continue (`∀ j, a j = false`) and `1` if at least one player quits. -/
lemma quitting_exitProb_none (Q : QuittingGame I) (a : JointAction (@quittingAction I) none) :
    exitProb Q.toStochasticGame none a =
      open scoped Classical in if ∃ j : I, (a j : Bool) = true then 1 else 0 := by
  classical
  unfold exitProb stayProb QuittingGame.toStochasticGame Game.ofRat quittingTransition
  dsimp only
  split_ifs with hQuit
  · simp [FinDist.pure]
  · simp [FinDist.pure]

/-- At the active state `none`, `exitReward Q.toStochasticGame none i a` is `0` if all players
continue and `(Q.payoff (fun j => a j) i : ℝ)` if at least one player quits. -/
lemma quitting_exitReward_none (Q : QuittingGame I) (i : I)
    (a : JointAction (@quittingAction I) none) :
    exitReward Q.toStochasticGame none i a =
      open scoped Classical in
        if ∃ j : I, (a j : Bool) = true then (Q.payoff (fun j => a j) i : ℝ) else 0 := by
  classical
  unfold exitReward
  by_cases hQuit : ∃ j : I, (a j : Bool) = true
  · simp only [hQuit, ↓reduceIte]
    let bVec : I → Bool := fun j => a j
    have htr : Q.toStochasticGame.transition none a = FinDist.pure (some bVec) := by
      ext s
      change (quittingTransition none a).pmf s = (FinDist.pure (some bVec)).pmf s
      unfold quittingTransition
      simp only [hQuit, ↓reduceDIte, FinDist.pure]
      rfl
    rw [htr]
    have hmem : (some bVec : QuittingState I) ∈ Finset.univ.erase none :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (some bVec)]
    · simp only [FinDist.pure, ↓reduceIte, one_mul]
      rfl
    · intro s _ hs
      simp [FinDist.pure, Ne.symm hs]
    · intro hnot
      exact absurd hmem hnot
  · simp only [hQuit, ↓reduceIte]
    have hall : ∀ j : I, (a j : Bool) = false := fun j => by
      cases h : (a j : Bool)
      · rfl
      · exact absurd ⟨j, h⟩ hQuit
    have htr : Q.toStochasticGame.transition none a = FinDist.pure none :=
      quittingTransition_active_allContinue a hall
    rw [htr]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne : none ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
    simp [FinDist.pure, hne]

/-- Stage payoff of `Q.toStochasticGame` at `none`. -/
lemma quitting_stagePayoff_none (Q : QuittingGame I) (i : I)
    (a : JointAction (@quittingAction I) none) :
    (Q.toStochasticGame.stageGame none).payoff i a =
      open scoped Classical in
        if ∃ j : I, (a j : Bool) = true then (Q.payoff (fun j => a j) i : ℝ)
        else (Q.continuation i : ℝ) := by
  classical
  change (quittingPayoff Q none i a : ℝ) = _
  unfold quittingPayoff
  dsimp only
  split_ifs <;> rfl

/-- Single-quitter Boolean profile where only player `k` quits. -/
def singleQuitAct (k : I) : I → Bool := fun j => decide (j = k)

/-- Pair-quitter Boolean profile where players `k₁` and `k₂` quit. -/
def pairQuitAct (k₁ k₂ : I) : I → Bool := fun j => decide (j = k₁ ∨ j = k₂)

/-- **`n`-Player All-Continue Quitting Equilibrium:**
If no player gains by unilaterally quitting when all others continue, then stationary
all-continue delivers `(Q.continuation i : ℝ)` as a uniform equilibrium payoff. -/
theorem quitting_allContinue_isUniformEquilibrium (Q : QuittingGame I)
    (hEq : ∀ i : I, Q.payoff (singleQuitAct i) i ≤ Q.continuation i) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.continuation i : ℝ))) := by
  let x0 : MixedRow (@quittingAction I) none := pureQuittingRow (fun _ => false)
  have hSafe : IsSafeProduct Q.toStochasticGame none x0 := by
    unfold IsSafeProduct hazard
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_exitProb_none]
    simp [qJoint]
  have hMean : liveMean Q.toStochasticGame none x0 = fun i => (Q.continuation i : ℝ) := by
    funext i
    unfold liveMean
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_stagePayoff_none]
    simp [qJoint]
  rw [← hMean]
  refine isUniformEquilibrium_of_stationary_safe (quittingGame_isAbsorbingGame Q) x0
    hSafe ?_ ?_
  · intro i a ha_pos
    rw [hMean]
    unfold soloScore
    dsimp only [x0]
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure]
    cases ha : (a : Bool) with
    | false =>
      unfold soloHazard hazard at ha_pos
      dsimp only [x0] at ha_pos
      rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
        quitting_exitProb_none, ha] at ha_pos
      have hupd : Function.update (fun _ : I => false) i false = fun _ => false := by
        funext j; by_cases hj : j = i <;> simp [hj]
      simp [qJoint] at ha_pos
    | true =>
      have hupd : Function.update (fun _ : I => false) i true = singleQuitAct i := by
        funext j; by_cases hj : j = i <;> simp [singleQuitAct, hj]
      rw [hupd, quitting_exitReward_none, quitting_exitProb_none]
      have hq : ∃ j : I, (qJoint (singleQuitAct i) j : Bool) = true :=
        ⟨i, by simp [qJoint, singleQuitAct]; rfl⟩
      simp only [hq, ↓reduceIte, one_mul]
      have hfn : (fun j : I => (qJoint (singleQuitAct i) j : Bool)) = singleQuitAct i := rfl
      rw [hfn]
      have hle : (Q.payoff (singleQuitAct i) i : ℝ) ≤ (Q.continuation i : ℝ) := by
        exact_mod_cast hEq i
      linarith
  · intro i a ha0
    rw [hMean]
    unfold soloLiveMean liveMean
    dsimp only [x0]
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      quitting_stagePayoff_none]
    cases ha : (a : Bool) with
    | false =>
      have hupd : Function.update (fun _ : I => false) i false = fun _ => false := by
        funext j; by_cases hj : j = i <;> simp [hj]
      simp [qJoint]
    | true =>
      unfold soloHazard hazard at ha0
      dsimp only [x0] at ha0
      rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
        quitting_exitProb_none, ha] at ha0
      have hq : ∃ j : I, (qJoint (Function.update (fun _ => false) i true) j : Bool) = true :=
        ⟨i, by simp [qJoint]; rfl⟩
      simp [hq] at ha0

/-- **`n`-Player Multi-Quitter Pure Absorbing Equilibrium:**
If a pure profile `b : I → Bool` has at least two distinct quitters and no player strictly
improves by flipping their action in `Q.payoff`, then `Q.payoff b` is a uniform equilibrium
payoff of `Q.toStochasticGame`. -/
theorem quitting_multiQuit_isUniformEquilibrium (Q : QuittingGame I) (b : I → Bool)
    (hTwo : ∃ j₁ j₂ : I, j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true)
    (hNash : ∀ (i : I) (a : Bool), Q.payoff (Function.update b i a) i ≤ Q.payoff b i) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.payoff b i : ℝ))) := by
  let xb : MixedRow (@quittingAction I) none := pureQuittingRow b
  obtain ⟨j₁, j₂, hjne, hb1, hb2⟩ := hTwo
  have hQuit_upd : ∀ (i : I) (a : Bool),
      ∃ k : I, (qJoint (Function.update b i a) k : Bool) = true := by
    intro i a
    by_cases hi1 : j₁ = i
    · refine ⟨j₂, ?_⟩
      have hne2 : j₂ ≠ i := fun h => hjne (hi1.trans h.symm)
      simp [qJoint, Function.update_of_ne hne2, hb2]; rfl
    · refine ⟨j₁, ?_⟩
      simp [qJoint, Function.update_of_ne hi1, hb1]; rfl
  have hQuit_b : ∃ k : I, (qJoint b k : Bool) = true := ⟨j₁, hb1⟩
  have hhaz_b : hazard Q.toStochasticGame none xb = 1 := by
    unfold hazard
    dsimp only [xb]
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_exitProb_none]
    simp [hQuit_b]
  have hPos : 0 < hazard Q.toStochasticGame none xb := by rw [hhaz_b]; norm_num
  have hRecItem : ∀ i : I, expectedExitReward Q.toStochasticGame none xb i /
      hazard Q.toStochasticGame none xb = (Q.payoff b i : ℝ) := by
    intro i
    rw [hhaz_b, div_one]
    unfold expectedExitReward
    dsimp only [xb]
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_exitReward_none]
    simp only [hQuit_b, ↓reduceIte]
    rfl
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xb i /
      hazard Q.toStochasticGame none xb) = fun i => (Q.payoff b i : ℝ) :=
    funext hRecItem
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xb hPos ?_ ?_
  · intro i a _
    rw [hRecItem i]
    unfold soloScore
    dsimp only [xb]
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      quitting_exitReward_none, quitting_exitProb_none]
    simp only [hQuit_upd i (a : Bool), ↓reduceIte, one_mul]
    have hfn : (fun j : I => (qJoint (Function.update b i (a : Bool)) j : Bool)) =
        Function.update b i (a : Bool) := rfl
    rw [hfn]
    have hle : (Q.payoff (Function.update b i (a : Bool)) i : ℝ) ≤ (Q.payoff b i : ℝ) := by
      exact_mod_cast hNash i (a : Bool)
    linarith
  · intro i a ha0
    unfold soloHazard hazard at ha0
    dsimp only [xb] at ha0
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      quitting_exitProb_none] at ha0
    simp [hQuit_upd i (a : Bool)] at ha0

/-- **`n`-Player / 3-Player Solan Single-Controller Mixed-Line Quitting Equilibrium:**
If player `m` mixes with quitting probability `p ∈ (0, 1)` while all `j ≠ m` continue, and
`continuation m ≤ r({m})_m` while `(1 - p) r({j})_j + p r({m, j})_j ≤ r({m})_j` for all `j ≠ m`,
then `r({m})` is a uniform equilibrium payoff of `Q.toStochasticGame`. -/
theorem quitting_singleMixer_isUniformEquilibrium (Q : QuittingGame I) (m : I)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hMixer : (Q.continuation m : ℝ) ≤ (Q.payoff (singleQuitAct m) m : ℝ))
    (hOthers : ∀ j : I, j ≠ m →
      (1 - p) * (Q.payoff (singleQuitAct j) j : ℝ) +
        p * (Q.payoff (pairQuitAct m j) j : ℝ) ≤
          (Q.payoff (singleQuitAct m) j : ℝ)) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.payoff (singleQuitAct m) i : ℝ))) := by
  let qVec : I → ℝ := fun i => if i = m then p else 0
  have hqBounds : ∀ i : I, 0 ≤ qVec i ∧ qVec i ≤ 1 := by
    intro i
    dsimp only [qVec]
    split_ifs <;> constructor <;> linarith
  let xm : MixedRow (@quittingAction I) none := quittingMixedRow qVec hqBounds
  have hupd_pure : ∀ bm : Bool,
      Function.update xm m (@FinDist.pure _ _ (fun x y => Classical.propDecidable (x = y))
                    (bm : quittingAction none m)) =
        pureQuittingRow (fun j => if j = m then bm else false) := by
    intro bm
    funext j
    by_cases hj : j = m
    · subst hj
      ext x
      simp only [Function.update_self, pureQuittingRow, ↓reduceIte]
      unfold FinDist.pure
      dsimp only
      by_cases hbx : (bm : quittingAction none j) = x <;> simp [hbx]
    · ext x
      cases (x : Bool) <;>
        simp [hj, xm, quittingMixedRow, qVec, boolFinDist, pureQuittingRow, FinDist.pure]; rfl
  have hexp_xm : ∀ F : JointAction (@quittingAction I) none → ℝ,
      (FinDist.productD xm).expect F =
        (1 - p) * F (qJoint (fun _ => false)) + p * F (qJoint (singleQuitAct m)) := by
    intro F
    have hdis := FinDist.expect_productD_update xm m (xm m) F
    rw [Function.update_eq_self] at hdis
    rw [hdis, expect_quittingMixedRow_coord]
    simp only [qVec, ↓reduceIte]
    rw [hupd_pure false, hupd_pure true, productD_pureQuittingRow, productD_pureQuittingRow,
      FinDist.expect_pure, FinDist.expect_pure]
    have hf0 : (fun j : I => if j = m then false else false) = fun _ => false := by
      funext j; simp
    have hf1 : (fun j : I => if j = m then true else false) = singleQuitAct m := by
      funext j; by_cases hj : j = m <;> simp [singleQuitAct, hj]
    rw [hf0, hf1]
  have hhaz : hazard Q.toStochasticGame none xm = p := by
    unfold hazard
    rw [hexp_xm, quitting_exitProb_none, quitting_exitProb_none]
    have hq1 : ¬ ∃ j : I, (qJoint (fun _ => false) j : Bool) = true := by simp [qJoint]
    have hq2 : ∃ j : I, (qJoint (singleQuitAct m) j : Bool) = true :=
      ⟨m, by simp [qJoint, singleQuitAct]; rfl⟩
    simp [hq1, hq2]
  have hPos : 0 < hazard Q.toStochasticGame none xm := by rw [hhaz]; exact hp0
  have hRecItem : ∀ i : I, expectedExitReward Q.toStochasticGame none xm i /
      hazard Q.toStochasticGame none xm =
      (Q.payoff (singleQuitAct m) i : ℝ) := by
    intro i
    rw [hhaz]
    unfold expectedExitReward
    rw [hexp_xm, quitting_exitReward_none, quitting_exitReward_none]
    have hq1 : ¬ ∃ j : I, (qJoint (fun _ => false) j : Bool) = true := by simp [qJoint]
    have hq2 : ∃ j : I, (qJoint (singleQuitAct m) j : Bool) = true :=
      ⟨m, by simp [qJoint, singleQuitAct]; rfl⟩
    simp only [hq1, ↓reduceIte, mul_zero, zero_add, hq2]
    have hfn : (fun j : I => (qJoint (singleQuitAct m) j : Bool)) = singleQuitAct m := rfl
    rw [hfn, mul_div_cancel_left₀ _ (ne_of_gt hp0)]
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xm i /
      hazard Q.toStochasticGame none xm) =
      fun i => (Q.payoff (singleQuitAct m) i : ℝ) :=
    funext hRecItem
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xm hPos ?_ ?_
  · intro i a ha_pos
    rw [hRecItem i]
    by_cases him : i = m
    · subst him
      have hsr : soloRow xm i a =
          pureQuittingRow (fun j => if j = i then (a : Bool) else false) := by
        simpa [soloRow] using hupd_pure (a : Bool)
      cases ha : (a : Bool) with
      | false =>
        unfold soloHazard hazard at ha_pos
        rw [hsr, ha, productD_pureQuittingRow, FinDist.expect_pure,
          quitting_exitProb_none] at ha_pos
        simp [qJoint] at ha_pos
      | true =>
        unfold soloScore
        rw [← ha, hsr, ha, productD_pureQuittingRow, FinDist.expect_pure,
          quitting_exitReward_none, quitting_exitProb_none]
        have hq : ∃ j : I,
            (qJoint (fun j => if j = i then true else false) j : Bool) = true :=
          ⟨i, by simp [qJoint]; rfl⟩
        have hact : (fun j : I => (qJoint (fun k => if k = i then true else false) j : Bool)) =
            singleQuitAct i := by
          funext j; by_cases hj : j = i <;> simp [qJoint, singleQuitAct, hj] <;> rfl
        rw [ite_eq_left hq, ite_eq_left hq, hact, one_mul, sub_self]
    · have hupd_i_m : ∀ bm : Bool,
          Function.update (soloRow xm i a) m
            (@FinDist.pure _ _ (fun x y => Classical.propDecidable (x = y))
                    (bm : quittingAction none m)) =
          pureQuittingRow
            (fun j => if j = m then bm else if j = i then (a : Bool) else false) := by
        intro bm
        funext j
        by_cases hjm : j = m
        · subst hjm
          ext x
          simp only [Function.update_self, pureQuittingRow, ↓reduceIte]
          unfold FinDist.pure
          dsimp only
          by_cases hbx : (bm : quittingAction none j) = x <;> simp [hbx]
        · simp only [Function.update_of_ne hjm]
          by_cases hji : j = i
          · subst hji
            ext x
            simp only [soloRow, Function.update_self, pureQuittingRow, hjm, ↓reduceIte]
            unfold FinDist.pure
            dsimp only
            by_cases hax : a = x <;> simp [hax]
          · ext x
            cases (x : Bool) <;>
              simp [soloRow, hji, hjm, xm, quittingMixedRow, qVec, boolFinDist,
                pureQuittingRow, FinDist.pure]; rfl
      have hexp_i : ∀ F : JointAction (@quittingAction I) none → ℝ,
          (FinDist.productD (soloRow xm i a)).expect F =
            (1 - p) * F (qJoint (fun j => if j = i then (a : Bool) else false)) +
              p * F (qJoint (fun j =>
                if j = m then true else if j = i then (a : Bool) else false)) := by
        intro F
        have hdis := FinDist.expect_productD_update (soloRow xm i a) m
          (soloRow xm i a m) F
        rw [Function.update_eq_self] at hdis
        rw [hdis]
        have hxm_m : soloRow xm i a m = quittingMixedRow qVec hqBounds m := by
          unfold soloRow
          rw [Function.update_of_ne (Ne.symm him)]
        rw [hxm_m, expect_quittingMixedRow_coord]
        simp only [qVec, ↓reduceIte]
        rw [hupd_i_m false, hupd_i_m true, productD_pureQuittingRow, productD_pureQuittingRow,
          FinDist.expect_pure, FinDist.expect_pure]
        have hf0 : (fun j : I =>
            if j = m then false else if j = i then (a : Bool) else false) =
            fun j => if j = i then (a : Bool) else false := by
          funext j
          by_cases hjm : j = m
          · subst hjm; simp [Ne.symm him]
          · simp [hjm]; rfl
        rw [hf0]; rfl
      unfold soloScore
      rw [hexp_i]
      cases ha : (a : Bool) with
      | false =>
        have hf1 : (fun j : I => if j = i then false else false) = fun _ => false := by
          funext j; simp
        have hf2 : (fun j : I => if j = m then true else if j = i then false else false) =
            singleQuitAct m := by
          funext j; by_cases hjm : j = m <;> simp [singleQuitAct, hjm]
        rw [hf1, hf2, quitting_exitReward_none, quitting_exitProb_none,
          quitting_exitReward_none, quitting_exitProb_none]
        have hq1 : ¬ ∃ j : I, (qJoint (fun _ => false) j : Bool) = true := by simp [qJoint]
        have hq2 : ∃ j : I, (qJoint (singleQuitAct m) j : Bool) = true :=
          ⟨m, by simp [qJoint, singleQuitAct]; rfl⟩
        simp only [hq1, ↓reduceIte, zero_mul, sub_zero, mul_zero, zero_add, hq2, one_mul]
        have hfn : (fun j : I => (qJoint (singleQuitAct m) j : Bool)) = singleQuitAct m := rfl
        rw [hfn, sub_self, mul_zero]
      | true =>
        have hf1 : (fun j : I => if j = i then true else false) = singleQuitAct i := by
          funext j; by_cases hji : j = i <;> simp [singleQuitAct, hji]
        have hf2 : (fun j : I => if j = m then true else if j = i then true else false) =
            pairQuitAct m i := by
          funext j
          by_cases hjm : j = m
          · subst hjm; simp [pairQuitAct]
          · by_cases hji : j = i <;> simp [pairQuitAct, hjm, hji]
        rw [hf1, hf2, quitting_exitReward_none, quitting_exitProb_none,
          quitting_exitReward_none, quitting_exitProb_none]
        have hq1 : ∃ j : I, (qJoint (singleQuitAct i) j : Bool) = true :=
          ⟨i, by simp [qJoint, singleQuitAct]; rfl⟩
        have hq2 : ∃ j : I, (qJoint (pairQuitAct m i) j : Bool) = true :=
          ⟨m, by simp [qJoint, pairQuitAct]; rfl⟩
        simp only [hq1, ↓reduceIte, one_mul, hq2]
        have hfn1 : (fun j : I => (qJoint (singleQuitAct i) j : Bool)) = singleQuitAct i := rfl
        have hfn2 : (fun j : I => (qJoint (pairQuitAct m i) j : Bool)) = pairQuitAct m i := rfl
        rw [hfn1, hfn2]
        linarith [hOthers i him]
  · intro i a ha0
    rw [hRecItem i]
    by_cases him : i = m
    · subst him
      have hsr : soloRow xm i a =
          pureQuittingRow (fun j => if j = i then (a : Bool) else false) := by
        simpa [soloRow] using hupd_pure (a : Bool)
      cases ha : (a : Bool) with
      | false =>
        unfold soloLiveMean liveMean
        rw [← ha, hsr, ha, productD_pureQuittingRow, FinDist.expect_pure, quitting_stagePayoff_none]
        have hno : ¬ ∃ j : I,
            (qJoint (fun k => if k = i then false else false) j : Bool) = true := by
          simp [qJoint]
        simp only [hno, ↓reduceIte]
        exact hMixer
      | true =>
        unfold soloHazard hazard at ha0
        rw [hsr, ha, productD_pureQuittingRow, FinDist.expect_pure,
          quitting_exitProb_none] at ha0
        have hq : ∃ j : I,
            (qJoint (fun k => if k = i then true else false) j : Bool) = true :=
          ⟨i, by simp [qJoint]; rfl⟩
        rw [ite_eq_left hq] at ha0
        exact absurd ha0 one_ne_zero
    · exfalso
      have hge : p ≤ soloHazard Q.toStochasticGame none xm i a := by
        unfold soloHazard hazard FinDist.expect
        let actM : JointAction (@quittingAction I) none :=
          qJoint (fun j => if j = m then true else if j = i then (a : Bool) else false)
        have hsingle := Finset.single_le_sum
          (f := fun b => (FinDist.productD (soloRow xm i a)).pmf b *
            exitProb Q.toStochasticGame none b)
          (fun b _ => mul_nonneg ((FinDist.productD (soloRow xm i a)).nonneg b)
            (exitProb_nonneg Q.toStochasticGame none b))
          (Finset.mem_univ actM)
        have hexit1 : exitProb Q.toStochasticGame none actM = 1 := by
          rw [quitting_exitProb_none]
          have hq : ∃ j : I, (actM j : Bool) = true := ⟨m, by simp [actM, qJoint]; rfl⟩
          simp [hq]
        have hpmf : (FinDist.productD (soloRow xm i a)).pmf actM = p := by
          unfold FinDist.productD
          dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          have hm : (soloRow xm i a m).pmf (actM m) = p := by
            unfold soloRow
            rw [Function.update_of_ne (Ne.symm him)]
            simp [xm, quittingMixedRow, actM, qJoint, qVec, boolFinDist]
          have hrest : ∏ j ∈ Finset.univ.erase m, (soloRow xm i a j).pmf (actM j) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hjm : j ≠ m := Finset.ne_of_mem_erase hj
            by_cases hji : j = i
            · subst hji
              simp only [soloRow, Function.update_self, actM, qJoint, hjm, ↓reduceIte]
              unfold FinDist.pure
              simp
            · simp only [soloRow, Function.update_of_ne hji, actM, qJoint, hjm, hji, ↓reduceIte]
              change (boolFinDist (qVec j) _ _).pmf false = 1
              simp [qVec, hjm, boolFinDist]
          rw [hm, hrest, mul_one]
        rw [hexit1, hpmf, mul_one] at hsingle
        exact hsingle
      linarith

end QuittingSubcases

/-! ## 3. Complete 2-Player Quitting Game Uniform Equilibrium Theorem (`Fintype.card I ≤ 2`) -/

section TwoPlayerQuitting

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Single-quitter stationary equilibrium in a 2-player quitting game (`{pA, pB}`):
if `continuation pA ≤ r({pA})_{pA}` and `r({pA, pB})_{pB} ≤ r({pA})_{pB}`, then stationary
`(Quit, Continue)` delivers `r({pA})`. -/
lemma twoPlayer_singleQuit_isUniformEquilibrium (Q : QuittingGame I)
    {pA pB : I} (hne : pA ≠ pB) (hUniv : ∀ i : I, i = pA ∨ i = pB)
    (hOwn : (Q.continuation pA : ℝ) ≤ (Q.payoff (singleQuitAct pA) pA : ℝ))
    (hOpp : (Q.payoff (fun _ => true) pB : ℝ) ≤ (Q.payoff (singleQuitAct pA) pB : ℝ)) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.payoff (singleQuitAct pA) i : ℝ))) := by
  let xA : MixedRow (@quittingAction I) none := pureQuittingRow (singleQuitAct pA)
  have hqA : ∃ j : I, (qJoint (singleQuitAct pA) j : Bool) = true :=
    ⟨pA, by simp [qJoint, singleQuitAct]; rfl⟩
  have hhaz : hazard Q.toStochasticGame none xA = 1 := by
    unfold hazard
    dsimp only [xA]
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_exitProb_none]
    simp [hqA]
  have hPos : 0 < hazard Q.toStochasticGame none xA := by rw [hhaz]; norm_num
  have hRecItem : ∀ i : I, expectedExitReward Q.toStochasticGame none xA i /
      hazard Q.toStochasticGame none xA =
      (Q.payoff (singleQuitAct pA) i : ℝ) := by
    intro i
    rw [hhaz, div_one]
    unfold expectedExitReward
    dsimp only [xA]
    rw [productD_pureQuittingRow, FinDist.expect_pure, quitting_exitReward_none]
    simp only [hqA, ↓reduceIte]
    rfl
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xA i /
      hazard Q.toStochasticGame none xA) =
      fun i => (Q.payoff (singleQuitAct pA) i : ℝ) :=
    funext hRecItem
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xA hPos ?_ ?_
  · intro i a ha_pos
    rw [hRecItem i]
    unfold soloScore
    dsimp only [xA]
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      quitting_exitReward_none, quitting_exitProb_none]
    rcases hUniv i with rfl | rfl
    · cases ha : (a : Bool) with
      | false =>
        unfold soloHazard hazard at ha_pos
        dsimp only [xA] at ha_pos
        rw [soloRow_pureQuittingRow, ha, productD_pureQuittingRow, FinDist.expect_pure,
          quitting_exitProb_none] at ha_pos
        have hno : ¬ ∃ j : I,
            (qJoint (Function.update (singleQuitAct i) i false) j : Bool) = true := by
          rintro ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; simp [qJoint] at hj
          · simp [qJoint, hji, singleQuitAct] at hj
        simp [hno] at ha_pos
      | true =>
        have hupd : Function.update (singleQuitAct i) i true = singleQuitAct i := by
          funext j; by_cases hj : j = i <;> simp [hj, singleQuitAct]
        rw [hupd]
        simp only [hqA, ↓reduceIte, one_mul]
        have hfn : (fun j : I => (qJoint (singleQuitAct i) j : Bool)) = singleQuitAct i := rfl
        rw [hfn, sub_self]
    · cases ha : (a : Bool) with
      | false =>
        have hupd : Function.update (singleQuitAct pA) i false = singleQuitAct pA := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [singleQuitAct, hne.symm]
          · simp [hj]
        rw [hupd]
        simp only [hqA, ↓reduceIte, one_mul]
        have hfn : (fun j : I => (qJoint (singleQuitAct pA) j : Bool)) = singleQuitAct pA := rfl
        rw [hfn, sub_self]
      | true =>
        have hupd : Function.update (singleQuitAct pA) i true = fun _ => true := by
          funext j
          rcases hUniv j with rfl | rfl
          · simp [hne, singleQuitAct]
          · simp
        rw [hupd]
        have hall : ∃ j : I, (qJoint (fun _ => true) j : Bool) = true := ⟨pA, rfl⟩
        simp only [hall, ↓reduceIte, one_mul]
        have hfn : (fun j : I => (qJoint (fun _ => true) j : Bool)) = fun _ => true := rfl
        rw [hfn]
        linarith [hOpp]
  · intro i a ha0
    rw [hRecItem i]
    unfold soloLiveMean liveMean
    dsimp only [xA]
    rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      quitting_stagePayoff_none]
    rcases hUniv i with rfl | rfl
    · cases ha : (a : Bool) with
      | false =>
        have hno : ¬ ∃ j : I,
            (qJoint (Function.update (singleQuitAct i) i false) j : Bool) = true := by
          rintro ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; simp [qJoint] at hj
          · simp [qJoint, hji, singleQuitAct] at hj
        simp only [hno, ↓reduceIte]
        exact hOwn
      | true =>
        unfold soloHazard hazard at ha0
        dsimp only [xA] at ha0
        rw [soloRow_pureQuittingRow, ha, productD_pureQuittingRow, FinDist.expect_pure,
          quitting_exitProb_none] at ha0
        have hq : ∃ j : I,
            (qJoint (Function.update (singleQuitAct i) i true) j : Bool) = true :=
          ⟨i, by simp [qJoint]; rfl⟩
        simp [hq] at ha0
    · unfold soloHazard hazard at ha0
      dsimp only [xA] at ha0
      rw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
        quitting_exitProb_none] at ha0
      have hq : ∃ j : I,
          (qJoint (Function.update (singleQuitAct pA) i (a : Bool)) j : Bool) = true :=
        ⟨pA, (Function.update_of_ne hne (a : Bool) (singleQuitAct pA)).trans
                  (by simp [singleQuitAct]; rfl)⟩
      simp [hq] at ha0

/-- Stage-0 `(Continue, Quit)` + post-deviation `δ`-punishment threat equilibrium in a
2-player quitting game (`{pA, pB}`): if `r({pA, pB})_{pA} ≤ r({pB})_{pA}` and
`r({pA})_{pB} ≤ r({pB})_{pB}`, then `r({pB})` is a uniform equilibrium payoff. -/
lemma twoPlayer_stageZeroThreat_isUniformEquilibrium (Q : QuittingGame I)
    {pA pB : I} (hne : pA ≠ pB) (hUniv : ∀ i : I, i = pA ∨ i = pB)
    (hNoJoin : (Q.payoff (fun _ => true) pA : ℝ) ≤ (Q.payoff (singleQuitAct pB) pA : ℝ))
    (hPunish : (Q.payoff (singleQuitAct pA) pB : ℝ) ≤ (Q.payoff (singleQuitAct pB) pB : ℝ)) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none
        (fun i => (Q.payoff (singleQuitAct pB) i : ℝ))) := by
  let G := Q.toStochasticGame
  have hAbs := quittingGame_isAbsorbingGame Q
  let w : I → ℝ := fun i => (Q.payoff (singleQuitAct pB) i : ℝ)
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  intro ε hε
  let B : ℝ := G.payoffBound
  have hB_nn : 0 ≤ B := G.payoffBound_nonneg
  let δ : ℝ := min (1 / 2) (ε / (4 * (B + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let rowNil : MixedRow (@quittingAction I) none := pureQuittingRow (singleQuitAct pB)
  let qCons : I → ℝ := fun j => if j = pA then δ else 1
  have hqCons : ∀ j : I, 0 ≤ qCons j ∧ qCons j ≤ 1 := by
    intro j
    dsimp only [qCons]
    split_ifs <;> constructor <;> linarith
  let rowCons : MixedRow (@quittingAction I) none := quittingMixedRow qCons hqCons
  let σ : Profile (@quittingAction I) := fun j h s =>
    match s with
    | some _ => FinDist.pure (() : quittingAction (some _) j)
    | none => if h.isEmpty then rowNil j else rowCons j
  let Ctot : ℝ := 2 * (B + 1) / δ + 2 * (B + 1)
  obtain ⟨N, hNpos, hN⟩ := exists_nat_threshold_of_const_div Ctot (half_pos hε)
  refine ⟨σ, N, hNpos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  have hlaw0 : jointLaw σ [] none = FinDist.pure (qJoint (singleQuitAct pB)) := by
    have hrow0 : (fun j : I => σ j [] none) = rowNil := rfl
    unfold jointLaw
    rw [hrow0]
    exact productD_pureQuittingRow (singleQuitAct pB)
  have hqpB : ∃ j : I, (qJoint (singleQuitAct pB) j : Bool) = true :=
    ⟨pB, by simp [qJoint, singleQuitAct]; rfl⟩
  have hbase_stream : ∀ (k : I) (t : ℕ), G.stream none σ k t = w k := by
    intro k t
    cases t with
    | zero =>
      unfold Game.stream Game.stage
      rw [hlaw0, FinDist.expect_pure, quitting_stagePayoff_none]
      simp only [hqpB, ↓reduceIte]
      rfl
    | succ m =>
      unfold Game.stream
      rw [stage_succ_live_eq hAbs, hlaw0, FinDist.expect_pure]
      have hex0 : exitProb G none (qJoint (singleQuitAct pB)) = 1 := by
        rw [quitting_exitProb_none]
        simp [hqpB]
      have hst0 : stayProb G none (qJoint (singleQuitAct pB)) = 0 := by
        have := stayProb_add_exitProb G none (qJoint (singleQuitAct pB))
        linarith
      rw [hst0, zero_mul, add_zero, quitting_exitReward_none]
      simp only [hqpB, ↓reduceIte]
      rfl
  have hbase_avg : ∀ k : I, average (G.stream none σ k) n = w k := by
    intro k
    have hfn : G.stream none σ k = fun _ => w k := funext (hbase_stream k)
    rw [hfn]
    exact average_const (w k) hn1
  constructor
  · rw [hbase_avg i, sub_self, abs_zero]
    exact le_of_lt hε
  · intro τ
    rw [hbase_avg i]
    rcases hUniv i with rfl | rfl
    · -- Deviator pA: at h = [], opponent pB plays pure Quit, absorbing at stage 0 ≤ w pA.
      have hcondA : ∀ a : quittingAction none i,
          Game.condJointLaw σ i [] none a =
            FinDist.pure (qJoint (Function.update (singleQuitAct pB) i (a : Bool))) := by
        intro a
        have hEq : Game.condJointLaw σ i [] none a =
            FinDist.productD (soloRow rowNil i a) := by
          unfold Game.condJointLaw soloRow
          rfl
        rw [hEq]
        dsimp only [rowNil]
        rw [soloRow_pureQuittingRow, productD_pureQuittingRow]
      have hcum : centeredCum G (Function.update σ i τ) i (w i) n [] none ≤ 0 := by
        cases n with
        | zero => omega
        | succ k =>
          rw [centeredCum_succ_live hAbs, Game.jointLaw_update_expect_eq_cond]
          refine (τ [] none).expect_le_const fun a => ?_
          have hcEq : Game.condJointLaw (Function.update σ i τ) i [] none a =
              Game.condJointLaw σ i [] none a := by
            ext b
            unfold Game.condJointLaw FinDist.productD
            dsimp only
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          rw [hcEq, hcondA a, FinDist.expect_pure]
          let bAct := Function.update (singleQuitAct pB) i (a : Bool)
          have hq : ∃ j : I, (qJoint bAct j : Bool) = true :=
            ⟨pB, (Function.update_of_ne hne.symm (a : Bool) (singleQuitAct pB)).trans
                  (by simp [singleQuitAct]; rfl)⟩
          have hex1 : exitProb G none (qJoint bAct) = 1 := by
            rw [quitting_exitProb_none]; simp [hq]
          have hst0 : stayProb G none (qJoint bAct) = 0 := by
            have := stayProb_add_exitProb G none (qJoint bAct)
            linarith
          change ((G.stageGame none).payoff i (qJoint bAct) - w i) +
            (k : ℝ) * (exitReward G none i (qJoint bAct) - exitProb G none (qJoint bAct) * w i) +
            stayProb G none (qJoint bAct) * _ ≤ 0
          rw [hst0, zero_mul, add_zero, quitting_stagePayoff_none, quitting_exitReward_none, hex1]
          simp only [hq, ↓reduceIte, one_mul]
          have hfn : (fun j : I => (qJoint bAct j : Bool)) = bAct := rfl
          rw [hfn]
          cases ha : (a : Bool) with
          | false =>
            have hact : bAct = singleQuitAct pB := by
              funext j
              rcases hUniv j with rfl | rfl
              · simp [bAct, ha, singleQuitAct, hne]
              · exact (Function.update_of_ne hne.symm (a : Bool) (singleQuitAct j)).trans
                  (by simp [singleQuitAct]; rfl)
            rw [hact]
            dsimp only [w]
            linarith
          | true =>
            have hact : bAct = fun _ => true := by
              funext j
              rcases hUniv j with rfl | rfl
              · simp [bAct, ha]
              · exact (Function.update_of_ne hne.symm (a : Bool) (singleQuitAct j)).trans
                  (by simp [singleQuitAct]; rfl)
            rw [hact]
            dsimp only [w]
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith [hNoJoin, hk0]
      rw [average_stream_eq_cumStage_div, div_le_iff₀ hnpos]
      unfold centeredCum at hcum
      have hepsN : 0 ≤ ε * (n : ℝ) := mul_nonneg (le_of_lt hε) (le_of_lt hnpos)
      have hmul : (w i + ε) * (n : ℝ) = (n : ℝ) * w i + ε * (n : ℝ) := by ring
      linarith
    · -- Deviator pB: faces pA playing false at [] and δ at every nonempty history!
      let zδ : ℝ := w i + 2 * (B + 1) * δ
      have hw_abs : |w i| ≤ B := abs_absorbingPayoff_le_payoffBound G (some (singleQuitAct i)) i
      let Φ : ℕ → History (@quittingAction I) → ℝ := fun _ h =>
        if h.isEmpty then Ctot else 2 * (B + 1) / δ
      have hpot := centeredCum_le_of_step_potential hAbs σ i zδ Φ
        (fun h => by
          dsimp only [Φ, Ctot]
          split_ifs <;> positivity)
        (fun k h a => by
          by_cases hnil : h.isEmpty
          · have hh : h = [] := List.isEmpty_iff.mp hnil
            subst hh
            have hcond0 : Game.condJointLaw σ i [] none a =
                FinDist.pure (qJoint (Function.update (singleQuitAct i) i (a : Bool))) := by
              have hEq : Game.condJointLaw σ i [] none a =
                  FinDist.productD (soloRow rowNil i a) := rfl
              rw [hEq]
              dsimp only [rowNil]
              rw [soloRow_pureQuittingRow, productD_pureQuittingRow]
            rw [hcond0, FinDist.expect_pure]
            dsimp only [Φ]
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases ha : (a : Bool) with
            | false =>
              have hupd : Function.update (singleQuitAct i) i false = fun _ => false := by
                funext j
                rcases hUniv j with rfl | rfl
                · simp [hne, singleQuitAct]
                · simp
              rw [hupd, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hno : ¬ ∃ j : I, (qJoint (fun _ => false) j : Bool) = true := by simp [qJoint]
              have hst1 : stayProb Q.toStochasticGame none (qJoint (fun _ => false)) = 1 := by
                have := stayProb_add_exitProb G none (qJoint (fun _ => false))
                rw [quitting_exitProb_none] at this
                simp [hno] at this
                linarith
              simp only [hno, ↓reduceIte, zero_mul, sub_zero, mul_zero, add_zero, hst1, one_mul]
              have hc_abs : |(Q.continuation i : ℝ)| ≤ B := by
                have h := G.abs_payoff_le_payoffBound i none (qJoint (fun _ => false))
                rw [quitting_stagePayoff_none, ite_eq_right hno] at h
                exact h
              dsimp only [zδ, Ctot]
              have hδB : 0 ≤ 2 * (B + 1) * δ := by positivity
              linarith [(abs_le.mp hc_abs).2, (abs_le.mp hw_abs).1, hδB]
            | true =>
              have hupd : Function.update (singleQuitAct i) i true = singleQuitAct i := by
                funext j; by_cases hj : j = i <;> simp [hj, singleQuitAct]
              rw [hupd, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hq : ∃ j : I, (qJoint (singleQuitAct i) j : Bool) = true :=
                ⟨i, by simp [qJoint, singleQuitAct]; rfl⟩
              have hst0 : stayProb Q.toStochasticGame none (qJoint (singleQuitAct i)) = 0 := by
                have := stayProb_add_exitProb G none (qJoint (singleQuitAct i))
                rw [quitting_exitProb_none] at this
                simp [hq] at this
                linarith
              simp only [hq, ↓reduceIte, one_mul, hst0, zero_mul, add_zero]
              have hfn : (fun j : I => (qJoint (singleQuitAct i) j : Bool)) =
                  singleQuitAct i := rfl
              rw [hfn]
              have hle : w i - zδ ≤ 0 := by dsimp [zδ]; nlinarith [hB_nn, hδ_pos]
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hCnn : 0 ≤ Ctot := by dsimp [Ctot]; positivity
              nlinarith
          · -- h is nonempty: opponent pA plays δ via rowCons
            have hcond_eq : Game.condJointLaw σ i h none a =
                FinDist.productD (soloRow rowCons i a) := by
              unfold Game.condJointLaw soloRow
              congr 1
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, σ, show h ≠ [] from mt List.isEmpty_iff.mpr hnil]
            have hupd_pA : ∀ bA : Bool,
                Function.update (soloRow rowCons i a) pA
                  (@FinDist.pure _ _ (fun x y => Classical.propDecidable (x = y))
                    (bA : quittingAction none pA)) =
                pureQuittingRow (fun j => if j = pA then bA else (a : Bool)) := by
              intro bA
              funext j
              rcases hUniv j with rfl | rfl
              · ext x
                simp only [Function.update_self, pureQuittingRow, ↓reduceIte]
                unfold FinDist.pure
                dsimp only
                by_cases hbx : (bA : quittingAction none j) = x <;> simp [hbx]
              · ext x
                simp only [Function.update_of_ne hne.symm, soloRow, Function.update_self,
                  pureQuittingRow, hne.symm, ↓reduceIte]
                unfold FinDist.pure
                dsimp only
                by_cases hax : a = x <;> simp [hax]
            have hexp_h : ∀ F : JointAction (@quittingAction I) none → ℝ,
                (Game.condJointLaw σ i h none a).expect F =
                  (1 - δ) * F (qJoint (fun j => if j = pA then false else (a : Bool))) +
                    δ * F (qJoint (fun j => if j = pA then true else (a : Bool))) := by
              intro F
              rw [hcond_eq]
              have hdis := FinDist.expect_productD_update (soloRow rowCons i a) pA
                (soloRow rowCons i a pA) F
              rw [Function.update_eq_self] at hdis
              rw [hdis]
              have hrc : soloRow rowCons i a pA = quittingMixedRow qCons hqCons pA := by
                unfold soloRow
                rw [Function.update_of_ne hne]
              rw [hrc, expect_quittingMixedRow_coord]
              simp only [qCons, ↓reduceIte]
              rw [hupd_pA false, hupd_pA true, productD_pureQuittingRow, productD_pureQuittingRow,
                FinDist.expect_pure, FinDist.expect_pure]
            rw [hexp_h]
            dsimp only [Φ]
            simp only [hnil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases ha : (a : Bool) with
            | false =>
              have hf1 : (fun j : I => if j = pA then false else false) = fun _ => false := by
                funext j; simp
              have hf2 : (fun j : I => if j = pA then true else false) = singleQuitAct pA := by
                funext j; by_cases hj : j = pA <;> simp [singleQuitAct, hj]
              rw [hf1, hf2, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hno : ¬ ∃ j : I, (qJoint (fun _ => false) j : Bool) = true := by simp [qJoint]
              have hqA : ∃ j : I, (qJoint (singleQuitAct pA) j : Bool) = true :=
                ⟨pA, by simp [qJoint, singleQuitAct]; rfl⟩
              have hst1 : stayProb Q.toStochasticGame none (qJoint (fun _ => false)) = 1 := by
                have := stayProb_add_exitProb G none (qJoint (fun _ => false))
                rw [quitting_exitProb_none] at this; simp [hno] at this; linarith
              have hst0 : stayProb Q.toStochasticGame none (qJoint (singleQuitAct pA)) = 0 := by
                have := stayProb_add_exitProb G none (qJoint (singleQuitAct pA))
                rw [quitting_exitProb_none] at this; simp [hqA] at this; linarith
              simp only [hno, ↓reduceIte, zero_mul, sub_zero, mul_zero, add_zero, hst1, one_mul,
                hqA, hst0]
              have hfn : (fun j : I => (qJoint (singleQuitAct pA) j : Bool)) =
                  singleQuitAct pA := rfl
              rw [hfn]
              have hc_abs : |(Q.continuation i : ℝ)| ≤ B := by
                have h := G.abs_payoff_le_payoffBound i none (qJoint (fun _ => false))
                rw [quitting_stagePayoff_none, ite_eq_right hno] at h
                exact h
              have hrA_le : (Q.payoff (singleQuitAct pA) i : ℝ) - zδ ≤ 0 := by
                dsimp only [zδ, w]
                nlinarith [hPunish, hB_nn, hδ_pos]
              have hc_diff : (Q.continuation i : ℝ) - zδ ≤ 2 * (B + 1) := by
                dsimp only [zδ]
                have hδB : 0 ≤ 2 * (B + 1) * δ := by positivity
                linarith [(abs_le.mp hc_abs).2, (abs_le.mp hw_abs).1, hδB]
              have h1δ : 0 ≤ 1 - δ := by linarith
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hcancel : (1 - δ) * (2 * (B + 1) / δ) = 2 * (B + 1) / δ - 2 * (B + 1) := by
                have hδne : δ ≠ 0 := ne_of_gt hδ_pos
                field_simp [hδne]
              have hterm1 : (1 - δ) * (((Q.continuation i : ℝ) - zδ) + 2 * (B + 1) / δ) ≤
                  2 * (B + 1) / δ := by
                have hm := mul_le_mul_of_nonneg_left hc_diff h1δ
                have hle1 : (1 - δ) * (2 * (B + 1)) ≤ 2 * (B + 1) := by nlinarith [hB_nn, hδ_pos]
                linarith [hm, hle1, hcancel]
              have hterm2 : δ * (((Q.payoff (singleQuitAct pA) i : ℝ) - zδ) +
                  (k : ℝ) * ((Q.payoff (singleQuitAct pA) i : ℝ) - zδ)) ≤ 0 := by
                have hsum_nonpos : ((Q.payoff (singleQuitAct pA) i : ℝ) - zδ) +
                    (k : ℝ) * ((Q.payoff (singleQuitAct pA) i : ℝ) - zδ) ≤ 0 := by
                  nlinarith [hrA_le, hk0]
                exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ_pos) hsum_nonpos
              linarith
            | true =>
              have hf1 : (fun j : I => if j = pA then false else true) = singleQuitAct i := by
                funext j
                rcases hUniv j with rfl | rfl
                · simp [singleQuitAct, hne]
                · simp [singleQuitAct, hne.symm]
              have hf2 : (fun j : I => if j = pA then true else true) = fun _ => true := by
                funext j; simp
              rw [hf1, hf2, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hqi : ∃ j : I, (qJoint (singleQuitAct i) j : Bool) = true :=
                ⟨i, by simp [qJoint, singleQuitAct]; rfl⟩
              have hqall : ∃ j : I, (qJoint (fun _ => true) j : Bool) = true := ⟨i, rfl⟩
              have hst0a : stayProb Q.toStochasticGame none (qJoint (singleQuitAct i)) = 0 := by
                have := stayProb_add_exitProb G none (qJoint (singleQuitAct i))
                rw [quitting_exitProb_none] at this; simp [hqi] at this; linarith
              have hst0b : stayProb Q.toStochasticGame none (qJoint (fun _ => true)) = 0 := by
                have := stayProb_add_exitProb G none (qJoint (fun _ => true))
                rw [quitting_exitProb_none] at this; simp [hqall] at this; linarith
              simp only [hqi, ↓reduceIte, one_mul, hst0a, zero_mul, add_zero, hqall, hst0b]
              have hfn1 : (fun j : I => (qJoint (singleQuitAct i) j : Bool)) =
                  singleQuitAct i := rfl
              have hfn2 : (fun j : I => (qJoint (fun _ => true) j : Bool)) =
                  fun _ => true := rfl
              rw [hfn1, hfn2]
              have hr12_abs : |(Q.payoff (fun _ => true) i : ℝ)| ≤ B :=
                abs_absorbingPayoff_le_payoffBound G (some (fun _ => true)) i
              have hcomb : (1 - δ) * (w i - zδ) + δ * ((Q.payoff (fun _ => true) i : ℝ) - zδ) ≤
                  0 := by
                have hdiff : (Q.payoff (fun _ => true) i : ℝ) - w i ≤ 2 * (B + 1) := by
                  linarith [(abs_le.mp hr12_abs).2, (abs_le.mp hw_abs).1]
                have hid : (1 - δ) * (w i - zδ) + δ * ((Q.payoff (fun _ => true) i : ℝ) - zδ) =
                    δ * ((Q.payoff (fun _ => true) i : ℝ) - w i) - 2 * (B + 1) * δ := by
                  dsimp only [zδ]; ring
                rw [hid]
                have hm := mul_le_mul_of_nonneg_left hdiff (le_of_lt hδ_pos)
                linarith
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have htotal :
                  (1 - δ) * ((w i - zδ) + (k : ℝ) * (w i - zδ)) +
                    δ * (((Q.payoff (fun _ => true) i : ℝ) - zδ) +
                      (k : ℝ) * ((Q.payoff (fun _ => true) i : ℝ) - zδ)) =
                  (1 + (k : ℝ)) * ((1 - δ) * (w i - zδ) +
                    δ * ((Q.payoff (fun _ => true) i : ℝ) - zδ)) := by ring
              change (1 - δ) * ((w i - zδ) + (k : ℝ) * (w i - zδ)) +
                δ * (((Q.payoff (fun _ => true) i : ℝ) - zδ) +
                  (k : ℝ) * ((Q.payoff (fun _ => true) i : ℝ) - zδ)) ≤ 2 * (B + 1) / δ
              rw [htotal]
              have hnonpos : (1 + (k : ℝ)) * ((1 - δ) * (w i - zδ) +
                  δ * ((Q.payoff (fun _ => true) i : ℝ) - zδ)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) hcomb
              have hposR : 0 ≤ 2 * (B + 1) / δ := by positivity
              linarith)
        τ n []
      dsimp only [Φ] at hpot
      simp only [List.isEmpty_nil, ↓reduceIte] at hpot
      rw [average_stream_eq_cumStage_div, div_le_iff₀ hnpos]
      unfold centeredCum at hpot
      have hzδ_le : zδ ≤ w i + ε / 2 := by
        dsimp only [zδ]
        have hδ_le : δ ≤ ε / (4 * (B + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 * (B + 1))
        have hden : 4 * (B + 1) ≠ 0 := by linarith
        have hsimp : 2 * (B + 1) * (ε / (4 * (B + 1))) = ε / 2 := by
          field_simp [hden]; ring
        linarith
      have hC_le : Ctot ≤ (ε / 2) * (n : ℝ) := by
        have h := (div_le_iff₀ hnpos).mp (hN n hn)
        linarith
      have hmul_z : (n : ℝ) * zδ ≤ (n : ℝ) * (w i + ε / 2) :=
        mul_le_mul_of_nonneg_left hzδ_le (le_of_lt hnpos)
      linarith

/-- **Complete 2-Player Quitting Game Uniform-Equilibrium Theorem:**
Every finite quitting game `Q : QuittingGame I` with `Fintype.card I ≤ 2` admits a uniform
equilibrium payoff vector `v : QuittingState I → I → ℝ` in `Q.toStochasticGame`. -/
theorem exists_uniform_equilibrium_quitting_card_le_two
    (Q : QuittingGame I) (hCard : Fintype.card I ≤ 2) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v := by
  by_cases hle1 : Fintype.card I ≤ 1
  · exact exists_uniform_equilibrium_absorbing_card_le_one Q.toStochasticGame none
      (quittingGame_isAbsorbingGame Q) hle1
  · have h2 : Fintype.card I = 2 := by omega
    have hfin2 : Fintype.card (Fin 2) = Fintype.card I := by simp [h2]
    let e : Fin 2 ≃ I := Fintype.equivOfCardEq hfin2
    let p1 : I := e 0
    let p2 : I := e 1
    have hne : p1 ≠ p2 := fun h => by
      have := e.injective h
      omega
    have hUniv : ∀ i : I, i = p1 ∨ i = p2 := by
      intro i
      have h := e.apply_symm_apply i
      rcases Fin.exists_fin_two.mp ⟨e.symm i, rfl⟩ with h0 | h1
      · left; rw [← h, h0]
      · right; rw [← h, h1]
    by_cases hCase1 : Q.payoff (singleQuitAct p1) p1 ≤ Q.continuation p1 ∧
        Q.payoff (singleQuitAct p2) p2 ≤ Q.continuation p2
    · refine ⟨_, quitting_allContinue_isUniformEquilibrium Q fun i => ?_⟩
      rcases hUniv i with rfl | rfl
      · exact hCase1.1
      · exact hCase1.2
    by_cases hCase2a : (Q.continuation p1 : ℝ) ≤ (Q.payoff (singleQuitAct p1) p1 : ℝ) ∧
        (Q.payoff (fun _ => true) p2 : ℝ) ≤ (Q.payoff (singleQuitAct p1) p2 : ℝ)
    · exact ⟨_, twoPlayer_singleQuit_isUniformEquilibrium Q hne hUniv hCase2a.1 hCase2a.2⟩
    by_cases hCase2b : (Q.continuation p2 : ℝ) ≤ (Q.payoff (singleQuitAct p2) p2 : ℝ) ∧
        (Q.payoff (fun _ => true) p1 : ℝ) ≤ (Q.payoff (singleQuitAct p2) p1 : ℝ)
    · have hUnivSwap : ∀ i : I, i = p2 ∨ i = p1 := fun i => (hUniv i).symm
      exact ⟨_, twoPlayer_singleQuit_isUniformEquilibrium Q hne.symm hUnivSwap
        hCase2b.1 hCase2b.2⟩
    by_cases hCase2c : Q.payoff (singleQuitAct p2) p1 ≤ Q.payoff (fun _ => true) p1 ∧
        Q.payoff (singleQuitAct p1) p2 ≤ Q.payoff (fun _ => true) p2
    · refine ⟨_, quitting_multiQuit_isUniformEquilibrium Q (fun _ => true)
        ⟨p1, p2, hne, rfl, rfl⟩ fun i a => ?_⟩
      cases a with
      | true =>
        have hupd : Function.update (fun _ : I => true) i true = fun _ => true := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [hupd]
      | false =>
        rcases hUniv i with rfl | rfl
        · have hupd : Function.update (fun _ : I => true) p1 false = singleQuitAct p2 := by
            funext j
            rcases hUniv j with rfl | rfl
            · simp [singleQuitAct, hne]
            · simp [singleQuitAct, hne.symm]
          rw [hupd]
          exact hCase2c.1
        · have hupd : Function.update (fun _ : I => true) p2 false = singleQuitAct p1 := by
            funext j
            rcases hUniv j with rfl | rfl
            · simp [singleQuitAct, hne]
            · simp [singleQuitAct, hne.symm]
          rw [hupd]
          exact hCase2c.2
    have hNot1 : (Q.continuation p1 : ℝ) < (Q.payoff (singleQuitAct p1) p1 : ℝ) ∨
        (Q.continuation p2 : ℝ) < (Q.payoff (singleQuitAct p2) p2 : ℝ) := by
      by_contra h
      push Not at h
      exact hCase1 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hNot2c : (Q.payoff (fun _ => true) p1 : ℝ) < (Q.payoff (singleQuitAct p2) p1 : ℝ) ∨
        (Q.payoff (fun _ => true) p2 : ℝ) < (Q.payoff (singleQuitAct p1) p2 : ℝ) := by
      by_contra h
      push Not at h
      exact hCase2c ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases hNot1 with h1_gt | h2_gt
    · have hr12_gt : (Q.payoff (singleQuitAct p1) p2 : ℝ) <
          (Q.payoff (fun _ => true) p2 : ℝ) := by
        by_contra hle
        push Not at hle
        exact hCase2a ⟨le_of_lt h1_gt, hle⟩
      have hr2_gt : (Q.payoff (fun _ => true) p1 : ℝ) <
          (Q.payoff (singleQuitAct p2) p1 : ℝ) := by
        rcases hNot2c with h | h
        · exact h
        · linarith
      rcases le_or_gt (Q.payoff (singleQuitAct p1) p2 : ℝ)
          (Q.payoff (singleQuitAct p2) p2 : ℝ) with h_le | h_gt
      · exact ⟨_, twoPlayer_stageZeroThreat_isUniformEquilibrium Q hne hUniv
          (le_of_lt hr2_gt) h_le⟩
      · let pStar : ℝ :=
          ((Q.payoff (singleQuitAct p1) p2 : ℝ) - (Q.payoff (singleQuitAct p2) p2 : ℝ)) /
            ((Q.payoff (fun _ => true) p2 : ℝ) - (Q.payoff (singleQuitAct p2) p2 : ℝ))
        have hden : 0 < (Q.payoff (fun _ => true) p2 : ℝ) -
            (Q.payoff (singleQuitAct p2) p2 : ℝ) := by linarith
        have hp0 : 0 < pStar := div_pos (by linarith) hden
        have hp1 : pStar < 1 := (div_lt_one hden).mpr (by linarith)
        refine ⟨_, quitting_singleMixer_isUniformEquilibrium Q p1 hp0 hp1 (le_of_lt h1_gt) ?_⟩
        intro j hj
        rcases hUniv j with hjp1 | rfl
        · exact absurd hjp1 hj
        · have hpair : pairQuitAct p1 p2 = fun _ => true := by
            funext k
            rcases hUniv k with rfl | rfl <;> simp [pairQuitAct]
          rw [hpair]
          have hden_ne : (Q.payoff (fun _ => true) p2 : ℝ) -
              (Q.payoff (singleQuitAct p2) p2 : ℝ) ≠ 0 := ne_of_gt hden
          have heq : (1 - pStar) * (Q.payoff (singleQuitAct p2) p2 : ℝ) +
              pStar * (Q.payoff (fun _ => true) p2 : ℝ) =
              (Q.payoff (singleQuitAct p1) p2 : ℝ) := by
            dsimp only [pStar]
            field_simp [hden_ne]
            ring
          linarith
    · have hUnivSwap : ∀ i : I, i = p2 ∨ i = p1 := fun i => (hUniv i).symm
      have hr12_gt : (Q.payoff (singleQuitAct p2) p1 : ℝ) <
          (Q.payoff (fun _ => true) p1 : ℝ) := by
        by_contra hle
        push Not at hle
        exact hCase2b ⟨le_of_lt h2_gt, hle⟩
      have hr1_gt : (Q.payoff (fun _ => true) p2 : ℝ) <
          (Q.payoff (singleQuitAct p1) p2 : ℝ) := by
        rcases hNot2c with h | h
        · linarith
        · exact h
      rcases le_or_gt (Q.payoff (singleQuitAct p2) p1 : ℝ)
          (Q.payoff (singleQuitAct p1) p1 : ℝ) with h_le | h_gt
      · exact ⟨_, twoPlayer_stageZeroThreat_isUniformEquilibrium Q hne.symm hUnivSwap
          (le_of_lt hr1_gt) h_le⟩
      · let pStar : ℝ :=
          ((Q.payoff (singleQuitAct p2) p1 : ℝ) - (Q.payoff (singleQuitAct p1) p1 : ℝ)) /
            ((Q.payoff (fun _ => true) p1 : ℝ) - (Q.payoff (singleQuitAct p1) p1 : ℝ))
        have hden : 0 < (Q.payoff (fun _ => true) p1 : ℝ) -
            (Q.payoff (singleQuitAct p1) p1 : ℝ) := by linarith
        have hp0 : 0 < pStar := div_pos (by linarith) hden
        have hp1 : pStar < 1 := (div_lt_one hden).mpr (by linarith)
        refine ⟨_, quitting_singleMixer_isUniformEquilibrium Q p2 hp0 hp1 (le_of_lt h2_gt) ?_⟩
        intro j hj
        rcases hUniv j with rfl | hjp2
        · have hpair : pairQuitAct p2 p1 = fun _ => true := by
            funext k
            rcases hUniv k with rfl | rfl <;> simp [pairQuitAct]
          rw [hpair]
          have hden_ne : (Q.payoff (fun _ => true) p1 : ℝ) -
              (Q.payoff (singleQuitAct p1) p1 : ℝ) ≠ 0 := ne_of_gt hden
          have heq : (1 - pStar) * (Q.payoff (singleQuitAct p1) p1 : ℝ) +
              pStar * (Q.payoff (fun _ => true) p1 : ℝ) =
              (Q.payoff (singleQuitAct p2) p1 : ℝ) := by
            dsimp only [pStar]
            field_simp [hden_ne]
            ring
          linarith
        · exact absurd hjp2 hj

end TwoPlayerQuitting

/-! ## 4. Sanity Check Against UNIFORM's 4-Player Solan--Vieille (2002/2003) Witness -/

section SafeSwitches

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- An opponent row bounding both kinds of replies gives a restartable punishment. -/
theorem hasPunishment_of_stationary_cap
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (y : MixedRow A s₀) (i : I) {z : ℝ} (hz : |z| ≤ G.payoffBound)
    (hr : bestSoloReceiptLe G s₀ y i z)
    (hg : ∀ a, soloHazard G s₀ y i a = 0 → soloLiveMean G s₀ y i a ≤ z) :
    HasPunishment G s₀ i z := by
  obtain ⟨C, hC, hdev⟩ := exists_slack_of_bestSoloReceiptLe hAbs y i hz hr hg
  intro η hη
  refine ⟨stationaryProfile s₀ y, C, hC, fun τ n => ?_⟩
  cases n with
  | zero => simpa using hC
  | succ n =>
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := hdev τ (Nat.succ_pos n)
    rw [average_stream_eq_cumStage_div, div_le_iff₀ hn, add_mul,
      div_mul_cancel₀ _ hn.ne'] at h
    unfold centeredCum
    linarith [mul_pos hn hη]

/-- A three-player L-shaped quitting subgame. Players 0 and 1 each have two actions.
At the prescribed row neither can cause absorption alone. Against the other player's
switch, staying pays at most the prescribed mean and switching causes absorption at
a weakly worse receipt. Player 2's safe replies and exit receipts are capped at the
prescribed row. This allows either switch to be profitable in live play, and imposes
no lower bound on the external payoff to player 2 at the missing corner. -/
theorem threePlayer_lShape_isUniformEquilibrium
    {B : S → Fin 3 → Type} [∀ s i, Fintype (B s i)] [∀ s i, Nonempty (B s i)]
    {G : Game B} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow B s₀) (hs : IsSafeProduct G s₀ x)
    (stay switch : ∀ i, B s₀ i)
    (hbin : ∀ i, i ≠ 2 → ∀ a : B s₀ i, a = stay i ∨ a = switch i)
    (hsafe : ∀ i, i ≠ 2 → ∀ a, soloHazard G s₀ x i a = 0)
    (hcorner : ∀ i, i ≠ 2 →
      let j := Equiv.swap (0 : Fin 3) 1 i
      let y := soloRow x j (switch j)
      soloHazard G s₀ y i (stay i) = 0 ∧
      soloLiveMean G s₀ y i (stay i) ≤ liveMean G s₀ x i ∧
      0 < soloHazard G s₀ y i (switch i) ∧
      soloScore G s₀ y i (switch i) (liveMean G s₀ x i) ≤ 0)
    (hr : bestSoloReceiptLe G s₀ x 2 (liveMean G s₀ x 2))
    (hg : ∀ a, soloHazard G s₀ x 2 a = 0 → soloLiveMean G s₀ x 2 a ≤ liveMean G s₀ x 2) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ (liveMean G s₀ x)) := by
  refine isUniformEquilibrium_of_safe_play hAbs x hs (liveMean G s₀ x) ?_ (fun _ => le_rfl) ?_
  · intro i
    by_cases hi : i = 2
    · subst i; exact hr
    intro a ha
    exact absurd (hsafe i hi a) ha.ne'
  · intro i
    have hb := abs_liveMean_le_payoffBound G s₀ x i
    by_cases hi : i = 2
    · subst i; exact hasPunishment_of_stationary_cap hAbs x 2 hb hr hg
    let j := Equiv.swap (0 : Fin 3) 1 i
    obtain ⟨h0, h1, h2, h3⟩ := hcorner i hi
    refine hasPunishment_of_stationary_cap hAbs (soloRow x j (switch j)) i hb ?_ ?_
    · intro a ha
      rcases hbin i hi a with rfl | rfl
      · exact absurd h0 ha.ne'
      · exact h3
    · intro a ha
      rcases hbin i hi a with rfl | rfl
      · exact h1
      · exact absurd ha h2.ne'

end SafeSwitches

section SolanVieilleSanity

open SolanVieille2002

/-- `SolanVieille2002.solanVieille2002` satisfies `IsAbsorbingGame` at active state `none`. -/
theorem solanVieille2002_isAbsorbingGame :
    IsAbsorbingGame solanVieille2002 none :=
  quittingGame_isAbsorbingGame solanVieilleQuittingGame

/-- Extended statewise target payoff vector for the Solan--Vieille `(1/4, 1/4)` period-2 witness:
`(181/175, 244/175, 172/175, 228/175)` at `none` and constant terminal payoffs on `some b`. -/
def svTargetPayoff : QuittingState Player → Player → ℝ :=
  extendPayoff solanVieille2002 none
    (fun i => (value0 rawPayoff phase0 phase1 i : ℝ))

/-- Phase-parity invariance of `solanVieille2002.stage` under `periodTwoProfile`. -/
lemma sv_stage_phase_invariant (i : Player) (t : ℕ)
    {h₁ h₂ : History (@quittingAction Player)} (hlen : h₁.length % 2 = h₂.length % 2)
    (s : QuittingState Player) :
    solanVieille2002.stage periodTwoProfile i t h₁ s =
      solanVieille2002.stage periodTwoProfile i t h₂ s := by
  induction t generalizing h₁ h₂ s with
  | zero =>
    unfold Game.stage
    rw [periodTwoProfile_jointLaw_phase_invariant hlen s]
  | succ _ ih =>
    rw [Game.stage_succ, Game.stage_succ, periodTwoProfile_jointLaw_phase_invariant hlen s]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    have hlen' : (⟨s, a⟩ :: h₁).length % 2 = (⟨s, a⟩ :: h₂).length % 2 := by
      simp only [List.length_cons]
      omega
    exact ih hlen' s'

/-- Exact stage-0 active expectations under `SolanVieille2002.periodTwoProfile`. -/
lemma sv_stage_zero_even_odd (i : Player) {h : History (@quittingAction Player)} :
    (h.length % 2 = 0 →
      solanVieille2002.stage periodTwoProfile i 0 h none =
        (stageReward rawPayoff phase0 i : ℝ)) ∧
    (h.length % 2 = 1 →
      solanVieille2002.stage periodTwoProfile i 0 h none =
        (stageReward rawPayoff phase1 i : ℝ)) := by
  have hexp : ∀ {h' : History (@quittingAction Player)},
      solanVieille2002.stage periodTwoProfile i 0 h' none =
        (stageReward rawPayoff (if h'.length % 2 = 0 then phase0 else phase1) i : ℝ) := by
    intro h'
    unfold Game.stage
    let qPhase := if h'.length % 2 = 0 then phase0 else phase1
    have hpmf : ∀ b : JointAction (@quittingAction Player) none,
        (jointLaw periodTwoProfile h' none).pmf b =
          (weight qPhase (maskEquiv (fun j => b j)) : ℝ) := by
      intro b
      unfold jointLaw FinDist.productD weight
      dsimp only
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbit : ((maskEquiv (fun k => b k)).val / 2 ^ j.val) % 2 = 1 ↔ b j = true := by
        have hinv : maskBit (maskEquiv (fun k => b k)) j = b j :=
          congrFun (maskEquiv.left_inv (fun k => b k)) j
        rw [← maskBit_eq_true_iff, hinv]; rfl
      rw [periodTwoProfile_eq_quittingPeriodTwoProfile]
      unfold quittingPeriodTwoProfile quittingPeriodTwoStrategy quittingPhaseDist boolFinDist
      dsimp only [qPhase]
      by_cases hlen : h'.length % 2 = 0 <;> by_cases hbj : (b j : Bool) = true <;>
        simp [quittingAction, hlen, hbj, hbit]
    unfold FinDist.expect
    have hsum :
        (∑ b : JointAction (@quittingAction Player) none,
          (jointLaw periodTwoProfile h' none).pmf b *
            (solanVieille2002.stageGame none).payoff i b) =
        ∑ b : Player → Bool,
          (weight qPhase (maskEquiv b) : ℝ) *
            (if maskEquiv b = 0 then 0 else (rawPayoff (maskEquiv b) i : ℝ)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hpmf b]
      change _ * (solanVieilleQuittingGame.toStochasticGame.stageGame none).payoff i b = _
      rw [quitting_stagePayoff_none]
      congr 1
      by_cases h0 : maskEquiv (fun j => b j) = 0
      · have hall := (maskEquiv_eq_zero_iff (fun j => b j)).mp h0
        have hno : ¬ ∃ j : Player, (b j : Bool) = true := by
          rintro ⟨j, hj⟩; rw [hall j] at hj; exact Bool.false_ne_true hj
        simp [h0, hno, solanVieilleQuittingGame]
      · have hq : ∃ j : Player, (b j : Bool) = true := by
          by_contra hno
          apply h0
          apply (maskEquiv_eq_zero_iff _).mpr
          intro j
          cases hbj : (b j : Bool)
          · rfl
          · exact absurd ⟨j, hbj⟩ hno
        simp only [h0, ↓reduceIte, hq]
        rfl
    rw [hsum, Equiv.sum_comp maskEquiv (fun m =>
      (weight qPhase m : ℝ) * (if m = 0 then 0 else (rawPayoff m i : ℝ)))]
    unfold stageReward
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [qPhase]
    split_ifs <;> push_cast <;> ring
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · simpa [he] using hexp (h' := h)
  · have hne : h.length % 2 ≠ 0 := by omega
    simpa [hne] using hexp (h' := h)

/-- One-step active recurrence under `SolanVieille2002.periodTwoProfile` (`survival = 9/16`). -/
lemma sv_stage_succ_even_odd (i : Player) (t : ℕ) {h : History (@quittingAction Player)}
    (stDummy : Σ s, JointAction (@quittingAction Player) s) :
    solanVieille2002.stage periodTwoProfile i (t + 1) h none =
      (stageReward rawPayoff (if h.length % 2 = 0 then phase0 else phase1) i : ℝ) +
        (9 / 16 : ℝ) * solanVieille2002.stage periodTwoProfile i t (stDummy :: h) none := by
  rw [stage_succ_live_eq solanVieille2002_isAbsorbingGame]
  have hcongr : ∀ a : JointAction (@quittingAction Player) none,
      exitReward solanVieille2002 none i a +
        stayProb solanVieille2002 none a *
          solanVieille2002.stage periodTwoProfile i t (⟨none, a⟩ :: h) none =
      (solanVieille2002.stageGame none).payoff i a +
        stayProb solanVieille2002 none a *
          solanVieille2002.stage periodTwoProfile i t (stDummy :: h) none := by
    intro a
    rw [sv_stage_phase_invariant i t (h₁ := ⟨none, a⟩ :: h) (h₂ := stDummy :: h) rfl none]
    congr 1
    change exitReward solanVieilleQuittingGame.toStochasticGame none i a =
      (solanVieilleQuittingGame.toStochasticGame.stageGame none).payoff i a
    rw [quitting_exitReward_none, quitting_stagePayoff_none]
    by_cases hq : ∃ j : Player, (a j : Bool) = true
    · simp [hq]
    · simp [hq, solanVieilleQuittingGame]
  rw [FinDist.expect_congr _ hcongr, FinDist.expect_add]
  simp_rw [mul_comm (stayProb solanVieille2002 none _)]
  rw [FinDist.expect_mul_const]
  have hfirst : (jointLaw periodTwoProfile h none).expect
      ((solanVieille2002.stageGame none).payoff i) =
      (stageReward rawPayoff (if h.length % 2 = 0 then phase0 else phase1) i : ℝ) := by
    change solanVieille2002.stage periodTwoProfile i 0 h none = _
    by_cases he : h.length % 2 = 0
    · simpa [he] using (sv_stage_zero_even_odd i (h := h)).1 he
    · have ho : h.length % 2 = 1 := by omega
      simpa [he] using (sv_stage_zero_even_odd i (h := h)).2 ho
  have hsurv : (jointLaw periodTwoProfile h none).expect (stayProb solanVieille2002 none) =
      (9 / 16 : ℝ) := by
    unfold FinDist.expect
    have hsingle :
        ∑ a : JointAction (@quittingAction Player) none,
          (jointLaw periodTwoProfile h none).pmf a * stayProb solanVieille2002 none a =
        (jointLaw periodTwoProfile h none).pmf (qJoint (fun _ => false)) * 1 := by
      rw [Finset.sum_eq_single (qJoint (fun _ => false))]
      · congr 1
        have hst := stayProb_add_exitProb solanVieilleQuittingGame.toStochasticGame none
          (qJoint (fun _ => false))
        rw [quitting_exitProb_none] at hst
        simpa [solanVieille2002, qJoint] using hst
      · intro a _ ha
        have hq : ∃ j : Player, (a j : Bool) = true := by
          by_contra hno
          apply ha
          funext j
          cases haj : (a j : Bool)
          · rfl
          · exact absurd ⟨j, haj⟩ hno
        have hst := stayProb_add_exitProb solanVieilleQuittingGame.toStochasticGame none a
        rw [quitting_exitProb_none] at hst
        have hst0 : stayProb solanVieille2002 none a = 0 := by
          simpa [solanVieille2002, hq] using hst
        rw [hst0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsingle, mul_one]
    unfold jointLaw FinDist.productD
    dsimp only
    rw [Fin.prod_univ_four, periodTwoProfile_eq_quittingPeriodTwoProfile]
    unfold quittingPeriodTwoProfile quittingPeriodTwoStrategy quittingPhaseDist boolFinDist
    by_cases he : h.length % 2 = 0 <;> simp [he, qJoint, phase0, phase1] <;> norm_num
  rw [hfirst, hsurv, mul_comm _ (9 / 16 : ℝ)]

/-- **Sanity Check Theorem (`SolanVieille2002` Period-2 Discounted `Delivers`):**
For every `ε > 128 / 6475`, there exists `l₀ ∈ (0, 1)` such that for all `0 < l ≤ l₀`,
`SolanVieille2002.periodTwoProfile` satisfies `solanVieille2002.Delivers (discounted · l)`
for `svTargetPayoff` across **all** 17 states `s : QuittingState Player` and against **all**
arbitrary history-dependent behavioral deviations. -/
theorem solanVieille2002_delivers_discounted_of_gt_regret
    {ε : ℝ} (hε : (128 / 6475 : ℝ) < ε) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        solanVieille2002.Delivers (fun x => discounted x l)
          svTargetPayoff ε periodTwoProfile := by
  let gap : ℝ := ε - 128 / 6475
  have hgap : 0 < gap := sub_pos.mpr hε
  let l₀ : ℝ := min (1 / 2) (gap / 64)
  have hl0_pos : 0 < l₀ := lt_min (by norm_num) (div_pos hgap (by norm_num))
  have hl0_lt : l₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨l₀, hl0_pos, hl0_lt, fun l hl0 hlle => ?_⟩
  have hl1 : l < 1 := lt_of_le_of_lt hlle hl0_lt
  rw [Game.delivers_iff]
  intro s i
  cases s with
  | some b =>
    have hsne : (some b : QuittingState Player) ≠ none := by simp
    have hbase := discounted_stream_eq_absorbingPayoff_of_ne solanVieille2002_isAbsorbingGame
      hsne periodTwoProfile i hl0 hl1
    simp only [svTargetPayoff, extendPayoff, hsne, ↓reduceIte]
    constructor
    · rw [hbase, sub_self, abs_zero]
      linarith
    · intro τ
      have hdev := discounted_stream_eq_absorbingPayoff_of_ne solanVieille2002_isAbsorbingGame
        hsne (Function.update periodTwoProfile i τ) i hl0 hl1
      rw [hdev, hbase]
      linarith
  | none =>
    let st0 : Σ s, JointAction (@quittingAction Player) s := ⟨none, qJoint (fun _ => false)⟩
    let str0 : ℕ → ℝ := fun t => solanVieille2002.stage periodTwoProfile i t [] none
    let str1 : ℕ → ℝ := fun t => solanVieille2002.stage periodTwoProfile i t [st0] none
    have hb0 : ∀ t, |str0 t| ≤ solanVieille2002.payoffBound :=
      fun t => solanVieille2002.abs_stage_le_payoffBound periodTwoProfile i t [] none
    have hb1 : ∀ t, |str1 t| ≤ solanVieille2002.payoffBound :=
      fun t => solanVieille2002.abs_stage_le_payoffBound periodTwoProfile i t [st0] none
    let c0 : ℝ := (stageReward rawPayoff phase0 i : ℝ)
    let c1 : ℝ := (stageReward rawPayoff phase1 i : ℝ)
    have hstep0 : discounted str0 l =
        l * c0 + (1 - l) * (c0 + (9 / 16 : ℝ) * discounted str1 l) := by
      have hs := StochasticBellman.discounted_eq_one_step hb0 hl0 (le_of_lt hl1)
      have hz : str0 0 = c0 := (sv_stage_zero_even_odd i (h := [])).1 rfl
      have hfn : (fun t => str0 (t + 1)) = fun t => c0 + (9 / 16 : ℝ) * str1 t :=
        funext fun t => by simpa [c0, str1] using sv_stage_succ_even_odd i t (h := []) st0
      have hsum1 : Summable (fun t : ℕ => l * (1 - l) ^ t * c0) :=
        discounted_summable (B := |c0|) (fun _ => le_rfl) hl0 hl1
      have hsum2 : Summable (fun t : ℕ => l * (1 - l) ^ t * ((9 / 16 : ℝ) * str1 t)) :=
        discounted_summable (B := (9 / 16 : ℝ) * solanVieille2002.payoffBound)
          (fun t => by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16)]
            exact mul_le_mul_of_nonneg_left (hb1 t) (by norm_num)) hl0 hl1
      have htail : discounted (fun t => str0 (t + 1)) l =
          c0 + (9 / 16 : ℝ) * discounted str1 l := by
        rw [hfn]
        unfold discounted
        have hsp : (fun t : ℕ => l * (1 - l) ^ t * (c0 + (9 / 16 : ℝ) * str1 t)) =
            fun t => l * (1 - l) ^ t * c0 + l * (1 - l) ^ t * ((9 / 16 : ℝ) * str1 t) := by
          funext t; ring
        rw [hsp, hsum1.tsum_add hsum2]
        change discounted (fun _ => c0) l + discounted (fun t => (9 / 16 : ℝ) * str1 t) l = _
        rw [discounted_const c0 l hl0 hl1, discounted_const_mul]
        rfl
      change discounted str0 l = _
      unfold tail at hs
      rw [hs, hz, htail]
    have hstep1 : discounted str1 l =
        l * c1 + (1 - l) * (c1 + (9 / 16 : ℝ) * discounted str0 l) := by
      have hs := StochasticBellman.discounted_eq_one_step hb1 hl0 (le_of_lt hl1)
      have hz : str1 0 = c1 := (sv_stage_zero_even_odd i (h := [st0])).2 rfl
      have hfn : (fun t => str1 (t + 1)) = fun t => c1 + (9 / 16 : ℝ) * str0 t :=
        funext fun t => by
          have hrec := sv_stage_succ_even_odd i t (h := [st0]) st0
          have hinv := sv_stage_phase_invariant i t (h₁ := [st0, st0]) (h₂ := []) (by simp) none
          rw [hinv] at hrec
          simpa [c1, str0] using hrec
      have hsum1 : Summable (fun t : ℕ => l * (1 - l) ^ t * c1) :=
        discounted_summable (B := |c1|) (fun _ => le_rfl) hl0 hl1
      have hsum2 : Summable (fun t : ℕ => l * (1 - l) ^ t * ((9 / 16 : ℝ) * str0 t)) :=
        discounted_summable (B := (9 / 16 : ℝ) * solanVieille2002.payoffBound)
          (fun t => by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16)]
            exact mul_le_mul_of_nonneg_left (hb0 t) (by norm_num)) hl0 hl1
      have htail : discounted (fun t => str1 (t + 1)) l =
          c1 + (9 / 16 : ℝ) * discounted str0 l := by
        rw [hfn]
        unfold discounted
        have hsp : (fun t : ℕ => l * (1 - l) ^ t * (c1 + (9 / 16 : ℝ) * str0 t)) =
            fun t => l * (1 - l) ^ t * c1 + l * (1 - l) ^ t * ((9 / 16 : ℝ) * str0 t) := by
          funext t; ring
        rw [hsp, hsum1.tsum_add hsum2]
        change discounted (fun _ => c1) l + discounted (fun t => (9 / 16 : ℝ) * str0 t) l = _
        rw [discounted_const c1 l hl0 hl1, discounted_const_mul]
        rfl
      change discounted str1 l = _
      rw [hs, hz]
      exact congrArg (fun z => l * c1 + (1 - l) * z) htail
    have hv0_eq : (value0 rawPayoff phase0 phase1 i : ℝ) =
        (c0 + (9 / 16 : ℝ) * c1) / (175 / 256 : ℝ) := by
      unfold value0
      rw [survival_phase0, survival_phase1]
      push_cast
      dsimp only [c0, c1]
      norm_num
    have hc_bound : |c0| ≤ 1 ∧ |c1| ≤ 1 := by
      fin_cases i <;>
        simp [c0, c1, stageReward_phase0, stageReward_phase1] <;> norm_num
    have hd1_bound : |discounted str1 l| ≤ 4 := by
      have hstage4 : ∀ (t : ℕ) (h' : History (@quittingAction Player))
          (s' : QuittingState Player),
          |solanVieille2002.stage periodTwoProfile i t h' s'| ≤ 4 := by
        intro t
        induction t with
        | zero =>
          intro h' s'
          unfold Game.stage
          refine (jointLaw periodTwoProfile h' s').abs_expect_le fun a => ?_
          cases s' with
          | none =>
            change |(solanVieilleQuittingGame.toStochasticGame.stageGame none).payoff i a| ≤ 4
            rw [quitting_stagePayoff_none]
            split_ifs
            · have hr : (solanVieilleQuittingGame.payoff (fun j => a j) i : ℝ) =
                  (rawPayoff (maskEquiv (fun j => a j)) i : ℝ) := rfl
              rw [hr]
              exact_mod_cast rawPayoff_abs_le_four (maskEquiv (fun j => a j)) i
            · simp [solanVieilleQuittingGame]
          | some b =>
            have hr : (solanVieille2002.stageGame (some b)).payoff i a =
                (rawPayoff (maskEquiv b) i : ℝ) := rfl
            rw [hr]
            exact_mod_cast rawPayoff_abs_le_four (maskEquiv b) i
        | succ _ ih =>
          intro h' s'
          rw [Game.stage_succ]
          exact (jointLaw periodTwoProfile h' s').abs_expect_le fun a =>
            (solanVieille2002.transition s' a).abs_expect_le fun s'' =>
              ih (⟨s', a⟩ :: h') s''
      exact discounted_abs_le (fun t => hstage4 t [st0] none) hl0 hl1
    have hd0_bound : |discounted str0 l| ≤ 4 := by
      rw [hstep0]
      have h1 : |l * c0 + (1 - l) * (c0 + (9 / 16 : ℝ) * discounted str1 l)| ≤
          |c0| + (1 - l) * (9 / 16 : ℝ) * |discounted str1 l| := by
        have hrew : l * c0 + (1 - l) * (c0 + (9 / 16 : ℝ) * discounted str1 l) =
            c0 + (1 - l) * (9 / 16 : ℝ) * discounted str1 l := by ring
        rw [hrew]
        calc |c0 + (1 - l) * (9 / 16 : ℝ) * discounted str1 l|
            ≤ |c0| + |(1 - l) * (9 / 16 : ℝ) * discounted str1 l| := abs_add_le _ _
          _ = |c0| + (1 - l) * (9 / 16 : ℝ) * |discounted str1 l| := by
              congr 1
              rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hl1),
                abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16)]
      have h1l_le : 1 - l ≤ 1 := by linarith
      nlinarith [hc_bound.1, hd1_bound, abs_nonneg (discounted str1 l)]
    have herr : |discounted str0 l - (value0 rawPayoff phase0 phase1 i : ℝ)| ≤ gap / 2 := by
      rw [hv0_eq]
      have h0' : discounted str0 l = c0 + (1 - l) * (9 / 16 : ℝ) * discounted str1 l := by
        linear_combination hstep0
      have h1' : discounted str1 l = c1 + (1 - l) * (9 / 16 : ℝ) * discounted str0 l := by
        linear_combination hstep1
      have hcomb : discounted str0 l =
          c0 + (1 - l) * (9 / 16 : ℝ) * (c1 + (1 - l) * (9 / 16 : ℝ) * discounted str0 l) := by
        conv_lhs => rw [h0', h1']
      have hlin : (175 / 256 : ℝ) *
          (discounted str0 l - (c0 + (9 / 16 : ℝ) * c1) / (175 / 256 : ℝ)) =
          -(9 / 16 : ℝ) * l * (c1 + (9 / 16 : ℝ) * (2 - l) * discounted str0 l) := by
        linear_combination hcomb
      have habs_rhs : |-(9 / 16 : ℝ) * l *
          (c1 + (9 / 16 : ℝ) * (2 - l) * discounted str0 l)| ≤ (9 / 16 : ℝ) * l * 6 := by
        have hinner : |c1 + (9 / 16 : ℝ) * (2 - l) * discounted str0 l| ≤ 6 := by
          calc |c1 + (9 / 16 : ℝ) * (2 - l) * discounted str0 l|
              ≤ |c1| + |(9 / 16 : ℝ) * (2 - l) * discounted str0 l| := abs_add_le _ _
            _ = |c1| + (9 / 16 : ℝ) * (2 - l) * |discounted str0 l| := by
                congr 1
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16),
                  abs_of_pos (by linarith : 0 < 2 - l)]
            _ ≤ 1 + (9 / 16 : ℝ) * 2 * 4 := by
                nlinarith [hc_bound.2, hd0_bound, hl0, abs_nonneg (discounted str0 l)]
            _ ≤ 6 := by norm_num
        rw [abs_mul, abs_mul, abs_of_pos hl0]
        have h9 : |-(9 / 16 : ℝ)| = 9 / 16 := by norm_num
        rw [h9]
        exact mul_le_mul_of_nonneg_left hinner (by positivity)
      have habs_lhs : (175 / 256 : ℝ) *
          |discounted str0 l - (c0 + (9 / 16 : ℝ) * c1) / (175 / 256 : ℝ)| ≤
          (27 / 8 : ℝ) * l := by
        have h1 := congrArg abs hlin
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 175 / 256)] at h1
        linarith [h1, habs_rhs]
      have hl_gap : l ≤ gap / 64 := le_trans hlle (min_le_right _ _)
      linarith
    simp only [svTargetPayoff, extendPayoff, ↓reduceIte]
    change |discounted str0 l - (value0 rawPayoff phase0 phase1 i : ℝ)| ≤ ε ∧
      ∀ τ : Strategy (@quittingAction Player) i,
        discounted (solanVieille2002.stream none (Function.update periodTwoProfile i τ) i) l ≤
          discounted str0 l + ε
    constructor
    · have hge128 : (0 : ℝ) ≤ 128 / 6475 := by norm_num
      have hgap_le : gap / 2 ≤ ε := by dsimp [gap]; linarith
      exact le_trans herr hgap_le
    · intro τ
      have hdev := solanVieille_any_deviation_discounted_le_value0_add_regret i
        (Function.update periodTwoProfile i τ)
        (fun j hj => Function.update_of_ne hj τ periodTwoProfile) hl0 (le_of_lt hl1)
      have hlow : (value0 rawPayoff phase0 phase1 i : ℝ) - gap / 2 ≤ discounted str0 l := by
        have := (abs_le.mp herr).1
        linarith
      dsimp only [gap] at hlow
      linarith [hdev, hlow, hgap]

end SolanVieilleSanity

end Uniform.Frontier.Cardozo
