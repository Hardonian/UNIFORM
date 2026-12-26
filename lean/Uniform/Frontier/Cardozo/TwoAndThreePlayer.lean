/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.ExitDecomposition
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.MathEconLib991SolanVieille
public import Uniform.MathEconLib991UG2Bridge

/-!
# Complete 1-/2-Player & Non-Rectangular Quitting Subcases + Solan--Vieille Sanity Check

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
3. **General `n`-Player / 3-Player Non-Rectangular Quitting Subcases:**
   * `quitting_allContinue_isUniformEquilibrium`: stationary all-continue equilibrium,
   * `quitting_multiQuit_isUniformEquilibrium`: multi-quitter pure absorbing equilibrium,
   * `quitting_singleMixer_isUniformEquilibrium`: Solan (1999) single-controller mixed-line
     equilibrium (valid for any `n` players, including `n = 3`).
4. **Sanity Check Against UNIFORM's 4-Player Solan--Vieille (2002/2003) Witness
   (`solanVieille2002_isAbsorbingGame`, `solanVieille2002_delivers_discounted_of_gt_regret`):**
   Connects `SolanVieille2002.solanVieille2002` to `IsAbsorbingGame` and proves full statewise
   `Game.Delivers (fun x => discounted x l)` across all 17 states `QuittingState Player` for
   every tolerance `ε > 128 / 6475` (and `ε > 32 / 6475` rescaled).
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

lemma productD_uniquePureRow {s₀ : S} {i₀ : I} (hU : ∀ j : I, j = i₀) (a : A s₀ i₀) :
    FinDist.productD (uniquePureRow (A := A) hU a) =
      by classical exact FinDist.pure (uniqueJointAction hU a) := by
  classical
  unfold uniquePureRow
  convert FinDist.productD_pure (uniqueJointAction (A := A) hU a)

lemma soloRow_uniquePureRow {s₀ : S} {i₀ : I} (hU : ∀ j : I, j = i₀)
    (a b : A s₀ i₀) :
    soloRow (uniquePureRow (A := A) hU a) i₀ b = uniquePureRow (A := A) hU b := by
  classical
  funext j
  rcases hU j with rfl
  simp only [soloRow, Function.update_self, uniquePureRow, uniqueJointAction]
  ext x
  unfold FinDist.pure
  dsimp only
  by_cases hbx : b = x <;> simp [hbx]

/-- **Complete 0-Player and 1-Player Absorbing Uniform-Equilibrium Theorem:**
Every finite absorbing stochastic game with `Fintype.card I ≤ 1` admits a uniform equilibrium
payoff vector `v : S → I → ℝ`. -/
theorem exists_uniform_equilibrium_absorbing_card_le_one
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (hCard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCard with h0 | h1
  · haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    let w : I → ℝ := fun i => IsEmpty.elim ‹IsEmpty I› i
    refine ⟨extendPayoff G s₀ w, (isUniformEquilibriumPayoff_extend_iff hAbs w).mpr ?_⟩
    intro ε _
    refine ⟨stationaryProfile s₀ (fun i => IsEmpty.elim ‹IsEmpty I› i), 1, Nat.zero_lt_one, ?_⟩
    intro _ _ i
    exact IsEmpty.elim ‹IsEmpty I› i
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
        rcases hU j with rfl
        intro b hb_pos
        rw [soloScore_eq_sub]
        unfold soloExitReward soloHazard at hb_pos ⊢
        rw [soloRow_uniquePureRow hU aStar b, hexit b, hhaz b] at hb_pos ⊢
        rw [hlive aStar]
        have hne : exitProb G s₀ (uniqueJointAction hU b) ≠ 0 := ne_of_gt hb_pos
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score, jaStar] at hle
        simp only [hne, ↓reduceIte, hSafeStar] at hle
        have hmul := (div_le_iff₀ hb_pos).mp hle
        linarith
      · intro j
        rcases hU j with rfl
        intro b hb0
        unfold soloHazard at hb0
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb0
        unfold soloLiveMean
        rw [soloRow_uniquePureRow hU aStar b, hlive b, hlive aStar]
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score, jaStar] at hle
        simpa [hb0, hSafeStar] using hle
    · have hPosStar : 0 < exitProb G s₀ jaStar :=
        lt_of_le_of_ne (exitProb_nonneg G s₀ jaStar) (Ne.symm hSafeStar)
      have hPosHaz : 0 < hazard G s₀ xStar := by
        change 0 < hazard G s₀ (uniquePureRow hU aStar)
        rw [hhaz]
        exact hPosStar
      refine ⟨_, isUniformEquilibrium_of_stationary_pos_hazard hAbs xStar hPosHaz ?_ ?_⟩
      · intro j
        rcases hU j with rfl
        intro b hb_pos
        rw [soloScore_eq_sub]
        unfold soloExitReward soloHazard at hb_pos ⊢
        rw [soloRow_uniquePureRow hU aStar b, hexit b, hhaz b] at hb_pos ⊢
        change exitReward G s₀ i₀ (uniqueJointAction hU b) -
            exitProb G s₀ (uniqueJointAction hU b) *
              (expectedExitReward G s₀ (uniquePureRow hU aStar) i₀ /
                hazard G s₀ (uniquePureRow hU aStar)) ≤ 0
        rw [hexit aStar, hhaz aStar]
        have hne : exitProb G s₀ (uniqueJointAction hU b) ≠ 0 := ne_of_gt hb_pos
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score, jaStar] at hle
        simp only [hne, ↓reduceIte, hSafeStar] at hle
        have hmul := (div_le_iff₀ hb_pos).mp hle
        linarith
      · intro j
        rcases hU j with rfl
        intro b hb0
        unfold soloHazard at hb0
        rw [soloRow_uniquePureRow hU aStar b, hhaz b] at hb0
        unfold soloLiveMean
        rw [soloRow_uniquePureRow hU aStar b, hlive b]
        change (G.stageGame s₀).payoff i₀ (uniqueJointAction hU b) ≤
          expectedExitReward G s₀ (uniquePureRow hU aStar) i₀ /
            hazard G s₀ (uniquePureRow hU aStar)
        rw [hexit aStar, hhaz aStar]
        have hle := hMax b (Finset.mem_univ b)
        dsimp only [score, jaStar] at hle
        simpa [hb0, hSafeStar] using hle

end SubsingletonPlayers

/-! ## 2. General `n`-Player Quitting Helpers and 3-Player Non-Rectangular Subcases -/

section QuittingSubcases

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Active-state (`none`) mixed row for a quitting game given per-player quitting probabilities. -/
def quittingMixedRow (q : I → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    MixedRow (@quittingAction I) none :=
  fun i => boolFinDist (q i) (hq i).1 (hq i).2

/-- At the active state `none`, `exitProb Q.toStochasticGame none a` is `0` if all players
continue (`∀ j, a j = false`) and `1` if at least one player quits. -/
lemma quitting_exitProb_none (Q : QuittingGame I) (a : JointAction (@quittingAction I) none) :
    exitProb Q.toStochasticGame none a =
      if ∃ j : I, a j = true then 1 else 0 := by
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
      if ∃ j : I, a j = true then (Q.payoff (fun j => a j) i : ℝ) else 0 := by
  classical
  unfold exitReward
  by_cases hQuit : ∃ j : I, a j = true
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
    have hall : ∀ j : I, a j = false := fun j => by
      cases h : a j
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
      if ∃ j : I, a j = true then (Q.payoff (fun j => a j) i : ℝ)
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
  let x0 : MixedRow (@quittingAction I) none :=
    quittingMixedRow (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hprod0 : FinDist.productD x0 =
      FinDist.pure (fun _ : I => (false : quittingAction none _)) := by
    have hx0 : x0 = fun _ => FinDist.pure (false : Bool) := by
      funext i
      ext b
      cases b <;> simp [x0, quittingMixedRow, boolFinDist, FinDist.pure]
    rw [hx0]
    exact FinDist.productD_pure (fun _ : I => (false : Bool))
  have hsolo : ∀ (i : I) (a : Bool),
      FinDist.productD (soloRow x0 i a) =
        FinDist.pure (fun j : I => if j = i then a else false) := by
    intro i a
    have hrow : soloRow x0 i a =
        fun j : I => FinDist.pure (if j = i then a else false : Bool) := by
      classical
      funext j
      by_cases hj : j = i
      · subst hj
        ext b
        simp [soloRow, FinDist.pure]
      · ext b
        cases b <;> simp [soloRow, hj, x0, quittingMixedRow, boolFinDist, FinDist.pure]
    rw [hrow]
    exact FinDist.productD_pure (fun j : I => (if j = i then a else false : Bool))
  have hSafe : IsSafeProduct Q.toStochasticGame none x0 := by
    unfold IsSafeProduct hazard
    rw [hprod0, FinDist.expect_pure, quitting_exitProb_none]
    simp
  have hMean : liveMean Q.toStochasticGame none x0 = fun i => (Q.continuation i : ℝ) := by
    funext i
    unfold liveMean
    rw [hprod0, FinDist.expect_pure, quitting_stagePayoff_none]
    simp
  rw [← hMean]
  refine isUniformEquilibrium_of_stationary_safe (quittingGame_isAbsorbingGame Q) x0
    hSafe ?_ ?_
  · intro i a ha_pos
    rw [hMean]
    unfold soloScore
    rw [hsolo i a, FinDist.expect_pure]
    cases a with
    | false =>
      unfold soloHazard hazard at ha_pos
      rw [hsolo i false, FinDist.expect_pure, quitting_exitProb_none] at ha_pos
      simp at ha_pos
    | true =>
      have hq : ∃ j : I, (if j = i then true else false) = true := ⟨i, by simp⟩
      rw [quitting_exitReward_none, quitting_exitProb_none]
      simp only [hq, ↓reduceIte, one_mul]
      have hact : (fun j : I => if j = i then true else false) = singleQuitAct i := by
        funext j
        by_cases hj : j = i <;> simp [singleQuitAct, hj]
      rw [hact]
      have hle : (Q.payoff (singleQuitAct i) i : ℝ) ≤ (Q.continuation i : ℝ) := by
        exact_mod_cast hEq i
      linarith
  · intro i a ha0
    rw [hMean]
    unfold soloLiveMean liveMean
    rw [hsolo i a, FinDist.expect_pure, quitting_stagePayoff_none]
    cases a with
    | false =>
      simp
    | true =>
      unfold soloHazard hazard at ha0
      rw [hsolo i true, FinDist.expect_pure, quitting_exitProb_none] at ha0
      have hq : ∃ j : I, (if j = i then true else false) = true := ⟨i, by simp⟩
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
  let xb : MixedRow (@quittingAction I) none := fun i => FinDist.pure (b i)
  have hprodb : FinDist.productD xb =
      FinDist.pure (fun i : I => (b i : quittingAction none i)) :=
    FinDist.productD_pure (fun i : I => (b i : Bool))
  have hsolo : ∀ (i : I) (a : Bool),
      FinDist.productD (soloRow xb i a) =
        FinDist.pure (Function.update b i a : JointAction (@quittingAction I) none) := by
    intro i a
    have hrow : soloRow xb i a =
        fun j : I => FinDist.pure (Function.update b i a j : Bool) := by
      classical
      funext j
      by_cases hj : j = i
      · subst hj
        ext x
        simp [soloRow, FinDist.pure]
      · ext x
        simp [soloRow, hj, xb, FinDist.pure]
    rw [hrow]
    exact FinDist.productD_pure (Function.update b i a : I → Bool)
  obtain ⟨j₁, j₂, hjne, hb1, hb2⟩ := hTwo
  have hQuit_upd : ∀ (i : I) (a : Bool), ∃ k : I, Function.update b i a k = true := by
    intro i a
    by_cases hi1 : j₁ = i
    · refine ⟨j₂, ?_⟩
      have hne2 : j₂ ≠ i := fun h => hjne (hi1.trans h.symm)
      rw [Function.update_of_ne hne2]
      exact hb2
    · refine ⟨j₁, ?_⟩
      rw [Function.update_of_ne hi1]
      exact hb1
  have hQuit_b : ∃ k : I, b k = true := ⟨j₁, hb1⟩
  have hhaz_b : hazard Q.toStochasticGame none xb = 1 := by
    unfold hazard
    rw [hprodb, FinDist.expect_pure, quitting_exitProb_none]
    simp [hQuit_b]
  have hPos : 0 < hazard Q.toStochasticGame none xb := by rw [hhaz_b]; norm_num
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xb i /
      hazard Q.toStochasticGame none xb) = fun i => (Q.payoff b i : ℝ) := by
    funext i
    rw [hhaz_b, div_one]
    unfold expectedExitReward
    rw [hprodb, FinDist.expect_pure, quitting_exitReward_none]
    simp [hQuit_b]
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xb hPos ?_ ?_
  · intro i a _
    rw [hRecEq]
    change soloScore Q.toStochasticGame none xb i a (Q.payoff b i : ℝ) ≤ 0
    unfold soloScore
    rw [hsolo i a, FinDist.expect_pure, quitting_exitReward_none, quitting_exitProb_none]
    simp only [hQuit_upd i a, ↓reduceIte, one_mul]
    have hle : (Q.payoff (Function.update b i a) i : ℝ) ≤ (Q.payoff b i : ℝ) := by
      exact_mod_cast hNash i a
    linarith
  · intro i a ha0
    unfold soloHazard hazard at ha0
    rw [hsolo i a, FinDist.expect_pure, quitting_exitProb_none] at ha0
    simp [hQuit_upd i a] at ha0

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
  have hexp_xm : ∀ F : JointAction (@quittingAction I) none → ℝ,
      (FinDist.productD xm).expect F =
        (1 - p) * F (fun _ => false) + p * F (singleQuitAct m) := by
    intro F
    have hdis := FinDist.expect_productD_update xm m (xm m) F
    rw [Function.update_eq_self] at hdis
    rw [hdis]
    have hpure : ∀ bm : Bool,
        FinDist.productD (Function.update xm m (by classical exact FinDist.pure bm)) =
          FinDist.pure (fun j : I => if j = m then bm else false) := by
      intro bm
      have hrow : Function.update xm m (by classical exact FinDist.pure bm) =
          fun j : I => FinDist.pure (if j = m then bm else false : Bool) := by
        funext j
        by_cases hj : j = m
        · subst hj
          ext x
          simp only [Function.update_self, ↓reduceIte]
          unfold FinDist.pure
          dsimp only
          by_cases hbx : bm = x <;> simp [hbx]
        · ext x
          cases x <;> simp [hj, xm, quittingMixedRow, qVec, boolFinDist, FinDist.pure]
      rw [hrow]
      exact FinDist.productD_pure (fun j : I => (if j = m then bm else false : Bool))
    have hbm_exp : ∀ f : Bool → ℝ, (xm m).expect f = (1 - p) * f false + p * f true := by
      intro f
      unfold FinDist.expect
      rw [Fintype.sum_bool]
      change (boolFinDist p _ _).pmf true * f true +
          (boolFinDist p _ _).pmf false * f false = _
      simp only [boolFinDist]
      ring
    rw [hbm_exp, hpure false, hpure true, FinDist.expect_pure, FinDist.expect_pure]
    have hfalse : (fun j : I => if j = m then false else false) = fun _ => false := by
      funext j; simp
    have htrue : (fun j : I => if j = m then true else false) = singleQuitAct m := by
      funext j; by_cases hj : j = m <;> simp [singleQuitAct, hj]
    rw [hfalse, htrue]
  have hhaz : hazard Q.toStochasticGame none xm = p := by
    unfold hazard
    rw [hexp_xm, quitting_exitProb_none, quitting_exitProb_none]
    have hq1 : ¬ ∃ j : I, (false : Bool) = true := by simp
    have hq2 : ∃ j : I, singleQuitAct m j = true := ⟨m, by simp [singleQuitAct]⟩
    simp [hq1, hq2]
  have hPos : 0 < hazard Q.toStochasticGame none xm := by rw [hhaz]; exact hp0
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xm i /
      hazard Q.toStochasticGame none xm) =
      fun i => (Q.payoff (singleQuitAct m) i : ℝ) := by
    funext i
    rw [hhaz]
    unfold expectedExitReward
    rw [hexp_xm, quitting_exitReward_none, quitting_exitReward_none]
    have hq1 : ¬ ∃ j : I, (false : Bool) = true := by simp
    have hq2 : ∃ j : I, singleQuitAct m j = true := ⟨m, by simp [singleQuitAct]⟩
    simp only [hq1, ↓reduceIte, mul_zero, zero_add, hq2]
    have hfn : (fun j : I => singleQuitAct m j) = singleQuitAct m := rfl
    rw [hfn, mul_div_cancel_left₀ _ (ne_of_gt hp0)]
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xm hPos ?_ ?_
  · intro i a ha_pos
    rw [hRecEq]
    change soloScore Q.toStochasticGame none xm i a
      (Q.payoff (singleQuitAct m) i : ℝ) ≤ 0
    by_cases him : i = m
    · subst him
      have hpure : FinDist.productD (soloRow xm i a) =
          FinDist.pure (fun j : I => if j = i then a else false) := by
        have hrow : soloRow xm i a =
            fun j : I => FinDist.pure (if j = i then a else false : Bool) := by
          classical
          funext j
          by_cases hj : j = i
          · subst hj; ext x; simp [soloRow, FinDist.pure]
          · ext x; cases x <;> simp [soloRow, hj, xm, quittingMixedRow, qVec, boolFinDist,
              FinDist.pure]
        rw [hrow]
        exact FinDist.productD_pure _
      cases a with
      | false =>
        unfold soloHazard hazard at ha_pos
        rw [hpure, FinDist.expect_pure, quitting_exitProb_none] at ha_pos
        simp at ha_pos
      | true =>
        unfold soloScore
        rw [hpure, FinDist.expect_pure, quitting_exitReward_none, quitting_exitProb_none]
        have hq : ∃ j : I, (if j = i then true else false) = true := ⟨i, by simp⟩
        have hact : (fun j : I => if j = i then true else false) = singleQuitAct i := by
          funext j; by_cases hj : j = i <;> simp [singleQuitAct, hj]
        simp [hq, hact]
    · have hexp_i : ∀ F : JointAction (@quittingAction I) none → ℝ,
          (FinDist.productD (soloRow xm i a)).expect F =
            (1 - p) * F (fun j => if j = i then a else false) +
              p * F (fun j => if j = m then true else if j = i then a else false) := by
        intro F
        have hdis := FinDist.expect_productD_update (soloRow xm i a) m
          (soloRow xm i a m) F
        rw [Function.update_eq_self] at hdis
        rw [hdis]
        have hxm_m : soloRow xm i a m = xm m := by
          unfold soloRow
          rw [Function.update_of_ne (Ne.symm him)]
        rw [hxm_m]
        have hbm_exp : ∀ f : Bool → ℝ, (xm m).expect f = (1 - p) * f false + p * f true := by
          intro f
          unfold FinDist.expect
          rw [Fintype.sum_bool]
          change (boolFinDist p _ _).pmf true * f true +
              (boolFinDist p _ _).pmf false * f false = _
          simp only [boolFinDist]
          ring
        rw [hbm_exp]
        have hpure_b : ∀ bm : Bool,
            FinDist.productD (Function.update (soloRow xm i a) m
              (by classical exact FinDist.pure bm)) =
            FinDist.pure (fun j : I =>
              if j = m then bm else if j = i then a else false) := by
          intro bm
          have hrow : Function.update (soloRow xm i a) m
              (by classical exact FinDist.pure bm) =
            fun j : I => FinDist.pure
              (if j = m then bm else if j = i then a else false : Bool) := by
            funext j
            by_cases hjm : j = m
            · subst hjm
              ext x
              simp only [Function.update_self, ↓reduceIte]
              unfold FinDist.pure
              dsimp only
              by_cases hbx : bm = x <;> simp [hbx]
            · simp only [Function.update_of_ne hjm, hjm, ↓reduceIte]
              by_cases hji : j = i
              · subst hji
                ext x
                simp [soloRow, FinDist.pure]
              · ext x
                cases x <;> simp [soloRow, hji, hjm, xm, quittingMixedRow, qVec,
                  boolFinDist, FinDist.pure]
          rw [hrow]
          exact FinDist.productD_pure _
        rw [hpure_b false, hpure_b true, FinDist.expect_pure, FinDist.expect_pure]
        have hf0 : (fun j : I => if j = m then false else if j = i then a else false) =
            fun j => if j = i then a else false := by
          funext j
          by_cases hjm : j = m
          · subst hjm; simp [Ne.symm him]
          · simp [hjm]
        rw [hf0]
      unfold soloScore
      rw [hexp_i]
      cases a with
      | false =>
        have hf1 : (fun j : I => if j = i then false else false) = fun _ => false := by
          funext j; simp
        have hf2 : (fun j : I => if j = m then true else if j = i then false else false) =
            singleQuitAct m := by
          funext j; by_cases hjm : j = m <;> simp [singleQuitAct, hjm]
        rw [hf1, hf2, quitting_exitReward_none, quitting_exitProb_none,
          quitting_exitReward_none, quitting_exitProb_none]
        have hq1 : ¬ ∃ j : I, (false : Bool) = true := by simp
        have hq2 : ∃ j : I, singleQuitAct m j = true := ⟨m, by simp [singleQuitAct]⟩
        simp [hq1, hq2]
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
        have hq1 : ∃ j : I, singleQuitAct i j = true := ⟨i, by simp [singleQuitAct]⟩
        have hq2 : ∃ j : I, pairQuitAct m i j = true := ⟨m, by simp [pairQuitAct]⟩
        simp only [hq1, ↓reduceIte, one_mul, hq2]
        have hbound := hOthers i him
        change (1 - p) * ((Q.payoff (singleQuitAct i) i : ℝ) -
            (Q.payoff (singleQuitAct m) i : ℝ)) +
          p * ((Q.payoff (pairQuitAct m i) i : ℝ) -
            (Q.payoff (singleQuitAct m) i : ℝ)) ≤ 0
        linarith [hbound]
  · intro i a ha0
    rw [hRecEq]
    by_cases him : i = m
    · subst him
      have hpure : FinDist.productD (soloRow xm i a) =
          FinDist.pure (fun j : I => if j = i then a else false) := by
        have hrow : soloRow xm i a =
            fun j : I => FinDist.pure (if j = i then a else false : Bool) := by
          classical
          funext j
          by_cases hj : j = i
          · subst hj; ext x; simp [soloRow, FinDist.pure]
          · ext x; cases x <;> simp [soloRow, hj, xm, quittingMixedRow, qVec, boolFinDist,
              FinDist.pure]
        rw [hrow]
        exact FinDist.productD_pure _
      cases a with
      | false =>
        unfold soloLiveMean liveMean
        rw [hpure, FinDist.expect_pure, quitting_stagePayoff_none]
        have hno : ¬ ∃ j : I, (if j = i then false else false) = true := by simp
        simp only [hno, ↓reduceIte]
        exact hMixer
      | true =>
        unfold soloHazard hazard at ha0
        rw [hpure, FinDist.expect_pure, quitting_exitProb_none] at ha0
        have hq : ∃ j : I, (if j = i then true else false) = true := ⟨i, by simp⟩
        simp [hq] at ha0
    · exfalso
      -- Any opponent j ≠ m faces mixer m quitting with probability p > 0, so soloHazard ≥ p > 0!
      have hge : p ≤ soloHazard Q.toStochasticGame none xm i a := by
        unfold soloHazard hazard FinDist.expect
        let actM : JointAction (@quittingAction I) none :=
          fun j => if j = m then true else if j = i then a else false
        have hsingle := Finset.single_le_sum
          (f := fun b => (FinDist.productD (soloRow xm i a)).pmf b *
            exitProb Q.toStochasticGame none b)
          (fun b _ => mul_nonneg ((FinDist.productD (soloRow xm i a)).nonneg b)
            (exitProb_nonneg Q.toStochasticGame none b))
          (Finset.mem_univ actM)
        have hexit1 : exitProb Q.toStochasticGame none actM = 1 := by
          rw [quitting_exitProb_none]
          have hq : ∃ j : I, actM j = true := ⟨m, by simp [actM]⟩
          simp [hq]
        have hpmf : (FinDist.productD (soloRow xm i a)).pmf actM = p := by
          unfold FinDist.productD
          dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          have hm : (soloRow xm i a m).pmf (actM m) = p := by
            unfold soloRow
            rw [Function.update_of_ne (Ne.symm him)]
            simp [actM, xm, quittingMixedRow, qVec, boolFinDist]
          have hrest : ∏ j ∈ Finset.univ.erase m, (soloRow xm i a j).pmf (actM j) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hjm : j ≠ m := Finset.ne_of_mem_erase hj
            by_cases hji : j = i
            · subst hji
              simp [soloRow, actM, hjm, FinDist.pure]
            · simp [soloRow, hji, hjm, actM, xm, quittingMixedRow, qVec, boolFinDist]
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
  let xA : MixedRow (@quittingAction I) none :=
    fun i => FinDist.pure (singleQuitAct pA i)
  have hprod : FinDist.productD xA =
      FinDist.pure (fun i : I => (singleQuitAct pA i : quittingAction none i)) :=
    FinDist.productD_pure _
  have hsolo : ∀ (i : I) (a : Bool),
      FinDist.productD (soloRow xA i a) =
        FinDist.pure (Function.update (singleQuitAct pA) i a :
          JointAction (@quittingAction I) none) := by
    intro i a
    have hrow : soloRow xA i a =
        fun j : I => FinDist.pure (Function.update (singleQuitAct pA) i a j : Bool) := by
      classical
      funext j
      by_cases hj : j = i
      · subst hj; ext x; simp [soloRow, FinDist.pure]
      · ext x; simp [soloRow, hj, xA, FinDist.pure]
    rw [hrow]
    exact FinDist.productD_pure _
  have hqA : ∃ j : I, singleQuitAct pA j = true := ⟨pA, by simp [singleQuitAct]⟩
  have hhaz : hazard Q.toStochasticGame none xA = 1 := by
    unfold hazard
    rw [hprod, FinDist.expect_pure, quitting_exitProb_none]
    simp [hqA]
  have hPos : 0 < hazard Q.toStochasticGame none xA := by rw [hhaz]; norm_num
  have hRecEq : (fun i => expectedExitReward Q.toStochasticGame none xA i /
      hazard Q.toStochasticGame none xA) =
      fun i => (Q.payoff (singleQuitAct pA) i : ℝ) := by
    funext i
    rw [hhaz, div_one]
    unfold expectedExitReward
    rw [hprod, FinDist.expect_pure, quitting_exitReward_none]
    simp [hqA]
  rw [← hRecEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q)
    xA hPos ?_ ?_
  · intro i a ha_pos
    rw [hRecEq]
    unfold soloScore
    rw [hsolo i a, FinDist.expect_pure, quitting_exitReward_none, quitting_exitProb_none]
    rcases hUniv i with rfl | rfl
    · cases a with
      | false =>
        unfold soloHazard hazard at ha_pos
        rw [hsolo i false, FinDist.expect_pure, quitting_exitProb_none] at ha_pos
        have hno : ¬ ∃ j : I, Function.update (singleQuitAct i) i false j = true := by
          rintro ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; simp at hj
          · simp [hji, singleQuitAct] at hj
        simp [hno] at ha_pos
      | true =>
        have hupd : Function.update (singleQuitAct i) i true = singleQuitAct i := by
          funext j; by_cases hj : j = i <;> simp [hj, singleQuitAct]
        simp [hupd, hqA]
    · cases a with
      | false =>
        have hupd : Function.update (singleQuitAct pA) i false = singleQuitAct pA := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [singleQuitAct, hne.symm]
          · simp [hj]
        simp [hupd, hqA]
      | true =>
        have hupd : Function.update (singleQuitAct pA) i true = fun _ => true := by
          funext j
          rcases hUniv j with rfl | rfl
          · simp [hne, singleQuitAct]
          · simp
        have hall : ∃ j : I, (true : Bool) = true := ⟨pA, rfl⟩
        simp only [hupd, hall, ↓reduceIte, one_mul]
        linarith [hOpp]
  · intro i a ha0
    rw [hRecEq]
    unfold soloLiveMean liveMean
    rw [hsolo i a, FinDist.expect_pure, quitting_stagePayoff_none]
    rcases hUniv i with rfl | rfl
    · cases a with
      | false =>
        have hno : ¬ ∃ j : I, Function.update (singleQuitAct i) i false j = true := by
          rintro ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; simp at hj
          · simp [hji, singleQuitAct] at hj
        simp only [hno, ↓reduceIte]
        exact hOwn
      | true =>
        unfold soloHazard hazard at ha0
        rw [hsolo i true, FinDist.expect_pure, quitting_exitProb_none] at ha0
        have hq : ∃ j : I, Function.update (singleQuitAct i) i true j = true := ⟨i, by simp⟩
        simp [hq] at ha0
    · unfold soloHazard hazard at ha0
      rw [hsolo i a, FinDist.expect_pure, quitting_exitProb_none] at ha0
      have hq : ∃ j : I, Function.update (singleQuitAct pA) i a j = true :=
        ⟨pA, by simp [hne, singleQuitAct]⟩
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
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (div_pos hε ?_)
    linarith
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let σ : Profile (@quittingAction I) := fun j h s =>
    match s with
    | some _ => FinDist.pure ()
    | none =>
        if j = pA then
          if h.isEmpty then FinDist.pure false
          else boolFinDist δ (le_of_lt hδ_pos) hδ_le_one
        else
          FinDist.pure true
  let Ctot : ℝ := 2 * (B + 1) / δ + 2 * (B + 1)
  obtain ⟨N, hNpos, hN⟩ := exists_nat_threshold_of_const_div Ctot (half_pos hε)
  refine ⟨σ, N, hNpos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  -- Under compliance σ at h = [], stage 0 plays pure singleQuitAct pB and absorbs immediately.
  have hlaw0 : jointLaw σ [] none =
      FinDist.pure (fun j : I => (singleQuitAct pB j : quittingAction none j)) := by
    have hrow0 : (fun j : I => σ j [] none) =
        fun j : I => FinDist.pure (singleQuitAct pB j : Bool) := by
      funext j
      rcases hUniv j with rfl | rfl
      · simp [σ, singleQuitAct, hne]
      · simp [σ, singleQuitAct, hne.symm]
    unfold jointLaw
    rw [hrow0]
    exact FinDist.productD_pure _
  have hqpB : ∃ j : I, singleQuitAct pB j = true := ⟨pB, by simp [singleQuitAct]⟩
  have hbase_stream : ∀ (k : I) (t : ℕ), G.stream none σ k t = w k := by
    intro k t
    cases t with
    | zero =>
      unfold Game.stream Game.stage
      rw [hlaw0, FinDist.expect_pure, quitting_stagePayoff_none]
      simp [hqpB, w]
    | succ m =>
      unfold Game.stream
      rw [stage_succ_live_eq hAbs, hlaw0, FinDist.expect_pure]
      have hex0 : exitProb G none (singleQuitAct pB) = 1 := by
        rw [quitting_exitProb_none]
        simp [hqpB]
      have hst0 : stayProb G none (singleQuitAct pB) = 0 := by
        have := stayProb_add_exitProb G none (singleQuitAct pB)
        linarith
      rw [hst0, zero_mul, add_zero, quitting_exitReward_none]
      simp [hqpB, w]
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
    · -- Deviator pA: at h = [], opponent pB plays pure Quit, so play absorbs at stage 0 ≤ w pA.
      have hcondA : ∀ a : Bool,
          Game.condJointLaw σ i [] none a =
            FinDist.pure (fun j : I => if j = i then a else true) := by
        intro a
        have hrow : Function.update (fun j => σ j [] none) i
            (by classical exact FinDist.pure a) =
            fun j : I => FinDist.pure (if j = i then a else true : Bool) := by
          funext j
          rcases hUniv j with rfl | rfl
          · ext x
            simp only [Function.update_self, ↓reduceIte]
            unfold FinDist.pure
            dsimp only
            by_cases hax : a = x <;> simp [hax]
          · ext x
            simp [hne.symm, σ, FinDist.pure]
        unfold Game.condJointLaw
        rw [hrow]
        exact FinDist.productD_pure _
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
          have hq : ∃ j : I, (if j = i then a else true) = true := ⟨pB, by simp [hne.symm]⟩
          have hex1 : exitProb G none (fun j : I => if j = i then a else true) = 1 := by
            rw [quitting_exitProb_none]; simp [hq]
          have hst0 : stayProb G none (fun j : I => if j = i then a else true) = 0 := by
            have := stayProb_add_exitProb G none (fun j : I => if j = i then a else true)
            linarith
          rw [hst0, zero_mul, add_zero, quitting_stagePayoff_none, quitting_exitReward_none, hex1]
          simp only [hq, ↓reduceIte, one_mul]
          cases a with
          | false =>
            have hact : (fun j : I => if j = i then false else true) = singleQuitAct pB := by
              funext j
              rcases hUniv j with rfl | rfl
              · simp [singleQuitAct, hne]
              · simp [singleQuitAct, hne.symm]
            rw [hact]
            dsimp only [w]
            linarith
          | true =>
            have hact : (fun j : I => if j = i then true else true) = fun _ => true := by
              funext j; simp
            rw [hact]
            dsimp only [w]
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith [hNoJoin, hk0]
      rw [average_stream_eq_cumStage_div, div_le_iff₀ hnpos]
      unfold centeredCum at hcum
      have hmul : (w i + ε) * (n : ℝ) = (n : ℝ) * w i + ε * (n : ℝ) := by ring
      have hepsN : 0 ≤ ε * (n : ℝ) := mul_nonneg (le_of_lt hε) (le_of_lt hnpos)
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
          have hnotEmpty : ∀ b, (⟨none, b⟩ :: h).isEmpty = false := fun _ => rfl
          by_cases hnil : h.isEmpty
          · have hh : h = [] := List.isEmpty_iff.mp hnil
            subst hh
            have hcond0 : Game.condJointLaw σ i [] none a =
                FinDist.pure (fun j : I => if j = i then a else false) := by
              have hrow : Function.update (fun j => σ j [] none) i
                  (by classical exact FinDist.pure a) =
                  fun j : I => FinDist.pure (if j = i then a else false : Bool) := by
                funext j
                rcases hUniv j with rfl | rfl
                · ext x; simp [hne, σ, FinDist.pure]
                · ext x
                  simp only [Function.update_self, ↓reduceIte]
                  unfold FinDist.pure
                  dsimp only
                  by_cases hax : a = x <;> simp [hax]
              unfold Game.condJointLaw
              rw [hrow]
              exact FinDist.productD_pure _
            rw [hcond0, FinDist.expect_pure]
            dsimp only [Φ]
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases a with
            | false =>
              have hact : (fun j : I => if j = i then false else false) = fun _ => false := by
                funext j; simp
              rw [hact, quitting_stagePayoff_none, quitting_exitReward_none, quitting_exitProb_none]
              have hno : ¬ ∃ j : I, (false : Bool) = true := by simp
              have hst1 : stayProb G none (fun _ => false) = 1 := by
                have := stayProb_add_exitProb G none (fun _ => false)
                rw [quitting_exitProb_none] at this
                simp [hno] at this
                linarith
              simp only [hno, ↓reduceIte, zero_mul, sub_zero, mul_zero, add_zero, hst1, one_mul]
              have hc_abs : |(Q.continuation i : ℝ)| ≤ B :=
                G.abs_payoff_le_payoffBound i none (fun _ => false)
              dsimp only [zδ, Ctot]
              have hδB : 0 ≤ 2 * (B + 1) * δ := by positivity
              linarith [(abs_le.mp hc_abs).2, (abs_le.mp hw_abs).1, hδB]
            | true =>
              have hact : (fun j : I => if j = i then true else false) = singleQuitAct i := by
                funext j; by_cases hj : j = i <;> simp [singleQuitAct, hj]
              rw [hact, quitting_stagePayoff_none, quitting_exitReward_none, quitting_exitProb_none]
              have hq : ∃ j : I, singleQuitAct i j = true := ⟨i, by simp [singleQuitAct]⟩
              have hst0 : stayProb G none (singleQuitAct i) = 0 := by
                have := stayProb_add_exitProb G none (singleQuitAct i)
                rw [quitting_exitProb_none] at this
                simp [hq] at this
                linarith
              simp only [hq, ↓reduceIte, one_mul, hst0, zero_mul, add_zero]
              have hfn : (fun j : I => singleQuitAct i j) = singleQuitAct i := rfl
              rw [hfn]
              have hle : w i - zδ ≤ 0 := by dsimp [zδ]; nlinarith [hB_nn, hδ_pos]
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hCnn : 0 ≤ Ctot := by dsimp [Ctot]; positivity
              nlinarith
          · -- h is nonempty: opponent pA mixes with probability δ
            have hexp_h : ∀ F : JointAction (@quittingAction I) none → ℝ,
                (Game.condJointLaw σ i h none a).expect F =
                  (1 - δ) * F (fun j => if j = i then a else false) +
                    δ * F (fun j => if j = pA then true else a) := by
              intro F
              unfold Game.condJointLaw
              have hdis := FinDist.expect_productD_update
                (Function.update (fun j => σ j h none) i (by classical exact FinDist.pure a))
                pA (σ pA h none) F
              have hupd_pA : Function.update
                  (Function.update (fun j => σ j h none) i (by classical exact FinDist.pure a))
                  pA (σ pA h none) =
                  Function.update (fun j => σ j h none) i (by classical exact FinDist.pure a) := by
                funext j
                by_cases hj : j = pA
                · subst hj; simp [hne]
                · simp [hj]
              rw [hupd_pA] at hdis
              rw [hdis]
              have hσpA : σ pA h none = boolFinDist δ (le_of_lt hδ_pos) hδ_le_one := by
                simp [σ, hnil]
              rw [hσpA]
              have hb_exp : ∀ f : Bool → ℝ,
                  (boolFinDist δ (le_of_lt hδ_pos) hδ_le_one).expect f =
                    (1 - δ) * f false + δ * f true := by
                intro f
                unfold FinDist.expect
                rw [Fintype.sum_bool]
                simp only [boolFinDist]
                ring
              rw [hb_exp]
              have hpure_b : ∀ bA : Bool,
                  FinDist.productD (Function.update
                    (Function.update (fun j => σ j h none) i
                      (by classical exact FinDist.pure a))
                    pA (by classical exact FinDist.pure bA)) =
                  FinDist.pure (fun j : I => if j = pA then bA else a) := by
                intro bA
                have hrow : Function.update
                    (Function.update (fun j => σ j h none) i
                      (by classical exact FinDist.pure a))
                    pA (by classical exact FinDist.pure bA) =
                  fun j : I => FinDist.pure (if j = pA then bA else a : Bool) := by
                  funext j
                  rcases hUniv j with rfl | rfl
                  · ext x
                    simp only [Function.update_self, ↓reduceIte]
                    unfold FinDist.pure
                    dsimp only
                    by_cases hbx : bA = x <;> simp [hbx]
                  · ext x
                    simp only [Function.update_of_ne hne.symm, Function.update_self, hne.symm,
                      ↓reduceIte]
                    unfold FinDist.pure
                    dsimp only
                    by_cases hax : a = x <;> simp [hax]
                rw [hrow]
                exact FinDist.productD_pure _
              rw [hpure_b false, hpure_b true, FinDist.expect_pure, FinDist.expect_pure]
              have hf0 : (fun j : I => if j = pA then false else a) =
                  fun j => if j = i then a else false := by
                funext j
                rcases hUniv j with rfl | rfl
                · simp [hne]
                · simp
              rw [hf0]
            rw [hexp_h]
            dsimp only [Φ]
            simp only [hnil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases a with
            | false =>
              have hf1 : (fun j : I => if j = i then false else false) = fun _ => false := by
                funext j; simp
              have hf2 : (fun j : I => if j = pA then true else false) = singleQuitAct pA := by
                funext j; by_cases hj : j = pA <;> simp [singleQuitAct, hj]
              rw [hf1, hf2, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hno : ¬ ∃ j : I, (false : Bool) = true := by simp
              have hqA : ∃ j : I, singleQuitAct pA j = true := ⟨pA, by simp [singleQuitAct]⟩
              have hst1 : stayProb G none (fun _ => false) = 1 := by
                have := stayProb_add_exitProb G none (fun _ => false)
                rw [quitting_exitProb_none] at this; simp [hno] at this; linarith
              have hst0 : stayProb G none (singleQuitAct pA) = 0 := by
                have := stayProb_add_exitProb G none (singleQuitAct pA)
                rw [quitting_exitProb_none] at this; simp [hqA] at this; linarith
              simp only [hno, ↓reduceIte, zero_mul, sub_zero, mul_zero, add_zero, hst1, one_mul,
                hqA, hst0]
              have hfn : (fun j : I => singleQuitAct pA j) = singleQuitAct pA := rfl
              rw [hfn]
              have hc_abs : |(Q.continuation i : ℝ)| ≤ B :=
                G.abs_payoff_le_payoffBound i none (fun _ => false)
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
                ring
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
              have hf1 : (fun j : I => if j = i then true else false) = singleQuitAct i := by
                funext j; by_cases hj : j = i <;> simp [singleQuitAct, hj]
              have hf2 : (fun j : I => if j = pA then true else true) = fun _ => true := by
                funext j; simp
              rw [hf1, hf2, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none, quitting_stagePayoff_none, quitting_exitReward_none,
                quitting_exitProb_none]
              have hqi : ∃ j : I, singleQuitAct i j = true := ⟨i, by simp [singleQuitAct]⟩
              have hqall : ∃ j : I, (true : Bool) = true := ⟨i, rfl⟩
              have hst0a : stayProb G none (singleQuitAct i) = 0 := by
                have := stayProb_add_exitProb G none (singleQuitAct i)
                rw [quitting_exitProb_none] at this; simp [hqi] at this; linarith
              have hst0b : stayProb G none (fun _ => true) = 0 := by
                have := stayProb_add_exitProb G none (fun _ => true)
                rw [quitting_exitProb_none] at this; simp [hqall] at this; linarith
              simp only [hqi, ↓reduceIte, one_mul, hst0a, zero_mul, add_zero, hqall, hst0b]
              have hfn1 : (fun j : I => singleQuitAct i j) = singleQuitAct i := rfl
              rw [hfn1]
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
      have h := e.right_inv i
      rcases Fin.exists_fin_two.mp ⟨e.symm i, rfl⟩ with h0 | h1
      · left; rw [← h, h0]
      · right; rw [← h, h1]
    -- Check pure Case 1: all-continue
    by_cases hCase1 : Q.payoff (singleQuitAct p1) p1 ≤ Q.continuation p1 ∧
        Q.payoff (singleQuitAct p2) p2 ≤ Q.continuation p2
    · refine ⟨_, quitting_allContinue_isUniformEquilibrium Q fun i => ?_⟩
      rcases hUniv i with rfl | rfl
      · exact hCase1.1
      · exact hCase1.2
    -- Check pure Case 2a: (Quit, Continue)
    by_cases hCase2a : (Q.continuation p1 : ℝ) ≤ (Q.payoff (singleQuitAct p1) p1 : ℝ) ∧
        (Q.payoff (fun _ => true) p2 : ℝ) ≤ (Q.payoff (singleQuitAct p1) p2 : ℝ)
    · exact ⟨_, twoPlayer_singleQuit_isUniformEquilibrium Q hne hUniv hCase2a.1 hCase2a.2⟩
    -- Check pure Case 2b: (Continue, Quit)
    by_cases hCase2b : (Q.continuation p2 : ℝ) ≤ (Q.payoff (singleQuitAct p2) p2 : ℝ) ∧
        (Q.payoff (fun _ => true) p1 : ℝ) ≤ (Q.payoff (singleQuitAct p2) p1 : ℝ)
    · have hUnivSwap : ∀ i : I, i = p2 ∨ i = p1 := fun i => (hUniv i).symm
      exact ⟨_, twoPlayer_singleQuit_isUniformEquilibrium Q hne.symm hUnivSwap
        hCase2b.1 hCase2b.2⟩
    -- Check pure Case 2c: (Quit, Quit)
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
    -- All four pure profiles failed: extract the cyclic strict inequalities!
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
    · -- Branch A: r({p1})_{p1} > c_{p1}
      have hr12_gt : (Q.payoff (singleQuitAct p1) p2 : ℝ) <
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
      · -- Subcase A.1: r({p1})_{p2} ≤ r({p2})_{p2} -> stage-0 threat delivers r({p2})
        exact ⟨_, twoPlayer_stageZeroThreat_isUniformEquilibrium Q hne hUniv
          (le_of_lt hr2_gt) h_le⟩
      · -- Subcase A.2: r({p2})_{p2} < r({p1})_{p2} < r({p1,p2})_{p2} -> 1-mixer delivers r({p1})
        let pStar : ℝ :=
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
    · -- Branch B (symmetric swap p2 ↔ p1): r({p2})_{p2} > c_{p2}
      have hUnivSwap : ∀ i : I, i = p2 ∨ i = p1 := fun i => (hUniv i).symm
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
  | succ n ih =>
    rw [Game.stage_succ, Game.stage_succ, periodTwoProfile_jointLaw_phase_invariant hlen s]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    have hlen' : (⟨s, a⟩ :: h₁).length % 2 = (⟨s, a⟩ :: h₂).length % 2 := by
      simp only [List.length_cons]
      omega
    exact ih hlen' s'

/-- Exact stage-0 and stage-1 active expectations under `SolanVieille2002.periodTwoProfile`. -/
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
        rw [← maskBit_eq_true_iff, hinv]
      rw [periodTwoProfile_eq_quittingPeriodTwoProfile]
      unfold quittingPeriodTwoProfile quittingPeriodTwoStrategy quittingPhaseDist boolFinDist
      dsimp only [qPhase]
      by_cases hlen : h'.length % 2 = 0 <;> by_cases hbj : b j = true <;>
        simp [hlen, hbj, hbit]
    unfold FinDist.expect
    have hsum :
        (∑ b : JointAction (@quittingAction Player) none,
          (jointLaw periodTwoProfile h' none).pmf b *
            (solanVieille2002.stageGame none).payoff i b) =
        ∑ b : Player → Bool,
          (weight qPhase (maskEquiv b) : ℝ) *
            (if maskEquiv b = 0 then 0 else (rawPayoff (maskEquiv b) i : ℝ)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hpmf b, quitting_stagePayoff_none]
      congr 1
      by_cases h0 : maskEquiv (fun j => b j) = 0
      · have hall := (maskEquiv_eq_zero_iff (fun j => b j)).mp h0
        have hno : ¬ ∃ j : Player, b j = true := by
          rintro ⟨j, hj⟩; rw [hall j] at hj; exact Bool.false_ne_true hj
        simp [h0, hno, solanVieilleQuittingGame]
      · have hq : ∃ j : Player, b j = true := by
          by_contra hno
          apply h0
          rw [maskEquiv_eq_zero_iff]
          intro j
          cases hbj : b j
          · exact hbj
          · exact absurd ⟨j, hbj⟩ hno
        simp only [h0, ↓reduceIte, hq]
        rfl
    rw [hsum, Equiv.sum_comp maskEquiv]
    unfold stageReward
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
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
    rw [quitting_exitReward_none, quitting_stagePayoff_none]
    by_cases hq : ∃ j : Player, a j = true
    · simp [hq]
    · simp [hq, solanVieilleQuittingGame]
  rw [FinDist.expect_congr _ hcongr, FinDist.expect_add, FinDist.expect_mul_const]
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
        (jointLaw periodTwoProfile h none).pmf (fun _ => false) * 1 := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · congr 1
        have hst := stayProb_add_exitProb solanVieille2002 none (fun _ => false)
        rw [quitting_exitProb_none] at hst
        simp at hst
        linarith
      · intro a _ ha
        have hq : ∃ j : Player, a j = true := by
          by_contra hno
          apply ha
          funext j
          cases haj : a j
          · rfl
          · exact absurd ⟨j, haj⟩ hno
        have hst := stayProb_add_exitProb solanVieille2002 none a
        rw [quitting_exitProb_none] at hst
        simp [hq] at hst
        have hst0 : stayProb solanVieille2002 none a = 0 := by linarith
        rw [hst0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsingle, mul_one]
    unfold jointLaw FinDist.productD
    dsimp only
    rw [Fin.prod_univ_four, periodTwoProfile_eq_quittingPeriodTwoProfile]
    unfold quittingPeriodTwoProfile quittingPeriodTwoStrategy quittingPhaseDist boolFinDist
    by_cases he : h.length % 2 = 0 <;> simp [he, phase0, phase1] <;> norm_num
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
    let st0 : Σ s, JointAction (@quittingAction Player) s := ⟨none, fun _ => false⟩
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
      simpa [hz, htail] using hs
    have hstep1 : discounted str1 l =
        l * c1 + (1 - l) * (c1 + (9 / 16 : ℝ) * discounted str0 l) := by
      have hs := StochasticBellman.discounted_eq_one_step hb1 hl0 (le_of_lt hl1)
      have hz : str1 0 = c1 := (sv_stage_zero_even_odd i (h := [st0])).2 rfl
      have hfn : (fun t => str1 (t + 1)) = fun t => c1 + (9 / 16 : ℝ) * str0 t :=
        funext fun t => by
          have hrec := sv_stage_succ_even_odd i t (h := [st0]) st0
          have hinv := sv_stage_phase_invariant i t (h₁ := [st0, st0]) (h₂ := []) rfl none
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
      simpa [hz, htail] using hs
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
      -- Every stage payoff of raw Solan-Vieille has |r| ≤ 4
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
            rw [quitting_stagePayoff_none]
            split_ifs
            · exact_mod_cast rawPayoff_abs_le_four (maskEquiv (fun j => a j)) i
            · simp [solanVieilleQuittingGame]
          | some b =>
            exact_mod_cast rawPayoff_abs_le_four (maskEquiv b) i
        | succ m ih =>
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
      have hlin : (175 / 256 : ℝ) *
          (discounted str0 l - (c0 + (9 / 16 : ℝ) * c1) / (175 / 256 : ℝ)) =
          -(9 / 16 : ℝ) * l * (c1 + (9 / 16 : ℝ) * (2 - l) * discounted str0 l) := by
        have hcomb : discounted str0 l =
            c0 + (1 - l) * (9 / 16 : ℝ) * (c1 + (1 - l) * (9 / 16 : ℝ) * discounted str0 l) := by
          linarith [hstep0, hstep1]
        linarith [hcomb]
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
    · linarith
    · intro τ
      have hdev := solanVieille_any_deviation_discounted_le_value0_add_regret i
        (Function.update periodTwoProfile i τ)
        (fun j hj => Function.update_of_ne hj) hl0 (le_of_lt hl1)
      have hlow : (value0 rawPayoff phase0 phase1 i : ℝ) - gap / 2 ≤ discounted str0 l := by
        have := (abs_le.mp herr).1
        linarith
      dsimp only [gap] at hlow
      linarith [hdev, hlow, hgap]

end SolanVieilleSanity

end Uniform.Frontier.Cardozo
