/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.AbsorbingModel
public import Uniform.Frontier.Cardozo.ExitDecomposition
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.MathEconLib991SolanVieille
public import Uniform.MathEconLib991UG2Bridge
public import Mathlib.Data.Fin.VecNotation

/-!
# Low-Player, Quitting, and Solan--Vieille Sanity Checks (Cardozo 2026 Stepping Stones)

Establishes complete, unconditional uniform-equilibrium existence results for foundational
subclasses of finite absorbing stochastic games and validates the Cardozo operators against
UNIFORM's existing Solan--Vieille (2002/2003) four-player quitting-game witness:

* **0-player and 1-player absorbing games** (`exists_uniform_equilibrium_absorbing_one_player`,
  `exists_uniform_equilibrium_absorbing_subsingleton`): exact optimal pure stationary equilibrium
  via `isUniformEquilibrium_of_stationary_safe` and `isUniformEquilibrium_of_stationary_pos_hazard`.
* **All-safe (repeated) absorbing games** (`isUniformEquilibrium_of_all_safe_nash`): every one-stage
  mixed Nash equilibrium of `G.stageGame s₀` induces a uniform equilibrium.
* **General `n`-player quitting-game stationary and stage-0 threat criteria**
  (`isUniformEquilibrium_quitting_allContinue`, `isUniformEquilibrium_quitting_pure`,
  `isUniformEquilibrium_quitting_stage0_threat`).
* **Complete 2-player quitting-game uniform equilibrium theorem**
  (`exists_uniform_equilibrium_quitting_two_player`): unconditional existence for every
  `Q : QuittingGame (Fin 2)`, handling all 4 pure equilibria, the mixed positive-hazard regime,
  and the non-stationary 4-cycle via stage-0 play plus post-survival ε-quitting punishment.
* **3-player non-rectangular cyclic quitting witness** (`threePlayerMatchingQuitting`): concrete
  3-player quitting game closed by an exact mixed stationary positive-hazard uniform equilibrium.
* **Solan--Vieille (2002/2003) witness alignment**: proves `solanVieille2002` satisfies
  `IsAbsorbingGame`, matches `hazard` at `phase0` to `1 - survival`, and verifies
  `discounted_stationary_live_eq_cardozo_ratio`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991 Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Complete 0-Player and 1-Player Finite Absorbing Uniform Equilibrium -/

section SubsingletonPlayers

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- In any finite absorbing game with at most one player (`[Subsingleton I]`), a uniform
equilibrium payoff exists unconditionally. -/
theorem exists_uniform_equilibrium_absorbing_subsingleton [Subsingleton I]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let pureJA : A s₀ i₀ → JointAction A s₀ := fun a j =>
      (Subsingleton.elim i₀ j) ▸ a
    let actionVal : A s₀ i₀ → ℝ := fun a =>
      if 0 < exitProb G s₀ (pureJA a) then
        exitReward G s₀ i₀ (pureJA a) / exitProb G s₀ (pureJA a)
      else
        (G.stageGame s₀).payoff i₀ (pureJA a)
    obtain ⟨aStar, -, haStar⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (A s₀ i₀)) actionVal Finset.univ_nonempty
    let xStar : MixedRow A s₀ := fun j =>
      (Subsingleton.elim i₀ j) ▸ FinDist.pure aStar
    have hprod_eq : ∀ a : A s₀ i₀,
        FinDist.productD (soloRow xStar i₀ a) = FinDist.pure (pureJA a) := by
      intro a
      ext b
      unfold FinDist.productD soloRow FinDist.pure
      dsimp only
      have hcard : (Finset.univ : Finset I) = {i₀} := by
        ext j
        simp [Subsingleton.elim j i₀]
      rw [hcard, Finset.prod_singleton]
      simp only [Function.update_self]
      have heq_iff : (pureJA a = b) ↔ (a = b i₀) := by
        constructor
        · intro h; subst h; simp [pureJA]
        · intro h
          funext j
          have hji : j = i₀ := Subsingleton.elim j i₀
          subst hji
          simpa [pureJA] using h
      by_cases h1 : a = b i₀
      · have h2 : pureJA a = b := heq_iff.mpr h1
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
            ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      · have h2 : pureJA a ≠ b := fun hp => h1 (heq_iff.mp hp)
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
            ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
    have hprod_xStar : FinDist.productD xStar = FinDist.pure (pureJA aStar) := by
      have hsolo : soloRow xStar i₀ aStar = xStar := by
        funext j
        have hji : j = i₀ := Subsingleton.elim j i₀
        subst hji
        simp [soloRow, xStar]
      rw [← hsolo]
      exact hprod_eq aStar
    have hsoloHaz : ∀ a : A s₀ i₀,
        soloHazard G s₀ xStar i₀ a = exitProb G s₀ (pureJA a) := by
      intro a
      unfold soloHazard hazard
      rw [hprod_eq a, FinDist.expect_pure]
    have hsoloRew : ∀ a : A s₀ i₀,
        soloExitReward G s₀ xStar i₀ a = exitReward G s₀ i₀ (pureJA a) := by
      intro a
      unfold soloExitReward expectedExitReward
      rw [hprod_eq a, FinDist.expect_pure]
    have hsoloLive : ∀ a : A s₀ i₀,
        soloLiveMean G s₀ xStar i₀ a = (G.stageGame s₀).payoff i₀ (pureJA a) := by
      intro a
      unfold soloLiveMean liveMean
      rw [hprod_eq a, FinDist.expect_pure]
    have hhaz_star : hazard G s₀ xStar = exitProb G s₀ (pureJA aStar) := by
      unfold hazard
      rw [hprod_xStar, FinDist.expect_pure]
    have hrew_star : expectedExitReward G s₀ xStar i₀ = exitReward G s₀ i₀ (pureJA aStar) := by
      unfold expectedExitReward
      rw [hprod_xStar, FinDist.expect_pure]
    have hlive_star : liveMean G s₀ xStar i₀ = (G.stageGame s₀).payoff i₀ (pureJA aStar) := by
      unfold liveMean
      rw [hprod_xStar, FinDist.expect_pure]
    by_cases hpos : 0 < exitProb G s₀ (pureJA aStar)
    · have hq : 0 < hazard G s₀ xStar := by rwa [hhaz_star]
      have hval_star : expectedExitReward G s₀ xStar i₀ / hazard G s₀ xStar = actionVal aStar := by
        rw [hrew_star, hhaz_star]
        simp [actionVal, hpos]
      refine ⟨extendPayoff G s₀ (fun i => expectedExitReward G s₀ xStar i / hazard G s₀ xStar), ?_⟩
      refine isUniformEquilibrium_of_stationary_pos_hazard hAbs xStar hq ?_ ?_
      · intro i a ha
        have hi : i = i₀ := Subsingleton.elim i i₀
        subst hi
        rw [soloScore_eq_sub, hsoloRew, hsoloHaz, hval_star]
        rw [hsoloHaz] at ha
        have hle := haStar a (Finset.mem_univ a)
        simp only [actionVal, ha, ↓reduceIte] at hle
        have hmul := (div_le_iff₀ ha).mp hle
        linarith
      · intro i a ha0
        have hi : i = i₀ := Subsingleton.elim i i₀
        subst hi
        rw [hsoloLive, hval_star]
        rw [hsoloHaz] at ha0
        have hnotpos : ¬ 0 < exitProb G s₀ (pureJA a) := by linarith
        have hle := haStar a (Finset.mem_univ a)
        simpa [actionVal, hnotpos] using hle
    · have h0 : exitProb G s₀ (pureJA aStar) = 0 :=
        le_antisymm (not_lt.mp hpos) (exitProb_nonneg G s₀ _)
      have hSafe : IsSafeProduct G s₀ xStar := by
        unfold IsSafeProduct
        rw [hhaz_star, h0]
      have hval_star : liveMean G s₀ xStar i₀ = actionVal aStar := by
        rw [hlive_star]
        simp [actionVal, hpos]
      refine ⟨extendPayoff G s₀ (liveMean G s₀ xStar), ?_⟩
      refine isUniformEquilibrium_of_stationary_safe hAbs xStar hSafe ?_ ?_
      · intro i a ha
        have hi : i = i₀ := Subsingleton.elim i i₀
        subst hi
        rw [soloScore_eq_sub, hsoloRew, hsoloHaz, hval_star]
        rw [hsoloHaz] at ha
        have hle := haStar a (Finset.mem_univ a)
        simp only [actionVal, ha, ↓reduceIte] at hle
        have hmul := (div_le_iff₀ ha).mp hle
        linarith
      · intro i a ha0
        have hi : i = i₀ := Subsingleton.elim i i₀
        subst hi
        rw [hsoloLive, hval_star]
        rw [hsoloHaz] at ha0
        have hnotpos : ¬ 0 < exitProb G s₀ (pureJA a) := by linarith
        have hle := haStar a (Finset.mem_univ a)
        simpa [actionVal, hnotpos] using hle
  · have : IsEmpty I := not_nonempty_iff.mp hI
    refine ⟨extendPayoff G s₀ (fun i => isEmptyElim i), ?_⟩
    rw [isUniformEquilibriumPayoff_extend_iff hAbs]
    intro ε _
    refine ⟨fun i => isEmptyElim i, 1, Nat.one_pos, fun _ _ i => isEmptyElim i⟩

/-- Corollary: every 1-player (`Fintype.card I = 1`) finite absorbing game admits a uniform
equilibrium payoff. -/
theorem exists_uniform_equilibrium_absorbing_one_player
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) (hcard : Fintype.card I = 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact exists_uniform_equilibrium_absorbing_subsingleton G s₀ hAbs

/-- All-safe (purely repeated) absorbing games: if every joint action at `s₀` has zero exit
probability, any one-stage mixed Nash equilibrium `x` of `G.stageGame s₀` yields a uniform
equilibrium payoff `extendPayoff G s₀ (liveMean G s₀ x)`. -/
theorem isUniformEquilibrium_of_all_safe_nash
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (hAllSafe : ∀ a : JointAction A s₀, exitProb G s₀ a = 0)
    (x : MixedRow A s₀)
    (hNash : ∀ i (a : A s₀ i), soloLiveMean G s₀ x i a ≤ liveMean G s₀ x i) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ (liveMean G s₀ x)) := by
  have hSafe : IsSafeProduct G s₀ x := by
    unfold IsSafeProduct hazard
    rw [FinDist.expect_congr _ hAllSafe, FinDist.expect_const]
  refine isUniformEquilibrium_of_stationary_safe hAbs x hSafe ?_ ?_
  · intro i a ha
    exfalso
    have h0 : soloHazard G s₀ x i a = 0 := by
      unfold soloHazard hazard
      rw [FinDist.expect_congr _ hAllSafe, FinDist.expect_const]
    linarith
  · intro i a _
    exact hNash i a

end SubsingletonPlayers

/-! ## 2. Quitting-Game Helper Identities and Pure/Stage-0 Threat Equilibria -/

section QuittingGeneral

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Explicit view of a live quitting joint action as a Boolean profile `I → Bool`. -/
def toBoolProfile (a : JointAction (@quittingAction I) none) : I → Bool := a

/-- Explicit view of a Boolean profile `I → Bool` as a live quitting joint action. -/
def ofBoolProfile (b : I → Bool) : JointAction (@quittingAction I) none := b

@[simp] theorem toBoolProfile_ofBoolProfile (b : I → Bool) :
    toBoolProfile (ofBoolProfile b) = b := rfl

@[simp] theorem ofBoolProfile_toBoolProfile (a : JointAction (@quittingAction I) none) :
    ofBoolProfile (toBoolProfile a) = a := rfl

/-- At an absorbing quitting state `some b`, `absorbingPayoff` equals `(Q.payoff b i : ℝ)`. -/
@[simp]
theorem quittingGame_absorbingPayoff (Q : QuittingGame I) (b : I → Bool) (i : I) :
    absorbingPayoff Q.toStochasticGame (some b) i = (Q.payoff b i : ℝ) := by
  simp [absorbingPayoff, QuittingGame.toStochasticGame, Game.ofRat, quittingPayoff]

/-- At the live quitting state `none`, `exitProb` is `1` if some player quits and `0` otherwise. -/
theorem quittingGame_exitProb_eq (Q : QuittingGame I)
    (a : JointAction (@quittingAction I) none) :
    exitProb Q.toStochasticGame none a =
      if ∃ j : I, toBoolProfile a j = true then 1 else 0 := by
  classical
  unfold exitProb stayProb QuittingGame.toStochasticGame Game.ofRat quittingTransition
  dsimp only
  by_cases hq : ∃ j : I, toBoolProfile a j = true
  · have hq' : ∃ j : I, a j = true := hq
    simp [hq, hq', FinDist.pure]
  · have hq' : ¬ ∃ j : I, a j = true := hq
    simp [hq, hq', FinDist.pure]

/-- At the live quitting state `none`, `exitReward` is `Q.payoff (toBoolProfile a) i` on quitting
and `0` on all-continue. -/
theorem quittingGame_exitReward_eq (Q : QuittingGame I) (i : I)
    (a : JointAction (@quittingAction I) none) :
    exitReward Q.toStochasticGame none i a =
      if ∃ j : I, toBoolProfile a j = true then (Q.payoff (toBoolProfile a) i : ℝ) else 0 := by
  classical
  unfold exitReward
  by_cases hq : ∃ j : I, toBoolProfile a j = true
  · have hq' : ∃ j : I, a j = true := hq
    simp only [hq, ↓reduceIte]
    have hmem : (some (toBoolProfile a) : QuittingState I) ∈
        (Finset.univ : Finset (QuittingState I)).erase none :=
      Finset.mem_erase.mpr ⟨Option.some_ne_none _, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (some (toBoolProfile a))]
    · have hpmf : (Q.toStochasticGame.transition none a).pmf (some (toBoolProfile a)) = 1 := by
        unfold QuittingGame.toStochasticGame Game.ofRat quittingTransition
        dsimp only
        simp [hq', FinDist.pure, toBoolProfile]
      rw [hpmf, one_mul, quittingGame_absorbingPayoff]
    · intro s _ hs
      have hpmf : (Q.toStochasticGame.transition none a).pmf s = 0 := by
        unfold QuittingGame.toStochasticGame Game.ofRat quittingTransition
        dsimp only
        simp only [hq', ↓reduceDIte, FinDist.pure]
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq.symm hs
      rw [hpmf, zero_mul]
    · intro hnot; exact absurd hmem hnot
  · have hq' : ¬ ∃ j : I, a j = true := hq
    simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsne : s ≠ none := Finset.ne_of_mem_erase hs
    have hpmf : (Q.toStochasticGame.transition none a).pmf s = 0 := by
      unfold QuittingGame.toStochasticGame Game.ofRat quittingTransition
      dsimp only
      simp [hq', FinDist.pure, Ne.symm hsne]
    rw [hpmf, zero_mul]

/-- At the live quitting state `none`, stage payoff is `Q.payoff (toBoolProfile a) i` on quitting
and `Q.continuation i` on all-continue. -/
theorem quittingGame_payoff_none_eq (Q : QuittingGame I) (i : I)
    (a : JointAction (@quittingAction I) none) :
    (Q.toStochasticGame.stageGame none).payoff i a =
      if ∃ j : I, toBoolProfile a j = true then
        (Q.payoff (toBoolProfile a) i : ℝ)
      else (Q.continuation i : ℝ) := by
  classical
  unfold QuittingGame.toStochasticGame Game.ofRat quittingPayoff
  dsimp only
  by_cases hq : ∃ j : I, toBoolProfile a j = true
  · have hq' : ∃ j : I, a j = true := hq
    simp only [hq, hq', ↓reduceDIte, ↓reduceIte]
    rfl
  · have hq' : ¬ ∃ j : I, a j = true := hq
    simp only [hq, hq', ↓reduceDIte, ↓reduceIte]

/-- Pure product row at `none` for a Boolean action profile `b : I → Bool`. -/
def pureQuittingRow (b : I → Bool) : MixedRow (@quittingAction I) none :=
  fun i => @FinDist.pure Bool _ _ (b i)

lemma expect_productD_pureQuittingRow (b : I → Bool)
    (f : JointAction (@quittingAction I) none → ℝ) :
    (FinDist.productD (pureQuittingRow b)).expect f = f (ofBoolProfile b) := by
  classical
  unfold FinDist.expect
  rw [Finset.sum_eq_single (ofBoolProfile b)]
  · have hpmf : (FinDist.productD (pureQuittingRow b)).pmf (ofBoolProfile b) = 1 := by
      unfold FinDist.productD pureQuittingRow FinDist.pure ofBoolProfile
      simp
    rw [hpmf, one_mul]
  · intro a _ ha
    have hne : ∃ j : I, toBoolProfile a j ≠ b j := by
      by_contra hall
      push Not at hall
      apply ha
      funext j
      exact hall j
    obtain ⟨j, hj⟩ := hne
    have hpmf : (FinDist.productD (pureQuittingRow b)).pmf a = 0 := by
      unfold FinDist.productD pureQuittingRow FinDist.pure
      dsimp only
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hj' : b j ≠ toBoolProfile a j := Ne.symm hj
      simp [toBoolProfile] at hj'
      simp [hj']
    rw [hpmf, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Explicit view of a live quitting action for player `i` as a `Bool`. -/
def toBoolAction {i : I} (a : quittingAction none i) : Bool := a

/-- Explicit view of a `Bool` as a live quitting action for player `i`. -/
def ofBoolAction {i : I} (b : Bool) : quittingAction none i := b

@[simp] theorem toBoolAction_ofBoolAction {i : I} (b : Bool) :
    toBoolAction (i := i) (ofBoolAction b) = b := rfl

@[simp] theorem ofBoolAction_toBoolAction {i : I} (a : quittingAction none i) :
    ofBoolAction (toBoolAction a) = a := rfl

lemma soloRow_pureQuittingRow (b : I → Bool) (i : I) (a : quittingAction none i) :
    soloRow (pureQuittingRow b) i a = pureQuittingRow (Function.update b i (toBoolAction a)) := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj
    ext c
    simp only [soloRow, pureQuittingRow, Function.update_self, FinDist.pure]
    change (if a = c then (1 : ℝ) else 0) = if toBoolAction a = toBoolAction c then 1 else 0
    have hiff : (a = c) ↔ (toBoolAction a = toBoolAction c) := Iff.rfl
    by_cases h1 : a = c
    · have h2 : toBoolAction a = toBoolAction c := hiff.mp h1
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
    · have h2 : toBoolAction a ≠ toBoolAction c := fun hp => h1 (hiff.mpr hp)
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
  · ext c
    simp only [soloRow, pureQuittingRow, Function.update_of_ne hj]

/-- All-continue stationary uniform equilibrium criterion for any `n`-player quitting game. -/
theorem isUniformEquilibrium_quitting_allContinue (Q : QuittingGame I)
    (hNoQuit : ∀ i : I, (Q.payoff (Function.update (fun _ => false) i true) i : ℝ) ≤
      (Q.continuation i : ℝ)) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.continuation i : ℝ))) := by
  let x := pureQuittingRow (fun _ : I => false)
  have hSafe : IsSafeProduct Q.toStochasticGame none x := by
    unfold IsSafeProduct hazard
    rw [expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
    simp
  have hLiveEq : liveMean Q.toStochasticGame none x = fun i => (Q.continuation i : ℝ) := by
    funext i
    unfold liveMean
    rw [expect_productD_pureQuittingRow, quittingGame_payoff_none_eq]
    simp
  rw [← hLiveEq]
  refine isUniformEquilibrium_of_stationary_safe (quittingGame_isAbsorbingGame Q) x hSafe ?_ ?_
  · intro i a ha
    rw [hLiveEq, soloScore_eq_sub]
    have hha : soloHazard Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update (fun _ : I => false) i (toBoolAction a) j = true
        then 1 else 0 := by
      unfold soloHazard hazard
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
      rfl
    have hra : soloExitReward Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update (fun _ : I => false) i (toBoolAction a) j = true then
          (Q.payoff (Function.update (fun _ : I => false) i (toBoolAction a)) i : ℝ)
        else 0 := by
      unfold soloExitReward expectedExitReward
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitReward_eq]
      rfl
    cases hb : toBoolAction a with
    | false =>
      rw [hb] at hha
      have hf : Function.update (fun _ : I => false) i false = fun _ => false :=
        Function.update_eq_self i _
      rw [hf] at hha
      simp at hha
      linarith
    | true =>
      rw [hb] at hha hra
      have hex : ∃ j : I, Function.update (fun _ : I => false) i true j = true := ⟨i, by simp⟩
      simp only [hex, ↓reduceIte] at hha hra
      rw [hha, hra, one_mul]
      linarith [hNoQuit i]
  · intro i a ha0
    rw [hLiveEq]
    have hha : soloHazard Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update (fun _ : I => false) i (toBoolAction a) j = true
        then 1 else 0 := by
      unfold soloHazard hazard
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
      rfl
    have hla : soloLiveMean Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update (fun _ : I => false) i (toBoolAction a) j = true then
          (Q.payoff (Function.update (fun _ : I => false) i (toBoolAction a)) i : ℝ)
        else (Q.continuation i : ℝ) := by
      unfold soloLiveMean liveMean
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_payoff_none_eq]
      rfl
    cases hb : toBoolAction a with
    | false =>
      rw [hb] at hla
      have hf : Function.update (fun _ : I => false) i false = fun _ => false :=
        Function.update_eq_self i _
      rw [hf] at hla
      simp [hla]
    | true =>
      exfalso
      rw [hb] at hha
      have hex : ∃ j : I, Function.update (fun _ : I => false) i true j = true := ⟨i, by simp⟩
      simp only [hex, ↓reduceIte] at hha
      linarith

/-- Pure positive-hazard stationary uniform equilibrium criterion for any `n`-player quitting game:
if `b` has at least one quitter and no unilateral flip yields a higher absorbing (or continuation)
payoff, then `b` delivers a uniform equilibrium. -/
theorem isUniformEquilibrium_quitting_pure (Q : QuittingGame I) (b : I → Bool)
    (hb : ∃ j : I, b j = true)
    (hDev : ∀ i : I, ∀ a : Bool,
      (if ∃ j : I, Function.update b i a j = true then
        (Q.payoff (Function.update b i a) i : ℝ)
      else
        (Q.continuation i : ℝ)) ≤ (Q.payoff b i : ℝ)) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.payoff b i : ℝ))) := by
  let x := pureQuittingRow b
  have hq : hazard Q.toStochasticGame none x = 1 := by
    unfold hazard
    rw [expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
    simp [hb]
  have hrew : ∀ i, expectedExitReward Q.toStochasticGame none x i = (Q.payoff b i : ℝ) := by
    intro i
    unfold expectedExitReward
    rw [expect_productD_pureQuittingRow, quittingGame_exitReward_eq]
    simp [hb]
  have hEq : (fun i => expectedExitReward Q.toStochasticGame none x i /
      hazard Q.toStochasticGame none x) = fun i => (Q.payoff b i : ℝ) := by
    funext i; rw [hrew, hq, div_one]
  rw [← hEq]
  refine isUniformEquilibrium_of_stationary_pos_hazard (quittingGame_isAbsorbingGame Q) x
    (by rw [hq]; norm_num) ?_ ?_
  · intro i a ha
    rw [hrew, hq, div_one, soloScore_eq_sub]
    have hha : soloHazard Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update b i a j = true then 1 else 0 := by
      unfold soloHazard hazard
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
      rfl
    have hra : soloExitReward Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update b i a j = true then
          (Q.payoff (Function.update b i a) i : ℝ)
        else 0 := by
      unfold soloExitReward expectedExitReward
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitReward_eq]
      rfl
    rw [hha] at ha
    split_ifs at ha with hex
    · rw [hha, hra]
      simp only [hex, ↓reduceIte, one_mul]
      have hd := hDev i a
      simp only [hex, ↓reduceIte] at hd
      linarith
    · linarith
  · intro i a ha0
    rw [hrew, hq, div_one]
    have hha : soloHazard Q.toStochasticGame none x i a =
        if ∃ j : I, Function.update b i (toBoolAction a) j = true then 1 else 0 := by
      unfold soloHazard hazard
      dsimp only [x]
      rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_exitProb_eq]
      rfl
    rw [hha] at ha0
    have hno : ¬ ∃ j : I, Function.update b i (toBoolAction a) j = true := by
      intro hex
      simp [hex] at ha0
    unfold soloLiveMean liveMean
    dsimp only [x]
    rw [soloRow_pureQuittingRow, expect_productD_pureQuittingRow, quittingGame_payoff_none_eq]
    have hd := hDev i (toBoolAction a)
    simp only [toBoolProfile_ofBoolProfile, hno, ↓reduceIte] at hd ⊢
    exact hd

/-- Stage-0 pure-absorbing profile with post-survival stationary punishment `xPun`: at `h = []`
play pure `b` (absorbing immediately under compliance); at any surviving history `h ≠ []`, play
`stationaryProfile none xPun`. -/
def stage0ThreatProfile (b : I → Bool) (xPun : MixedRow (@quittingAction I) none) :
    Profile (@quittingAction I) :=
  fun i h s =>
    match s with
    | none => if h = [] then @FinDist.pure Bool _ _ (b i) else xPun i
    | some _ => @FinDist.pure Unit _ _ ()

/-- **General `n`-Player Stage-0 Threat Equilibrium Constructor:**
Suppose pure profile `b` has a unique quitter `k` (`b k = true`, `∀ j ≠ k, b j = false`).
If every non-quitter `j ≠ k` cannot gain by quitting at stage 0, AND for every `ε > 0` there is
a stationary post-survival punishment `xPun` holding `k` to `bestSoloReceiptLe` and safe-action
bound at `Q.payoff b k + ε`, then `b`'s absorbing payoff is a uniform equilibrium payoff. -/
theorem isUniformEquilibrium_quitting_stage0_threat (Q : QuittingGame I) (b : I → Bool) (k : I)
    (hk : b k = true) (hothers : ∀ j : I, j ≠ k → b j = false)
    (hNonQuitters : ∀ j : I, j ≠ k →
      (Q.payoff (Function.update b j true) j : ℝ) ≤ (Q.payoff b j : ℝ))
    (hPunish : ∀ ε : ℝ, 0 < ε → ∃ xPun : MixedRow (@quittingAction I) none,
      bestSoloReceiptLe Q.toStochasticGame none xPun k ((Q.payoff b k : ℝ) + ε) ∧
      ∀ a : quittingAction none k, soloHazard Q.toStochasticGame none xPun k a = 0 →
        soloLiveMean Q.toStochasticGame none xPun k a ≤ (Q.payoff b k : ℝ) + ε) :
    Q.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff Q.toStochasticGame none (fun i => (Q.payoff b i : ℝ))) := by
  classical
  let G := Q.toStochasticGame
  have hAbs := quittingGame_isAbsorbingGame Q
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  intro ε hε
  obtain ⟨xPun, hPunRec, hPunSafe⟩ := hPunish (ε / 2) (half_pos hε)
  let σ := stage0ThreatProfile b xPun
  have hjoint0_eq : jointLaw σ [] none = FinDist.productD (pureQuittingRow b) := by
    unfold jointLaw
    refine congrArg FinDist.productD ?_
    funext i
    ext c
    simp only [σ, stage0ThreatProfile, pureQuittingRow, ↓reduceIte, FinDist.pure]
  have hb_ex : ∃ j : I, b j = true := ⟨k, hk⟩
  have hstay_b : stayProb G none (ofBoolProfile b) = 0 := by
    have := stayProb_add_exitProb G none (ofBoolProfile b)
    rw [quittingGame_exitProb_eq] at this
    simp only [toBoolProfile_ofBoolProfile, hb_ex, ↓reduceIte] at this
    linarith
  have hstream_comp : ∀ (i : I) (t : ℕ), G.stream none σ i t = (Q.payoff b i : ℝ) := by
    intro i t
    cases t with
    | zero =>
      unfold Game.stream Game.stage
      rw [hjoint0_eq, expect_productD_pureQuittingRow, quittingGame_payoff_none_eq]
      simp [hb_ex]
    | succ m =>
      unfold Game.stream
      rw [stage_succ_live_eq hAbs, hjoint0_eq, expect_productD_pureQuittingRow,
        quittingGame_exitReward_eq, hstay_b]
      simp [hb_ex]
  let zPun : ℝ := (Q.payoff b k : ℝ) + ε / 2
  have hzPun_bound : |zPun| ≤ G.payoffBound + ε / 2 := by
    have h1 : |(Q.payoff b k : ℝ)| ≤ G.payoffBound := by
      simpa [G, quittingGame_absorbingPayoff] using
        abs_absorbingPayoff_le_payoffBound Q.toStochasticGame (some b) k
    have h2 := abs_add_le (Q.payoff b k : ℝ) (ε / 2)
    rw [abs_of_pos (half_pos hε)] at h2
    linarith
  let posSet : Finset Bool := Finset.univ.filter (fun a => 0 < soloHazard G none xPun k a)
  have hPunBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ' : Strategy (@quittingAction I) k) (m : ℕ),
      centeredCum G (Function.update (stationaryProfile none xPun) k τ') k zPun m [] none ≤ C := by
    by_cases hne : posSet.Nonempty
    · let pMin : ℝ := posSet.inf' hne (soloHazard G none xPun k)
      have hpMin_pos : 0 < pMin := by
        obtain ⟨a₀, ha₀, heq⟩ := Finset.exists_min_image posSet (soloHazard G none xPun k) hne
        have hinf : pMin = soloHazard G none xPun k a₀ :=
          le_antisymm (Finset.inf'_le _ ha₀) (Finset.le_inf' hne _ heq)
        rw [hinf]
        exact (Finset.mem_filter.mp ha₀).2
      let C : ℝ := (2 * G.payoffBound + ε / 2) / pMin
      have hC : 0 ≤ C := div_nonneg (by linarith [G.payoffBound_nonneg, hε]) (le_of_lt hpMin_pos)
      refine ⟨C, hC, fun τ' m => ?_⟩
      by_cases hm : m = 0
      · subst hm; simp [centeredCum, hC]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hm1)
        have havg := average_update_stationary_le hAbs xPun k zPun C hC
          (fun a => by
            by_cases hp : 0 < soloHazard G none xPun k a
            · exact hPunRec a hp
            · have h0 : soloHazard G none xPun k a = 0 :=
                le_antisymm (not_lt.mp hp) (soloHazard_nonneg G none xPun k a)
              rw [soloScore_eq_sub, h0, zero_mul, sub_zero]
              have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G none
                (soloRow xPun k a) k
              change |soloExitReward G none xPun k a| ≤
                soloHazard G none xPun k a * G.payoffBound at habs
              rw [h0, zero_mul] at habs
              exact (abs_le.mp habs).2)
          (fun a => by
            by_cases hp : 0 < soloHazard G none xPun k a
            · have hmem : a ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩
              have hge : pMin ≤ soloHazard G none xPun k a := Finset.inf'_le _ hmem
              have hg : |soloLiveMean G none xPun k a| ≤ G.payoffBound :=
                abs_liveMean_le_payoffBound G none (soloRow xPun k a) k
              have hdiff : soloLiveMean G none xPun k a - zPun ≤ 2 * G.payoffBound + ε / 2 := by
                linarith [(abs_le.mp hg).2, (abs_le.mp hzPun_bound).1]
              have hratio : 1 ≤ soloHazard G none xPun k a / pMin :=
                (one_le_div hpMin_pos).mpr hge
              calc soloLiveMean G none xPun k a - zPun
                  ≤ 1 * (2 * G.payoffBound + ε / 2) := by linarith
                _ ≤ (soloHazard G none xPun k a / pMin) * (2 * G.payoffBound + ε / 2) :=
                    mul_le_mul_of_nonneg_right hratio (by linarith [G.payoffBound_nonneg, hε])
                _ = soloHazard G none xPun k a * C := by dsimp only [C]; ring
            · have h0 : soloHazard G none xPun k a = 0 :=
                le_antisymm (not_lt.mp hp) (soloHazard_nonneg G none xPun k a)
              rw [h0, zero_mul]
              dsimp only [G, zPun] at h0 ⊢
              linarith [hPunSafe a h0])
          τ' hm1
        rw [average_stream_eq_cumStage_div, div_le_iff₀ hmpos] at havg
        unfold centeredCum
        have hmul : (zPun + C / (m : ℝ)) * (m : ℝ) = (m : ℝ) * zPun + C := by
          field_simp [ne_of_gt hmpos]
        linarith
    · refine ⟨0, le_rfl, fun τ' m => ?_⟩
      by_cases hm : m = 0
      · subst hm; simp [centeredCum]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hm1)
        have havg := average_update_stationary_le hAbs xPun k zPun 0 le_rfl
          (fun a => by
            have h0 : soloHazard G none xPun k a = 0 :=
              le_antisymm (not_lt.mp fun hp => hne ⟨a, Finset.mem_filter.mpr
                ⟨Finset.mem_univ a, hp⟩⟩) (soloHazard_nonneg G none xPun k a)
            rw [soloScore_eq_sub, h0, zero_mul, sub_zero]
            have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G none
              (soloRow xPun k a) k
            change |soloExitReward G none xPun k a| ≤
              soloHazard G none xPun k a * G.payoffBound at habs
            rw [h0, zero_mul] at habs
            exact (abs_le.mp habs).2)
          (fun a => by
            have h0 : soloHazard G none xPun k a = 0 :=
              le_antisymm (not_lt.mp fun hp => hne ⟨a, Finset.mem_filter.mpr
                ⟨Finset.mem_univ a, hp⟩⟩) (soloHazard_nonneg G none xPun k a)
            rw [h0, zero_mul]
            dsimp only [G, zPun] at h0 ⊢
            linarith [hPunSafe a h0])
          τ' hm1
        rw [average_stream_eq_cumStage_div, div_le_iff₀ hmpos, zero_div, add_zero] at havg
        unfold centeredCum
        linarith
  obtain ⟨C, hC_nn, hC_bound⟩ := hPunBound
  let Ctot : ℝ := 2 * G.payoffBound + C
  obtain ⟨N, hNpos, hN⟩ := exists_nat_threshold_of_const_div Ctot (half_pos hε)
  refine ⟨σ, N, hNpos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  have hbase : average (G.stream none σ i) n = (Q.payoff b i : ℝ) := by
    have hfn : G.stream none σ i = fun _ => (Q.payoff b i : ℝ) := funext (hstream_comp i)
    rw [hfn]
    exact average_const _ hn1
  constructor
  · rw [hbase, sub_self, abs_zero]
    exact le_of_lt hε
  · intro τ
    rw [hbase]
    have hcond_eq : ∀ (j : I) (τj : Strategy (@quittingAction I) j) (a : Bool),
        Game.condJointLaw (Function.update σ j τj) j [] none a =
          FinDist.productD (pureQuittingRow (Function.update b j a)) := by
      intro j τj a
      unfold Game.condJointLaw
      refine congrArg FinDist.productD ?_
      funext l
      by_cases hlj : l = j
      · subst hlj
        ext c
        simp only [pureQuittingRow, Function.update_self, FinDist.pure]
        change (if ofBoolAction (i := l) a = c then (1 : ℝ) else 0) =
          if a = toBoolAction c then 1 else 0
        have hiff : (ofBoolAction (i := l) a = c) ↔ (a = toBoolAction c) := Iff.rfl
        by_cases h1 : ofBoolAction (i := l) a = c
        · have h2 : a = toBoolAction c := hiff.mp h1
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        · have h2 : a ≠ toBoolAction c := fun hp => h1 (hiff.mpr hp)
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
      · ext c
        simp only [Function.update_of_ne hlj, σ, stage0ThreatProfile, pureQuittingRow, ↓reduceIte]
    by_cases hik : i = k
    · subst hik
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [average_stream_eq_cumStage_div, div_le_iff₀ hnpos]
      have hcum : cumStage G (Function.update σ i τ) i (m + 1) [] none =
          (τ [] none).expect (fun a =>
            (Game.condJointLaw (Function.update σ i τ) i [] none a).expect (fun c =>
              (G.stageGame none).payoff i c + (m : ℝ) * exitReward G none i c +
                stayProb G none c *
                  cumStage G (Function.update σ i τ) i m [⟨none, c⟩] none)) := by
        rw [cumStage_succ_live hAbs, Game.jointLaw_update_expect_eq_cond]
      rw [hcum]
      have hbound_each : ∀ a : Bool,
          (Game.condJointLaw (Function.update σ i τ) i [] none a).expect (fun c =>
            (G.stageGame none).payoff i c + (m : ℝ) * exitReward G none i c +
              stayProb G none c * cumStage G (Function.update σ i τ) i m [⟨none, c⟩] none) ≤
            ((m + 1 : ℕ) : ℝ) * ((Q.payoff b i : ℝ) + ε / 2) + Ctot := by
        intro a
        rw [hcond_eq i τ a, expect_productD_pureQuittingRow]
        cases a with
        | true =>
          have hupd : Function.update b i true = b := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [hk]
            · simp [hj]
          rw [hupd, quittingGame_payoff_none_eq, quittingGame_exitReward_eq, hstay_b,
            zero_mul, add_zero]
          simp only [toBoolProfile_ofBoolProfile, hb_ex, ↓reduceIte]
          have hCtot_nn : 0 ≤ Ctot := by dsimp [Ctot]; linarith [G.payoffBound_nonneg, hC_nn]
          push_cast
          nlinarith [hε, hCtot_nn]
        | false =>
          let b0 : I → Bool := Function.update b i false
          let c0 : JointAction (@quittingAction I) none := ofBoolProfile b0
          have hno : ¬ ∃ j : I, b0 j = true := by
            rintro ⟨j, hj⟩
            by_cases hji : j = i
            · subst hji; simp [b0] at hj
            · simp [b0, hji, hothers j hji] at hj
          have hex0 : exitProb G none c0 = 0 := by
            rw [quittingGame_exitProb_eq]; simp [c0, hno]
          have hstay1 : stayProb G none c0 = 1 := by
            linarith [stayProb_add_exitProb G none c0]
          have hrew0 : exitReward G none i c0 = 0 := by
            rw [quittingGame_exitReward_eq]; simp [c0, hno]
          change (G.stageGame none).payoff i c0 + (m : ℝ) * exitReward G none i c0 +
              stayProb G none c0 * cumStage G (Function.update σ i τ) i m [⟨none, c0⟩] none ≤ _
          rw [hrew0, mul_zero, add_zero, hstay1, one_mul]
          have hshift_eq : ∀ (t : ℕ) (h' : History (@quittingAction I)) (s : QuittingState I),
              G.stage (Function.update σ i τ) i t (h' ++ [⟨none, c0⟩]) s =
                G.stage (Function.update (shiftProfile 1 (stationaryProfile none xPun)) i τ)
                  i t (h' ++ [⟨none, c0⟩]) s := by
            intro t
            induction t with
            | zero =>
              intro h' s
              unfold Game.stage
              have hlaw : jointLaw (Function.update σ i τ) (h' ++ [⟨none, c0⟩]) s =
                  jointLaw (Function.update (shiftProfile 1 (stationaryProfile none xPun)) i τ)
                    (h' ++ [⟨none, c0⟩]) s := by
                refine jointLaw_congr fun j => ?_
                by_cases hj : j = i
                · subst hj; simp
                · simp only [Function.update_of_ne hj, shiftProfile]
                  cases s with
                  | none =>
                    have hne : h' ++ [⟨none, c0⟩] ≠ [] := by simp
                    simp [σ, stage0ThreatProfile, stationaryProfile, hne]
                  | some val =>
                    ext u
                    cases u
                    simp only [σ, stage0ThreatProfile, stationaryProfile,
                      Option.some_ne_none, ↓reduceIte, FinDist.pure]
                    have hu : (Classical.arbitrary (quittingAction (some val) j) : Unit) = () := rfl
                    simp [hu]
                    rfl
              rw [hlaw]
            | succ t' ih =>
              intro h' s
              rw [Game.stage_succ, Game.stage_succ]
              have hlaw : jointLaw (Function.update σ i τ) (h' ++ [⟨none, c0⟩]) s =
                  jointLaw (Function.update (shiftProfile 1 (stationaryProfile none xPun)) i τ)
                    (h' ++ [⟨none, c0⟩]) s := by
                refine jointLaw_congr fun j => ?_
                by_cases hj : j = i
                · subst hj; simp
                · simp only [Function.update_of_ne hj, shiftProfile]
                  cases s with
                  | none =>
                    have hne : h' ++ [⟨none, c0⟩] ≠ [] := by simp
                    simp [σ, stage0ThreatProfile, stationaryProfile, hne]
                  | some val =>
                    ext u
                    cases u
                    simp only [σ, stage0ThreatProfile, stationaryProfile,
                      Option.some_ne_none, ↓reduceIte, FinDist.pure]
                    have hu : (Classical.arbitrary (quittingAction (some val) j) : Unit) = () := rfl
                    simp [hu]
                    rfl
              rw [hlaw]
              refine FinDist.expect_congr _ fun a' => ?_
              refine FinDist.expect_congr _ fun s' => ?_
              exact ih (⟨s, a'⟩ :: h') s'
          have hcum_sub : cumStage G (Function.update σ i τ) i m [⟨none, c0⟩] none =
              cumStage G (Function.update (stationaryProfile none xPun) i
                (fun h'' s' => τ (h'' ++ [⟨none, c0⟩]) s')) i m [] none := by
            unfold cumStage
            refine Finset.sum_congr rfl fun t _ => ?_
            have h1 := hshift_eq t [] none
            have h2 := stage_update_shiftProfile_eq G (stationaryProfile none xPun) i τ
              (m := 1) (h₀ := [⟨none, c0⟩]) rfl t [] none
            simpa using h1.trans h2
          rw [hcum_sub]
          have hsub_le := hC_bound (fun h'' s' => τ (h'' ++ [⟨none, c0⟩]) s') m
          unfold centeredCum at hsub_le
          have hpay_le : (G.stageGame none).payoff i c0 ≤ G.payoffBound :=
            (abs_le.mp (G.abs_payoff_le_payoffBound i none c0)).2
          have hqb_le : |(Q.payoff b i : ℝ)| ≤ G.payoffBound := by
            simpa [G, quittingGame_absorbingPayoff] using
              abs_absorbingPayoff_le_payoffBound Q.toStochasticGame (some b) i
          have hqb_low : -G.payoffBound ≤ (Q.payoff b i : ℝ) := (abs_le.mp hqb_le).1
          dsimp only [zPun, Ctot] at hsub_le ⊢
          push_cast
          linarith
      have htot := (τ [] none).expect_le_const hbound_each
      have hNle := hN (m + 1) hn
      rw [div_le_iff₀ hnpos] at hNle
      linarith
    · have hstage_le : ∀ t : ℕ,
          G.stream none (Function.update σ i τ) i t ≤ (Q.payoff b i : ℝ) := by
        intro t
        have hex_upd : ∀ a : Bool, ∃ j : I, Function.update b i a j = true := fun a =>
          ⟨k, by simp [Ne.symm hik, hk]⟩
        have hdev_a : ∀ a : Bool,
            (Q.payoff (Function.update b i a) i : ℝ) ≤ (Q.payoff b i : ℝ) := by
          intro a
          cases a with
          | false =>
            have hbi : b i = false := hothers i hik
            have hupd : Function.update b i false = b := by
              funext j; by_cases hj : j = i
              · subst hj; simp [hbi]
              · simp [hj]
            rw [hupd]
          | true => exact hNonQuitters i hik
        cases t with
        | zero =>
          unfold Game.stream Game.stage
          rw [Game.jointLaw_update_expect_eq_cond]
          refine (τ [] none).expect_le_const fun a => ?_
          rw [hcond_eq i τ a, expect_productD_pureQuittingRow, quittingGame_payoff_none_eq]
          simp only [toBoolProfile_ofBoolProfile, hex_upd a, ↓reduceIte]
          exact hdev_a a
        | succ m =>
          unfold Game.stream
          rw [stage_succ_live_update_eq hAbs]
          refine (τ [] none).expect_le_const fun a => ?_
          rw [hcond_eq i τ a, expect_productD_pureQuittingRow, quittingGame_exitReward_eq]
          have hstay : stayProb G none (ofBoolProfile (Function.update b i a)) = 0 := by
            have := stayProb_add_exitProb G none (ofBoolProfile (Function.update b i a))
            rw [quittingGame_exitProb_eq] at this
            simp only [toBoolProfile_ofBoolProfile, hex_upd a, ↓reduceIte] at this
            linarith
          rw [hstay, zero_mul, add_zero]
          simp only [toBoolProfile_ofBoolProfile, hex_upd a, ↓reduceIte]
          exact hdev_a a
      have havg_le : average (G.stream none (Function.update σ i τ) i) n ≤ (Q.payoff b i : ℝ) := by
        unfold average
        rw [div_le_iff₀ hnpos]
        calc ∑ t ∈ Finset.range n, G.stream none (Function.update σ i τ) i t
            ≤ ∑ _t ∈ Finset.range n, (Q.payoff b i : ℝ) :=
              Finset.sum_le_sum fun t _ => hstage_le t
          _ = (Q.payoff b i : ℝ) * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      linarith

end QuittingGeneral

/-! ## 3. Complete 2-Player Quitting Game Uniform Equilibrium Theorem -/

section TwoPlayerQuitting

/-- Mixed action row for a 2-player quitting game with quitting probabilities `(p₀, p₁)`. -/
def row2 (p₀ p₁ : ℝ) (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) :
    MixedRow (@quittingAction (Fin 2)) none :=
  fun i => if i = 0 then boolFinDist p₀ h₀.1 h₀.2 else boolFinDist p₁ h₁.1 h₁.2

/-- Closed-form sum over `JointAction (@quittingAction (Fin 2)) none`. -/
lemma sum_fin2_quitting (f : JointAction (@quittingAction (Fin 2)) none → ℝ) :
    ∑ a : JointAction (@quittingAction (Fin 2)) none, f a =
      f (ofBoolProfile ![false, false]) + f (ofBoolProfile ![true, false]) +
      f (ofBoolProfile ![false, true]) + f (ofBoolProfile ![true, true]) := by
  let e : JointAction (@quittingAction (Fin 2)) none ≃ Bool × Bool :=
    { toFun := fun a => (toBoolProfile a 0, toBoolProfile a 1)
      invFun := fun p => ofBoolProfile ![p.1, p.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [← Equiv.sum_comp e.symm]
  simp [e, Fintype.sum_prod_type, add_assoc]
  ring

lemma productD_row2_pmf (p₀ p₁ : ℝ) (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1)
    (a : JointAction (@quittingAction (Fin 2)) none) :
    (FinDist.productD (row2 p₀ p₁ h₀ h₁)).pmf a =
      (if toBoolProfile a 0 then p₀ else 1 - p₀) *
      (if toBoolProfile a 1 then p₁ else 1 - p₁) := by
  unfold FinDist.productD row2 boolFinDist toBoolProfile
  dsimp only
  rw [Fin.prod_univ_two]
  rfl

lemma hazard_row2 (Q : QuittingGame (Fin 2)) (p₀ p₁ : ℝ)
    (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) :
    hazard Q.toStochasticGame none (row2 p₀ p₁ h₀ h₁) = p₀ + p₁ - p₀ * p₁ := by
  unfold hazard FinDist.expect
  rw [sum_fin2_quitting]
  simp only [productD_row2_pmf, quittingGame_exitProb_eq, toBoolProfile_ofBoolProfile]
  have h00 : ¬ ∃ j : Fin 2, (![false, false] : Fin 2 → Bool) j = true := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
  have h10 : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  have h01 : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
  have h11 : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  simp [h00, h10, h01, h11]
  ring

lemma expectedExitReward_row2 (Q : QuittingGame (Fin 2)) (p₀ p₁ : ℝ)
    (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (i : Fin 2) :
    expectedExitReward Q.toStochasticGame none (row2 p₀ p₁ h₀ h₁) i =
      p₀ * (1 - p₁) * (Q.payoff ![true, false] i : ℝ) +
      (1 - p₀) * p₁ * (Q.payoff ![false, true] i : ℝ) +
      p₀ * p₁ * (Q.payoff ![true, true] i : ℝ) := by
  unfold expectedExitReward FinDist.expect
  rw [sum_fin2_quitting]
  simp only [productD_row2_pmf, quittingGame_exitReward_eq, toBoolProfile_ofBoolProfile]
  have h00 : ¬ ∃ j : Fin 2, (![false, false] : Fin 2 → Bool) j = true := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
  have h10 : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  have h01 : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
  have h11 : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  simp [h00, h10, h01, h11]

lemma liveMean_row2 (Q : QuittingGame (Fin 2)) (p₀ p₁ : ℝ)
    (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (i : Fin 2) :
    liveMean Q.toStochasticGame none (row2 p₀ p₁ h₀ h₁) i =
      (1 - p₀) * (1 - p₁) * (Q.continuation i : ℝ) +
      p₀ * (1 - p₁) * (Q.payoff ![true, false] i : ℝ) +
      (1 - p₀) * p₁ * (Q.payoff ![false, true] i : ℝ) +
      p₀ * p₁ * (Q.payoff ![true, true] i : ℝ) := by
  unfold liveMean FinDist.expect
  rw [sum_fin2_quitting]
  simp only [productD_row2_pmf, quittingGame_payoff_none_eq, toBoolProfile_ofBoolProfile]
  have h00 : ¬ ∃ j : Fin 2, (![false, false] : Fin 2 → Bool) j = true := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
  have h10 : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  have h01 : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
  have h11 : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
  simp [h00, h10, h01, h11]

lemma soloRow_row2_zero (p₀ p₁ : ℝ) (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1)
    (a : quittingAction none (0 : Fin 2)) :
    soloRow (row2 p₀ p₁ h₀ h₁) 0 a =
      row2 (if toBoolAction a = true then 1 else 0) p₁
        (by cases toBoolAction a <;> norm_num) h₁ := by
  classical
  funext j
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · ext c
    simp only [soloRow, row2, Function.update_self, ↓reduceIte, boolFinDist, FinDist.pure]
    change (if a = c then (1 : ℝ) else 0) =
      if toBoolAction c = true then (if toBoolAction a = true then 1 else 0)
      else 1 - (if toBoolAction a = true then 1 else 0)
    have hiff : (a = c) ↔ (toBoolAction a = toBoolAction c) := Iff.rfl
    cases ha : toBoolAction a <;> cases hc : toBoolAction c <;>
      simp [hiff, ha, hc]
  · ext c
    simp [soloRow, row2]

lemma soloRow_row2_one (p₀ p₁ : ℝ) (h₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (h₁ : 0 ≤ p₁ ∧ p₁ ≤ 1)
    (a : quittingAction none (1 : Fin 2)) :
    soloRow (row2 p₀ p₁ h₀ h₁) 1 a =
      row2 p₀ (if toBoolAction a = true then 1 else 0) h₀
        (by cases toBoolAction a <;> norm_num) := by
  classical
  funext j
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · ext c
    simp [soloRow, row2]
  · ext c
    simp only [soloRow, row2, Function.update_self, Fin.one_eq_zero_iff, boolFinDist, FinDist.pure]
    change (if a = c then (1 : ℝ) else 0) =
      if toBoolAction c = true then (if toBoolAction a = true then 1 else 0)
      else 1 - (if toBoolAction a = true then 1 else 0)
    have hiff : (a = c) ↔ (toBoolAction a = toBoolAction c) := Iff.rfl
    cases ha : toBoolAction a <;> cases hc : toBoolAction c <;>
      simp [hiff, ha, hc]

/-- **Complete 2-Player Quitting Game Uniform Equilibrium Theorem (Unconditional):**
Every finite 2-player quitting game `Q : QuittingGame (Fin 2)` admits a uniform equilibrium
payoff `v : QuittingState (Fin 2) → Fin 2 → ℝ` in UNIFORM's full joint Cesàro-and-discounted
UG1--UG4 sense (`Game.IsUniformEquilibriumPayoff`). -/
theorem exists_uniform_equilibrium_quitting_two_player (Q : QuittingGame (Fin 2)) :
    ∃ v : QuittingState (Fin 2) → Fin 2 → ℝ,
      Q.toStochasticGame.IsUniformEquilibriumPayoff v := by
  let c0 : ℝ := (Q.continuation 0 : ℝ)
  let c1 : ℝ := (Q.continuation 1 : ℝ)
  let a0 : ℝ := (Q.payoff ![true, false] 0 : ℝ)
  let a1 : ℝ := (Q.payoff ![true, false] 1 : ℝ)
  let b0 : ℝ := (Q.payoff ![false, true] 0 : ℝ)
  let b1 : ℝ := (Q.payoff ![false, true] 1 : ℝ)
  let d0 : ℝ := (Q.payoff ![true, true] 0 : ℝ)
  let d1 : ℝ := (Q.payoff ![true, true] 1 : ℝ)
  have hAbs := quittingGame_isAbsorbingGame Q
  -- Case 1: All-continue `(C, C)` is a stationary safe equilibrium.
  by_cases h1 : a0 ≤ c0 ∧ b1 ≤ c1
  · refine ⟨_, isUniformEquilibrium_quitting_allContinue Q fun i => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hupd : Function.update (fun _ : Fin 2 => false) 0 true = ![true, false] := by
        funext j; fin_cases j <;> rfl
      rw [hupd]; exact h1.1
    · have hupd : Function.update (fun _ : Fin 2 => false) 1 true = ![false, true] := by
        funext j; fin_cases j <;> rfl
      rw [hupd]; exact h1.2
  -- Case 2: Both-quit `(Q, Q)` is a stationary positive-hazard equilibrium.
  by_cases h2 : b0 ≤ d0 ∧ a1 ≤ d1
  · refine ⟨_, isUniformEquilibrium_quitting_pure Q ![true, true] ⟨0, rfl⟩ fun i a => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases a
    · have hupd : Function.update (![true, true] : Fin 2 → Bool) 0 false = ![false, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact h2.1
    · have hupd : Function.update (![true, true] : Fin 2 → Bool) 0 true = ![true, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
    · have hupd : Function.update (![true, true] : Fin 2 → Bool) 1 false = ![true, false] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact h2.2
    · have hupd : Function.update (![true, true] : Fin 2 → Bool) 1 true = ![true, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
  -- Case 3: `(Q, C)` is a stationary positive-hazard equilibrium.
  by_cases h3 : c0 ≤ a0 ∧ d1 ≤ a1
  · refine ⟨_, isUniformEquilibrium_quitting_pure Q ![true, false] ⟨0, rfl⟩ fun i a => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases a
    · have hupd : Function.update (![true, false] : Fin 2 → Bool) 0 false = ![false, false] := by
        funext j; fin_cases j <;> rfl
      have hno : ¬ ∃ j : Fin 2, (![false, false] : Fin 2 → Bool) j = true := by
        rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
      rw [hupd]; simp only [hno, ↓reduceIte]; exact h3.1
    · have hupd : Function.update (![true, false] : Fin 2 → Bool) 0 true = ![true, false] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
    · have hupd : Function.update (![true, false] : Fin 2 → Bool) 1 false = ![true, false] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
    · have hupd : Function.update (![true, false] : Fin 2 → Bool) 1 true = ![true, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact h3.2
  -- Case 4: `(C, Q)` is a stationary positive-hazard equilibrium.
  by_cases h4 : c1 ≤ b1 ∧ d0 ≤ b0
  · refine ⟨_, isUniformEquilibrium_quitting_pure Q ![false, true] ⟨1, rfl⟩ fun i a => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases a
    · have hupd : Function.update (![false, true] : Fin 2 → Bool) 0 false = ![false, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
    · have hupd : Function.update (![false, true] : Fin 2 → Bool) 0 true = ![true, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := ⟨0, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact h4.2
    · have hupd : Function.update (![false, true] : Fin 2 → Bool) 1 false = ![false, false] := by
        funext j; fin_cases j <;> rfl
      have hno : ¬ ∃ j : Fin 2, (![false, false] : Fin 2 → Bool) j = true := by
        rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
      rw [hupd]; simp only [hno, ↓reduceIte]; exact h4.1
    · have hupd : Function.update (![false, true] : Fin 2 → Bool) 1 true = ![false, true] := by
        funext j; fin_cases j <;> rfl
      have hex : ∃ j : Fin 2, (![false, true] : Fin 2 → Bool) j = true := ⟨1, rfl⟩
      rw [hupd]; simp only [hex, ↓reduceIte]; exact le_rfl
  -- Case 5: Strict 4-cycle in one of two symmetric orientations.
  have hcyc : (c0 < a0 ∧ a1 < d1 ∧ d0 < b0 ∧ b1 < c1) ∨
      (c1 < b1 ∧ b0 < d0 ∧ d1 < a1 ∧ a0 < c0) := by
    by_cases hca : c0 < a0
    · left
      have had : a1 < d1 := by by_contra h; exact h3 ⟨le_of_lt hca, not_lt.mp h⟩
      have hdb : d0 < b0 := by by_contra h; exact h2 ⟨not_lt.mp h, le_of_lt had⟩
      have hbc : b1 < c1 := by by_contra h; exact h4 ⟨not_lt.mp h, le_of_lt hdb⟩
      exact ⟨hca, had, hdb, hbc⟩
    · right
      have hbc : c1 < b1 := by by_contra h; exact h1 ⟨not_lt.mp hca, not_lt.mp h⟩
      have hdb : b0 < d0 := by by_contra h; exact h4 ⟨le_of_lt hbc, not_lt.mp h⟩
      have had : d1 < a1 := by by_contra h; exact h2 ⟨le_of_lt hdb, not_lt.mp h⟩
      have hac : a0 < c0 := by by_contra h; exact h3 ⟨not_lt.mp h, le_of_lt had⟩
      exact ⟨hbc, hdb, had, hac⟩
  rcases hcyc with ⟨hca, had, hdb, hbc⟩ | ⟨hcb, hbd, hda, hac⟩
  · -- Orientation 1: `c0 < a0, a1 < d1, d0 < b0, b1 < c1`.
    by_cases hba : b1 < a1
    · -- Subcase 5a: `b1 < a1 < d1` -> stationary positive-hazard `(q0, 0)`.
      let q0 : ℝ := (a1 - b1) / (d1 - b1)
      have hq0_pos : 0 < q0 := div_pos (by linarith) (by linarith)
      have hq0_lt1 : q0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let x := row2 q0 0 ⟨le_of_lt hq0_pos, le_of_lt hq0_lt1⟩ ⟨le_rfl, zero_le_one⟩
      have hq : hazard Q.toStochasticGame none x = q0 := by
        rw [hazard_row2]; ring
      have hrew0 : expectedExitReward Q.toStochasticGame none x 0 = q0 * a0 := by
        rw [expectedExitReward_row2]; dsimp only [a0]; ring
      have hrew1 : expectedExitReward Q.toStochasticGame none x 1 = q0 * a1 := by
        rw [expectedExitReward_row2]; dsimp only [a1]; ring
      have hR0 : expectedExitReward Q.toStochasticGame none x 0 /
          hazard Q.toStochasticGame none x = a0 := by
        rw [hrew0, hq]; field_simp [ne_of_gt hq0_pos]
      have hR1 : expectedExitReward Q.toStochasticGame none x 1 /
          hazard Q.toStochasticGame none x = a1 := by
        rw [hrew1, hq]; field_simp [ne_of_gt hq0_pos]
      refine ⟨_, isUniformEquilibrium_of_stationary_pos_hazard hAbs x
        (by rw [hq]; exact hq0_pos) ?_ ?_⟩
      · intro i a _
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [hR0, soloScore_eq_sub]
          unfold soloExitReward soloHazard
          dsimp only [x]
          rw [soloRow_row2_zero, expectedExitReward_row2, hazard_row2]
          cases toBoolAction a <;> simp [a0]
        · rw [hR1, soloScore_eq_sub]
          unfold soloExitReward soloHazard
          dsimp only [x]
          rw [soloRow_row2_one, expectedExitReward_row2, hazard_row2]
          cases toBoolAction a with
          | false => simp [a1]
          | true =>
            simp only [↓reduceIte, sub_self, mul_zero, zero_mul, zero_add, mul_one]
            change (1 - q0) * b1 + q0 * d1 - (q0 + 1 - q0) * a1 ≤ 0
            have hind : (1 - q0) * b1 + q0 * d1 = a1 := by
              dsimp only [q0]
              have hne : d1 - b1 ≠ 0 := by linarith
              field_simp [hne]; ring
            linarith
      · intro i a ha0
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [hR0]
          unfold soloLiveMean
          dsimp only [x]
          rw [soloRow_row2_zero, liveMean_row2]
          cases toBoolAction a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero,
              mul_one]
            exact le_of_lt hca
          | true => simp [a0]
        · rw [hR1]
          unfold soloHazard at ha0
          dsimp only [x] at ha0
          rw [soloRow_row2_one, hazard_row2] at ha0
          cases hb : toBoolAction a <;> simp [hb] at ha0
          linarith
    · -- Subcase 5b: `a1 ≤ b1` -> stage-0 `(C, Q)` with post-survival `ε`-quitting punishment.
      have hab : a1 ≤ b1 := not_lt.mp hba
      refine ⟨_, isUniformEquilibrium_quitting_stage0_threat Q ![false, true] 1 rfl
        (fun j hj => by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · rfl
          · exact absurd rfl hj)
        (fun j hj => by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · have hupd : Function.update (![false, true] : Fin 2 → Bool) 0 true = ![true, true] := by
              funext l; fin_cases l <;> rfl
            rw [hupd]; exact le_of_lt hdb
          · exact absurd rfl hj)
        (fun δ hδ => ?_)⟩
      let q0 : ℝ := min (1 / 2) (δ / (|d1 - b1| + 1))
      have hd1b1 : 0 < |d1 - b1| + 1 := by linarith [abs_nonneg (d1 - b1)]
      have hq0_pos : 0 < q0 := lt_min (by norm_num) (div_pos hδ hd1b1)
      have hq0_le1 : q0 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hq0_le_div : q0 ≤ δ / (|d1 - b1| + 1) := min_le_right _ _
      let xPun := row2 q0 0 ⟨le_of_lt hq0_pos, hq0_le1⟩ ⟨le_rfl, zero_le_one⟩
      refine ⟨xPun, ?_, ?_⟩
      · intro a _
        rw [soloScore_eq_sub]
        unfold soloExitReward soloHazard
        dsimp only [xPun]
        rw [soloRow_row2_one, expectedExitReward_row2, hazard_row2]
        cases toBoolAction a with
        | false =>
          change (q0 * (1 - 0) * a1 + (1 - q0) * 0 * b1 + q0 * 0 * d1) -
            (q0 + 0 - q0 * 0) * (b1 + δ) ≤ 0
          nlinarith
        | true =>
          change (q0 * (1 - 1) * a1 + (1 - q0) * 1 * b1 + q0 * 1 * d1) -
            (q0 + 1 - q0 * 1) * (b1 + δ) ≤ 0
          have hmul : q0 * (|d1 - b1| + 1) ≤ δ := (le_div_iff₀ hd1b1).mp hq0_le_div
          have hle_abs : d1 - b1 ≤ |d1 - b1| := le_abs_self _
          nlinarith
      · intro a ha0
        exfalso
        unfold soloHazard at ha0
        dsimp only [xPun] at ha0
        rw [soloRow_row2_one, hazard_row2] at ha0
        cases hb : toBoolAction a <;> simp [hb] at ha0
        linarith
  · -- Orientation 2: `c1 < b1, b0 < d0, d1 < a1, a0 < c0`.
    by_cases hab : a0 < b0
    · -- Subcase 5a': `a0 < b0 < d0` -> stationary positive-hazard `(0, q1)`.
      let q1 : ℝ := (b0 - a0) / (d0 - a0)
      have hq1_pos : 0 < q1 := div_pos (by linarith) (by linarith)
      have hq1_lt1 : q1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let x := row2 0 q1 ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt hq1_pos, le_of_lt hq1_lt1⟩
      have hq : hazard Q.toStochasticGame none x = q1 := by
        rw [hazard_row2]; ring
      have hrew0 : expectedExitReward Q.toStochasticGame none x 0 = q1 * b0 := by
        rw [expectedExitReward_row2]; dsimp only [b0]; ring
      have hrew1 : expectedExitReward Q.toStochasticGame none x 1 = q1 * b1 := by
        rw [expectedExitReward_row2]; dsimp only [b1]; ring
      have hR0 : expectedExitReward Q.toStochasticGame none x 0 /
          hazard Q.toStochasticGame none x = b0 := by
        rw [hrew0, hq]; field_simp [ne_of_gt hq1_pos]
      have hR1 : expectedExitReward Q.toStochasticGame none x 1 /
          hazard Q.toStochasticGame none x = b1 := by
        rw [hrew1, hq]; field_simp [ne_of_gt hq1_pos]
      refine ⟨_, isUniformEquilibrium_of_stationary_pos_hazard hAbs x
        (by rw [hq]; exact hq1_pos) ?_ ?_⟩
      · intro i a _
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [hR0, soloScore_eq_sub]
          unfold soloExitReward soloHazard
          dsimp only [x]
          rw [soloRow_row2_zero, expectedExitReward_row2, hazard_row2]
          cases toBoolAction a with
          | false => simp [b0]
          | true =>
            simp only [↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
            change (1 - q1) * a0 + q1 * d0 - (1 + q1 - q1) * b0 ≤ 0
            have hind : (1 - q1) * a0 + q1 * d0 = b0 := by
              dsimp only [q1]
              have hne : d0 - a0 ≠ 0 := by linarith
              field_simp [hne]; ring
            linarith
        · rw [hR1, soloScore_eq_sub]
          unfold soloExitReward soloHazard
          dsimp only [x]
          rw [soloRow_row2_one, expectedExitReward_row2, hazard_row2]
          cases toBoolAction a <;> simp [b1]
      · intro i a ha0
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [hR0]
          unfold soloHazard at ha0
          dsimp only [x] at ha0
          rw [soloRow_row2_zero, hazard_row2] at ha0
          cases hb : toBoolAction a <;> simp [hb] at ha0
          linarith
        · rw [hR1]
          unfold soloLiveMean
          dsimp only [x]
          rw [soloRow_row2_one, liveMean_row2]
          cases toBoolAction a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero,
              mul_one]
            exact le_of_lt hcb
          | true => simp [b1]
    · -- Subcase 5b': `b0 ≤ a0` -> stage-0 `(Q, C)` with post-survival `ε`-quitting punishment.
      have hba : b0 ≤ a0 := not_lt.mp hab
      refine ⟨_, isUniformEquilibrium_quitting_stage0_threat Q ![true, false] 0 rfl
        (fun j hj => by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact absurd rfl hj
          · rfl)
        (fun j hj => by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact absurd rfl hj
          · have hupd : Function.update (![true, false] : Fin 2 → Bool) 1 true = ![true, true] := by
              funext l; fin_cases l <;> rfl
            rw [hupd]; exact le_of_lt hda)
        (fun δ hδ => ?_)⟩
      let q1 : ℝ := min (1 / 2) (δ / (|d0 - a0| + 1))
      have hd0a0 : 0 < |d0 - a0| + 1 := by linarith [abs_nonneg (d0 - a0)]
      have hq1_pos : 0 < q1 := lt_min (by norm_num) (div_pos hδ hd0a0)
      have hq1_le1 : q1 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hq1_le_div : q1 ≤ δ / (|d0 - a0| + 1) := min_le_right _ _
      let xPun := row2 0 q1 ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt hq1_pos, hq1_le1⟩
      refine ⟨xPun, ?_, ?_⟩
      · intro a _
        rw [soloScore_eq_sub]
        unfold soloExitReward soloHazard
        dsimp only [xPun]
        rw [soloRow_row2_zero, expectedExitReward_row2, hazard_row2]
        cases toBoolAction a with
        | false =>
          change (0 * (1 - q1) * a0 + (1 - 0) * q1 * b0 + 0 * q1 * d0) -
            (0 + q1 - 0 * q1) * (a0 + δ) ≤ 0
          nlinarith
        | true =>
          change (1 * (1 - q1) * a0 + (1 - 1) * q1 * b0 + 1 * q1 * d0) -
            (1 + q1 - 1 * q1) * (a0 + δ) ≤ 0
          have hmul : q1 * (|d0 - a0| + 1) ≤ δ := (le_div_iff₀ hd0a0).mp hq1_le_div
          have hle_abs : d0 - a0 ≤ |d0 - a0| := le_abs_self _
          nlinarith
      · intro a ha0
        exfalso
        unfold soloHazard at ha0
        dsimp only [xPun] at ha0
        rw [soloRow_row2_zero, hazard_row2] at ha0
        cases hb : toBoolAction a <;> simp [hb] at ha0
        linarith

end TwoPlayerQuitting

/-! ## 4. Three-Player Cyclic Quitting Witness & Solan--Vieille Sanity Check -/

section ThreePlayerAndSanity

/-- Closed-form sum over `JointAction (@quittingAction (Fin 3)) none`. -/
lemma sum_fin3_quitting (f : JointAction (@quittingAction (Fin 3)) none → ℝ) :
    ∑ a : JointAction (@quittingAction (Fin 3)) none, f a =
      f (ofBoolProfile ![false, false, false]) + f (ofBoolProfile ![true, false, false]) +
      f (ofBoolProfile ![false, true, false]) + f (ofBoolProfile ![true, true, false]) +
      f (ofBoolProfile ![false, false, true]) + f (ofBoolProfile ![true, false, true]) +
      f (ofBoolProfile ![false, true, true]) + f (ofBoolProfile ![true, true, true]) := by
  let e : JointAction (@quittingAction (Fin 3)) none ≃ Bool × Bool × Bool :=
    { toFun := fun a => (toBoolProfile a 0, toBoolProfile a 1, toBoolProfile a 2)
      invFun := fun p => ofBoolProfile ![p.1, p.2.1, p.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨x, y, z⟩; rfl }
  rw [← Equiv.sum_comp e.symm]
  simp [e, Fintype.sum_prod_type]
  ring

/-- Three-player cyclic matching quitting game: player `i` earns `+2` when quitting while `(i+1)`
continues, `-2` when both `i` and `(i+1)` quit, and `0` otherwise. -/
def threePlayerMatchingQuitting : QuittingGame (Fin 3) where
  continuation := fun _ => 0
  payoff a i :=
    let next : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    if a i = true then
      if a next = false then 2 else -2
    else
      0

/-- At `q = (1/2, 1/2, 1/2)`, `threePlayerMatchingQuitting` has an exact mixed stationary
positive-hazard uniform equilibrium with payoff `(0, 0, 0)`. -/
theorem threePlayerMatchingQuitting_isUniformEquilibrium :
    threePlayerMatchingQuitting.toStochasticGame.IsUniformEquilibriumPayoff
      (extendPayoff threePlayerMatchingQuitting.toStochasticGame none (fun _ => 0)) := by
  classical
  let x : MixedRow (@quittingAction (Fin 3)) none :=
    fun _ => boolFinDist (1 / 2) (by norm_num) (by norm_num)
  have hAbs := quittingGame_isAbsorbingGame threePlayerMatchingQuitting
  have hprod : ∀ a : JointAction (@quittingAction (Fin 3)) none,
      (FinDist.productD x).pmf a = 1 / 8 := by
    intro a
    unfold FinDist.productD x boolFinDist
    dsimp only
    rw [Fin.prod_univ_three]
    cases toBoolProfile a 0 <;> cases toBoolProfile a 1 <;> cases toBoolProfile a 2 <;> norm_num
  have hpmf_solo : ∀ (i : Fin 3) (a : quittingAction none i)
      (b : JointAction (@quittingAction (Fin 3)) none),
      (FinDist.productD (soloRow x i a)).pmf b =
        if toBoolProfile b i = (a : Bool) then 1 / 4 else 0 := by
    intro i a b
    unfold FinDist.productD
    dsimp only
    rw [Fin.prod_univ_three]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [soloRow, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      unfold x boolFinDist FinDist.pure toBoolProfile
      dsimp only
      cases (a : Bool) <;> cases (b 0 : Bool) <;> cases (b 1 : Bool) <;>
        cases (b 2 : Bool) <;> norm_num <;> rfl
    · simp only [soloRow, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      unfold x boolFinDist FinDist.pure toBoolProfile
      dsimp only
      cases (a : Bool) <;> cases (b 0 : Bool) <;> cases (b 1 : Bool) <;>
        cases (b 2 : Bool) <;> norm_num <;> rfl
    · simp only [soloRow, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      unfold x boolFinDist FinDist.pure toBoolProfile
      dsimp only
      cases (a : Bool) <;> cases (b 0 : Bool) <;> cases (b 1 : Bool) <;>
        cases (b 2 : Bool) <;> norm_num <;> rfl
  have h0 : ¬ ∃ j : Fin 3, (![false, false, false] : Fin 3 → Bool) j = true := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
  have h1 : ∃ j : Fin 3, (![true, false, false] : Fin 3 → Bool) j = true := ⟨0, rfl⟩
  have h2 : ∃ j : Fin 3, (![false, true, false] : Fin 3 → Bool) j = true := ⟨1, rfl⟩
  have h3 : ∃ j : Fin 3, (![true, true, false] : Fin 3 → Bool) j = true := ⟨0, rfl⟩
  have h4 : ∃ j : Fin 3, (![false, false, true] : Fin 3 → Bool) j = true := ⟨2, rfl⟩
  have h5 : ∃ j : Fin 3, (![true, false, true] : Fin 3 → Bool) j = true := ⟨0, rfl⟩
  have h6 : ∃ j : Fin 3, (![false, true, true] : Fin 3 → Bool) j = true := ⟨1, rfl⟩
  have h7 : ∃ j : Fin 3, (![true, true, true] : Fin 3 → Bool) j = true := ⟨0, rfl⟩
  have hq : hazard threePlayerMatchingQuitting.toStochasticGame none x = 7 / 8 := by
    unfold hazard FinDist.expect
    rw [sum_fin3_quitting]
    simp only [hprod, quittingGame_exitProb_eq, toBoolProfile_ofBoolProfile,
      h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    norm_num
  have hrew : ∀ i : Fin 3,
      expectedExitReward threePlayerMatchingQuitting.toStochasticGame none x i = 0 := by
    intro i
    unfold expectedExitReward FinDist.expect
    rw [sum_fin3_quitting]
    simp only [hprod, quittingGame_exitReward_eq, toBoolProfile_ofBoolProfile,
      h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, threePlayerMatchingQuitting]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num
  have hR : (fun i => expectedExitReward threePlayerMatchingQuitting.toStochasticGame none x i /
      hazard threePlayerMatchingQuitting.toStochasticGame none x) = fun _ => 0 := by
    funext i; rw [hrew i, hq]; norm_num
  rw [← hR]
  refine isUniformEquilibrium_of_stationary_pos_hazard hAbs x (by rw [hq]; norm_num) ?_ ?_
  · intro i a _
    rw [hrew i, hq, zero_div, soloScore_eq_sub, mul_zero, sub_zero]
    unfold soloExitReward expectedExitReward FinDist.expect
    rw [sum_fin3_quitting]
    simp only [hpmf_solo, quittingGame_exitReward_eq, toBoolProfile_ofBoolProfile,
      h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, threePlayerMatchingQuitting]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> cases a <;> norm_num
  · intro i a ha0
    exfalso
    unfold soloHazard hazard FinDist.expect at ha0
    rw [sum_fin3_quitting] at ha0
    simp only [hpmf_solo, quittingGame_exitProb_eq, toBoolProfile_ofBoolProfile,
      h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at ha0
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> cases a <;> norm_num at ha0

/-- Sanity check: UNIFORM's 4-player Solan--Vieille (2002/2003) stochastic game is an
`IsAbsorbingGame` with unique live state `none`. -/
theorem solanVieille2002_isAbsorbingGame :
    IsAbsorbingGame SolanVieille2002.solanVieille2002 none :=
  quittingGame_isAbsorbingGame SolanVieille2002.solanVieilleQuittingGame

/-- Phase-0 live mixed row of UNIFORM's Solan--Vieille (2002/2003) witness. -/
def solanVieillePhase0Row : MixedRow (@quittingAction SolanVieille2002.Player) none :=
  fun i => SolanVieille2002.phase0Profile i [] none

/-- Sanity check: Cardozo's `hazard` on Solan--Vieille `phase0` equals
`1 - SolanVieille2002.survival phase0`. -/
theorem solanVieille2002_hazard_phase0 :
    hazard SolanVieille2002.solanVieille2002 none solanVieillePhase0Row =
      1 - (SolanVieille2002.survival SolanVieille2002.phase0 : ℝ) := by
  classical
  let a0 : JointAction (@quittingAction SolanVieille2002.Player) none :=
    ofBoolProfile fun _ => false
  have hstay : (FinDist.productD solanVieillePhase0Row).expect
      (stayProb SolanVieille2002.solanVieille2002 none) =
      (SolanVieille2002.survival SolanVieille2002.phase0 : ℝ) := by
    unfold FinDist.expect
    rw [Finset.sum_eq_single a0]
    · have hst : stayProb SolanVieille2002.solanVieille2002 none a0 = 1 := by
        change stayProb SolanVieille2002.solanVieilleQuittingGame.toStochasticGame none a0 = 1
        have := stayProb_add_exitProb
          SolanVieille2002.solanVieilleQuittingGame.toStochasticGame none a0
        rw [quittingGame_exitProb_eq] at this
        simp [a0] at this
        linarith
      rw [hst, mul_one]
      unfold FinDist.productD solanVieillePhase0Row SolanVieille2002.phase0Profile
        quittingPhaseProfile boolFinDist SolanVieille2002.survival
      simp [a0, ofBoolProfile, Fin.prod_univ_four, SolanVieille2002.phase0]
    · intro a _ ha
      have hex : ∃ j : SolanVieille2002.Player, toBoolProfile a j = true := by
        by_contra hall
        push Not at hall
        apply ha
        funext j
        cases h : toBoolProfile a j
        · exact h
        · exact absurd h (hall j)
      have hst : stayProb SolanVieille2002.solanVieille2002 none a = 0 := by
        change stayProb SolanVieille2002.solanVieilleQuittingGame.toStochasticGame none a = 0
        have := stayProb_add_exitProb
          SolanVieille2002.solanVieilleQuittingGame.toStochasticGame none a
        rw [quittingGame_exitProb_eq] at this
        simp only [hex, ↓reduceIte] at this
        linarith
      rw [hst, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ a0) hnot
  unfold hazard
  have hcongr : ∀ a : JointAction (@quittingAction SolanVieille2002.Player) none,
      exitProb SolanVieille2002.solanVieille2002 none a =
        1 - stayProb SolanVieille2002.solanVieille2002 none a := fun _ => rfl
  unfold FinDist.expect at hstay ⊢
  calc ∑ a, (FinDist.productD solanVieillePhase0Row).pmf a *
        exitProb SolanVieille2002.solanVieille2002 none a
      = ∑ a, ((FinDist.productD solanVieillePhase0Row).pmf a -
        (FinDist.productD solanVieillePhase0Row).pmf a *
          stayProb SolanVieille2002.solanVieille2002 none a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcongr a]; ring
    _ = (∑ a, (FinDist.productD solanVieillePhase0Row).pmf a) -
        ∑ a, (FinDist.productD solanVieillePhase0Row).pmf a *
          stayProb SolanVieille2002.solanVieille2002 none a := Finset.sum_sub_distrib _ _
    _ = 1 - (SolanVieille2002.survival SolanVieille2002.phase0 : ℝ) := by
        rw [(FinDist.productD solanVieillePhase0Row).sum_one, hstay]

/-- Sanity check: Cardozo's discounted rational formula holds on UNIFORM's Solan--Vieille
4-player witness at `phase0`. -/
theorem solanVieille2002_discounted_phase0_eq_cardozo_ratio
    (i : SolanVieille2002.Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (SolanVieille2002.solanVieille2002.stream none
        (stationaryProfile none solanVieillePhase0Row) i) l =
      (rateOfLambda l * liveMean SolanVieille2002.solanVieille2002 none solanVieillePhase0Row i +
          expectedExitReward SolanVieille2002.solanVieille2002 none solanVieillePhase0Row i) /
        (rateOfLambda l +
          (1 - (SolanVieille2002.survival SolanVieille2002.phase0 : ℝ))) := by
  rw [← solanVieille2002_hazard_phase0]
  exact discounted_stationary_live_eq_cardozo_ratio solanVieille2002_isAbsorbingGame
    solanVieillePhase0Row i hl0 hl1

end ThreePlayerAndSanity

end Uniform.Frontier.Cardozo
