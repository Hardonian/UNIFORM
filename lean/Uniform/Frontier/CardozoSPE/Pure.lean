/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Stationary

/-! # Pure rows in quitting games -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- The payoff of the simultaneous game obtained by paying continuation
immediately on the all-wait row. -/
def receipt (Q : QuittingGame I) (b : I → Bool) (i : I) : ℝ :=
  if ∃ j, b j = true then Q.payoff b i else Q.continuation i

/-- A pure best-response certificate can be checked on just two actions per player. -/
def PureRowNash (Q : QuittingGame I) (b : I → Bool) : Prop :=
  ∀ i a, receipt Q (Function.update b i a) i ≤ receipt Q b i

lemma stage_receipt (Q : QuittingGame I) (b : I → Bool) (i : I) :
    (Q.toStochasticGame.stageGame none).payoff i (qJoint b) = receipt Q b i := by
  rw [quitting_stagePayoff_none]
  by_cases h : ∃ j, (qJoint b j : Bool) = true
  · simp only [h, ↓reduceIte, receipt, ite_eq_left (show ∃ j, b j = true from h)]
    simp [qJoint]
  · simp only [h, ↓reduceIte, receipt, ite_eq_right (show ¬∃ j, b j = true from h)]

lemma exit_receipt (Q : QuittingGame I) (b : I → Bool) (i : I) :
    exitReward Q.toStochasticGame none i (qJoint b) =
      exitProb Q.toStochasticGame none (qJoint b) * receipt Q b i := by
  rw [quitting_exitReward_none, quitting_exitProb_none]
  by_cases h : ∃ j, (qJoint b j : Bool) = true
  · simp only [h, ↓reduceIte, receipt, ite_eq_left (show ∃ j, b j = true from h)]
    simp [qJoint]
  · simp only [h, ↓reduceIte, receipt, ite_eq_right (show ¬∃ j, b j = true from h)]
    simp

lemma pure_stream (Q : QuittingGame I) (b : I → Bool) (i : I) :
    Q.toStochasticGame.stream none (stationaryProfile none (pureQuittingRow b)) i =
      fun _ => receipt Q b i := by
  funext t
  induction t with
  | zero =>
    simp only [Game.stream, Game.stage, jointLaw_stationaryProfile_live,
      productD_pureQuittingRow, FinDist.expect_pure, stage_receipt]
  | succ t ih =>
    rw [stream_stationary_succ_live (quittingGame_isAbsorbingGame Q), ih]
    simp only [expectedExitReward, hazard, productD_pureQuittingRow, FinDist.expect_pure,
      exit_receipt]
    ring

/-- A pure one-date Nash row repeated forever resists arbitrary behavioral
deviations in every subgame, including after histories of zero probability. -/
theorem periodic_of_pure_row {b : I → Bool} (hb : PureRowNash Q b) :
    PeriodicExistence Q := by
  intro ε he
  refine ⟨1, stationaryProfile none (pureQuittingRow b), ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    periodic_of_live_average he ⟨by decide, fun _ _ _ _ _ => rfl⟩ (w := receipt Q b)
      (N := 1) le_rfl ?_⟩
  intro n hn i
  rw [pure_stream, average_const _ hn]
  refine ⟨by simpa using (half_pos he).le, fun τ => ?_⟩
  have hd := average_update_stationary_le (quittingGame_isAbsorbingGame Q)
    (pureQuittingRow b) i (receipt Q b i) 0 le_rfl
    (fun a => by
      rw [soloScore, soloRow_pureQuittingRow, productD_pureQuittingRow,
        FinDist.expect_pure, exit_receipt, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (exitProb_nonneg ..) (sub_nonpos.mpr (hb i _)))
    (fun a => by
      rw [soloLiveMean, liveMean, soloRow_pureQuittingRow, productD_pureQuittingRow,
        FinDist.expect_pure, stage_receipt, mul_zero]
      exact sub_nonpos.mpr (hb i _)) τ hn
  rw [zero_div, add_zero] at hd
  exact hd.trans (le_add_of_nonneg_right (half_pos he).le)

omit [Fintype I] in
lemma update_wait (i : I) (a : Bool) :
    Function.update (fun _ => false) i a = if a then singleQuitAct i else fun _ => false := by
  funext j
  cases a <;> by_cases h : j = i <;> simp [h, singleQuitAct]

lemma solo_receipt (Q : QuittingGame I) (m i : I) :
    receipt Q (singleQuitAct m) i = (Q.payoff (singleQuitAct m) i : ℝ) := by
  exact ite_eq_left ⟨m, by simp [singleQuitAct]⟩

theorem periodic_of_wait (h : ∀ i, Q.payoff (singleQuitAct i) i ≤ Q.continuation i) :
    PeriodicExistence Q := by
  apply periodic_of_pure_row (b := fun _ => false)
  intro i a
  rw [update_wait]
  cases a
  · exact le_rfl
  · simp only [↓reduceIte, solo_receipt]
    simpa [receipt] using h i

/-- No player other than the designated quitter wants to join. -/
theorem periodic_of_solo (m : I) (hm : Q.continuation m ≤ Q.payoff (singleQuitAct m) m)
    (hj : ∀ j, j ≠ m → Q.payoff (Function.update (singleQuitAct m) j true) j ≤
      Q.payoff (singleQuitAct m) j) : PeriodicExistence Q := by
  apply periodic_of_pure_row (b := singleQuitAct m)
  intro i a
  by_cases ha : a = singleQuitAct m i
  · rw [ha, Function.update_eq_self]
  rw [solo_receipt]
  by_cases hi : i = m
  · subst i
    have hw : Function.update (singleQuitAct m) m a = fun _ => false := by
      funext j
      have h : a = false := by simpa [singleQuitAct] using ha
      by_cases h' : j = m <;> simp [h, h', singleQuitAct]
    rw [hw]
    simpa [receipt] using hm
  · have ht : a = true := by simpa [singleQuitAct, hi] using ha
    rw [ht, receipt, ite_eq_left ⟨i, Function.update_self ..⟩]
    exact_mod_cast hj i hi

theorem periodic_of_card_le_one (Q : QuittingGame I) (hc : Fintype.card I ≤ 1) :
    PeriodicExistence Q := by
  by_cases h : ∀ i, Q.payoff (singleQuitAct i) i ≤ Q.continuation i
  · exact periodic_of_wait h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hc
  exact periodic_of_solo i hi.le fun j hj => (hj (Subsingleton.elim j i)).elim

end Uniform.Frontier.CardozoQuittingSPE2026
