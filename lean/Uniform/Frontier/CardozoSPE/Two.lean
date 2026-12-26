/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Mixer

/-! # Two-player stationary equilibria -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- In a two-player game, let i quit for sure while m quits with a small positive
probability. The latter makes indefinite waiting by i unprofitable even if i
strictly prefers perpetual play. -/
theorem periodic_of_backed_solo {m i : I} (hne : m ≠ i) (hu : ∀ j, j = m ∨ j = i)
    (hi : receipt Q (singleQuitAct m) i ≤ receipt Q (singleQuitAct i) i)
    (hm : receipt Q (Function.update (singleQuitAct i) m true) m ≤
      receipt Q (singleQuitAct i) m) : PeriodicExistence Q := by
  intro ε he
  let b := singleQuitAct i
  let c := Function.update b m true
  let d := fun j => receipt Q b j - receipt Q c j
  let B := ∑ j, |d j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let p := min 1 (ε / 4 / (B + 1))
  have hp : 0 < p := by unfold p; positivity
  have ht : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, min_le_left ..⟩
  let x := rareSwitch (pureQuittingRow b) m true p ht
  let w := fun j => (1 - p) * receipt Q b j + p * receipt Q c j
  have low (j : I) : receipt Q b j ≤ w j + ε / 4 := by
    have hl : d j ≤ B := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |d k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h : p * (B + 1) ≤ ε / 4 :=
      (le_div_iff₀ (by linarith : 0 < B + 1)).mp (min_le_right ..)
    have h' := (mul_le_mul_of_nonneg_left (show d j ≤ B + 1 by linarith) hp.le).trans h
    unfold d at h'
    unfold w
    linarith
  have hb : exitProb Q.toStochasticGame none (qJoint b) = 1 :=
    exit_quit Q ⟨i, by simp [b, singleQuitAct]⟩
  have hc : exitProb Q.toStochasticGame none (qJoint c) = 1 :=
    exit_quit Q ⟨m, Function.update_self ..⟩
  have hsolo : exitProb Q.toStochasticGame none (qJoint (singleQuitAct m)) = 1 :=
    exit_quit Q ⟨m, by simp [singleQuitAct]⟩
  have mix (f : JointAction (@quittingAction I) none → ℝ) :
      (FinDist.productD x).expect f = (1 - p) * f (qJoint b) + p * f (qJoint c) := by
    erw [expect_rareSwitch, soloRow_pureQuittingRow, productD_pureQuittingRow,
      productD_pureQuittingRow, FinDist.expect_pure, FinDist.expect_pure]
  have haz : hazard Q.toStochasticGame none x = 1 := by
    rw [hazard, mix, hb, hc]
    ring
  have hw (j : I) : expectedExitReward Q.toStochasticGame none x j /
      hazard Q.toStochasticGame none x = w j := by
    rw [haz, div_one, expectedExitReward, mix, exit_receipt, exit_receipt, hb, hc, one_mul, one_mul]
  have own (a : quittingAction none m) :
      soloRow x m a = pureQuittingRow (Function.update b m (a : Bool)) := by
    rw [← soloRow_pureQuittingRow]
    unfold x rareSwitch soloRow
    rw [Function.update_idem]
  have stay : Function.update b m false = b := by
    have h : b m = false := by simp [b, singleQuitAct, hne]
    exact h ▸ (show Function.update b m (b m) = b from Function.update_eq_self ..)
  have iq : soloRow x i true = x := by
    have h : Function.update b i true = b := by
      have ht' : b i = true := by simp [b, singleQuitAct]
      exact ht' ▸ (show Function.update b i (b i) = b from Function.update_eq_self ..)
    erw [soloRow_rareSwitch _ hne, soloRow_pureQuittingRow, h]
  have iw : soloRow x i false = rareSwitch (pureQuittingRow (fun _ => false)) m true p ht := by
    have h : Function.update b i false = fun _ => false := by
      funext j
      by_cases hj : j = i <;> simp [b, singleQuitAct, hj]
    erw [soloRow_rareSwitch _ hne, soloRow_pureQuittingRow, h]
  refine ⟨1, stationaryProfile none x, ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    periodic_of_exit_cap x w he (by rw [haz]; norm_num) hw ?_ ?_⟩
  · intro j a _
    unfold soloScore
    rcases hu j with rfl | rfl
    · erw [own, productD_pureQuittingRow, FinDist.expect_pure, exit_receipt]
      cases (a : Bool)
      · rw [stay, hb]
        linarith [low j]
      · change exitProb _ _ (qJoint c) * receipt Q c j -
          exitProb _ _ (qJoint c) * _ ≤ _
        rw [hc]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hm.trans (low j)) zero_le_one)
    · change Bool at a
      cases a
      · erw [iw, expect_rareSwitch, soloRow_pureQuittingRow, update_wait, ite_eq_left rfl,
          productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
          FinDist.expect_pure, exit_receipt, exit_receipt, exit_wait, hsolo]
        simp only [zero_mul, sub_self, mul_zero, zero_add, one_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (hi.trans (low j)))
      · erw [iq, mix, exit_receipt, exit_receipt, hb, hc]
        unfold w
        linarith
  · intro j a ha
    unfold soloHazard at ha
    rcases hu j with rfl | rfl
    · erw [own, hazard, productD_pureQuittingRow, FinDist.expect_pure] at ha
      cases h : (a : Bool)
      · rw [h, stay, hb] at ha
        norm_num at ha
      · rw [h, hc] at ha
        norm_num at ha
    · change Bool at a
      cases a
      · erw [iw, hazard, expect_rareSwitch, soloRow_pureQuittingRow, update_wait,
          ite_eq_left rfl, productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
          FinDist.expect_pure, exit_wait, hsolo] at ha
        linarith
      · erw [iq, haz] at ha
        norm_num at ha

/-- Complete two-player dichotomy. A player who strictly prefers quitting alone
either has a harmless exit, can leave immediately, or needs a rival's exit. -/
theorem periodic_of_card_le_two (Q : QuittingGame I) (hc : Fintype.card I ≤ 2) :
    PeriodicExistence Q := by
  by_cases hw : ∀ i, Q.payoff (singleQuitAct i) i ≤ Q.continuation i
  · exact periodic_of_wait hw
  push Not at hw
  obtain ⟨m, hm⟩ := hw
  by_cases hh : Harmless Q m
  · exact periodic_of_harmless m hm.le hh
  unfold Harmless at hh
  push Not at hh
  obtain ⟨i, hi⟩ := hh
  have hne : m ≠ i := by rintro rfl; exact lt_irrefl _ hi
  have hu (j : I) : j = m ∨ j = i := by
    by_contra! h
    have h3 : ({j, m, i} : Finset I).card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simpa using hc)
    simp [h.1, h.2, hne] at h3
  let c := Function.update (singleQuitAct i) m true
  have hc' : c = Function.update (singleQuitAct m) i true := by
    funext j
    rcases hu j with rfl | rfl <;> simp [c, singleQuitAct, hne, hne.symm]
  by_cases hj : Q.payoff c i ≤ Q.payoff (singleQuitAct m) i
  · apply periodic_of_solo m hm.le
    intro j hj'
    obtain rfl := (hu j).resolve_left hj'
    rwa [hc'] at hj
  by_cases hk : Q.payoff c m ≤ Q.payoff (singleQuitAct i) m
  · refine periodic_of_backed_solo hne hu ?_ ?_
    · rw [solo_receipt, solo_receipt]
      exact_mod_cast hi.le
    · rw [solo_receipt, receipt, ite_eq_left ⟨m, Function.update_self ..⟩]
      exact_mod_cast hk
  have quit : ∃ j, c j = true := ⟨m, Function.update_self ..⟩
  apply periodic_of_pure_row (b := c)
  intro j a
  have hq (k : I) : c k = true := by
    rcases hu k with rfl | rfl <;> simp [c, hne.symm, singleQuitAct]
  cases a
  · have drop (k l : I) (h : k ≠ l) : Function.update (Function.update
        (singleQuitAct l) k true) k false = singleQuitAct l := by
      rw [Function.update_idem]
      funext u
      by_cases he : u = k <;> simp [he, singleQuitAct, h]
    rw [show receipt Q c j = (Q.payoff c j : ℝ) from ite_eq_left quit]
    rcases hu j with rfl | rfl
    · unfold c
      rw [drop _ _ hne, solo_receipt]
      exact_mod_cast (lt_of_not_ge hk).le
    · have he : Function.update c j false = singleQuitAct m := by
        rw [hc', drop _ _ hne.symm]
      rw [he, solo_receipt]
      exact_mod_cast (lt_of_not_ge hj).le
  · rw [← hq j, Function.update_eq_self]
end Uniform.Frontier.CardozoQuittingSPE2026
