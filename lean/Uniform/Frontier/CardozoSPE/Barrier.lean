/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Surplus

/-! # Backward propagation using the remaining deviation budgets -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def others (t) := D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4
def reserve (t) := 200000000 * (D.d t 1 + D.d t 2 + D.d t 3 + D.d t 4)

lemma reserve_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Good (t + 1)) :
    2 * D.others t + (1 - D.q t) * D.reserve (t + 1) ≤ D.reserve t := by
  obtain ⟨ha, hb, hc, hd⟩ := D.good_small he ht h
  unfold Small at *
  unfold others reserve
  linarith only [ha, hb, hc, hd]

lemma reserve_bound (ht : t ≤ D.n) : 0 ≤ D.reserve t ∧ D.reserve t ≤ 800000000 * δ := by
  unfold reserve
  constructor <;> linarith [D.atCut ht 1, D.atCut ht 2, D.atCut ht 3, D.atCut ht 4]

lemma union_bound (t) : 1 - waitAll (D.p t) ≤ D.others t := by
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have m (i) := sub_le_self 1 (D.unit t i).1
  have a := (mul_le_of_le_one_right (h 1) (m 2)).trans (m 1)
  have b := (mul_le_of_le_one_right (mul_nonneg (h 1) (h 2)) (m 3)).trans a
  unfold waitAll others
  linarith only [mul_le_mul_of_nonneg_right (m 1) (D.unit t 2).1,
    mul_le_mul_of_nonneg_right a (D.unit t 3).1, mul_le_mul_of_nonneg_right b (D.unit t 4).1]

lemma payout (ht : t < D.n) (h : D.Good (t + 1)) (i) (hi : i ≠ 0) :
    D.p t 0 - D.others t + (1 - D.q t) * D.u (t + 1) i ≤ D.u t i := by
  have hu := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 100000) (h i hi)
  have hw : waitPay (D.p t) i 0 + (1 - D.q t) * D.u (t + 1) i ≤ D.u t i := by
    rw [p, ← evaluate_wait, advance, mul_zero, add_zero]
    refine le_trans ?_ (D.cap t ht i false)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (rival_le_hazard fiveGame (D.row t) i) _) hu)
  refine le_trans (add_le_add ?_ le_rfl) hw
  have ha (j) := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t j).1
  have hb (j) := mul_nonneg (D.unit t 0).1 (D.unit t j).1
  have hn (j) := sub_nonneg.mpr (D.unit t j).2
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (hn 1) (hn 3)) (hn 4)) (D.unit t 0).1
  unfold others
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    simp only [waitPay, Fin.isValue]
    linarith only [ha 1, ha 2, ha 3, ha 4, hb 1, hb 2, hb 3, hb 4, hc, (D.unit t 0).1]

def High (t) := ∀ i, i ≠ 0 → 3 / 100000 ≤ D.u t i + D.reserve t

lemma high_good (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (h : D.High t) : D.Good t :=
  fun i hi => by linarith only [he, h i hi, (D.reserve_bound ht).2]

lemma high_back (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.High (t + 1)) : D.High t := by
  have hg := D.high_good he ht h
  have hq : D.q t ≤ D.p t 0 + D.others t := by
    rw [D.joint, exitMass]
    have ha (i) := sub_nonneg.mpr (D.unit t i).2
    have hw : waitAll (D.p t) ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ha 1) (ha 2)) (ha 3))
        (sub_le_self _ (D.unit t 4).1)).trans
      ((mul_le_of_le_one_right (mul_nonneg (ha 1) (ha 2)) (sub_le_self _ (D.unit t 3).1)).trans
      ((mul_le_of_le_one_right (ha 1) (sub_le_self _ (D.unit t 2).1)).trans
        (sub_le_self _ (D.unit t 1).1)))
    linarith only [D.union_bound t, mul_le_mul_of_nonneg_left hw (D.unit t 0).1]
  intro i hi
  linarith only [D.reserve_step he ht hg, D.payout ht hg i hi, hq,
    mul_le_mul_of_nonneg_left (h i hi) (D.survive t), (show 0 ≤ D.q t from hazard_nonneg ..)]

lemma high_all (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (h : D.High t) :
    ∀ s ≤ D.n, D.High s := by
  have hzero (k : ℕ) (hk : k ≤ D.n) (hh : D.High k) : D.High 0 := by
    induction k with
    | zero => exact hh
    | succ k ih => exact ih (by omega) (D.high_back he hk hh)
  have hz := hzero t ht h
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self =>
    unfold High reserve d at *
    rw [D.cu, D.cv]; exact hz
  | of_succ k hk ih => exact D.high_back he hk ih

lemma no_high (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) : ¬D.High t := by
  intro h
  have hh := D.high_all he ht h
  have hg (s) (hs : s ≤ D.n) := D.high_good he hs (hh _ hs)
  have g : D.Covers 4 := by
    apply D.covers_of_gap
    intro s hs
    have hw := D.wait_floor hs 4 (.inr (.inr rfl))
    simp only [waitPay] at hw
    change _ ≤ _ - D.p s 0
    have ha (i) := mul_nonneg (sub_nonneg.mpr (D.unit s 0).2) (D.unit s i).1
    linarith only [hw, hh s hs.le 4 (by decide), (D.reserve_bound hs.le).2,
      D.small_rate hs (D.small_two he hs (hg _ hs)), he, ha 1, ha 3,
      mul_nonneg (D.unit s 0).1 (D.unit s 2).1]
  have hb := D.lower (fun s => D.reserve s - D.v s 0) (by simp only [reserve, d, D.cu, D.cv])
    (by
      intro s hs
      have hp := (all_columns _ (D.unit s)).2.2.2.2.1
      change forecast (D.p s) 0 0 ≤ 2 * D.others s at hp
      linarith only [hp, D.paid hs 0, D.reserve_step he hs (hg _ hs)])
  linarith only [hb 0 (Nat.zero_le _), D.slack 0 D.length 0, (D.reserve_bound (Nat.zero_le _)).2,
    D.wait_zero (by linarith only [he]) g 0 (Nat.zero_le _), he]

lemma low_cut (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) :
    ∃ i, i ≠ 0 ∧ D.u t i < 3 / 100000 := by
  by_contra! h
  exact D.no_high he ht fun i hi => (h i hi).trans (le_add_of_nonneg_right (D.reserve_bound ht).1)

lemma zero_rate (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) : D.p t 0 < 3 / 4 := by
  by_contra! hn
  obtain ⟨i, hi, hu⟩ := D.low_cut he ht.le
  have hs := D.stop ht i
  have ha (j) := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t j).1
  have hb := mul_le_mul_of_nonneg_left (D.unit t 3).2 (sub_nonneg.mpr (D.unit t 0).2)
  fin_cases i
  · exact hi rfl
  all_goals
    simp only [quitPay, Fin.isValue] at hs
    linarith only [hs, hu, hn, ha 1, ha 4, hb]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
