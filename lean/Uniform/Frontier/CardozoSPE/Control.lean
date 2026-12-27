/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Barrier

/-! # Uniform bounds on one-date comparisons -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma mass_nonneg (t) : 0 ≤ waitAll (D.p t) := by
  have a (i) := sub_nonneg.mpr (D.unit t i).2
  exact mul_nonneg (mul_nonneg (mul_nonneg (a _) (a _)) (a _)) (a _)

lemma mass_floor (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) : 1 / 300 ≤ waitAll (D.p t) := by
  by_contra! hn
  have hg : 1 / 200 ≤ quitPay (D.p t) 0 - waitPay (D.p t) 0 (D.v (t + 1) 0) := by
    simp only [quitPay, waitPay]
    linarith only [hn, mul_le_mul_of_nonneg_left (D.bound_zero _ ht) (D.mass_nonneg t)]
  have hv := D.step t ht 0
  rw [evaluate] at hv
  change D.v t 0 = forecast (D.p t) 0 _ at hv
  unfold forecast at hv
  linarith only [D.stop ht 0, hv, (D.slack t ht 0).2, he, D.zero_rate he ht,
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (D.unit t 0).2)]

lemma rival_zero (t) : 1 - rivalRate fiveGame (D.row t) 0 = waitAll (D.p t) := by
  unfold rivalRate
  rw [survival, change_rate]
  norm_num [p, waitAll, Function.update]

lemma rival_bound (t) (i) (hi : i ≠ 0) : D.p t i ≤ 1 - waitAll (D.p t) := by
  rw [← D.rival_zero, sub_sub_cancel]
  exact rate_le_rival fiveGame _ hi

lemma prob_wait (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (i) : 1 / 300 ≤ 1 - D.p t i := by
  by_cases hi : i = 0
  · subst i; linarith only [D.zero_rate he ht]
  linarith only [D.rival_bound t i hi, D.mass_floor he ht]

include D in
lemma nonneg_delta : 0 ≤ δ :=
  (D.atCut (Nat.zero_le _) 0).1.trans (D.atCut (Nat.zero_le _) 0).2

lemma quit_wait (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (i) :
    quitPay (D.p t) i ≤ waitPay (D.p t) i (D.v (t + 1) i) + 300 * δ := by
  have hv := D.step t ht i
  rw [evaluate] at hv
  change D.v t i = forecast (D.p t) i _ at hv
  unfold forecast at hv
  by_contra! hn
  have hg := mul_lt_mul_of_pos_left (show 300 * δ <
      quitPay (D.p t) i - waitPay (D.p t) i (D.v (t + 1) i) by linarith only [hn])
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 300) (D.prob_wait he ht i))
  linarith only [D.stop ht i, hv, (D.slack t ht i).2, hg,
    mul_le_mul_of_nonneg_right (D.prob_wait he ht i) D.nonneg_delta]

lemma wait_error (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (i) :
    |D.v t i - waitPay (D.p t) i (D.v (t + 1) i)| ≤ 300 * δ := by
  have hv := D.step t ht i
  rw [evaluate] at hv
  change D.v t i = forecast (D.p t) i _ at hv
  unfold forecast at hv
  apply abs_le.mpr
  constructor
  · linarith only [D.wait ht i, (D.slack t ht i).2, D.nonneg_delta]
  · linarith only [hv, mul_le_mul_of_nonneg_left (D.quit_wait he ht i) (D.unit t i).1,
      mul_le_mul_of_nonneg_right (D.unit t i).2 D.nonneg_delta]

lemma predecessor (ht : t ≤ D.n) : ∃ s < D.n, D.v (s + 1) = D.v t := by
  have := D.length
  cases t with
  | zero => exact ⟨D.n - 1, by omega, by rw [Nat.sub_add_cancel this, D.cv]⟩
  | succ k => exact ⟨k, ht, rfl⟩

lemma zero_lower (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) : -1 / 10 ^ 20 ≤ D.v t 0 := by
  obtain ⟨s, hs, hv⟩ := D.predecessor ht
  have h := D.quit_wait he hs 0
  simp only [waitPay, quitPay, hv] at h
  have ha := D.rival_bound s 1 (by decide)
  by_contra! hn
  linarith only [h, ha, he, (D.unit s 1).1,
    mul_le_mul_of_nonneg_left hn.le (D.mass_nonneg s), D.mass_floor he hs]

lemma ordinary_lower (ht : t ≤ D.n) (i) (hi : i = 1 ∨ i = 3 ∨ i = 4) : -δ ≤ D.v t i := by
  have hd := (D.atCut ht i).2
  unfold d at hd
  linarith only [hd, D.before ht i hi]

lemma two_lower (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) {H : ℝ}
    (hm : ∀ s < D.n, D.p s 0 ≤ H) (hh : H < 3 / 4) :
    -H / 50 - 1 / 10 ^ 20 ≤ D.v t 2 := by
  obtain ⟨s, hs, hv⟩ := D.predecessor ht
  have h := D.quit_wait he hs 2
  simp only [waitPay, quitPay, hv] at h
  have ha := D.opponents_wait hs (by linarith only [he])
  by_contra! hn
  have hz : 0 ≤ H := (D.unit s 0).1.trans (hm s hs)
  have hw : (1 - D.p s 0) * D.v t 2 + D.p s 0 / 200 ≤ -(1 / 10 ^ 21) := by
    linarith only [hm s hs, hn, mul_le_mul_of_nonpos_right
      (show 1 / 4 ≤ 1 - D.p s 0 by linarith only [hm s hs, hh])
      (show D.v t 2 ≤ 0 by linarith only [hn, hz])]
  linarith only [h, he, mul_le_mul_of_nonneg_left hw
    ((by norm_num : (0 : ℝ) ≤ 1 / 300).trans ha), ha]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
