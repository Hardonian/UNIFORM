/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Control

/-! # Bounding the fourth payoff using the incentive to wait at zero -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def m (t) := 1 - waitAll (D.p t)

lemma m_le (t) : D.m t ≤ 1 := sub_le_self _ (D.mass_nonneg t)

lemma m_nn (t) : 0 ≤ D.m t :=
  (D.unit t 1).1.trans (D.rival_bound t 1 (by decide))

lemma q_ge (t) : D.p t 0 ≤ D.q t := rate_le_hazard fiveGame _ _

lemma joint_m (t) : D.q t = D.p t 0 + (1 - D.p t 0) * D.m t := by
  rw [D.joint, exitMass, m]; ring

lemma paid_two (t) : D.p t 0 - D.m t ≤ forecast (D.p t) 2 0 := by
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have ha (i) := mul_nonneg (h 0) (D.unit t i).1
  have hb := mul_nonneg (h 2) (mul_nonneg (mul_nonneg
    (mul_nonneg (h 1) (h 3)) (h 4)) (D.unit t 0).1)
  simp only [forecast, waitPay, quitPay, m]
  linarith only [D.rival_bound t 3 (by decide), hb, ha 1, ha 4,
    mul_nonneg (D.unit t 0).1 (D.unit t 3).1]

lemma paid_four (t) : forecast (D.p t) 4 0 ≤ 2 * D.p t 0 + 6 * D.m t := by
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have ha (i) := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (h 4) (sub_le_self 1 (D.unit t 0).1)).trans
      (sub_le_self _ (D.unit t 4).1)) (D.unit t i).1
  simp only [forecast, waitPay, quitPay, m]
  linarith only [ha 1, ha 3, mul_nonneg (mul_nonneg (h 4) (h 0)) (D.unit t 2).1,
    D.rival_bound t 1 (by decide), D.rival_bound t 3 (by decide),
    mul_nonneg (D.unit t 0).1 (D.unit t 4).1]

lemma zero_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hp : D.p t 4 ≤ 1 / 10 ^ 7) :
    (1 - D.q t) * D.u (t + 1) 0 + 9 / 10 * D.m t - D.q t / 10 ^ 20 ≤ D.u t 0 := by
  have hw := D.wait_actual ht 0
  simp only [waitPay] at hw
  have hm : 0 ≤ D.q t - D.m t := by
    rw [D.joint_m]
    linarith only [mul_le_mul_of_nonneg_left (D.m_le t) (D.unit t 0).1]
  have hu : -1 / 10 ^ 20 ≤ D.u (t + 1) 0 :=
    (D.zero_lower he ht).trans (sub_nonneg.mp (D.atCut ht 0).1)
  have hk := mul_le_mul_of_nonneg_left hp (D.unit t 3).1
  have hl : D.p t 3 ≤ D.m t := D.rival_bound t 3 (by decide)
  have hn := D.m_nn t
  have heq : waitAll (D.p t) = 1 - D.m t := by rw [m, sub_sub_cancel]
  rw [heq] at hw
  linarith only [hw, hk, hl, hn, mul_le_mul_of_nonneg_left hu hm]

lemma premium_cap (ht : t < D.n) (i) :
    D.p t i * (D.u t i - quitPay (D.p t) i) ≤ δ := by
  linarith only [D.budget ht i, (D.atCut ht.le i).2,
    mul_nonneg (D.survive t) (D.atCut ht i).1]

lemma link (he : δ ≤ 1 / 10 ^ 30) {H : ℝ} (hm : ∀ s < D.n, D.p s 0 ≤ H)
    (hh : H < 3 / 4) :
    ∀ s ≤ D.n, D.v s 4 ≤ 10 * D.u s 0 + 2 * D.v s 2 + 11 / 10 * H + 1 / 10 ^ 15 := by
  let a (s : ℕ) := 10 * D.u s 0 + 2 * D.v s 2 + 11 / 10 * H + 1 / 10 ^ 15 - D.v s 4
  have hn := (D.unit 0 0).1.trans (hm 0 D.length)
  have step (s) (hs : s < D.n) : (1 - D.q s) * min 0 (a (s + 1)) ≤ min 0 (a s) := by
    apply le_min (mul_nonpos_of_nonneg_of_nonpos (D.survive _) (min_le_left ..))
    by_cases hp : D.p s 4 ≤ 1 / 10 ^ 7
    · refine (mul_le_mul_of_nonneg_left (min_le_right ..) (D.survive _)).trans ?_
      unfold a
      have hq : 0 ≤ D.q s := hazard_nonneg ..
      linarith only [D.zero_step he hs hp, D.paid_two s, D.paid_four s, D.paid hs 2, D.paid hs 4,
        hq, D.m_nn s, mul_nonneg hq hn]
    · apply le_trans (mul_nonpos_of_nonneg_of_nonpos (D.survive _) (min_le_left ..))
      have hg := D.premium_cap hs 4
      change D.p s 4 * (D.u s 4 - D.p s 0) ≤ δ at hg
      have hl : D.u s 4 ≤ H + 1 / 10 ^ 18 := by
        by_contra! hx
        have hb := mul_le_mul_of_nonneg_left
          (show 1 / 10 ^ 18 ≤ D.u s 4 - D.p s 0 by linarith [hm s hs]) (D.unit s 4).1
        linarith only [hg, hb, hp, he]
      unfold a
      linarith only [hl, D.slack s hs 4, D.slack s hs 0, D.zero_lower he hs.le,
        D.two_lower he hs.le hm hh, hn]
  have h := D.lower (fun s => min 0 (a s)) (by simp only [a, D.cu, D.cv]) step
  exact fun s hs => sub_nonneg.mp ((h s hs).trans (min_le_right ..))

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
