/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Premiums

/-! # The last contradiction in Appendix C -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

/-- A periodic upper bound on the probability that player 3 participates in
the first absorption, from each cut of the period. -/
structure Participation (R : ℕ → ℝ) : Prop where
  cyclic : R D.n = R 0
  bound : ∀ t ≤ D.n, R t ≤ 7 / 100
  step : ∀ t < D.n, D.p t 3 + (1 - D.q t) * R (t + 1) ≤ R t

variable {R : ℕ → ℝ}

lemma two_bound (H : D.Participation R) (he : δ ≤ 1 / 10 ^ 15) :
    ∀ t ≤ D.n, 1 / 100 ≤ D.v t 2 := by
  have hb := D.lower (fun t => 60 * D.v t 2 - 2 * D.v t 3 - 5 * D.v t 4 + 87 * R t - 7)
    (by rw [D.cv, H.cyclic]) (by
      intro t ht
      have hc := (all_columns _ (D.unit t)).1
      rw [← D.joint] at hc
      linarith only [hc, D.paid ht 2, D.paid ht 3, D.paid ht 4, H.step t ht])
  intro t ht
  have h₃ := (D.atCut ht 3).2
  have h₄ := (D.atCut ht 4).2
  unfold d at h₃ h₄
  linarith only [hb t ht, H.bound t ht, h₃, h₄, he,
    D.before ht 3 (.inr (.inl rfl)), D.before ht 4 (.inr (.inr rfl))]

lemma cover_three (h : D.Covers 2) (g : D.Covers 4) (f : D.Covers 1)
    (he : δ ≤ 1 / 10 ^ 15) (H : D.Participation R) : D.Covers 3 := by
  have hb := D.lower (fun t => D.u t 3 + R t +
      400000 * (D.d t 1 + D.d t 2 + D.d t 4) - 1)
    (by simp only [d, D.cu, D.cv, H.cyclic]) (by
      intro t ht
      have hh := (all_columns _ (D.unit t)).2.2.2.1
      rw [← D.joint] at hh
      linarith only [hh, D.waited ht 3 (.inr (.inl rfl)), H.step t ht,
        h t ht, g t ht, f t ht])
  apply D.covers_of_gap
  intro t ht
  have hw := D.wait_floor ht 3 (.inr (.inl rfl))
  simp only [waitPay] at hw
  change _ ≤ _ - (D.p t 0 + 8 * (1 - D.p t 0) * D.p t 4)
  have ha (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [hb t ht.le, H.bound t ht.le, hw, D.tiny g ht, D.tiny h ht, D.tiny f ht,
    he, ha 1, ha 2, ha 4, (D.atCut ht.le 1).2, (D.atCut ht.le 2).2, (D.atCut ht.le 4).2]

lemma wait_zero (he : δ ≤ 1 / 10 ^ 15) (g : D.Covers 4) :
    ∀ t ≤ D.n, 9 / 10 ≤ D.u t 0 := by
  let m := fun t => rivalRate fiveGame (D.row t) 0
  have hm (t) : 1 - m t = waitAll (D.p t) := by
    unfold m rivalRate
    rw [survival, change_rate]
    norm_num [p, waitAll, Function.update]
  have hb := periodic_lower (q := m) (n := D.n)
    (fun _ _ => ⟨hazard_nonneg .., hazard_le_one ..⟩) (D.exit 0)
    (fun t => D.u t 0 - 9 / 10) (by rw [D.cu]) (by
      intro t ht
      have hw := D.cap t ht 0 false
      rw [evaluate_wait] at hw
      change waitPay (D.p t) 0 _ ≤ _ at hw
      simp only [waitPay, ← hm t] at hw
      have hp : D.p t 3 ≤ m t := rate_le_rival fiveGame _ (by decide : (3 : Player) ≠ 0)
      have hs : 1000000 * D.p t 4 ≤ 1 / 10 := by linarith only [D.tiny g ht, he]
      linarith only [hw, hp, mul_le_mul_of_nonneg_left hs (D.unit t 3).1])
  exact fun t ht => sub_nonneg.mp (hb t ht)

theorem participation_impossible (he : δ ≤ 1 / 10 ^ 15) (H : D.Participation R) : False := by
  have h := D.cover_two he (D.two_bound H he)
  have g := D.cover_four h he
  have f := D.cover_one h g he
  have k := D.cover_three h g f he H
  have hb := D.lower (fun t => 200000 * (D.d t 1 + D.d t 2 + D.d t 3 + D.d t 4) - D.v t 0)
    (by simp only [d, D.cu, D.cv]) (by
      intro t ht
      have hh := (all_columns _ (D.unit t)).2.2.2.2.1
      linarith only [hh, D.paid ht 0, h t ht, g t ht, f t ht, k t ht])
  have hl := Nat.zero_le D.n
  linarith only [hb 0 hl, (D.atCut hl 1).2, (D.atCut hl 2).2, (D.atCut hl 3).2,
    (D.atCut hl 4).2, he, D.wait_zero he g 0 hl, (D.slack 0 D.length 0).2]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
