/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Equations

/-! # Closing a finite string of payoff and deviation inequalities -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

structure Circuit (δ : ℝ) where
  n : ℕ
  length : 0 < n
  row : ℕ → QuitRow Player
  v : ℕ → Vector
  u : ℕ → Vector
  cv : v n = v 0
  cu : u n = u 0
  slack : ∀ t < n, ∀ i, v t i ≤ u t i ∧ u t i ≤ v t i + δ
  step : ∀ t < n, ∀ i, v t i = advance fiveGame (row t) i (v (t + 1) i)
  cap : ∀ t < n, ∀ i b, advance fiveGame (soloRow (row t) i b) i (u (t + 1) i) ≤ u t i
  exit : ∀ i, ∃ t < n, 0 < rivalRate fiveGame (row t) i

variable {δ : ℝ}

def circuitOf {n x v u} (h : PeriodTest fiveGame δ n x v u) : Circuit δ where
  n := n
  length := h.pos
  row := x
  v := v
  u t := if t = n then u 0 else u t
  cv := h.closeV
  cu := by simp
  slack t ht i := by rw [ite_eq_right ht.ne]; exact h.slack t ht i
  step := h.step
  cap := by
    intro t ht i b
    rw [ite_eq_right ht.ne]
    refine le_trans ?_ (h.cap t ht i b)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hazard_le_one ..))
    split
    · rw [‹t + 1 = n›]; exact h.closeU i
    · exact le_rfl
  exit := h.exit

/-- A periodic subsolution of the waiting recursion has nonnegative values
if at least one transition loses mass. -/
lemma periodic_lower {n : ℕ} {q : ℕ → ℝ} (hq : ∀ t < n, q t ∈ Set.Icc (0 : ℝ) 1)
    (he : ∃ t < n, 0 < q t) (a : ℕ → ℝ) (hc : a n = a 0)
    (h : ∀ t < n, (1 - q t) * a (t + 1) ≤ a t) : ∀ t ≤ n, 0 ≤ a t := by
  obtain ⟨k, hk, hk'⟩ := he
  have hz : 0 ≤ a n := by
    by_contra! hn
    have hw (t) (ht : t ≤ n) : a n ≤ a t ∧ (t ≤ k → a n < a t) := by
      induction ht using Nat.decreasingInduction with
      | self => exact ⟨le_rfl, fun h => by omega⟩
      | of_succ t ht ih =>
        have hm := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hq t ht).2)
        have hq' := mul_nonpos_of_nonneg_of_nonpos (hq t ht).1 hn.le
        refine ⟨by linarith only [hm, h t ht, hq'], fun hu => ?_⟩
        rcases hu.eq_or_lt with rfl | hl
        · linarith only [hm, h t ht, mul_neg_of_pos_of_neg hk' hn]
        rcases (hq t ht).2.eq_or_lt with hh | hh
        · have ha := h t ht
          rw [hh, sub_self, zero_mul] at ha
          exact hn.trans_le ha
        linarith only [hq', h t ht,
          mul_lt_mul_of_pos_left (ih.2 hl) (sub_pos.mpr hh)]
    exact (hw 0 (by omega)).2 (Nat.zero_le _) |>.ne hc
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => exact hz
  | of_succ t ht ih =>
    exact (mul_nonneg (sub_nonneg.mpr (hq t ht).2) ih).trans (h t ht)

namespace Circuit

variable (D : Circuit δ)

def p (t) := quitRate (D.row t)
def q (t) := hazard fiveGame.toStochasticGame none (D.row t)
def d (t) (i : Player) := D.u t i - D.v t i

lemma lower (a : ℕ → ℝ) (hc : a D.n = a 0)
    (h : ∀ t < D.n, (1 - D.q t) * a (t + 1) ≤ a t) : ∀ t ≤ D.n, 0 ≤ a t := by
  obtain ⟨k, hk, he⟩ := D.exit 0
  exact periodic_lower (q := D.q) (fun _ _ => ⟨hazard_nonneg .., hazard_le_one ..⟩)
    ⟨k, hk, he.trans_le (rival_le_hazard ..)⟩ a hc h

lemma atCut {t} (ht : t ≤ D.n) (i) : 0 ≤ D.d t i ∧ D.d t i ≤ δ := by
  unfold d
  rcases ht.eq_or_lt with rfl | h
  · rw [D.cu, D.cv]
    constructor <;> linarith [D.slack 0 D.length i]
  constructor <;> linarith [D.slack t h i]

lemma stop {t} (ht : t < D.n) (i) : quitPay (D.p t) i ≤ D.u t i := by
  have h := D.cap t ht i true
  rw [evaluate_quit] at h
  exact h

lemma wait {t} (ht : t < D.n) (i) : waitPay (D.p t) i (D.v (t + 1) i) ≤ D.u t i := by
  rw [p, ← evaluate_wait]
  refine le_trans ?_ (D.cap t ht i false)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (D.atCut ht i).1) (sub_nonneg.mpr (hazard_le_one ..)))

lemma budget {t} (ht : t < D.n) (i) :
    D.p t i * (D.u t i - quitPay (D.p t) i) + (1 - D.q t) * D.d (t + 1) i ≤ D.d t i := by
  have hw := mul_le_mul_of_nonneg_left (D.cap t ht i false)
    (sub_nonneg.mpr (rate_mem (D.row t) i).2)
  unfold d p q
  rw [D.step t ht, split_advance fiveGame _ i, evaluate_quit, hazard_split fiveGame _ i]
  unfold advance rivalRate at *
  linarith only [hw]

lemma premium {t} (ht : t < D.n) (i) :
    D.p t i * (waitPay (D.p t) i (D.v (t + 1) i) - quitPay (D.p t) i) ≤ δ := by
  have h := D.wait ht i
  have hz := mul_nonneg (sub_nonneg.mpr (show D.q t ≤ 1 from hazard_le_one ..))
    (D.atCut ht i).1
  linarith only [D.budget ht i, (D.atCut ht.le i).2, hz,
    mul_le_mul_of_nonneg_left h (show 0 ≤ D.p t i from (rate_mem _ _).1)]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
