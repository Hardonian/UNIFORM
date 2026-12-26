/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Terminal

/-! # Accumulated incentives to postpone quitting -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

variable {ε : ℝ} {x : ℕ → QuitRow I}

lemma terminal_congr {y : ℕ → QuitRow I} (Q : QuittingGame I) (i : I) (t : ℕ)
    (h : ∀ k ≥ t, x k = y k) : terminal Q x i t = terminal Q y i t := by
  have ht (n) : truncated Q x i n t = truncated Q y i n t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => rw [truncated, truncated, h t le_rfl, ih (t + 1) (fun k hk => h k (by omega))]
  unfold terminal
  exact congrArg _ (funext ht)

lemma DateEq.action (H : DateEq Q ε x) (i : I) (t : ℕ) (b : quittingAction none i) :
    advance Q (soloRow (x t) i b) i (terminal Q x i (t + 1)) ≤ terminal Q x i t + ε := by
  let y := Function.update x t (soloRow (x t) i b)
  have h := H t i y (by
    intro k j hj
    by_cases hk : k = t
    · subst k; simp [y, soloRow, hj]
    · simp [y, hk])
  rw [terminal_step Q y, terminal_congr (x := y) (y := x) Q i (t + 1)
    (fun k hk => Function.update_of_ne (by omega) _ _), show y t = _ from Function.update_self ..]
    at h
  exact h

/-- Formula (20) with the reach weights incorporated recursively.
The first term equals pᵢ times the positive part of Wᵢ - Qᵢ. -/
def waitLoss (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, t =>
    max 0 (advance Q (soloRow (x t) i false) i (terminal Q x i (t + 1)) - terminal Q x i t) +
      (1 - hazard Q.toStochasticGame none (x t)) * waitLoss Q x i n (t + 1)

lemma waitLoss_nonneg (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (n t : ℕ) :
    0 ≤ waitLoss Q x i n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (le_max_left ..) (mul_nonneg (sub_nonneg.mpr (hazard_le_one ..)) (ih _))

/-- Postpone stopping wherever doing so is profitable. The modified player
reaches every later date at least as often as under the prescription. -/
theorem deviation_for_loss (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (n t : ℕ) :
    ∃ y : ℕ → QuitRow I, (∀ k j, j ≠ i → y k j = x k j) ∧
      terminal Q x i t + waitLoss Q x i n t ≤ terminal Q y i t := by
  induction n generalizing t with
  | zero => exact ⟨x, fun _ _ _ => rfl, by rw [waitLoss, add_zero]⟩
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := ih (t + 1)
    let z := terminal Q x i (t + 1)
    let w := advance Q (soloRow (x t) i false) i z
    let a := if terminal Q x i t ≤ w then soloRow (x t) i false else x t
    let r := Function.update y t a
    have ha : hazard Q.toStochasticGame none a ≤ hazard Q.toStochasticGame none (x t) := by
      unfold a
      split
      · exact rival_le_hazard ..
      · exact le_rfl
    have hw : terminal Q x i t + max 0 (w - terminal Q x i t) = advance Q a i z := by
      unfold a
      split
      next hu => rw [max_eq_right (sub_nonneg.mpr hu), add_sub_cancel]
      next hu =>
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hu)), add_zero]
        exact terminal_step ..
    refine ⟨r, ?_, ?_⟩
    · intro k j hj
      by_cases hk : k = t
      · subst k
        rw [show r t = a from Function.update_self ..]
        unfold a
        split
        · exact Function.update_of_ne hj _ _
        · rfl
      · rw [show r k = y k from Function.update_of_ne hk _ _]
        exact hy k j hj
    rw [terminal_step Q r, terminal_congr (x := r) (y := y) Q i (t + 1)
      (fun k hk => Function.update_of_ne (by omega) _ _), show r t = a from Function.update_self ..,
      waitLoss, ← add_assoc, hw]
    have h1 := mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr (hazard_le_one Q.toStochasticGame none a))
    have h2 := mul_le_mul_of_nonneg_right ha (waitLoss_nonneg Q x i n (t + 1))
    unfold advance z
    linarith only [h1, h2]

theorem DateEq.loss (H : DateEq Q ε x) (i : I) (n t : ℕ) : waitLoss Q x i n t ≤ ε := by
  obtain ⟨y, hy, h⟩ := deviation_for_loss Q x i n t
  exact le_of_add_le_add_left (h.trans (H t i y hy))

end Uniform.Frontier.CardozoQuittingSPE2026

