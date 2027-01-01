/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.AutonomousDevice

/-! # Private signal incentive bounds -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase11.AutonomousDevice
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Unnormalized incentive bounds per private signal suffice for arbitrary
signal-dependent deviations. Null signals require no conditional probabilities. -/
theorem signalRegret (G : Game A) (D : PrivateCorrelationDevice A) (s : S) (i : I)
    [DecidableEq (D.M i)] (n : ℕ) (b : D.M i → ℝ)
    (h : ∀ x : D.M i, ∀ τ : Strategy A i,
      (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val *
        (average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
          average (G.stream s (D.profileOf m.val) i) n)) ≤ b x)
    (δ : D.M i → Strategy A i) :
    average (privateDevStream G D s i δ) n ≤
      average (privateStream G D s i) n + ∑ x, b x := by
  classical
  rw [average_privateDevStream, average_privateStream, add_comm, ← sub_le_iff_le_add]
  unfold FinDist.expect
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [← Fintype.sum_fiberwise (fun m : ∀ j, D.M j => m i)]
  apply Finset.sum_le_sum
  intro x _
  refine le_trans (le_of_eq ?_) (h x (δ x))
  apply Finset.sum_congr rfl
  intro m _
  rw [m.property]

/-- Long-horizon private obedience at every tolerance gives one device for both
evaluation families, allocating half the requested tolerance to the Abel bound. -/
theorem privateUniformOfAverage (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (D : PrivateCorrelationDevice A) (N : ℕ), 1 ≤ N ∧
      ∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D) :
    IsUniformPrivateCorrelatedEquilibriumPayoff G v := by
  classical
  intro ε hε
  obtain ⟨D, N, hn, ha⟩ := h (ε / 2) (half_pos hε)
  have hd := privateCorrelatedDelivers_average_to_discounted G D hn (half_pos hε) ha
  dsimp only at hd
  refine ⟨D, N, _, hn, hd.1, hd.2.1, ?_, ?_⟩
  · intro n hh s i
    obtain ⟨hp, hb⟩ := ha n hh s i
    exact ⟨hp.trans (by linarith), fun δ => (hb δ).trans (by linarith)⟩
  · simpa only [show 2 * (ε / 2) = ε by ring] using hd.2.2

end Uniform.Phase11.AutonomousDevice
