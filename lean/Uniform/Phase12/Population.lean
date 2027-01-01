module
public import Uniform.Phase11.Signal

/-! # Influence of one agent on empirical observables -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- Any unit-interval test of the empirical distribution changes by at most 1/N. -/
theorem empiricalInfluence {X : Type} {N : ℕ} (x : Fin N → X) (i : Fin N) (y : X)
    (f : X → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ j, f (Function.update x i y j)) / N - (∑ j, f (x j)) / N| ≤ 1 / (N : ℝ) := by
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf y).2, (hf (x i)).1],
      by linarith [(hf y).1, (hf (x i)).2]⟩
  · intro j _ hj
    simp [hj]
  · simp

end Uniform.Phase12
