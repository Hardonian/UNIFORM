module
public import Uniform.Phase11.Signal

/-! # Second-moment budgets for private signal fibres -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- Apply on each signal fibre with the score centered under obedience or deviation.
Masses need no normalization. Gains outside the error event must be nonpositive. -/
theorem monitorBudget {M : Type} [Fintype M] (p z g : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    {d B V : ℝ} (hd : 0 < d) (hb : 0 ≤ B) (hg : ∀ m, g m ≤ B)
    (good : ∀ m, z m ^ 2 < d ^ 2 → g m ≤ 0)
    (hv : ∑ m, p m * z m ^ 2 ≤ V) :
    ∑ m, p m * g m ≤ V * B / d ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hb)
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_assoc, mul_assoc (p m) (z m ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (hp m)
  rcases lt_or_ge (z m ^ 2) (d ^ 2) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (good m h) (sq_nonneg d)).trans (by positivity)
  · rw [mul_comm (z m ^ 2)]
    exact (mul_le_mul_of_nonneg_right (hg m) (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_left h hb)

end Uniform.Phase12
