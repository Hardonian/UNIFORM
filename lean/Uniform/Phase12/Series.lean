module
public import Uniform.Phase11.Fractional

/-! # Convergence after ramification -/
@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- A geometric majorant gives absolute convergence in the ramified coordinate. -/
theorem rootSeries {a : ℕ → ℝ} {C R t : ℝ}
    (ha : ∀ n, |a n| ≤ C * R ^ n) (ht : R * |t| < 1) (hr : 0 ≤ R) :
    Summable (fun n => |a n * t ^ n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg hr (abs_nonneg t)) ht).mul_left C)
  intro n
  rw [abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

end Uniform.Phase12
