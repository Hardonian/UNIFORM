module
public import Uniform.Phase11.ZeroCore
public import Uniform.MathEconLib991Phase3

/-! # Weighted escape bounds on cyclic blocks -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A contracting potential (zero on the core) controls every profile after any history.
Taking the block indicator gives a uniform exit hazard, even with internal cycles. -/
theorem blockDecay (G : Game A) (i : I) (w : S → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ s a, |(G.stageGame s).payoff i a| ≤ w s)
    (he : ∀ s a, (G.transition s a).expect w ≤ w s * r)
    (σ : Profile A) (n : ℕ) (h : History A) (s : S) :
    |G.stage σ i n h s| ≤ w s * r ^ n := by
  induction n generalizing h s with
  | zero =>
    rw [Game.stage, pow_zero, mul_one]
    exact FinDist.abs_expect_le _ (hp s)
  | succ n ih =>
    rw [Game.stage]
    apply FinDist.abs_expect_le
    intro a
    unfold FinDist.expect
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ (G.transition s a).expect (fun u => w u * r ^ n) := by
        apply Finset.sum_le_sum
        intro u _
        rw [abs_mul, abs_of_nonneg ((G.transition s a).nonneg u)]
        exact mul_le_mul_of_nonneg_left (ih _ u) ((G.transition s a).nonneg u)
      _ ≤ _ := by
        simp_rw [mul_comm (w _) (r ^ n)]
        rw [FinDist.expect_mul_const, mul_comm (r ^ n), pow_succ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (he s a) (pow_nonneg hr n)

end Uniform.Phase12
