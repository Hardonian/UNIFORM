module
public import Uniform.Phase11.Signal

/-! # Filtering after a public control and a private observation -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype S]
variable {A : S → I → Type}

/-- Unnormalized next-state mass for one observation with likelihood L. -/
def evidence (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (u : S) : ℝ :=
  b.expect (fun s => (G.transition s (a s)).pmf u) * L u

/-- Positive evidence determines a normalized posterior satisfying Bayes' identity. -/
theorem filterStep (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u)
    (hz : 0 < ∑ u, evidence G b a L u) :
    ∃ q : FinDist S, ∀ u, q.pmf u * (∑ t, evidence G b a L t) = evidence G b a L u := by
  refine ⟨⟨fun u => evidence G b a L u / ∑ t, evidence G b a L t, ?_, ?_⟩,
    fun _ => div_mul_cancel₀ _ hz.ne'⟩
  · intro u
    apply div_nonneg _ hz.le
    exact mul_nonneg (Finset.sum_nonneg fun s _ =>
      mul_nonneg (b.nonneg s) ((G.transition s (a s)).nonneg u)) (hl u)
  · rw [← Finset.sum_div, div_self hz.ne']

end Uniform.Phase12
