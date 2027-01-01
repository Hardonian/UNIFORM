module
public import Uniform.Phase11.Bottom

/-! # Recurrent punishment by a superharmonic ceiling -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Local response tests imply a ceiling even for deviations that never exit. -/
theorem punishment (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hp : ∀ h s (d : FinDist (A s i)),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i d)
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) (n : ℕ) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i n h s ≤ v s := by
  induction n generalizing h s with
  | _ =>
    have he : jointLaw (Function.update σ i τ) h s =
        FinDist.productD (Function.update (fun j => σ j h s) i (τ h s)) := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [Game.stage, he]
    first
    | exact (hp h s (τ h s)).1
    | refine le_trans (FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun u => ?_)
        (hp h s (τ h s)).2
      apply_assumption

end Uniform.Phase12
