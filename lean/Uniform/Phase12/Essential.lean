module
public import Uniform.Phase11.Signal

/-! # Essential APS on unions of convex continuation sets -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

variable {I : Type}

/-- A successor point is selected before mixing, so distinct components never mix. -/
def essentialB (edge : I → I → Prop) (quit : I → I → ℚ)
    (W : I → Set (I → ℚ)) (i : I) : Set (I → ℚ) :=
  {x | (∀ k, 0 ≤ x k) ∧ (x = quit i ∨
    (x i = 0 ∧ ∃ j, edge i j ∧ ∃ y ∈ W j, ∃ p ∈ Set.Icc (0 : ℚ) 1,
      ∀ k, x k = p * quit i k + (1 - p) * y k))}

/-- Every promised payoff has a feasible one-step decomposition. -/
def selfGenerating (edge : I → I → Prop) (quit : I → I → ℚ)
    (W : I → Set (I → ℚ)) : Prop :=
  ∀ i, W i ⊆ essentialB edge quit W i

/-- Promises survive every finite iteration from any outer approximation. -/
theorem survivesIteration {edge : I → I → Prop} {quit : I → I → ℚ}
    {W U : I → Set (I → ℚ)} (hw : selfGenerating edge quit W)
    (hu : ∀ i, W i ⊆ U i) (n : ℕ) (i : I) :
    W i ⊆ (essentialB edge quit)^[n] U i := by
  induction n generalizing i with
  | zero => exact hu i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    obtain ⟨hn, h⟩ := hw i hx
    refine ⟨hn, h.imp_right ?_⟩
    rintro ⟨hz, j, he, y, hy, hm⟩
    exact ⟨hz, j, he, y, ih j hy, hm⟩

end Uniform.Phase12
