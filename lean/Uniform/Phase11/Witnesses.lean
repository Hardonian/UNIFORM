/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.CommunicatingComponents
public import Uniform.Phase11.MertensNeymanProof

/-! # Ranked exits and two finite game receipts -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981
open Uniform.Phase11.CommunicatingComponents Uniform.Phase11.MertensNeymanProof
namespace Uniform.Phase11.Frontier

/-- All states are singleton components when every strict step lowers a rank. -/
theorem rankedEquilibrium {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (r : S → ℕ) (hr : ∀ s t, CanStep G s t → t = s ∨ r t < r s) :
    ∃ v, G.IsUniformEquilibriumPayoff v := by
  classical
  have h : HasAcyclicExitOver G ∅ :=
    ⟨by simp [IsClosedSet], r, fun s _ a t ht => Or.inr (hr s t ⟨a, ht⟩)⟩
  apply exists_uniformEquilibrium_of_acyclicExit G ∅ h
  refine ⟨fun _ _ => 0, fun ε _ => ?_⟩
  refine ⟨fun _ _ s => False.elim (Finset.notMem_empty _ s.property), 1, 1 / 2,
    by decide, by norm_num, by norm_num, ?_, ?_⟩
  · intro _ _ s
    exact (Finset.notMem_empty _ s.property).elim
  · intro _ _ _ s
    exact (Finset.notMem_empty _ s.property).elim

/-- Matching pennies with deterministic alternation or a one-way exit to false. -/
def pennies (cycle : Bool) : Game (I := Fin 2) (S := Bool) (fun _ _ => Bool) where
  stageGame s := { payoff := fun i a =>
    let x : ℝ := if a 0 = a 1 then (if s then 2 else 1) else -1
    if i = 0 then x else -x }
  transition s _ := FinDist.pure (cycle && !s)

/-- A two-component example with a strict edge and uniform equilibrium. -/
theorem dagReceipt :
    CanStep (pennies false) true false ∧ ¬ CanStep (pennies false) false true ∧
      ∃ v, (pennies false).IsUniformEquilibriumPayoff v := by
  classical
  refine ⟨⟨fun _ => true, by simp [pennies, FinDist.pure]⟩, ?_, ?_⟩
  · simp [CanStep, pennies, FinDist.pure]
  · apply rankedEquilibrium _ (fun s => if s then 1 else 0)
    rintro s t ⟨a, ha⟩
    cases s <;> cases t <;> simp_all [pennies, FinDist.pure]

/-- Every state moves with certainty and the uniform value is unique. -/
theorem cycleReceipt :
    (∀ s a, ((pennies true).transition s a).pmf (!s) = 1) ∧
      ∃! v, HasUniformValue (pennies true) v := by
  classical
  refine ⟨by simp [pennies, FinDist.pure], existsUnique_uniformValue_zeroSum _ ?_⟩
  intro s a
  simp [pennies]

end Uniform.Phase11.Frontier
