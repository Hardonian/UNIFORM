/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.CommunicatingComponents

/-! # Ranked games with a zero-reward core -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
open Uniform.Phase11.CommunicatingComponents
namespace Uniform.Phase11.Frontier

/-- Arbitrary cycling is allowed in a closed zero-reward region. Outside it, strict
moves lower a rank. This includes three-player recursive games with ranked exits. -/
theorem rankedZeroCore {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (C : Finset S) (h : HasAcyclicExitOver G C)
    (hz : ∀ s ∈ C, ∀ i a, (G.stageGame s).payoff i a = 0) :
    ∃ v, G.IsUniformEquilibriumPayoff v := by
  classical
  let H := restrictGame G C h.1
  have hs (σ : Profile (SubAct A C)) (i : I) (t : ℕ) :
      ∀ b s, H.stage σ i t b s = 0 := by
    induction t with
    | zero =>
      intro b s
      have he : (H.stageGame s).payoff i = fun _ => 0 := funext (hz s s.property i)
      rw [Game.stage, he, FinDist.expect_const]
    | succ t ih =>
      intro b s
      simp only [Game.stage, ih, FinDist.expect_const]
  have he (s) (σ : Profile (SubAct A C)) (i : I) :
      H.stream s σ i = fun _ => 0 := funext fun t => hs σ i t [] s
  apply exists_uniformEquilibrium_of_acyclicExit G C h
  refine ⟨fun _ _ => 0, fun ε hε => ?_⟩
  let σ : Profile (SubAct A C) := fun _ _ _ => FinDist.pure (Classical.arbitrary _)
  have hd (E : (ℕ → ℝ) → ℝ) (hE : E (fun _ => 0) = 0) :
      H.Delivers E (fun _ _ => 0) ε σ := by
    rw [Game.delivers_iff]
    intro s i
    simp [he, hE, hε.le]
  exact ⟨σ, 1, 1 / 2, by decide, by norm_num, by norm_num,
    fun _ _ => hd _ (by simp [average]), fun _ _ _ => hd _ (by simp [discounted])⟩

end Uniform.Phase11.Frontier
