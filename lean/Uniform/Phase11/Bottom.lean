module
public import Uniform.Phase11.CommunicatingComponents
public import Uniform.Phase11.MertensNeymanProof

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981
open Uniform.Phase11.CommunicatingComponents Uniform.Phase11.MertensNeymanProof
namespace Uniform.Phase11.Frontier

/-- From every starting state one can reach an entire bottom communicating class. -/
theorem reachableBottom {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (s : S) :
    ∃ M, IsMinimalClosedSet G M ∧ (∀ t ∈ M, CanReach G s t) ∧
      ∀ t ∈ M, ∀ u ∈ M, Communicates G t u := by
  obtain ⟨M, hm, hc⟩ := exists_minimalClosedSet_subset G (reachableFinset G s)
    ⟨s, mem_reachableFinset_self G s⟩ (isClosedSet_reachableFinset G s)
  refine ⟨M, hc, fun t ht => ?_, fun _ ht _ hu => minimalClosedSet_communicates hc ht hu⟩
  simpa [reachableFinset] using hm ht

/-- Only the closed core has to be zero-sum. Ranked predecessor states can have
arbitrary bimatrix rewards and action-dependent self-loops. -/
theorem rankedZeroSumCore {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (C : Finset S) (h : HasAcyclicExitOver G C)
    (hz : ∀ s ∈ C, ∀ a, (G.stageGame s).payoff 0 a + (G.stageGame s).payoff 1 a = 0) :
    ∃ v, G.IsUniformEquilibriumPayoff v := by
  have hc : IsZeroSum (restrictGame G C h.1) := fun s => hz s s.property
  obtain ⟨v, hv⟩ := exists_uniformEquilibrium_zeroSum _ hc
  exact exists_uniformEquilibrium_of_acyclicExit G C h ⟨zeroSumPayoffVec v, hv⟩

end Uniform.Phase11.Frontier
