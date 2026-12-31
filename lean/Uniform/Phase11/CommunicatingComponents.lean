/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase11.CorrelatedMinmax
public import Mathlib.Logic.Relation

/-!
# Phase 11 (Track B.2): Communicating Components & Finite-Exit Reduction to Absorbing Games

Decomposes an arbitrary finite `n`-player stochastic game `G : Uniform.MathEconLib991.Game A`
into its transition graph, communicating classes, closed (invariant) subsets, and minimal
closed (bottom communicating) components, and proves the exact finite-exit reduction to
absorbing games (`CardozoAbsorbing2026`):

1. **Transition Graph & Minimal Closed Components (`CanStep`, `CanReach`, `Communicates`,
   `IsClosedSet`, `IsMinimalClosedSet`)**:
   - `exists_minimalClosedSet`: every finite nonempty game contains a minimal closed
     communicating component `M ⊆ S`.
   - `minimalClosedSet_communicates`: every pair of states in a minimal closed set mutually
     communicates.
   - `isClosedSet_singleton_iff_isAbsorbingState`: a singleton `{s}` is closed iff `s` is
     absorbing.
2. **Closed Subgame Restriction (`restrictGame`) & Disjoint Closed Partition Lifting**:
   - Exact stage-expectation and stream preservation on any closed subset `C ⊆ S`.
   - `exists_uniformEquilibrium_of_closedPartition` &
     `exists_uniformCorrelatedEquilibrium_of_closedPartition`: if `S` decomposes into a closed
     subset `C` and its closed complement `Cᶜ` (or any finite partition into closed sets),
     uniform (correlated) equilibria on the pieces assemble on `G`.
3. **Finite-Exit Reduction to Absorbing Games & History Splicing
   (`collapseToAbsorbing`, `spliceProfile`, `exists_uniformEquilibrium_of_closed_insert`,
   `exists_uniformCorrelatedEquilibrium_of_closed_insert`)**:
   - Whenever `C ⊆ S` is closed, `S = insert s₀ C`, and `restrictGame G C hC` admits a
     uniform equilibrium payoff `vC`, collapsing `C` to absorbing states with payoff `vC`
     produces an absorbing game `collapseToAbsorbing G s₀ C hC vC`, applying
     `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite` yields a uniform
     equilibrium on `s₀`, and splicing via `cPrefix` (switching cleanly to `σ_C` at first
     entry into `C`) lifts to a full uniform equilibrium and uniform correlated equilibrium
     on `G`.
4. **General Acyclic / Hierarchical Exit Reduction (`HasAcyclicExitOver`,
   `exists_uniformEquilibrium_of_acyclicExit`,
   `exists_uniformCorrelatedEquilibrium_of_acyclicExit`)**:
   - Induction over arbitrary finite hierarchies of transient states sitting above any
     solved closed core `C` (absorbing, 1-player, 2-player zero-sum, or recursively solved).
-/

@[expose] public noncomputable section

open Finset
open Uniform.MathEconLib991
open Uniform.Cardozo
open Uniform.CardozoAbsorbing2026
open Uniform.Phase10.SolanVieille2002CE

namespace Uniform.Phase11.CommunicatingComponents

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Transition Graph, Communicating Classes, and Minimal Closed Sets -/

section Graph

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- One-step reachability in the state graph of `G`: some joint action at `s` transitions to
`s'` with strictly positive probability. -/
def CanStep (G : Game A) (s s' : S) : Prop :=
  ∃ a : JointAction A s, 0 < (G.transition s a).pmf s'

/-- Multi-step reachability in the state graph of `G`. -/
def CanReach (G : Game A) (s s' : S) : Prop :=
  Relation.ReflTransGen (CanStep G) s s'

/-- Mutual reachability (strong connectivity / communicating relation) on `S`. -/
def Communicates (G : Game A) (s s' : S) : Prop :=
  CanReach G s s' ∧ CanReach G s' s

lemma canReach_refl (G : Game A) (s : S) : CanReach G s s :=
  Relation.ReflTransGen.refl

lemma canReach_trans {G : Game A} {s₁ s₂ s₃ : S}
    (h₁ : CanReach G s₁ s₂) (h₂ : CanReach G s₂ s₃) : CanReach G s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

lemma canReach_of_canStep {G : Game A} {s s' : S} (h : CanStep G s s') : CanReach G s s' :=
  Relation.ReflTransGen.single h

lemma communicates_refl (G : Game A) (s : S) : Communicates G s s :=
  ⟨canReach_refl G s, canReach_refl G s⟩

lemma communicates_symm {G : Game A} {s t : S} (h : Communicates G s t) : Communicates G t s :=
  ⟨h.2, h.1⟩

lemma communicates_trans {G : Game A} {s t u : S}
    (h₁ : Communicates G s t) (h₂ : Communicates G t u) : Communicates G s u :=
  ⟨canReach_trans h₁.1 h₂.1, canReach_trans h₂.2 h₁.2⟩

/-- A subset `C ⊆ S` is closed (invariant / trapping) in `G` if no joint action from any
state in `C` places positive transition probability outside `C`. -/
def IsClosedSet (G : Game A) (C : Finset S) : Prop :=
  ∀ s ∈ C, ∀ a : JointAction A s, ∀ s' : S, 0 < (G.transition s a).pmf s' → s' ∈ C

/-- A minimal closed (bottom communicating) component of `G`. -/
def IsMinimalClosedSet (G : Game A) (M : Finset S) : Prop :=
  M.Nonempty ∧ IsClosedSet G M ∧
    ∀ D : Finset S, D.Nonempty → IsClosedSet G D → D ⊆ M → D = M

lemma isClosedSet_univ (G : Game A) : IsClosedSet G Finset.univ :=
  fun _ _ _ _ _ => Finset.mem_univ _

lemma isClosedSet_union {G : Game A} {C₁ C₂ : Finset S}
    (h₁ : IsClosedSet G C₁) (h₂ : IsClosedSet G C₂) : IsClosedSet G (C₁ ∪ C₂) := by
  intro s hs a s' hpos
  rcases Finset.mem_union.mp hs with hs₁ | hs₂
  · exact Finset.mem_union_left _ (h₁ s hs₁ a s' hpos)
  · exact Finset.mem_union_right _ (h₂ s hs₂ a s' hpos)

lemma isClosedSet_inter {G : Game A} {C₁ C₂ : Finset S}
    (h₁ : IsClosedSet G C₁) (h₂ : IsClosedSet G C₂) : IsClosedSet G (C₁ ∩ C₂) := by
  intro s hs a s' hpos
  rcases Finset.mem_inter.mp hs with ⟨hs₁, hs₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ s hs₁ a s' hpos, h₂ s hs₂ a s' hpos⟩

lemma isClosedSet_pmf_eq_zero {G : Game A} {C : Finset S} (hC : IsClosedSet G C)
    {s : S} (hs : s ∈ C) (a : JointAction A s) {s' : S} (hs' : s' ∉ C) :
    (G.transition s a).pmf s' = 0 := by
  by_contra hne
  have hpos : 0 < (G.transition s a).pmf s' :=
    lt_of_le_of_ne ((G.transition s a).nonneg s') (Ne.symm hne)
  exact hs' (hC s hs a s' hpos)

lemma isClosedSet_singleton_iff_isAbsorbingState (G : Game A) (s : S) :
    IsClosedSet G {s} ↔ IsAbsorbingState G s := by
  constructor
  · intro hC a
    ext s'
    by_cases hs' : s' = s
    · subst s'
      have hsum := (G.transition s a).sum_one
      have hzero : ∀ t ∈ Finset.univ.erase s, (G.transition s a).pmf t = 0 := by
        intro t ht
        exact isClosedSet_pmf_eq_zero hC (Finset.mem_singleton_self s) a
          (by simpa [Finset.mem_singleton] using (Finset.mem_erase.mp ht).1)
      have h1 : (G.transition s a).pmf s = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
          Finset.sum_eq_zero hzero, add_zero] at hsum
        exact hsum
      simp [FinDist.pure, h1]
    · have h0 := isClosedSet_pmf_eq_zero hC (Finset.mem_singleton_self s) a
        (by simpa [Finset.mem_singleton] using hs')
      simp [FinDist.pure, Ne.symm hs', h0]
  · intro hAbs t ht a s' hpos
    have hts : t = s := Finset.mem_singleton.mp ht
    subst hts
    rw [hAbs a] at hpos
    simp only [FinDist.pure] at hpos
    split_ifs at hpos with heq
    · exact Finset.mem_singleton.mpr heq.symm
    · exact absurd hpos (lt_irrefl 0)

/-- Set of all states reachable from `s` in `G`. -/
def reachableFinset (G : Game A) (s : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun s' => CanReach G s s')

lemma mem_reachableFinset_self (G : Game A) (s : S) : s ∈ reachableFinset G s := by
  classical
  simp [reachableFinset, canReach_refl]

lemma isClosedSet_reachableFinset (G : Game A) (s : S) : IsClosedSet G (reachableFinset G s) := by
  classical
  intro t ht a s' hpos
  simp only [reachableFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact canReach_trans ht (canReach_of_canStep ⟨a, hpos⟩)

/-- Every nonempty closed subset `C` of a finite stochastic game contains a minimal closed
(bottom communicating) component `M ⊆ C`. -/
theorem exists_minimalClosedSet_subset (G : Game A) (C : Finset S)
    (hne : C.Nonempty) (hC : IsClosedSet G C) :
    ∃ M : Finset S, M ⊆ C ∧ IsMinimalClosedSet G M := by
  suffices h : ∀ k : ℕ, ∀ C : Finset S, C.card ≤ k → C.Nonempty → IsClosedSet G C →
      ∃ M : Finset S, M ⊆ C ∧ IsMinimalClosedSet G M from
    h C.card C le_rfl hne hC
  intro k
  induction k with
  | zero =>
    intro C hcard hne _
    exfalso
    have hpos : 0 < C.card := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro C hcard hne hC
    by_cases hmin : ∀ D : Finset S, D.Nonempty → IsClosedSet G D → D ⊆ C → D = C
    · exact ⟨C, Finset.Subset.refl C, hne, hC, hmin⟩
    · push Not at hmin
      obtain ⟨D, hDne, hDcl, hDsub, hDneq⟩ := hmin
      have hssub : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDsub, hDneq⟩
      have hDlt : D.card < C.card := Finset.card_lt_card hssub
      obtain ⟨M, hMD, hMmin⟩ := ih D (by omega) hDne hDcl
      exact ⟨M, Finset.Subset.trans hMD hDsub, hMmin⟩

/-- Every finite stochastic game with nonempty state space contains at least one minimal
closed (bottom communicating) component. -/
theorem exists_minimalClosedSet [Nonempty S] (G : Game A) :
    ∃ M : Finset S, IsMinimalClosedSet G M := by
  obtain ⟨M, -, hM⟩ := exists_minimalClosedSet_subset G Finset.univ
    Finset.univ_nonempty (isClosedSet_univ G)
  exact ⟨M, hM⟩

/-- Every pair of states in a minimal closed component mutually communicates. -/
theorem minimalClosedSet_communicates {G : Game A} {M : Finset S}
    (hM : IsMinimalClosedSet G M) {s t : S} (hs : s ∈ M) (ht : t ∈ M) :
    Communicates G s t := by
  have hreach : ∀ u ∈ M, ∀ v ∈ M, CanReach G u v := by
    intro u hu v hv
    let D := M ∩ reachableFinset G u
    have hDne : D.Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hu, mem_reachableFinset_self G u⟩⟩
    have hDcl : IsClosedSet G D := isClosedSet_inter hM.2.1 (isClosedSet_reachableFinset G u)
    have hDsub : D ⊆ M := Finset.inter_subset_left
    have hDeq : D = M := hM.2.2 D hDne hDcl hDsub
    have hvD : v ∈ D := hDeq.symm ▸ hv
    have hvR : v ∈ reachableFinset G u := (Finset.mem_inter.mp hvD).2
    classical
    simpa [reachableFinset] using hvR
  exact ⟨hreach s hs t ht, hreach t ht s hs⟩

end Graph

/-! ## Section 2: Restricted Subgame on Any Closed Component `C` -/

section Restriction

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Restricted action family on a closed subset `C ⊆ S`. -/
abbrev SubAct (A : S → I → Type) (C : Finset S) (s : {s : S // s ∈ C}) (i : I) : Type :=
  A s.1 i

/-- Restricted transition distribution on a closed subset `C ⊆ S`. -/
def restrictDist (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (s : {s : S // s ∈ C}) (a : JointAction (SubAct A C) s) :
    FinDist {s : S // s ∈ C} where
  pmf t := (G.transition s.1 a).pmf t.1
  nonneg t := (G.transition s.1 a).nonneg t.1
  sum_one := by
    have h1 : (∑ t : {s : S // s ∈ C}, (G.transition s.1 a).pmf t.1) =
        ∑ s' ∈ C, (G.transition s.1 a).pmf s' :=
      Finset.sum_coe_sort C (fun s' => (G.transition s.1 a).pmf s')
    rw [h1]
    have h2 : (∑ s' ∈ C, (G.transition s.1 a).pmf s') =
        ∑ s' : S, (G.transition s.1 a).pmf s' := by
      refine Finset.sum_subset (Finset.subset_univ C) fun s' _ hs' => ?_
      exact isClosedSet_pmf_eq_zero hC s.2 a hs'
    rw [h2, (G.transition s.1 a).sum_one]

lemma restrictDist_expect (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (s : {s : S // s ∈ C}) (a : JointAction (SubAct A C) s) (f : S → ℝ) :
    (restrictDist G C hC s a).expect (fun t => f t.1) =
      (G.transition s.1 a).expect f := by
  unfold FinDist.expect restrictDist
  dsimp only
  rw [Finset.sum_coe_sort C (fun s' => (G.transition s.1 a).pmf s' * f s')]
  refine Finset.sum_subset (Finset.subset_univ C) fun s' _ hs' => ?_
  rw [isClosedSet_pmf_eq_zero hC s.2 a hs', zero_mul]

/-- The restricted stochastic game `restrictGame G C hC` on a closed subset `C ⊆ S`. -/
def restrictGame (G : Game A) (C : Finset S) (hC : IsClosedSet G C) :
    Game (SubAct A C) where
  transition s a := restrictDist G C hC s a
  stageGame s := G.stageGame s.1

/-- Lift a history in `restrictGame G C hC` to a history in `G`. -/
def liftHist {C : Finset S} (h : History (SubAct A C)) : History A :=
  h.map fun x => ⟨x.1.1, x.2⟩

@[simp]
lemma liftHist_nil {C : Finset S} : liftHist (A := A) (C := C) [] = [] := rfl

@[simp]
lemma liftHist_cons {C : Finset S} (s : {s : S // s ∈ C}) (a : JointAction (SubAct A C) s)
    (h : History (SubAct A C)) :
    liftHist (A := A) (C := C) (⟨s, a⟩ :: h) = ⟨s.1, a⟩ :: liftHist h := rfl

/-- Extract the longest newest-first prefix of `h` whose states all lie in `C`. -/
def cPrefix (C : Finset S) : History A → History (SubAct A C)
  | [] => []
  | ⟨s, a⟩ :: rest =>
      if hs : s ∈ C then ⟨⟨s, hs⟩, a⟩ :: cPrefix C rest else []

@[simp]
lemma cPrefix_nil (C : Finset S) : cPrefix (A := A) C [] = [] := rfl

lemma cPrefix_cons_mem {C : Finset S} {s : S} (hs : s ∈ C) (a : JointAction A s)
    (h : History A) :
    cPrefix C (⟨s, a⟩ :: h) = ⟨⟨s, hs⟩, a⟩ :: cPrefix C h := by
  simp [cPrefix, hs]

lemma cPrefix_cons_not_mem {C : Finset S} {s : S} (hs : s ∉ C) (a : JointAction A s)
    (h : History A) :
    cPrefix C (⟨s, a⟩ :: h) = [] := by
  simp [cPrefix, hs]

lemma cPrefix_liftHist_append (C : Finset S) (hC : History (SubAct A C)) {h₀ : History A}
    (hh₀ : cPrefix C h₀ = []) :
    cPrefix C (liftHist hC ++ h₀) = hC := by
  induction hC with
  | nil => simpa using hh₀
  | cons x xs ih =>
    rcases x with ⟨⟨s, hs⟩, a⟩
    simp only [liftHist_cons, List.cons_append, cPrefix_cons_mem hs, ih]

@[simp]
lemma cPrefix_liftHist (C : Finset S) (hC : History (SubAct A C)) :
    cPrefix C (liftHist hC) = hC := by
  simpa using cPrefix_liftHist_append C hC (cPrefix_nil C)

/-- Restrict a strategy `τ : Strategy A i` to `restrictGame G C hC` after prefix `h₀`. -/
def tailDev (C : Finset S) (h₀ : History A) {i : I} (τ : Strategy A i) :
    Strategy (SubAct A C) i :=
  fun hC s => τ (liftHist hC ++ h₀) s.1

/-- Restrict a full profile `σ : Profile A` to `restrictGame G C hC` after prefix `h₀`. -/
def tailProfile (C : Finset S) (h₀ : History A) (σ : Profile A) : Profile (SubAct A C) :=
  fun i => tailDev C h₀ (σ i)

/-- Exact stage-expectation agreement between `G` and `restrictGame G C hC`. -/
lemma restrictGame_stage_eq (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (σ : Profile A) (i : I) (h₀ : History A) :
    ∀ (t : ℕ) (h : History (SubAct A C)) (s : {s : S // s ∈ C}),
      (restrictGame G C hC).stage (tailProfile C h₀ σ) i t h s =
        G.stage σ i t (liftHist h ++ h₀) s.1
  | 0, h, s => rfl
  | t + 1, h, s => by
    unfold Game.stage
    change (jointLaw (tailProfile C h₀ σ) h s).expect (fun a =>
        (restrictDist G C hC s a).expect (fun s' =>
          (restrictGame G C hC).stage (tailProfile C h₀ σ) i t (⟨s, a⟩ :: h) s')) =
      (jointLaw σ (liftHist h ++ h₀) s.1).expect (fun a =>
        (G.transition s.1 a).expect (fun s' =>
          G.stage σ i t (⟨s.1, a⟩ :: (liftHist h ++ h₀)) s'))
    have hlaw : jointLaw (tailProfile C h₀ σ) h s = jointLaw σ (liftHist h ++ h₀) s.1 := rfl
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => ?_
    have hstep : ∀ s' : {s : S // s ∈ C},
        (restrictGame G C hC).stage (tailProfile C h₀ σ) i t (⟨s, a⟩ :: h) s' =
          G.stage σ i t (⟨s.1, a⟩ :: (liftHist h ++ h₀)) s'.1 := fun s' => by
      simpa [liftHist_cons] using
        restrictGame_stage_eq G C hC σ i h₀ t (⟨s, a⟩ :: h) s'
    rw [FinDist.expect_congr _ hstep]
    exact restrictDist_expect G C hC s a (fun s' =>
      G.stage σ i t (⟨s.1, a⟩ :: (liftHist h ++ h₀)) s')

end Restriction

/-! ## Section 3: Disjoint Closed Partition Assembly -/

section ClosedPartition

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Assemble two profiles on complementary closed subsets `C` and `Cᶜ` into a single profile
on `G`. -/
def glueClosedProfile (C : Finset S)
    (σ₁ : Profile (SubAct A C)) (σ₂ : Profile (SubAct A Cᶜ)) : Profile A :=
  fun i h s =>
    if hs : s ∈ C then σ₁ i (cPrefix C h) ⟨s, hs⟩
    else σ₂ i (cPrefix Cᶜ h) ⟨s, Finset.mem_compl.mpr hs⟩

lemma glueClosedProfile_tailProfile_left (C : Finset S)
    (σ₁ : Profile (SubAct A C)) (σ₂ : Profile (SubAct A Cᶜ)) :
    tailProfile C [] (glueClosedProfile C σ₁ σ₂) = σ₁ := by
  funext i h s
  simp [tailProfile, tailDev, glueClosedProfile, s.2]

lemma glueClosedProfile_tailProfile_right (C : Finset S)
    (σ₁ : Profile (SubAct A C)) (σ₂ : Profile (SubAct A Cᶜ)) :
    tailProfile Cᶜ [] (glueClosedProfile C σ₁ σ₂) = σ₂ := by
  funext i h s
  have hnot : s.1 ∉ C := Finset.mem_compl.mp s.2
  simp [tailProfile, tailDev, glueClosedProfile, hnot]

lemma update_tailProfile (C : Finset S) (h₀ : History A) (σ : Profile A)
    (i : I) (τ : Strategy A i) :
    tailProfile C h₀ (Function.update σ i τ) =
      Function.update (tailProfile C h₀ σ) i (tailDev C h₀ τ) := by
  funext j h s
  by_cases hj : j = i
  · subst hj; simp [tailProfile, tailDev]
  · simp [tailProfile, tailDev, Function.update_of_ne hj]

/-- **Complementary Closed-Component Assembly (Uniform Equilibrium):**
If `C` and `Cᶜ` are both closed in `G` and each restricted game admits a uniform equilibrium
payoff, then `G` admits a uniform equilibrium payoff. -/
theorem exists_uniformEquilibrium_of_closed_compl (G : Game A) (C : Finset S)
    (hC : IsClosedSet G C) (hCc : IsClosedSet G Cᶜ)
    (h₁ : ∃ v₁, (restrictGame G C hC).IsUniformEquilibriumPayoff v₁)
    (h₂ : ∃ v₂, (restrictGame G Cᶜ hCc).IsUniformEquilibriumPayoff v₂) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  obtain ⟨v₁, hv₁⟩ := h₁
  obtain ⟨v₂, hv₂⟩ := h₂
  let v : S → I → ℝ := fun s i =>
    if hs : s ∈ C then v₁ ⟨s, hs⟩ i else v₂ ⟨s, Finset.mem_compl.mpr hs⟩ i
  refine ⟨v, (Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_⟩
  obtain ⟨σ₁, N₁, -, hN₁, -, -, havg₁, -⟩ := hv₁ ε hε
  obtain ⟨σ₂, N₂, -, hN₂, -, -, havg₂, -⟩ := hv₂ ε hε
  let σ : Profile A := glueClosedProfile C σ₁ σ₂
  refine ⟨σ, max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _), fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  by_cases hs : s ∈ C
  · have hdel := (Game.delivers_iff _ _ _ _ _).mp
      (havg₁ n (le_trans (le_max_left _ _) hn)) ⟨s, hs⟩ i
    have hbase : G.stream s σ i = (restrictGame G C hC).stream ⟨s, hs⟩ σ₁ i := by
      funext t
      have hst := restrictGame_stage_eq G C hC σ i [] t [] ⟨s, hs⟩
      rw [glueClosedProfile_tailProfile_left] at hst
      exact hst.symm
    refine ⟨by simpa [v, hs, hbase] using hdel.1, fun τ => ?_⟩
    have hdev : G.stream s (Function.update σ i τ) i =
        (restrictGame G C hC).stream ⟨s, hs⟩ (Function.update σ₁ i (tailDev C [] τ)) i := by
      funext t
      have hst := restrictGame_stage_eq G C hC (Function.update σ i τ) i [] t [] ⟨s, hs⟩
      rw [update_tailProfile, glueClosedProfile_tailProfile_left] at hst
      exact hst.symm
    rw [hbase, hdev]
    exact hdel.2 (tailDev C [] τ)
  · have hs' : s ∈ Cᶜ := Finset.mem_compl.mpr hs
    have hdel := (Game.delivers_iff _ _ _ _ _).mp
      (havg₂ n (le_trans (le_max_right _ _) hn)) ⟨s, hs'⟩ i
    have hbase : G.stream s σ i = (restrictGame G Cᶜ hCc).stream ⟨s, hs'⟩ σ₂ i := by
      funext t
      have hst := restrictGame_stage_eq G Cᶜ hCc σ i [] t [] ⟨s, hs'⟩
      rw [glueClosedProfile_tailProfile_right] at hst
      exact hst.symm
    refine ⟨by simpa [v, hs, hbase] using hdel.1, fun τ => ?_⟩
    have hdev : G.stream s (Function.update σ i τ) i =
        (restrictGame G Cᶜ hCc).stream ⟨s, hs'⟩ (Function.update σ₂ i (tailDev Cᶜ [] τ)) i := by
      funext t
      have hst := restrictGame_stage_eq G Cᶜ hCc (Function.update σ i τ) i [] t [] ⟨s, hs'⟩
      rw [update_tailProfile, glueClosedProfile_tailProfile_right] at hst
      exact hst.symm
    rw [hbase, hdev]
    exact hdel.2 (tailDev Cᶜ [] τ)

/-- Product correlation device combining independent correlation devices on complementary
closed subsets `C` and `Cᶜ`. -/
def glueClosedDevice (C : Finset S)
    (D₁ : CorrelationDevice (SubAct A C)) (D₂ : CorrelationDevice (SubAct A Cᶜ)) :
    CorrelationDevice A where
  Ω := D₁.Ω × D₂.Ω
  law := D₁.law.bind fun ω₁ => D₂.law.map fun ω₂ => (ω₁, ω₂)
  recommend p := glueClosedProfile C (D₁.recommend p.1) (D₂.recommend p.2)

/-- **Complementary Closed-Component Assembly (Uniform Correlated Equilibrium):**
If `C` and `Cᶜ` are both closed in `G` and each restricted game admits a uniform correlated
equilibrium payoff, then `G` admits a uniform correlated equilibrium payoff. -/
theorem exists_uniformCorrelatedEquilibrium_of_closed_compl (G : Game A) (C : Finset S)
    (hC : IsClosedSet G C) (hCc : IsClosedSet G Cᶜ)
    (h₁ : ∃ v₁, IsUniformCorrelatedEquilibriumPayoff (restrictGame G C hC) v₁)
    (h₂ : ∃ v₂, IsUniformCorrelatedEquilibriumPayoff (restrictGame G Cᶜ hCc) v₂) :
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v₁, hv₁⟩ := h₁
  obtain ⟨v₂, hv₂⟩ := h₂
  let v : S → I → ℝ := fun s i =>
    if hs : s ∈ C then v₁ ⟨s, hs⟩ i else v₂ ⟨s, Finset.mem_compl.mpr hs⟩ i
  refine ⟨v, (hasUniformCorrelatedPayoffs_iff_joint G v).mp fun ε hε => ?_⟩
  obtain ⟨D₁, N₁, -, hN₁, -, -, havg₁, -⟩ := hv₁ ε hε
  obtain ⟨D₂, N₂, -, hN₂, -, -, havg₂, -⟩ := hv₂ ε hε
  refine ⟨glueClosedDevice C D₁ D₂, max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _),
    fun n hn s i => ?_⟩
  by_cases hs : s ∈ C
  · have hdel := havg₁ n (le_trans (le_max_left _ _) hn) ⟨s, hs⟩ i
    have hstream : correlatedStream G (glueClosedDevice C D₁ D₂) s i =
        correlatedStream (restrictGame G C hC) D₁ ⟨s, hs⟩ i := by
      funext t
      unfold correlatedStream glueClosedDevice
      simp only [FinDist.expect_bind, FinDist.expect_map]
      refine FinDist.expect_congr _ fun ω₁ => ?_
      have hconst : ∀ ω₂ : D₂.Ω,
          G.stream s (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂)) i t =
            (restrictGame G C hC).stream ⟨s, hs⟩ (D₁.recommend ω₁) i t := fun ω₂ => by
        have hst := restrictGame_stage_eq G C hC
          (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂)) i [] t [] ⟨s, hs⟩
        rw [glueClosedProfile_tailProfile_left] at hst
        exact hst.symm
      rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
    refine ⟨by simpa [v, hs, hstream] using hdel.1, fun δ => ?_⟩
    dsimp only
    rw [hstream]
    have hdev : correlatedDevStream G (glueClosedDevice C D₁ D₂) s i δ = fun t =>
        D₂.law.expect fun ω₂ =>
          correlatedDevStream (restrictGame G C hC) D₁ ⟨s, hs⟩ i
            (fun ω₁ => tailDev C [] (δ (ω₁, ω₂))) t := by
      funext t
      unfold correlatedDevStream glueClosedDevice
      simp only [FinDist.expect_bind, FinDist.expect_map]
      unfold FinDist.expect
      have hswap : ∀ ω₁ ω₂,
          G.stream s (Function.update
            (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂)) i (δ (ω₁, ω₂))) i t =
          (restrictGame G C hC).stream ⟨s, hs⟩
            (Function.update (D₁.recommend ω₁) i (tailDev C [] (δ (ω₁, ω₂)))) i t := by
        intro ω₁ ω₂
        have hst := restrictGame_stage_eq G C hC
          (Function.update (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂))
            i (δ (ω₁, ω₂))) i [] t [] ⟨s, hs⟩
        rw [update_tailProfile, glueClosedProfile_tailProfile_left] at hst
        exact hst.symm
      simp_rw [hswap, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω₂ _ => Finset.sum_congr rfl fun ω₁ _ => by ring
    rw [hdev, average_expect_finDist]
    calc (D₂.law.expect fun ω₂ =>
            average (correlatedDevStream (restrictGame G C hC) D₁ ⟨s, hs⟩ i
              (fun ω₁ => tailDev C [] (δ (ω₁, ω₂)))) n)
        ≤ D₂.law.expect fun _ =>
            average (correlatedStream (restrictGame G C hC) D₁ ⟨s, hs⟩ i) n + ε :=
          D₂.law.expect_mono fun ω₂ => hdel.2 (fun ω₁ => tailDev C [] (δ (ω₁, ω₂)))
      _ = average (correlatedStream (restrictGame G C hC) D₁ ⟨s, hs⟩ i) n + ε :=
          D₂.law.expect_const _
  · have hs' : s ∈ Cᶜ := Finset.mem_compl.mpr hs
    have hdel := havg₂ n (le_trans (le_max_right _ _) hn) ⟨s, hs'⟩ i
    have hstream : correlatedStream G (glueClosedDevice C D₁ D₂) s i =
        correlatedStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i := by
      funext t
      unfold correlatedStream glueClosedDevice
      simp only [FinDist.expect_bind, FinDist.expect_map]
      have hconst : ∀ ω₁ : D₁.Ω,
          (D₂.law.expect fun ω₂ =>
            G.stream s (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂)) i t) =
          correlatedStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i t := fun ω₁ => by
        unfold correlatedStream
        refine FinDist.expect_congr _ fun ω₂ => ?_
        have hst := restrictGame_stage_eq G Cᶜ hCc
          (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂)) i [] t [] ⟨s, hs'⟩
        rw [glueClosedProfile_tailProfile_right] at hst
        exact hst.symm
      rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
      rfl
    refine ⟨by simpa [v, hs, hstream] using hdel.1, fun δ => ?_⟩
    dsimp only
    rw [hstream]
    have hdev : correlatedDevStream G (glueClosedDevice C D₁ D₂) s i δ = fun t =>
        D₁.law.expect fun ω₁ =>
          correlatedDevStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i
            (fun ω₂ => tailDev Cᶜ [] (δ (ω₁, ω₂))) t := by
      funext t
      unfold correlatedDevStream glueClosedDevice
      simp only [FinDist.expect_bind, FinDist.expect_map]
      refine FinDist.expect_congr _ fun ω₁ => FinDist.expect_congr _ fun ω₂ => ?_
      have hst := restrictGame_stage_eq G Cᶜ hCc
        (Function.update (glueClosedProfile C (D₁.recommend ω₁) (D₂.recommend ω₂))
          i (δ (ω₁, ω₂))) i [] t [] ⟨s, hs'⟩
      rw [update_tailProfile, glueClosedProfile_tailProfile_right] at hst
      exact hst.symm
    rw [hdev, average_expect_finDist]
    calc (D₁.law.expect fun ω₁ =>
            average (correlatedDevStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i
              (fun ω₂ => tailDev Cᶜ [] (δ (ω₁, ω₂)))) n)
        ≤ D₁.law.expect fun _ =>
            average (correlatedStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i) n + ε :=
          D₁.law.expect_mono fun ω₁ => hdel.2 (fun ω₂ => tailDev Cᶜ [] (δ (ω₁, ω₂)))
      _ = average (correlatedStream (restrictGame G Cᶜ hCc) D₂ ⟨s, hs'⟩ i) n + ε :=
          D₁.law.expect_const _

end ClosedPartition

/-! ## Section 4: Finite-Exit Reduction to Absorbing Games & History Splicing -/

section FiniteExitReduction

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Collapse a closed subset `C ⊆ S` (with `s₀ ∉ C` and `∀ s, s = s₀ ∨ s ∈ C`) to absorbing
states paying constant target vector `vC : {s // s ∈ C} → I → ℝ`, leaving `s₀` untouched. -/
def collapseToAbsorbing (G : Game A) (s₀ : S) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) : Game A where
  transition s a :=
    if s = s₀ then G.transition s a else FinDist.pure s
  stageGame s :=
    if hs : s ∈ C then ⟨fun i _ => vC ⟨s, hs⟩ i⟩
    else G.stageGame s

lemma collapseToAbsorbing_isAbsorbingGame (G : Game A) (s₀ : S) (C : Finset S)
    (hCover : ∀ s : S, s = s₀ ∨ s ∈ C) (vC : {s : S // s ∈ C} → I → ℝ) :
    IsAbsorbingGame (collapseToAbsorbing G s₀ C vC) s₀ where
  absorbing_of_ne s hs a := by
    simp [collapseToAbsorbing, hs]
  payoff_const_of_ne s hs i a b := by
    have hsC : s ∈ C := (hCover s).resolve_left hs
    simp [collapseToAbsorbing, hsC]

lemma collapseToAbsorbing_stage_of_mem (G : Game A) (s₀ : S) (C : Finset S)
    (hs₀ : s₀ ∉ C) (hCover : ∀ s : S, s = s₀ ∨ s ∈ C) (vC : {s : S // s ∈ C} → I → ℝ)
    (σ : Profile A) (i : I) (t : ℕ) (h : History A) {s : S} (hs : s ∈ C) :
    (collapseToAbsorbing G s₀ C vC).stage σ i t h s = vC ⟨s, hs⟩ i := by
  have hne : s ≠ s₀ := fun heq => hs₀ (heq ▸ hs)
  have hAbs := collapseToAbsorbing_isAbsorbingGame G s₀ C hCover vC
  rw [stage_eq_absorbingPayoff_of_ne hAbs σ i t h hne]
  simp [absorbingPayoff, collapseToAbsorbing, hs]

/-- Splice a profile `σ_abs` (played on `s₀`) with a closed-subgame profile `σ_C` (played on `C`
using the post-entry suffix `cPrefix C h`). -/
def spliceProfile (C : Finset S) (σ_abs : Profile A) (σ_C : Profile (SubAct A C)) : Profile A :=
  fun i h s =>
    if hs : s ∈ C then σ_C i (cPrefix C h) ⟨s, hs⟩
    else σ_abs i h s

lemma spliceProfile_tailProfile (C : Finset S) {h₀ : History A} (hh₀ : cPrefix C h₀ = [])
    (σ_abs : Profile A) (σ_C : Profile (SubAct A C)) :
    tailProfile C h₀ (spliceProfile C σ_abs σ_C) = σ_C := by
  funext i h s
  simp [tailProfile, tailDev, spliceProfile, s.2, cPrefix_liftHist_append C h hh₀]

lemma spliceProfile_stage_mem (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (σ_abs : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) (t : ℕ) {h₀ : History A} (hh₀ : cPrefix C h₀ = []) {s : S} (hs : s ∈ C) :
    G.stage (spliceProfile C σ_abs σ_C) i t h₀ s =
      (restrictGame G C hC).stage σ_C i t [] ⟨s, hs⟩ := by
  have hst := restrictGame_stage_eq G C hC (spliceProfile C σ_abs σ_C) i h₀ t [] ⟨s, hs⟩
  rw [spliceProfile_tailProfile C hh₀] at hst
  simpa using hst.symm

lemma spliceProfile_dev_stage_mem (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (σ_abs : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) (τ : Strategy A i) (t : ℕ) {h₀ : History A} (hh₀ : cPrefix C h₀ = [])
    {s : S} (hs : s ∈ C) :
    G.stage (Function.update (spliceProfile C σ_abs σ_C) i τ) i t h₀ s =
      (restrictGame G C hC).stage (Function.update σ_C i (tailDev C h₀ τ)) i t [] ⟨s, hs⟩ := by
  have hst := restrictGame_stage_eq G C hC
    (Function.update (spliceProfile C σ_abs σ_C) i τ) i h₀ t [] ⟨s, hs⟩
  rw [update_tailProfile, spliceProfile_tailProfile C hh₀] at hst
  simpa using hst.symm

/-- Auxiliary sum-splitting identity for `Game.stage` over `Finset.range (n + 1)`. -/
lemma sum_range_succ_stage (G : Game A) (σ : Profile A) (i : I) (n : ℕ)
    (h : History A) (s : S) :
    (∑ t ∈ Finset.range (n + 1), G.stage σ i t h s) =
      (jointLaw σ h s).expect (fun a => (G.stageGame s).payoff i a) +
        (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect (fun s' =>
            ∑ t ∈ Finset.range n, G.stage σ i t (⟨s, a⟩ :: h) s')) := by
  rw [Finset.sum_range_succ']
  have h0 : G.stage σ i 0 h s = (jointLaw σ h s).expect ((G.stageGame s).payoff i) := rfl
  rw [h0, add_comm]
  congr 1
  -- Swap finite sum over `range n` with `FinDist.expect` twice!
  have hswap1 :
      (∑ k ∈ Finset.range n, G.stage σ i (k + 1) h s) =
        (jointLaw σ h s).expect (fun a =>
          ∑ k ∈ Finset.range n,
            (G.transition s a).expect (fun s' => G.stage σ i k (⟨s, a⟩ :: h) s')) := by
    have hstep : ∀ k, G.stage σ i (k + 1) h s =
        (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect (fun s' => G.stage σ i k (⟨s, a⟩ :: h) s')) := fun _ => rfl
    simp_rw [hstep]
    unfold FinDist.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap1]
  refine FinDist.expect_congr _ fun a => ?_
  unfold FinDist.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← Finset.mul_sum]

/-- **Core Splicing Comparison (Deviation Upper Bound):**
For every horizon `n`, history `h` with `cPrefix C h = []`, state `s`, and unilateral
deviation `τ : Strategy A i`, the `n`-stage total payoff of `update (spliceProfile) i τ` in `G`
exceeds that of `update σ_abs i τ` in `collapseToAbsorbing` by at most `n * δ + 2 * B * N_C`. -/
lemma sum_stage_splice_dev_le (G : Game A) (s₀ : S) (C : Finset S)
    (hC : IsClosedSet G C) (hs₀ : s₀ ∉ C) (hCover : ∀ s : S, s = s₀ ∨ s ∈ C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (σ_abs : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) (τ : Strategy A i) {δ B : ℝ} {N_C : ℕ}
    (hδ : 0 ≤ δ) (hBG : G.payoffBound ≤ B)
    (hBv : ∀ s : {s : S // s ∈ C}, |vC s i| ≤ B)
    (hSub : ∀ (m : ℕ), N_C ≤ m → ∀ (s : {s : S // s ∈ C}) (τ_C : Strategy (SubAct A C) i),
      average ((restrictGame G C hC).stream s (Function.update σ_C i τ_C) i) m ≤ vC s i + δ) :
    ∀ (n : ℕ) (h : History A), cPrefix C h = [] → ∀ (s : S),
      (∑ t ∈ Finset.range n,
          G.stage (Function.update (spliceProfile C σ_abs σ_C) i τ) i t h s) ≤
        (∑ t ∈ Finset.range n,
          (collapseToAbsorbing G s₀ C vC).stage (Function.update σ_abs i τ) i t h s) +
          (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
  have hB0 : 0 ≤ B := le_trans G.payoffBound_nonneg hBG
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  | succ n ih =>
    intro h hh s
    by_cases hs : s ∈ C
    · -- Case `s ∈ C`: exact subgame stream vs constant `vC ⟨s, hs⟩ i`!
      have hlhs :
          (∑ t ∈ Finset.range (n + 1),
            G.stage (Function.update (spliceProfile C σ_abs σ_C) i τ) i t h s) =
          ∑ t ∈ Finset.range (n + 1),
            (restrictGame G C hC).stream ⟨s, hs⟩
              (Function.update σ_C i (tailDev C h τ)) i t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact spliceProfile_dev_stage_mem G C hC σ_abs σ_C i τ t hh hs
      have hrhs :
          (∑ t ∈ Finset.range (n + 1),
            (collapseToAbsorbing G s₀ C vC).stage (Function.update σ_abs i τ) i t h s) =
          ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i := by
        have hconst : ∀ t ∈ Finset.range (n + 1),
            (collapseToAbsorbing G s₀ C vC).stage (Function.update σ_abs i τ) i t h s =
              vC ⟨s, hs⟩ i := fun t _ =>
          collapseToAbsorbing_stage_of_mem G s₀ C hs₀ hCover vC _ i t h hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hlhs, hrhs]
      by_cases hge : N_C ≤ n + 1
      · have havg := hSub (n + 1) hge ⟨s, hs⟩ (tailDev C h τ)
        unfold average at havg
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hmul := (div_le_iff₀ hpos).mp havg
        have hnonneg : 0 ≤ 2 * B * (N_C : ℝ) := by positivity
        push_cast at hmul ⊢
        linarith
      · -- `n + 1 < N_C`: crude stage bound `|r_t - vC| ≤ 2 * B`!
        have hlt : n + 1 ≤ N_C := by omega
        have hcrude :
            (∑ t ∈ Finset.range (n + 1),
              (restrictGame G C hC).stream ⟨s, hs⟩
                (Function.update σ_C i (tailDev C h τ)) i t) ≤
              ((n + 1 : ℕ) : ℝ) * B := by
          calc (∑ t ∈ Finset.range (n + 1),
                (restrictGame G C hC).stream ⟨s, hs⟩
                  (Function.update σ_C i (tailDev C h τ)) i t)
              ≤ ∑ _t ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun t _ => by
                have hst := spliceProfile_dev_stage_mem G C hC σ_abs σ_C i τ t hh hs
                unfold Game.stream
                rw [← hst]
                exact le_trans (le_abs_self _) (le_trans (G.abs_stage_le_payoffBound _ _ _ _ _) hBG)
            _ = ((n + 1 : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        have hv_lo : -B ≤ vC ⟨s, hs⟩ i := (abs_le.mp (hBv ⟨s, hs⟩)).1
        have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast hlt
        have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_C : ℝ) := by nlinarith
        have h2 : ((n + 1 : ℕ) : ℝ) * B ≤ ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i +
            ((n + 1 : ℕ) : ℝ) * (2 * B) := by nlinarith
        have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
        push_cast at hcrude h1 h2 h3 ⊢
        linarith
    · -- Case `s ∉ C` (so `s = s₀`): identical law, stage payoff, transition; apply IH!
      have hsEq : s = s₀ := (hCover s).resolve_right hs
      subst s
      rw [sum_range_succ_stage, sum_range_succ_stage]
      have hlaw : jointLaw (Function.update (spliceProfile C σ_abs σ_C) i τ) h s₀ =
          jointLaw (Function.update σ_abs i τ) h s₀ := by
        unfold jointLaw
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, spliceProfile, hs₀]
      have hsg : (collapseToAbsorbing G s₀ C vC).stageGame s₀ = G.stageGame s₀ := by
        simp [collapseToAbsorbing, hs₀]
      have htr : ∀ a, (collapseToAbsorbing G s₀ C vC).transition s₀ a = G.transition s₀ a := by
        intro a; simp [collapseToAbsorbing]
      rw [hlaw, hsg]
      simp_rw [htr]
      have htail :
          (jointLaw (Function.update σ_abs i τ) h s₀).expect (fun a =>
            (G.transition s₀ a).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                G.stage (Function.update (spliceProfile C σ_abs σ_C) i τ) i t
                  (⟨s₀, a⟩ :: h) s')) ≤
          (jointLaw (Function.update σ_abs i τ) h s₀).expect (fun a =>
            (G.transition s₀ a).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                (collapseToAbsorbing G s₀ C vC).stage (Function.update σ_abs i τ) i t
                  (⟨s₀, a⟩ :: h) s')) + ((n : ℝ) * δ + 2 * B * (N_C : ℝ)) := by
        have hstep_le :
            (jointLaw (Function.update σ_abs i τ) h s₀).expect (fun a =>
              (G.transition s₀ a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (Function.update (spliceProfile C σ_abs σ_C) i τ) i t
                    (⟨s₀, a⟩ :: h) s')) ≤
            (jointLaw (Function.update σ_abs i τ) h s₀).expect (fun a =>
              (G.transition s₀ a).expect (fun s' =>
                (∑ t ∈ Finset.range n,
                  (collapseToAbsorbing G s₀ C vC).stage (Function.update σ_abs i τ) i t
                    (⟨s₀, a⟩ :: h) s') + ((n : ℝ) * δ + 2 * B * (N_C : ℝ)))) := by
          refine FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun s' => ?_
          have hih := ih (⟨s₀, a⟩ :: h) (cPrefix_cons_not_mem hs₀ a h) s'
          linarith
        simpa only [FinDist.expect_add, FinDist.expect_const] using hstep_le
      push_cast
      linarith

/-- **Core Splicing Comparison (On-Path Two-Sided Bound):**
For every horizon `n`, history `h` with `cPrefix C h = []`, and state `s`, the `n`-stage
total payoff of `spliceProfile C σ_abs σ_C` in `G` differs from that of `σ_abs` in
`collapseToAbsorbing` by at most `n * δ + 2 * B * N_C`. -/
lemma abs_sum_stage_splice_sub_le (G : Game A) (s₀ : S) (C : Finset S)
    (hC : IsClosedSet G C) (hs₀ : s₀ ∉ C) (hCover : ∀ s : S, s = s₀ ∨ s ∈ C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (σ_abs : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) {δ B : ℝ} {N_C : ℕ}
    (hδ : 0 ≤ δ) (hBG : G.payoffBound ≤ B)
    (hBv : ∀ s : {s : S // s ∈ C}, |vC s i| ≤ B)
    (hSub : ∀ (m : ℕ), N_C ≤ m → ∀ (s : {s : S // s ∈ C}),
      |average ((restrictGame G C hC).stream s σ_C i) m - vC s i| ≤ δ) :
    ∀ (n : ℕ) (h : History A), cPrefix C h = [] → ∀ (s : S),
      |(∑ t ∈ Finset.range n, G.stage (spliceProfile C σ_abs σ_C) i t h s) -
        (∑ t ∈ Finset.range n, (collapseToAbsorbing G s₀ C vC).stage σ_abs i t h s)| ≤
        (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
  have hB0 : 0 ≤ B := le_trans G.payoffBound_nonneg hBG
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    positivity
  | succ n ih =>
    intro h hh s
    by_cases hs : s ∈ C
    · have hlhs :
          (∑ t ∈ Finset.range (n + 1), G.stage (spliceProfile C σ_abs σ_C) i t h s) =
          ∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact spliceProfile_stage_mem G C hC σ_abs σ_C i t hh hs
      have hrhs :
          (∑ t ∈ Finset.range (n + 1),
            (collapseToAbsorbing G s₀ C vC).stage σ_abs i t h s) =
          ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i := by
        have hconst : ∀ t ∈ Finset.range (n + 1),
            (collapseToAbsorbing G s₀ C vC).stage σ_abs i t h s = vC ⟨s, hs⟩ i := fun t _ =>
          collapseToAbsorbing_stage_of_mem G s₀ C hs₀ hCover vC _ i t h hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hlhs, hrhs]
      by_cases hge : N_C ≤ n + 1
      · have havg := hSub (n + 1) hge ⟨s, hs⟩
        unfold average at havg
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
        have heq :
            (∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) -
              ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i =
            ((n + 1 : ℕ) : ℝ) *
              ((∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) /
                ((n + 1 : ℕ) : ℝ) - vC ⟨s, hs⟩ i) := by
          field_simp [hne]
        rw [heq, abs_mul, abs_of_pos hpos]
        have hmul : ((n + 1 : ℕ) : ℝ) *
            |(∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) /
              ((n + 1 : ℕ) : ℝ) - vC ⟨s, hs⟩ i| ≤ ((n + 1 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_left havg hpos.le
        have hnonneg : 0 ≤ 2 * B * (N_C : ℝ) := by positivity
        push_cast at hmul ⊢
        linarith
      · have hlt : n + 1 ≤ N_C := by omega
        have hcrude :
            |(∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) -
              ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i| ≤
              ((n + 1 : ℕ) : ℝ) * (2 * B) := by
          have hsub :
              (∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) -
                ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i =
              ∑ t ∈ Finset.range (n + 1),
                ((restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t - vC ⟨s, hs⟩ i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hsub]
          calc |∑ t ∈ Finset.range (n + 1),
                  ((restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t - vC ⟨s, hs⟩ i)|
              ≤ ∑ t ∈ Finset.range (n + 1),
                  |(restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t - vC ⟨s, hs⟩ i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ Finset.range (n + 1), (2 * B) := Finset.sum_le_sum fun t _ => by
                have hst := spliceProfile_stage_mem G C hC σ_abs σ_C i t hh hs
                have h1 : |(restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t| ≤ B := by
                  unfold Game.stream
                  rw [← hst]
                  exact le_trans (G.abs_stage_le_payoffBound _ _ _ _ _) hBG
                have h2 := hBv ⟨s, hs⟩
                calc |(restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t - vC ⟨s, hs⟩ i|
                    ≤ |(restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t| + |vC ⟨s, hs⟩ i| :=
                      abs_sub _ _
                  _ ≤ B + B := add_le_add h1 h2
                  _ = 2 * B := by ring
            _ = ((n + 1 : ℕ) : ℝ) * (2 * B) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast hlt
        have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_C : ℝ) := by nlinarith
        have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
        push_cast at hcrude h1 h2 ⊢
        linarith
    · have hsEq : s = s₀ := (hCover s).resolve_right hs
      subst s
      rw [sum_range_succ_stage, sum_range_succ_stage]
      have hlaw : jointLaw (spliceProfile C σ_abs σ_C) h s₀ = jointLaw σ_abs h s₀ := by
        unfold jointLaw
        congr 1
        funext j
        simp [spliceProfile, hs₀]
      have hsg : (collapseToAbsorbing G s₀ C vC).stageGame s₀ = G.stageGame s₀ := by
        simp [collapseToAbsorbing, hs₀]
      have htr : ∀ a, (collapseToAbsorbing G s₀ C vC).transition s₀ a = G.transition s₀ a := by
        intro a; simp [collapseToAbsorbing]
      rw [hlaw, hsg]
      simp_rw [htr]
      have hcancel :
          ((jointLaw σ_abs h s₀).expect (fun a => (G.stageGame s₀).payoff i a) +
            (jointLaw σ_abs h s₀).expect (fun a =>
              (G.transition s₀ a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_abs σ_C) i t (⟨s₀, a⟩ :: h) s'))) -
          ((jointLaw σ_abs h s₀).expect (fun a => (G.stageGame s₀).payoff i a) +
            (jointLaw σ_abs h s₀).expect (fun a =>
              (G.transition s₀ a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  (collapseToAbsorbing G s₀ C vC).stage σ_abs i t (⟨s₀, a⟩ :: h) s'))) =
          (jointLaw σ_abs h s₀).expect (fun a =>
            (G.transition s₀ a).expect (fun s' =>
              (∑ t ∈ Finset.range n,
                G.stage (spliceProfile C σ_abs σ_C) i t (⟨s₀, a⟩ :: h) s') -
              (∑ t ∈ Finset.range n,
                (collapseToAbsorbing G s₀ C vC).stage σ_abs i t (⟨s₀, a⟩ :: h) s'))) := by
        have hsub : ∀ {α : Type} [Fintype α] (d : FinDist α) (f g : α → ℝ),
            d.expect f - d.expect g = d.expect (fun x => f x - g x) := by
          intro α _ d f g
          unfold FinDist.expect
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [add_sub_add_left_eq_sub, hsub]
        refine FinDist.expect_congr _ fun a => hsub _ _ _
      rw [hcancel]
      have hbound :
          |(jointLaw σ_abs h s₀).expect (fun a =>
            (G.transition s₀ a).expect (fun s' =>
              (∑ t ∈ Finset.range n,
                G.stage (spliceProfile C σ_abs σ_C) i t (⟨s₀, a⟩ :: h) s') -
              (∑ t ∈ Finset.range n,
                (collapseToAbsorbing G s₀ C vC).stage σ_abs i t (⟨s₀, a⟩ :: h) s')))| ≤
            (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
        refine (jointLaw σ_abs h s₀).abs_expect_le fun a =>
          (G.transition s₀ a).abs_expect_le fun s' => ?_
        exact ih (⟨s₀, a⟩ :: h) (cPrefix_cons_not_mem hs₀ a h) s'
      push_cast
      linarith

/-- **Finite-Exit Reduction to Absorbing Games (Uniform Equilibrium):**
If `C ⊆ S` is a closed subset of `G`, `s₀ ∉ C`, `∀ s, s = s₀ ∨ s ∈ C`, and
`restrictGame G C hC` admits a uniform equilibrium payoff `vC`, then `G` admits a uniform
equilibrium payoff `v` (via `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite`
and `cPrefix`-splicing). -/
theorem exists_uniformEquilibrium_of_closed_insert (G : Game A) (s₀ : S) (C : Finset S)
    (hC : IsClosedSet G C) (hs₀ : s₀ ∉ C) (hCover : ∀ s : S, s = s₀ ∨ s ∈ C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  let G_abs := collapseToAbsorbing G s₀ C vC
  have hAbs : IsAbsorbingGame G_abs s₀ :=
    collapseToAbsorbing_isAbsorbingGame G s₀ C hCover vC
  obtain ⟨v, hv⟩ := exists_uniform_equilibrium_absorbing_finite G_abs s₀ hAbs
  refine ⟨v, (Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_⟩
  have hε6 : 0 < ε / 6 := by linarith
  obtain ⟨σ_abs, N_abs, -, hN_abs, -, -, havg_abs, -⟩ := hv (ε / 6) hε6
  obtain ⟨σ_C, N_C, -, hN_C, -, -, havg_C, -⟩ := hvC (ε / 6) hε6
  let Bv : ℝ := ∑ s : {s : S // s ∈ C}, ∑ i : I, |vC s i|
  let B : ℝ := G.payoffBound + Bv + 1
  have hB0 : 0 ≤ B := by
    have hBv0 : 0 ≤ Bv := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [G.payoffBound_nonneg]
  have hBG : G.payoffBound ≤ B := by
    have hBv0 : 0 ≤ Bv := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hBv : ∀ (s : {s : S // s ∈ C}) (i : I), |vC s i| ≤ B := fun s i => by
    have h1 : |vC s i| ≤ Bv := Game.abs_target_le_sum vC s i
    linarith [G.payoffBound_nonneg]
  let N_tail : ℕ := Nat.ceil (12 * B * (N_C : ℝ) / ε) + 1
  let N : ℕ := max N_abs N_tail
  have hN_pos : 0 < N := lt_of_lt_of_le hN_abs (le_max_left _ _)
  refine ⟨spliceProfile C σ_abs σ_C, N, hN_pos, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have hn_abs : N_abs ≤ n := le_trans (le_max_left _ _) hn
  have hn_tail : N_tail ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hN_pos hn)
  have htail_eps : 2 * B * (N_C : ℝ) / (n : ℝ) ≤ ε / 6 := by
    have hceil : 12 * B * (N_C : ℝ) / ε ≤ (n : ℝ) := by
      have h1 : 12 * B * (N_C : ℝ) / ε ≤ (Nat.ceil (12 * B * (N_C : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (12 * B * (N_C : ℝ) / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hn_tail)
      linarith
    rw [div_le_iff₀ hn_pos]
    have h3 := (div_le_iff₀ hε).mp hceil
    linarith
  have hdel_abs := (Game.delivers_iff _ _ _ _ _).mp (havg_abs n hn_abs) s i
  have hSub_base : ∀ m ≥ N_C, ∀ s' : {s : S // s ∈ C},
      |average ((restrictGame G C hC).stream s' σ_C i) m - vC s' i| ≤ ε / 6 := fun m hm s' =>
    ((Game.delivers_iff _ _ _ _ _).mp (havg_C m hm) s' i).1
  have hSub_dev : ∀ m ≥ N_C, ∀ (s' : {s : S // s ∈ C}) (τ_C : Strategy (SubAct A C) i),
      average ((restrictGame G C hC).stream s' (Function.update σ_C i τ_C) i) m ≤
        vC s' i + 2 * (ε / 6) := by
    intro m hm s' τ_C
    have hd := (Game.delivers_iff _ _ _ _ _).mp (havg_C m hm) s' i
    have h1 := (abs_le.mp hd.1).2
    have h2 := hd.2 τ_C
    linarith
  -- Bound 1: on-path payoff closeness `|avg(G, splice) - v| ≤ ε`.
  have hdiff_base_sum := abs_sum_stage_splice_sub_le G s₀ C hC hs₀ hCover vC σ_abs σ_C i
    hε6.le hBG (fun s' => hBv s' i) hSub_base n [] (cPrefix_nil C) s
  have hdiff_base :
      |average (G.stream s (spliceProfile C σ_abs σ_C) i) n -
        average (G_abs.stream s σ_abs i) n| ≤ ε / 6 + 2 * B * (N_C : ℝ) / (n : ℝ) := by
    unfold average Game.stream
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    have hdiv := div_le_div_of_nonneg_right hdiff_base_sum hn_pos.le
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
    exact hdiv
  constructor
  · have htri := abs_sub_le
      (average (G.stream s (spliceProfile C σ_abs σ_C) i) n)
      (average (G_abs.stream s σ_abs i) n)
      (v s i)
    linarith [htri, hdiff_base, hdel_abs.1, htail_eps]
  · -- Bound 2: unilateral deviation regret `≤ ε`.
    intro τ
    have hdev_sum := sum_stage_splice_dev_le G s₀ C hC hs₀ hCover vC σ_abs σ_C i τ
      (by linarith : (0 : ℝ) ≤ 2 * (ε / 6)) hBG (fun s' => hBv s' i) hSub_dev
      n [] (cPrefix_nil C) s
    have hdev_avg :
        average (G.stream s (Function.update (spliceProfile C σ_abs σ_C) i τ) i) n ≤
          average (G_abs.stream s (Function.update σ_abs i τ) i) n +
            2 * (ε / 6) + 2 * B * (N_C : ℝ) / (n : ℝ) := by
      unfold average Game.stream
      have hdiv := div_le_div_of_nonneg_right hdev_sum hn_pos.le
      rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      exact hdiv
    have hbase_lo : average (G_abs.stream s σ_abs i) n ≤
        average (G.stream s (spliceProfile C σ_abs σ_C) i) n +
          (ε / 6 + 2 * B * (N_C : ℝ) / (n : ℝ)) := by
      linarith [(abs_le.mp hdiff_base).1]
    linarith [hdev_avg, hdel_abs.2 τ, hbase_lo, htail_eps]

/-- **Finite-Exit Reduction to Absorbing Games (Uniform Correlated Equilibrium):**
Immediate corollary delivering `IsUniformCorrelatedEquilibriumPayoff` on `G`. -/
theorem exists_uniformCorrelatedEquilibrium_of_closed_insert (G : Game A) (s₀ : S) (C : Finset S)
    (hC : IsClosedSet G C) (hs₀ : s₀ ∉ C) (hCover : ∀ s : S, s = s₀ ∨ s ∈ C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC) :
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v, hv⟩ := exists_uniformEquilibrium_of_closed_insert G s₀ C hC hs₀ hCover vC hvC
  exact ⟨v, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hv⟩

/-! ## Section 5: General Acyclic / Hierarchical Exit Reduction Over Any Solved Core -/

/-- A game `G` has an acyclic exit hierarchy over a closed subset `C ⊆ S` when `S \ C` can be
ordered so that every state outside `C` only transitions into strictly earlier states (or
itself), i.e., `G` reaches `C` along a finite DAG of transient states. -/
def HasAcyclicExitOver (G : Game A) (C : Finset S) : Prop :=
  IsClosedSet G C ∧
    ∃ rank : S → ℕ, ∀ s ∉ C, ∀ a : JointAction A s, ∀ s' : S,
      0 < (G.transition s a).pmf s' → s' ∈ C ∨ s' = s ∨ rank s' < rank s

/-- **General Hierarchical / DAG Finite-Exit Theorem (Uniform Equilibrium):**
If `G : Game A` has an acyclic exit hierarchy over a closed subset `C ⊆ S`, and the
restricted subgame `restrictGame G C hC` admits a uniform equilibrium payoff (e.g., any
absorbing, 1-player, or 2-player zero-sum closed core), then the entire game `G` admits a
uniform equilibrium payoff. -/
theorem exists_uniformEquilibrium_of_acyclicExit (G : Game A) (C : Finset S)
    (hAcy : HasAcyclicExitOver G C)
    (hCore : ∃ vC, (restrictGame G C hAcy.1).IsUniformEquilibriumPayoff vC) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  rcases hAcy with ⟨hC, rank, hrank⟩
  -- Induct on `(Finset.univ \ C).card`, adding the minimum-rank state outside `C` one at a time!
  suffices hInd : ∀ k : ℕ, ∀ D : Finset S, (hD : IsClosedSet G D) →
      (Finset.univ \ D).card = k →
      (∀ s ∉ D, ∀ a : JointAction A s, ∀ s' : S,
        0 < (G.transition s a).pmf s' → s' ∈ D ∨ s' = s ∨ rank s' < rank s) →
      (∃ vD, (restrictGame G D hD).IsUniformEquilibriumPayoff vD) →
      ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v from
    hInd (Finset.univ \ C).card C hC rfl hrank hCore
  intro k
  induction k with
  | zero =>
    intro D hD hcard _ hD_eq
    have hD_univ : D = Finset.univ := by
      ext s
      simp only [Finset.mem_univ, iff_true]
      by_contra hs
      have hmem : s ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
      have hpos : 0 < (Finset.univ \ D).card := Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    obtain ⟨vD, hvD⟩ := hD_eq
    let v : S → I → ℝ := fun s i => vD ⟨s, hD_univ ▸ Finset.mem_univ s⟩ i
    refine ⟨v, (Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_⟩
    obtain ⟨σD, N, -, hN, -, -, havg, -⟩ := hvD ε hε
    let σ : Profile A := fun i h s => σD i (cPrefix D h) ⟨s, hD_univ ▸ Finset.mem_univ s⟩
    refine ⟨σ, N, hN, fun n hn => ?_⟩
    rw [Game.delivers_iff]
    intro s i
    have hs : s ∈ D := hD_univ ▸ Finset.mem_univ s
    have hdel := (Game.delivers_iff _ _ _ _ _).mp (havg n hn) ⟨s, hs⟩ i
    have htail_eq : tailProfile D [] σ = σD := by
      funext j h' s'
      simp [tailProfile, tailDev, σ]
    have hbase : G.stream s σ i = (restrictGame G D hD).stream ⟨s, hs⟩ σD i := by
      funext t
      have hst := restrictGame_stage_eq G D hD σ i [] t [] ⟨s, hs⟩
      rw [htail_eq] at hst
      exact hst.symm
    refine ⟨by simpa [v, hbase] using hdel.1, fun τ => ?_⟩
    have hdev : G.stream s (Function.update σ i τ) i =
        (restrictGame G D hD).stream ⟨s, hs⟩ (Function.update σD i (tailDev D [] τ)) i := by
      funext t
      have hst := restrictGame_stage_eq G D hD (Function.update σ i τ) i [] t [] ⟨s, hs⟩
      rw [update_tailProfile, htail_eq] at hst
      exact hst.symm
    rw [hbase, hdev]
    exact hdel.2 (tailDev D [] τ)
  | succ k ih =>
    intro D hD hcard hrankD hD_eq
    have hne : (Finset.univ \ D).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image (Finset.univ \ D) rank hne
    have hs₀_notD : s₀ ∉ D := (Finset.mem_sdiff.mp hs₀_mem).2
    let D' : Finset S := insert s₀ D
    have hD' : IsClosedSet G D' := by
      intro s hs a s' hpos
      rcases Finset.mem_insert.mp hs with hs_eq | hsD
      · subst s
        rcases hrankD s₀ hs₀_notD a s' hpos with hs'D | hs'_eq | hlt
        · exact Finset.mem_insert_of_mem hs'D
        · subst s'; exact Finset.mem_insert_self s₀ D
        · by_contra hs'_notD'
          have hs'_notD : s' ∉ D := fun h => hs'_notD' (Finset.mem_insert_of_mem h)
          have hle := hs₀_min s' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s', hs'_notD⟩)
          omega
      · exact Finset.mem_insert_of_mem (hD s hsD a s' hpos)
    -- Apply `exists_uniformEquilibrium_of_closed_insert` to `restrictGame G D' hD'`!
    let G' := restrictGame G D' hD'
    let C_sub : Finset {s : S // s ∈ D'} := Finset.univ.filter (fun s => s.1 ∈ D)
    have hC_sub : IsClosedSet G' C_sub := by
      intro s hs a s' hpos
      have hsD : s.1 ∈ D := (Finset.mem_filter.mp hs).2
      have hs'D : s'.1 ∈ D := hD s.1 hsD a s'.1 hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'D⟩
    let s₀' : {s : S // s ∈ D'} := ⟨s₀, Finset.mem_insert_self s₀ D⟩
    have hs₀'_not : s₀' ∉ C_sub := by
      simp [C_sub, s₀', hs₀_notD]
    have hCover_sub : ∀ s : {s : S // s ∈ D'}, s = s₀' ∨ s ∈ C_sub := by
      intro s
      rcases Finset.mem_insert.mp s.2 with h1 | h2
      · left; exact Subtype.ext h1
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, h2⟩
    -- Transport `hD_eq` from `restrictGame G D hD` to `restrictGame G' C_sub hC_sub`!
    obtain ⟨vD, hvD⟩ := hD_eq
    have hC_sub_eq : ∃ vSub, (restrictGame G' C_sub hC_sub).IsUniformEquilibriumPayoff vSub := by
      let toD : {x : {s : S // s ∈ D'} // x ∈ C_sub} → {s : S // s ∈ D} :=
        fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      let fromD : {s : S // s ∈ D} → {x : {s : S // s ∈ D'} // x ∈ C_sub} :=
        fun s => ⟨⟨s.1, Finset.mem_insert_of_mem s.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
      let mapHist : History (SubAct (SubAct A D') C_sub) → History (SubAct A D) :=
        List.map fun x => ⟨toD x.1, x.2⟩
      let unmapHist : History (SubAct A D) → History (SubAct (SubAct A D') C_sub) :=
        List.map fun x => ⟨fromD x.1, x.2⟩
      have hunmap_map : ∀ h, unmapHist (mapHist h) = h := by
        intro h
        induction h with
        | nil => rfl
        | cons x xs ih =>
          rcases x with ⟨⟨⟨s, hs'⟩, hsC⟩, a⟩
          simp only [mapHist, unmapHist, List.map_cons]
          exact congrArg₂ List.cons rfl ih
      have hmap_unmap : ∀ h, mapHist (unmapHist h) = h := by
        intro h
        induction h with
        | nil => rfl
        | cons x xs ih =>
          rcases x with ⟨⟨s, hsD⟩, a⟩
          simp only [mapHist, unmapHist, List.map_cons]
          exact congrArg₂ List.cons rfl ih
      let liftProf : Profile (SubAct A D) → Profile (SubAct (SubAct A D') C_sub) :=
        fun σ i h s => σ i (mapHist h) (toD s)
      let downStrat : ∀ {i : I}, Strategy (SubAct (SubAct A D') C_sub) i →
          Strategy (SubAct A D) i :=
        fun τ h s => τ (unmapHist h) (fromD s)
      have hstage_eq : ∀ (σ : Profile (SubAct (SubAct A D') C_sub)) (i : I) (t : ℕ)
          (h : History (SubAct (SubAct A D') C_sub)) (s : {x : {s : S // s ∈ D'} // x ∈ C_sub}),
          (restrictGame G' C_sub hC_sub).stage σ i t h s =
            (restrictGame G D hD).stage (fun j => downStrat (σ j)) i t (mapHist h) (toD s) := by
        intro σ i t
        induction t with
        | zero =>
          intro h s
          unfold Game.stage
          have hlaw : jointLaw σ h s =
              jointLaw (fun j => downStrat (σ j)) (mapHist h) (toD s) := by
            unfold jointLaw
            congr 1
            funext j
            simp [downStrat, hunmap_map, toD, fromD]
          rw [hlaw]
          rfl
        | succ t ih_t =>
          intro h s
          unfold Game.stage
          have hlaw : jointLaw σ h s =
              jointLaw (fun j => downStrat (σ j)) (mapHist h) (toD s) := by
            unfold jointLaw
            congr 1
            funext j
            simp [downStrat, hunmap_map, toD, fromD]
          rw [hlaw]
          refine FinDist.expect_congr _ fun a => ?_
          let e : {x : {s : S // s ∈ D'} // x ∈ C_sub} ≃ {s : S // s ∈ D} :=
            { toFun := toD
              invFun := fromD
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          unfold FinDist.expect
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          dsimp only
          have hpmf : ((restrictGame G' C_sub hC_sub).transition s a).pmf (e.symm s') =
              ((restrictGame G D hD).transition (toD s) a).pmf s' := rfl
          rw [hpmf, ih_t]
          rfl
      refine ⟨fun s i => vD (toD s) i,
        (Game.hasUniformPayoffs_iff_joint _ _).mp fun ε hε => ?_⟩
      obtain ⟨σD, N, -, hN, -, -, havg, -⟩ := hvD ε hε
      refine ⟨liftProf σD, N, hN, fun n hn => ?_⟩
      rw [Game.delivers_iff]
      intro s i
      have hdel := (Game.delivers_iff _ _ _ _ _).mp (havg n hn) (toD s) i
      have hdown_lift : (fun j => downStrat (liftProf σD j)) = σD := by
        funext j h' s'
        simp [downStrat, liftProf, hmap_unmap, toD, fromD]
      have hbase : (restrictGame G' C_sub hC_sub).stream s (liftProf σD) i =
          (restrictGame G D hD).stream (toD s) σD i := by
        funext t
        have hst := hstage_eq (liftProf σD) i t [] s
        rw [hdown_lift] at hst
        exact hst
      refine ⟨by simpa [hbase] using hdel.1, fun τ => ?_⟩
      have hdev : (restrictGame G' C_sub hC_sub).stream s (Function.update (liftProf σD) i τ) i =
          (restrictGame G D hD).stream (toD s) (Function.update σD i (downStrat τ)) i := by
        funext t
        have hst := hstage_eq (Function.update (liftProf σD) i τ) i t [] s
        have hupd : (fun j => downStrat (Function.update (liftProf σD) i τ j)) =
            Function.update σD i (downStrat τ) := by
          funext j h' s'
          by_cases hj : j = i
          · subst hj; simp [downStrat]
          · simp [Function.update_of_ne hj, downStrat, liftProf, hmap_unmap, toD, fromD]
        rw [hupd] at hst
        exact hst
      rw [hbase, hdev]
      exact hdel.2 (downStrat τ)
    obtain ⟨vSub, hvSub⟩ := hC_sub_eq
    have hD'_eq := exists_uniformEquilibrium_of_closed_insert G' s₀' C_sub hC_sub hs₀'_not
      hCover_sub vSub hvSub
    have hcard' : (Finset.univ \ D').card = k := by
      have hsdiff : Finset.univ \ D' = (Finset.univ \ D).erase s₀ := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, D', Finset.mem_insert,
          Finset.mem_erase]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem hs₀_mem]
      omega
    have hrankD' : ∀ s ∉ D', ∀ a : JointAction A s, ∀ s' : S,
        0 < (G.transition s a).pmf s' → s' ∈ D' ∨ s' = s ∨ rank s' < rank s := by
      intro s hs a s' hpos
      have hs_notD : s ∉ D := fun h => hs (Finset.mem_insert_of_mem h)
      rcases hrankD s hs_notD a s' hpos with h1 | h2 | h3
      · exact Or.inl (Finset.mem_insert_of_mem h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    exact ih D' hD' hcard' hrankD' hD'_eq

/-- **General Hierarchical / DAG Finite-Exit Theorem (Uniform Correlated Equilibrium):**
Every finite `n`-player stochastic game with an acyclic exit hierarchy over any closed core
admitting a uniform equilibrium payoff (absorbing, 1-player, 2-player zero-sum, or solved)
admits a uniform correlated equilibrium payoff. -/
theorem exists_uniformCorrelatedEquilibrium_of_acyclicExit (G : Game A) (C : Finset S)
    (hAcy : HasAcyclicExitOver G C)
    (hCore : ∃ vC, (restrictGame G C hAcy.1).IsUniformEquilibriumPayoff vC) :
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v, hv⟩ := exists_uniformEquilibrium_of_acyclicExit G C hAcy hCore
  exact ⟨v, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hv⟩

end FiniteExitReduction

end Uniform.Phase11.CommunicatingComponents
