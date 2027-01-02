/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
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

/-! ## Section 1: Monotonicity, Component-Wise Decomposition & Knaster–Tarski Fixed Point -/

section EssentialAPSCore

/-- Pointwise monotonicity of the essential APS operator `essentialB`. -/
theorem essentialB_mono {edge : I → I → Prop} {quit : I → I → ℚ}
    {W₁ W₂ : I → Set (I → ℚ)} (hsub : ∀ i, W₁ i ⊆ W₂ i) (i : I) :
    essentialB edge quit W₁ i ⊆ essentialB edge quit W₂ i := by
  intro x ⟨hnn, hcase⟩
  refine ⟨hnn, hcase.imp_right ?_⟩
  rintro ⟨hz, j, he, y, hy, p, hp, hmix⟩
  exact ⟨hz, j, he, y, hsub j hy, p, hp, hmix⟩

/-- Iterated monotonicity of `(essentialB edge quit)^[n]`. -/
theorem essentialB_iter_mono {edge : I → I → Prop} {quit : I → I → ℚ}
    {U₁ U₂ : I → Set (I → ℚ)} (hsub : ∀ i, U₁ i ⊆ U₂ i) (n : ℕ) (i : I) :
    (essentialB edge quit)^[n] U₁ i ⊆ (essentialB edge quit)^[n] U₂ i := by
  induction n generalizing i with
  | zero => exact hsub i
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact essentialB_mono ih i

/-- Antitonicity along outer shrinking iterations: if `essentialB edge quit U ⊆ U`, then
`(essentialB edge quit)^[m] U ⊆ (essentialB edge quit)^[n] U` whenever `n ≤ m`. -/
theorem essentialB_iter_antitone {edge : I → I → Prop} {quit : I → I → ℚ}
    {U : I → Set (I → ℚ)} (hshrink : ∀ i, essentialB edge quit U i ⊆ U i)
    {n m : ℕ} (hnm : n ≤ m) (i : I) :
    (essentialB edge quit)^[m] U i ⊆ (essentialB edge quit)^[n] U i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ j,
        (essentialB edge quit)^[n + k + 1] U j ⊆ (essentialB edge quit)^[n + k] U j := by
      intro j
      rw [Function.iterate_succ_apply]
      exact essentialB_iter_mono hshrink (n + k) j
    exact Set.Subset.trans (hstep i) (ih i (Nat.le_add_right n k))

/-- Every point produced by `essentialB` lies in the nonnegative orthant. -/
theorem essentialB_subset_nonneg (edge : I → I → Prop) (quit : I → I → ℚ)
    (W : I → Set (I → ℚ)) (i : I) :
    essentialB edge quit W i ⊆ {x | ∀ k, 0 ≤ x k} :=
  fun _ hx => hx.1

/-- Nonnegative quit rows belong to `essentialB edge quit W i` for every continuation family `W`. -/
theorem quit_mem_essentialB_of_nonneg {edge : I → I → Prop} {quit : I → I → ℚ}
    (W : I → Set (I → ℚ)) {i : I} (hnn : ∀ k, 0 ≤ quit i k) :
    quit i ∈ essentialB edge quit W i :=
  ⟨hnn, Or.inl rfl⟩

/-- **Exact Component-Wise Union Decomposition (certifying `polytopes.py`):**
`essentialB` distributes exactly over pointwise unions of continuation families. Distinct
components never mix across successor choices. -/
theorem essentialB_union (edge : I → I → Prop) (quit : I → I → ℚ)
    (W₁ W₂ : I → Set (I → ℚ)) (i : I) :
    essentialB edge quit (fun j => W₁ j ∪ W₂ j) i =
      essentialB edge quit W₁ i ∪ essentialB edge quit W₂ i := by
  ext x
  constructor
  · rintro ⟨hnn, hq | ⟨hz, j, he, y, hy₁ | hy₂, p, hp, hmix⟩⟩
    · exact Or.inl ⟨hnn, Or.inl hq⟩
    · exact Or.inl ⟨hnn, Or.inr ⟨hz, j, he, y, hy₁, p, hp, hmix⟩⟩
    · exact Or.inr ⟨hnn, Or.inr ⟨hz, j, he, y, hy₂, p, hp, hmix⟩⟩
  · rintro (hx | hx)
    · exact essentialB_mono (fun j => Set.subset_union_left) i hx
    · exact essentialB_mono (fun j => Set.subset_union_right) i hx

/-- Arbitrary indexed union distribution over nonempty index types: `essentialB` commutes with
nonempty unions of continuation families. -/
theorem essentialB_iUnion {ι : Type*} [Nonempty ι] (edge : I → I → Prop) (quit : I → I → ℚ)
    (W : ι → I → Set (I → ℚ)) (i : I) :
    essentialB edge quit (fun j => ⋃ α, W α j) i =
      ⋃ α, essentialB edge quit (W α) i := by
  ext x
  constructor
  · rintro ⟨hnn, hq | ⟨hz, j, he, y, hy, p, hp, hmix⟩⟩
    · obtain ⟨α₀⟩ := ‹Nonempty ι›
      exact Set.mem_iUnion.mpr ⟨α₀, hnn, Or.inl hq⟩
    · obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨α, hnn, Or.inr ⟨hz, j, he, y, hα, p, hp, hmix⟩⟩
  · intro hx
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hx
    exact essentialB_mono (fun j => Set.subset_iUnion (fun β => W β j) α) i hα

/-- Self-generation is preserved under binary unions. -/
theorem selfGenerating_union {edge : I → I → Prop} {quit : I → I → ℚ}
    {W₁ W₂ : I → Set (I → ℚ)}
    (h₁ : selfGenerating edge quit W₁) (h₂ : selfGenerating edge quit W₂) :
    selfGenerating edge quit (fun i => W₁ i ∪ W₂ i) := by
  intro i x hx
  rw [essentialB_union]
  rcases hx with hx₁ | hx₂
  · exact Or.inl (h₁ i hx₁)
  · exact Or.inr (h₂ i hx₂)

/-- The **largest self-generating family** `W*` (Knaster–Tarski greatest post-fixed point of
`essentialB`): the union of all self-generating families `W`. -/
def largestSelfGenerating (edge : I → I → Prop) (quit : I → I → ℚ) (i : I) : Set (I → ℚ) :=
  {x | ∃ W : I → Set (I → ℚ), selfGenerating edge quit W ∧ x ∈ W i}

/-- Every self-generating family is contained in `largestSelfGenerating`. -/
theorem selfGenerating_subset_largest {edge : I → I → Prop} {quit : I → I → ℚ}
    {W : I → Set (I → ℚ)} (hW : selfGenerating edge quit W) (i : I) :
    W i ⊆ largestSelfGenerating edge quit i :=
  fun _ hx => ⟨W, hW, hx⟩

/-- `largestSelfGenerating` is itself self-generating (`W* ⊆ essentialB W*`). -/
theorem largestSelfGenerating_selfGenerating (edge : I → I → Prop) (quit : I → I → ℚ) :
    selfGenerating edge quit (largestSelfGenerating edge quit) := by
  intro i x ⟨W, hW, hx⟩
  exact essentialB_mono (selfGenerating_subset_largest hW) i (hW i hx)

/-- **Knaster–Tarski Greatest Fixed-Point Theorem for Essential APS:**
`essentialB edge quit (largestSelfGenerating edge quit) = largestSelfGenerating edge quit`. -/
theorem essentialB_largestSelfGenerating_eq (edge : I → I → Prop) (quit : I → I → ℚ) :
    essentialB edge quit (largestSelfGenerating edge quit) =
      largestSelfGenerating edge quit := by
  funext i
  refine Set.Subset.antisymm ?_ (largestSelfGenerating_selfGenerating edge quit i)
  have hB_sg : selfGenerating edge quit
      (essentialB edge quit (largestSelfGenerating edge quit)) := fun j =>
    essentialB_mono (largestSelfGenerating_selfGenerating edge quit) j
  exact selfGenerating_subset_largest hB_sg i

/-- Every nonnegative quit row automatically lies in the largest self-generating fixed point. -/
theorem quit_mem_largestSelfGenerating_of_nonneg {edge : I → I → Prop} {quit : I → I → ℚ}
    {i : I} (hnn : ∀ k, 0 ≤ quit i k) :
    quit i ∈ largestSelfGenerating edge quit i := by
  rw [← essentialB_largestSelfGenerating_eq edge quit]
  exact quit_mem_essentialB_of_nonneg (largestSelfGenerating edge quit) hnn

/-- Every finite outer iteration starting from the nonnegative orthant contains `W*`. -/
theorem largestSelfGenerating_subset_iter_nonneg (edge : I → I → Prop) (quit : I → I → ℚ)
    (n : ℕ) (i : I) :
    largestSelfGenerating edge quit i ⊆
      (essentialB edge quit)^[n] (fun _ => {x | ∀ k, 0 ≤ x k}) i := by
  refine survivesIteration (largestSelfGenerating_selfGenerating edge quit) ?_ n i
  intro j x hx
  exact (largestSelfGenerating_selfGenerating edge quit j hx).1

/-! ## Section 2: Halfspace Clipping Soundness & Exact Convex-Component Preservation -/

/-- **Rational Halfspace Clipping Soundness (certifying `polytopes.py` `clip`):**
If a linear halfspace `∑ k, a k * y k ≤ b` holds on `quit i` and on every continuation point
`y ∈ W j` for every successor `j` of `i`, then it holds on all of `essentialB edge quit W i`. -/
theorem essentialB_halfspace_sound [Fintype I] {edge : I → I → Prop} {quit : I → I → ℚ}
    {W : I → Set (I → ℚ)} {i : I} (a : I → ℚ) (b : ℚ)
    (hquit : ∑ k : I, a k * quit i k ≤ b)
    (hsucc : ∀ j, edge i j → ∀ y ∈ W j, ∑ k : I, a k * y k ≤ b)
    {x : I → ℚ} (hx : x ∈ essentialB edge quit W i) :
    ∑ k : I, a k * x k ≤ b := by
  rcases hx.2 with rfl | ⟨_, j, he, y, hy, p, hp, hmix⟩
  · exact hquit
  · have hlin :
        (∑ k : I, a k * x k) =
          p * (∑ k : I, a k * quit i k) + (1 - p) * (∑ k : I, a k * y k) := by
      simp_rw [hmix, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hterm1 : p * (∑ k : I, a k * quit i k) ≤ p * b :=
      mul_le_mul_of_nonneg_left hquit hp.1
    have hterm2 : (1 - p) * (∑ k : I, a k * y k) ≤ (1 - p) * b :=
      mul_le_mul_of_nonneg_left (hsucc j he y hy) h1p
    linarith

/-- **Coordinate Upper-Bound Preservation:**
If `quit i k ≤ M` and every successor continuation satisfies `y k ≤ M`, then every point in
`essentialB edge quit W i` satisfies `x k ≤ M`. -/
theorem essentialB_coord_le {edge : I → I → Prop} {quit : I → I → ℚ}
    {W : I → Set (I → ℚ)} {i k : I} {M : ℚ}
    (hquit : quit i k ≤ M)
    (hsucc : ∀ j, edge i j → ∀ y ∈ W j, y k ≤ M)
    {x : I → ℚ} (hx : x ∈ essentialB edge quit W i) :
    x k ≤ M := by
  rcases hx.2 with rfl | ⟨_, j, he, y, hy, p, hp, hmix⟩
  · exact hquit
  · rw [hmix k]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have h1 : p * quit i k ≤ p * M := mul_le_mul_of_nonneg_left hquit hp.1
    have h2 : (1 - p) * y k ≤ (1 - p) * M := mul_le_mul_of_nonneg_left (hsucc j he y hy) h1p
    linarith

/-- **Convex Hull Segment Preservation within a Single Successor Component:**
If `W j` is `ℚ`-convex and `x₁, x₂` arise from the same successor `j` with `x₁ i = 0 = x₂ i`,
then every rational convex combination `t * x₁ + (1 - t) * x₂` (`t ∈ [0, 1]`) remains inside
`essentialB edge quit W i`. -/
theorem essentialB_convex_same_successor {edge : I → I → Prop} {quit : I → I → ℚ}
    {W : I → Set (I → ℚ)} {i j : I} (he : edge i j)
    (hconv : ∀ y₁ ∈ W j, ∀ y₂ ∈ W j, ∀ α ∈ Set.Icc (0 : ℚ) 1,
      (fun k => α * y₁ k + (1 - α) * y₂ k) ∈ W j)
    {x₁ x₂ : I → ℚ} (hnn₁ : ∀ k, 0 ≤ x₁ k) (hnn₂ : ∀ k, 0 ≤ x₂ k)
    (hz₁ : x₁ i = 0) (hz₂ : x₂ i = 0)
    {y₁ y₂ : I → ℚ} (hy₁ : y₁ ∈ W j) (hy₂ : y₂ ∈ W j)
    {p₁ p₂ : ℚ} (hp₁ : p₁ ∈ Set.Icc (0 : ℚ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℚ) 1)
    (hmix₁ : ∀ k, x₁ k = p₁ * quit i k + (1 - p₁) * y₁ k)
    (hmix₂ : ∀ k, x₂ k = p₂ * quit i k + (1 - p₂) * y₂ k)
    {t : ℚ} (ht : t ∈ Set.Icc (0 : ℚ) 1) :
    (fun k => t * x₁ k + (1 - t) * x₂ k) ∈ essentialB edge quit W i := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hnn : ∀ k, 0 ≤ t * x₁ k + (1 - t) * x₂ k := fun k =>
    add_nonneg (mul_nonneg ht.1 (hnn₁ k)) (mul_nonneg h1t (hnn₂ k))
  have hz : t * x₁ i + (1 - t) * x₂ i = 0 := by rw [hz₁, hz₂]; ring
  let p : ℚ := t * p₁ + (1 - t) * p₂
  have hp0 : 0 ≤ p := add_nonneg (mul_nonneg ht.1 hp₁.1) (mul_nonneg h1t hp₂.1)
  have hp1 : p ≤ 1 := by
    have h1 : t * p₁ ≤ t * 1 := mul_le_mul_of_nonneg_left hp₁.2 ht.1
    have h2 : (1 - t) * p₂ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hp₂.2 h1t
    dsimp only [p]
    linarith
  have h1p_eq : 1 - p = t * (1 - p₁) + (1 - t) * (1 - p₂) := by dsimp only [p]; ring
  refine ⟨hnn, Or.inr ⟨hz, j, he, ?_⟩⟩
  by_cases h1p0 : 1 - p = 0
  · have hq1 : t * (1 - p₁) = 0 := by
      have ha : 0 ≤ t * (1 - p₁) := mul_nonneg ht.1 (sub_nonneg.mpr hp₁.2)
      have hb : 0 ≤ (1 - t) * (1 - p₂) := mul_nonneg h1t (sub_nonneg.mpr hp₂.2)
      linarith
    have hq2 : (1 - t) * (1 - p₂) = 0 := by
      have ha : 0 ≤ t * (1 - p₁) := mul_nonneg ht.1 (sub_nonneg.mpr hp₁.2)
      have hb : 0 ≤ (1 - t) * (1 - p₂) := mul_nonneg h1t (sub_nonneg.mpr hp₂.2)
      linarith
    refine ⟨y₁, hy₁, p, ⟨hp0, hp1⟩, fun k => ?_⟩
    dsimp only
    rw [hmix₁ k, hmix₂ k, h1p0, zero_mul, add_zero]
    have hsub :
        t * (p₁ * quit i k + (1 - p₁) * y₁ k) + (1 - t) * (p₂ * quit i k + (1 - p₂) * y₂ k) =
          (t * p₁ + (1 - t) * p₂) * quit i k +
            (t * (1 - p₁)) * y₁ k + ((1 - t) * (1 - p₂)) * y₂ k := by ring
    rw [hsub, hq1, hq2]
    dsimp only [p]
    ring
  · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (Ne.symm h1p0)
    let α : ℚ := t * (1 - p₁) / (1 - p)
    have hα0 : 0 ≤ α :=
      div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr hp₁.2)) h1p_pos.le
    have h1α : 1 - α = (1 - t) * (1 - p₂) / (1 - p) := by
      dsimp only [α]
      have hne : 1 - p ≠ 0 := ne_of_gt h1p_pos
      field_simp [hne]
      linarith
    have hα1 : α ≤ 1 := by
      have hnonneg : 0 ≤ 1 - α := by
        rw [h1α]
        exact div_nonneg (mul_nonneg h1t (sub_nonneg.mpr hp₂.2)) h1p_pos.le
      linarith
    refine ⟨fun k => α * y₁ k + (1 - α) * y₂ k, hconv y₁ hy₁ y₂ hy₂ α ⟨hα0, hα1⟩,
      p, ⟨hp0, hp1⟩, fun k => ?_⟩
    dsimp only
    rw [hmix₁ k, hmix₂ k, h1α]
    have hne : 1 - p ≠ 0 := ne_of_gt h1p_pos
    dsimp only [α, p] at hne ⊢
    field_simp [hne]
    ring

/-! ## Section 3: Exact Finite-Horizon Promise Realization Trees -/

/-- An explicit `n`-step feasible promise realization plan for a promised vector `x : I → ℚ`
at node `i` under a self-generating family `W`: either terminates immediately at `quit i`, or
mixes `quit i` with a nonnegative weight `p ∈ [0, 1]` and an `(n - 1)`-step realization plan at
a successor `j` with `edge i j` and `x i = 0`. -/
inductive PromisePlan (edge : I → I → Prop) (quit : I → I → ℚ) :
    ℕ → I → (I → ℚ) → Prop
  | leaf (n : ℕ) (i : I) (hnn : ∀ k, 0 ≤ quit i k) :
      PromisePlan edge quit n i (quit i)
  | base (i : I) (x : I → ℚ) (hnn : ∀ k, 0 ≤ x k) :
      PromisePlan edge quit 0 i x
  | step {n : ℕ} {i j : I} {x y : I → ℚ} {p : ℚ}
      (hnn : ∀ k, 0 ≤ x k) (hz : x i = 0) (he : edge i j)
      (hp : p ∈ Set.Icc (0 : ℚ) 1)
      (hmix : ∀ k, x k = p * quit i k + (1 - p) * y k)
      (hcont : PromisePlan edge quit n j y) :
      PromisePlan edge quit (n + 1) i x

/-- Every promise `x ∈ W i` in a self-generating family admits an exact `n`-step feasible
realization plan for every horizon `n : ℕ`. -/
theorem promisePlan_of_selfGenerating {edge : I → I → Prop} {quit : I → I → ℚ}
    {W : I → Set (I → ℚ)} (hW : selfGenerating edge quit W) :
    ∀ (n : ℕ) (i : I) {x : I → ℚ}, x ∈ W i → PromisePlan edge quit n i x := by
  intro n
  induction n with
  | zero =>
    intro i x hx
    exact PromisePlan.base i x (hW i hx).1
  | succ n ih =>
    intro i x hx
    obtain ⟨hnn, hq | ⟨hz, j, he, y, hy, p, hp, hmix⟩⟩ := hW i hx
    · subst hq
      exact PromisePlan.leaf (n + 1) i hnn
    · exact PromisePlan.step hnn hz he hp hmix (ih j hy)

end EssentialAPSCore

/-! ## Section 4: Exact Finite V-Polytope Vertex Enumeration Verification (`#10` Part A) -/

section VPolytopeVerification

open Classical in
/-- Rational inner product `a · x = ∑ k, a k * x k`. -/
def dotQ [Fintype I] (a x : I → ℚ) : ℚ :=
  ∑ k : I, a k * x k

/-- Exact rational convex hull of a finite vertex set `V : Finset (I → ℚ)`. -/
def ratConvexHull (V : Finset (I → ℚ)) : Set (I → ℚ) :=
  {x | ∃ w : (I → ℚ) → ℚ,
    (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v = 1) ∧ ∀ k : I, x k = ∑ v ∈ V, w v * v k}

lemma mem_ratConvexHull_of_mem {V : Finset (I → ℚ)} {v : I → ℚ} (hv : v ∈ V) :
    v ∈ ratConvexHull V := by
  classical
  refine ⟨fun u => if u = v then 1 else 0, fun u _ => by dsimp only; split_ifs <;> norm_num,
    ?_, fun k => ?_⟩
  · rw [Finset.sum_ite_eq' V v]
    simp [hv]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro u _ hne
      simp [hne]
    · intro hnot
      exact absurd hv hnot

lemma ratConvexHull_mono {V₁ V₂ : Finset (I → ℚ)} (hsub : V₁ ⊆ V₂) :
    ratConvexHull V₁ ⊆ ratConvexHull V₂ := by
  classical
  intro x ⟨w, hw0, hw1, hwx⟩
  refine ⟨fun u => if u ∈ V₁ then w u else 0, fun u _ => by
    dsimp only
    split_ifs with hu
    · exact hw0 u hu
    · exact le_rfl, ?_, fun k => ?_⟩
  · rw [← Finset.sum_subset hsub (fun u _ hu => by simp [hu])]
    have h1 : ∑ u ∈ V₁, (if u ∈ V₁ then w u else 0) = ∑ u ∈ V₁, w u :=
      Finset.sum_congr rfl fun u hu => by simp [hu]
    rw [h1, hw1]
  · rw [hwx k]
    symm
    rw [← Finset.sum_subset hsub (fun u _ hu => by simp [hu])]
    exact Finset.sum_congr rfl (fun u hu => by simp [hu])

/-- **Weighted-Sum Closure of `ratConvexHull`:**
Any finite rational convex combination of points already in `ratConvexHull V` stays in
`ratConvexHull V`. -/
theorem mem_ratConvexHull_of_weighted_sum {α : Type*} (S : Finset α)
    (c : α → ℚ) (f : α → I → ℚ) {V : Finset (I → ℚ)}
    (hc0 : ∀ s ∈ S, 0 ≤ c s) (hc1 : ∑ s ∈ S, c s = 1)
    (hf : ∀ s ∈ S, f s ∈ ratConvexHull V)
    {x : I → ℚ} (hx : ∀ k : I, x k = ∑ s ∈ S, c s * f s k) :
    x ∈ ratConvexHull V := by
  classical
  choose w hw0 hw1 hwf using fun (s : {a // a ∈ S}) => hf s.1 s.2
  let W : (I → ℚ) → ℚ := fun v =>
    ∑ s ∈ S.attach, c s.1 * w s v
  refine ⟨W, fun v hv => Finset.sum_nonneg fun s _ => mul_nonneg (hc0 s.1 s.2) (hw0 s v hv),
    ?_, fun k => ?_⟩
  · dsimp only [W]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ S.attach, ∑ v ∈ V, c s.1 * w s v = c s.1 := fun s _ => by
      rw [← Finset.mul_sum, hw1 s, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_attach S c, hc1]
  · rw [hx k]
    dsimp only [W]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ S.attach,
        ∑ v ∈ V, c s.1 * w s v * v k = c s.1 * f s.1 k := fun s _ => by
      rw [hwf s k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_attach S (fun a => c a * f a k)]

lemma ratConvexHull_convex {V : Finset (I → ℚ)} {x₁ x₂ : I → ℚ}
    (hx₁ : x₁ ∈ ratConvexHull V) (hx₂ : x₂ ∈ ratConvexHull V)
    {t : ℚ} (ht : t ∈ Set.Icc (0 : ℚ) 1) :
    (fun k => t * x₁ k + (1 - t) * x₂ k) ∈ ratConvexHull V := by
  refine mem_ratConvexHull_of_weighted_sum (Finset.univ : Finset Bool)
    (fun b => if b then t else 1 - t) (fun b => if b then x₁ else x₂)
    (fun b _ => by cases b <;> simp [ht.1, sub_nonneg.mpr ht.2])
    (by simp) (fun b _ => by cases b <;> simpa using ‹_›) (fun k => by simp)

/-- **Redundant Vertex Elimination Soundness (certifies `RationalPolytope.__post_init__`):**
If a vertex `v` lies in the rational convex hull of `V.erase v`, removing `v` leaves
`ratConvexHull V` identically unchanged. -/
theorem ratConvexHull_erase_of_mem [DecidableEq (I → ℚ)] {V : Finset (I → ℚ)} {v : I → ℚ}
    (hv : v ∈ ratConvexHull (V.erase v)) :
    ratConvexHull (V.erase v) = ratConvexHull V := by
  refine Set.Subset.antisymm (ratConvexHull_mono (Finset.erase_subset v V)) ?_
  intro x ⟨w, hw0, hw1, hwx⟩
  refine mem_ratConvexHull_of_weighted_sum V w id hw0 hw1 (fun u hu => ?_) hwx
  by_cases huv : u = v
  · subst huv
    exact hv
  · exact mem_ratConvexHull_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)

section PolytopeClipping

variable [Fintype I]

/-- Exact segment-hyperplane intersection point between `u` (`a · u < b`) and `v` (`b < a · v`). -/
def clipEdgePoint (a : I → ℚ) (b : ℚ) (u v : I → ℚ) : I → ℚ :=
  fun k => u k + ((b - dotQ a u) / (dotQ a v - dotQ a u)) * (v k - u k)

lemma clipEdgePoint_eq_convex (a : I → ℚ) (b : ℚ) (u v : I → ℚ) (k : I) :
    let t := (b - dotQ a u) / (dotQ a v - dotQ a u)
    clipEdgePoint a b u v k = (1 - t) * u k + t * v k := by
  intro t
  unfold clipEdgePoint
  ring

lemma clipEdgePoint_param_mem_Icc {a : I → ℚ} {b : ℚ} {u v : I → ℚ}
    (hu : dotQ a u < b) (hv : b < dotQ a v) :
    (b - dotQ a u) / (dotQ a v - dotQ a u) ∈ Set.Icc (0 : ℚ) 1 := by
  have hden : 0 < dotQ a v - dotQ a u := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

lemma clipEdgePoint_dotQ {a : I → ℚ} {b : ℚ} {u v : I → ℚ}
    (hu : dotQ a u < b) (hv : b < dotQ a v) :
    dotQ a (clipEdgePoint a b u v) = b := by
  have hden : dotQ a v - dotQ a u ≠ 0 := by linarith
  unfold dotQ clipEdgePoint
  let t : ℚ := (b - dotQ a u) / (dotQ a v - dotQ a u)
  have hlin :
      (∑ k : I, a k * (u k + t * (v k - u k))) =
        (∑ k : I, a k * u k) + t * ((∑ k : I, a k * v k) - ∑ k : I, a k * u k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlin]
  change dotQ a u + t * (dotQ a v - dotQ a u) = b
  dsimp only [t]
  field_simp [hden]
  ring

open Classical in
/-- **Exact Rational V-Polytope Halfspace Clipping (`clipGenerators`, certifying
`src/uniform_lab/polytopes.py` `RationalPolytope.clip_halfspace`):**
Keeps all vertices `u ∈ V` with `a · u ≤ b` together with the exact segment-hyperplane crossing
points `clipEdgePoint a b u v` for all pairs `(u, v)` with `a · u < b < a · v`. -/
def clipGenerators (V : Finset (I → ℚ)) (a : I → ℚ) (b : ℚ) : Finset (I → ℚ) :=
  let Vle := V.filter (fun u => dotQ a u ≤ b)
  let Vlt := V.filter (fun u => dotQ a u < b)
  let Vgt := V.filter (fun v => b < dotQ a v)
  Vle ∪ (Vlt ×ˢ Vgt).image (fun p => clipEdgePoint a b p.1 p.2)

open Classical in
/-- **Soundness & Completeness of V-Polytope Halfspace Clipping (`#10` Core Polytope Theorem):**
For EVERY finite vertex set `V : Finset (I → ℚ)` and EVERY rational halfspace `a · x ≤ b`,
`ratConvexHull (clipGenerators V a b) = ratConvexHull V ∩ {x | dotQ a x ≤ b}` identically! -/
theorem ratConvexHull_clipGenerators_eq (V : Finset (I → ℚ)) (a : I → ℚ) (b : ℚ) :
    ratConvexHull (clipGenerators V a b) = ratConvexHull V ∩ {x | dotQ a x ≤ b} := by
  let Vle := V.filter (fun u => dotQ a u ≤ b)
  let Vlt := V.filter (fun u => dotQ a u < b)
  let Veq := V.filter (fun u => dotQ a u = b)
  let Vgt := V.filter (fun v => b < dotQ a v)
  ext x
  constructor
  · intro ⟨w, hw0, hw1, hwx⟩
    have hgen_hull : ∀ g ∈ clipGenerators V a b, g ∈ ratConvexHull V := by
      intro g hg
      unfold clipGenerators at hg
      rcases Finset.mem_union.mp hg with hle | himg
      · exact mem_ratConvexHull_of_mem (Finset.mem_filter.mp hle).1
      · rcases Finset.mem_image.mp himg with ⟨⟨u, v⟩, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        have hu' := Finset.mem_filter.mp hu
        have hv' := Finset.mem_filter.mp hv
        have ht := clipEdgePoint_param_mem_Icc hu'.2 hv'.2
        have hconv := ratConvexHull_convex (mem_ratConvexHull_of_mem hv'.1)
          (mem_ratConvexHull_of_mem hu'.1) ht
        convert hconv using 1
        funext k
        rw [clipEdgePoint_eq_convex]
        ring
    have hgen_half : ∀ g ∈ clipGenerators V a b, dotQ a g ≤ b := by
      intro g hg
      unfold clipGenerators at hg
      rcases Finset.mem_union.mp hg with hle | himg
      · exact (Finset.mem_filter.mp hle).2
      · rcases Finset.mem_image.mp himg with ⟨⟨u, v⟩, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        exact le_of_eq (clipEdgePoint_dotQ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    refine ⟨mem_ratConvexHull_of_weighted_sum (clipGenerators V a b) w id hw0 hw1 hgen_hull hwx,
      ?_⟩
    change dotQ a x ≤ b
    unfold dotQ
    simp_rw [hwx, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrew : ∀ g ∈ clipGenerators V a b,
        ∑ k : I, a k * (w g * g k) = w g * dotQ a g := fun g _ => by
      unfold dotQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hrew]
    calc
      ∑ g ∈ clipGenerators V a b, w g * dotQ a g
          ≤ ∑ g ∈ clipGenerators V a b, w g * b :=
            Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hgen_half g hg) (hw0 g hg)
      _ = (∑ g ∈ clipGenerators V a b, w g) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hw1, one_mul]
  · rintro ⟨⟨w, hw0, hw1, hwx⟩, hax⟩
    change dotQ a x ≤ b at hax
    have hVle_sub : Vle ⊆ clipGenerators V a b := by
      intro u hu
      unfold clipGenerators
      exact Finset.mem_union_left _ hu
    have hpart : ∀ f : (I → ℚ) → ℚ,
        ∑ v ∈ V, f v = (∑ u ∈ Vlt, f u) + (∑ u ∈ Veq, f u) + ∑ v ∈ Vgt, f v := by
      intro f
      have h1 : Vle = Vlt ∪ Veq := by
        ext u
        simp only [Vle, Vlt, Veq, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hu, hle⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩),
          fun h => h.elim (fun ⟨hu, hlt⟩ => ⟨hu, le_of_lt hlt⟩)
            (fun ⟨hu, heq⟩ => ⟨hu, le_of_eq heq⟩)⟩
      have hdisj1 : Disjoint Vlt Veq := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact ne_of_lt (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
      have h2 : V = Vle ∪ Vgt := by
        ext u
        simp only [Vle, Vgt, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hu => (le_or_gt (dotQ a u) b).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩),
          fun h => h.elim And.left And.left⟩
      have hdisj2 : Disjoint Vle Vgt := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact not_lt_of_ge (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
      rw [h2, Finset.sum_union hdisj2, h1, Finset.sum_union hdisj1]
    let Dneg : ℚ := ∑ u ∈ Vlt, w u * (b - dotQ a u)
    let Dpos : ℚ := ∑ v ∈ Vgt, w v * (dotQ a v - b)
    have hDneg_nn : 0 ≤ Dneg := Finset.sum_nonneg fun u hu =>
      mul_nonneg (hw0 u (Finset.mem_filter.mp hu).1)
        (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hu).2))
    have hDpos_nn : 0 ≤ Dpos := Finset.sum_nonneg fun v hv =>
      mul_nonneg (hw0 v (Finset.mem_filter.mp hv).1)
        (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hv).2))
    have hdiff : Dpos - Dneg = dotQ a x - b := by
      have hdot : dotQ a x = ∑ v ∈ V, w v * dotQ a v := by
        unfold dotQ
        simp_rw [hwx, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsub : dotQ a x - b = ∑ v ∈ V, w v * (dotQ a v - b) := by
        have hb : b = ∑ v ∈ V, w v * b := by rw [← Finset.sum_mul, hw1, one_mul]
        calc
          dotQ a x - b = (∑ v ∈ V, w v * dotQ a v) - ∑ v ∈ V, w v * b := by rw [hdot, ← hb]
          _ = ∑ v ∈ V, (w v * dotQ a v - w v * b) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ v ∈ V, w v * (dotQ a v - b) := Finset.sum_congr rfl fun v _ => by ring
      rw [hsub, hpart (fun v => w v * (dotQ a v - b))]
      have heq0 : ∑ u ∈ Veq, w u * (dotQ a u - b) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          rw [(Finset.mem_filter.mp hu).2, sub_self, mul_zero]
      have hlt_neg : ∑ u ∈ Vlt, w u * (dotQ a u - b) = -Dneg := by
        dsimp only [Dneg]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [heq0, hlt_neg, add_zero]
      dsimp only [Dpos]
      ring
    have hDpos_le : Dpos ≤ Dneg := by linarith
    by_cases hDpos0 : Dpos = 0
    · have hw_gt0 : ∀ v ∈ Vgt, w v = 0 := by
        intro v hv
        have hterm0 : w v * (dotQ a v - b) = 0 := by
          have hle := Finset.single_le_sum (f := fun u => w u * (dotQ a u - b))
            (fun u hu => mul_nonneg (hw0 u (Finset.mem_filter.mp hu).1)
              (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hu).2))) hv
          have hge : 0 ≤ w v * (dotQ a v - b) :=
            mul_nonneg (hw0 v (Finset.mem_filter.mp hv).1)
              (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hv).2))
          dsimp only [Dpos] at hDpos0
          linarith
        have hpos : dotQ a v - b ≠ 0 := ne_of_gt (sub_pos.mpr (Finset.mem_filter.mp hv).2)
        exact (mul_eq_zero.mp hterm0).resolve_right hpos
      have hsum_le : ∑ u ∈ Vle, w u = 1 := by
        have hpart2 : ∑ v ∈ V, w v = (∑ u ∈ Vle, w u) + ∑ v ∈ Vgt, w v := by
          have hlt_eq : ∑ u ∈ Vle, w u = (∑ u ∈ Vlt, w u) + ∑ u ∈ Veq, w u := by
            have h1 : Vle = Vlt ∪ Veq := by
              ext u
              simp only [Vle, Vlt, Veq, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun ⟨hu, hle⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨hu, h⟩)
                (fun h => ⟨hu, h⟩),
                fun h => h.elim (fun ⟨hu, hlt⟩ => ⟨hu, le_of_lt hlt⟩)
                  (fun ⟨hu, heq⟩ => ⟨hu, le_of_eq heq⟩)⟩
            have hdisj1 : Disjoint Vlt Veq := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              exact ne_of_lt (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
            rw [h1, Finset.sum_union hdisj1]
          rw [hlt_eq]
          exact hpart w
        have hgt0 : ∑ v ∈ Vgt, w v = 0 := Finset.sum_eq_zero hw_gt0
        linarith
      have hx_le : ∀ k : I, x k = ∑ u ∈ Vle, w u * u k := by
        intro k
        rw [hwx]
        have hlt_eq : ∑ u ∈ Vle, w u * u k =
            (∑ u ∈ Vlt, w u * u k) + ∑ u ∈ Veq, w u * u k := by
          have h1 : Vle = Vlt ∪ Veq := by
            ext u
            simp only [Vle, Vlt, Veq, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun ⟨hu, hle⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨hu, h⟩)
              (fun h => ⟨hu, h⟩),
              fun h => h.elim (fun ⟨hu, hlt⟩ => ⟨hu, le_of_lt hlt⟩)
                (fun ⟨hu, heq⟩ => ⟨hu, le_of_eq heq⟩)⟩
          have hdisj1 : Disjoint Vlt Veq := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact ne_of_lt (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
          rw [h1, Finset.sum_union hdisj1]
        have hgt0 : ∑ v ∈ Vgt, w v * v k = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hw_gt0 v hv, zero_mul]
        rw [hpart (fun v => w v * v k), hgt0, add_zero, hlt_eq]
      exact mem_ratConvexHull_of_weighted_sum Vle w id
        (fun u hu => hw0 u (Finset.mem_filter.mp hu).1) hsum_le
        (fun u hu => mem_ratConvexHull_of_mem (hVle_sub hu)) hx_le
    · have hDpos_pos : 0 < Dpos := lt_of_le_of_ne hDpos_nn (Ne.symm hDpos0)
      have hDneg_pos : 0 < Dneg := lt_of_lt_of_le hDpos_pos hDpos_le
      have hDneg_ne : Dneg ≠ 0 := ne_of_gt hDneg_pos
      let α : (I → ℚ) → ℚ := fun u => w u * (1 - Dpos / Dneg)
      let γ : (I → ℚ) × (I → ℚ) → ℚ :=
        fun p => w p.1 * w p.2 * (dotQ a p.2 - dotQ a p.1) / Dneg
      let S : Finset ((I → ℚ) ⊕ ((I → ℚ) × (I → ℚ))) :=
        Vle.disjSum (Vlt ×ˢ Vgt)
      let c : ((I → ℚ) ⊕ ((I → ℚ) × (I → ℚ))) → ℚ
        | Sum.inl u => if dotQ a u < b then α u else w u
        | Sum.inr p => γ p
      let f : ((I → ℚ) ⊕ ((I → ℚ) × (I → ℚ))) → (I → ℚ)
        | Sum.inl u => u
        | Sum.inr p => clipEdgePoint a b p.1 p.2
      have h1m : 0 ≤ 1 - Dpos / Dneg := by
        rw [sub_nonneg, div_le_one hDneg_pos]
        exact hDpos_le
      have hc0 : ∀ s ∈ S, 0 ≤ c s := by
        intro s hs
        cases s with
        | inl u =>
          have huV : u ∈ V := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hs)).1
          dsimp only [c]
          split_ifs
          · exact mul_nonneg (hw0 u huV) h1m
          · exact hw0 u huV
        | inr p =>
          have hp := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hs)
          have hu := Finset.mem_filter.mp hp.1
          have hv := Finset.mem_filter.mp hp.2
          dsimp only [c, γ]
          exact div_nonneg
            (mul_nonneg (mul_nonneg (hw0 p.1 hu.1) (hw0 p.2 hv.1)) (by linarith [hu.2, hv.2]))
            hDneg_pos.le
      have hsum_Vle_c : ∀ g : (I → ℚ) → ℚ,
          ∑ u ∈ Vle, (if dotQ a u < b then α u else w u) * g u =
            (1 - Dpos / Dneg) * (∑ u ∈ Vlt, w u * g u) + ∑ u ∈ Veq, w u * g u := by
        intro g
        have h1 : Vle = Vlt ∪ Veq := by
          ext u
          simp only [Vle, Vlt, Veq, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun ⟨hu, hle⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩),
            fun h => h.elim (fun ⟨hu, hlt⟩ => ⟨hu, le_of_lt hlt⟩)
              (fun ⟨hu, heq⟩ => ⟨hu, le_of_eq heq⟩)⟩
        have hdisj1 : Disjoint Vlt Veq := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact ne_of_lt (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
        rw [h1, Finset.sum_union hdisj1]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [ite_eq_left (Finset.mem_filter.mp hu).2]
          dsimp only [α]
          ring
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hnot : ¬ dotQ a u < b := by
            rw [(Finset.mem_filter.mp hu).2]
            exact lt_irrefl b
          rw [ite_eq_right hnot]
      have hc1 : ∑ s ∈ S, c s = 1 := by
        rw [Finset.sum_disjSum]
        have hleft : ∑ u ∈ Vle, c (Sum.inl u) =
            (1 - Dpos / Dneg) * (∑ u ∈ Vlt, w u) + ∑ u ∈ Veq, w u := by
          have h := hsum_Vle_c (fun _ => 1)
          simpa [c] using h
        have hright : ∑ p ∈ Vlt ×ˢ Vgt, γ p =
            (Dpos / Dneg) * (∑ u ∈ Vlt, w u) + ∑ v ∈ Vgt, w v := by
          rw [Finset.sum_product]
          have hsplit : ∀ u ∈ Vlt,
              ∑ v ∈ Vgt, γ (u, v) =
                (Dpos / Dneg) * w u + (w u * (b - dotQ a u) / Dneg) * ∑ v ∈ Vgt, w v := by
            intro u _
            have hterm : ∀ v ∈ Vgt,
                γ (u, v) =
                  (w u / Dneg) * (w v * (dotQ a v - b)) +
                    (w u * (b - dotQ a u) / Dneg) * w v := fun v _ => by
              dsimp only [γ]
              field_simp [hDneg_ne]
              ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            change (w u / Dneg) * Dpos + _ = _
            ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.sum_div]
          change (Dpos / Dneg) * (∑ u ∈ Vlt, w u) + (Dneg / Dneg) * (∑ v ∈ Vgt, w v) = _
          rw [div_self hDneg_ne, one_mul]
        change (∑ u ∈ Vle, c (Sum.inl u)) + ∑ p ∈ Vlt ×ˢ Vgt, γ p = 1
        rw [hleft, hright]
        have hp := hpart w
        linarith
      have hf : ∀ s ∈ S, f s ∈ ratConvexHull (clipGenerators V a b) := by
        intro s hs
        cases s with
        | inl u =>
          exact mem_ratConvexHull_of_mem (hVle_sub (Finset.inl_mem_disjSum.mp hs))
        | inr p =>
          refine mem_ratConvexHull_of_mem ?_
          unfold clipGenerators
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨p, Finset.inr_mem_disjSum.mp hs, rfl⟩
      have hxs : ∀ k : I, x k = ∑ s ∈ S, c s * f s k := by
        intro k
        rw [Finset.sum_disjSum]
        have hleft : ∑ u ∈ Vle, c (Sum.inl u) * u k =
            (1 - Dpos / Dneg) * (∑ u ∈ Vlt, w u * u k) + ∑ u ∈ Veq, w u * u k :=
          hsum_Vle_c (fun u => u k)
        have hright : ∑ p ∈ Vlt ×ˢ Vgt, γ p * clipEdgePoint a b p.1 p.2 k =
            (Dpos / Dneg) * (∑ u ∈ Vlt, w u * u k) + ∑ v ∈ Vgt, w v * v k := by
          rw [Finset.sum_product]
          have hsplit : ∀ u ∈ Vlt,
              ∑ v ∈ Vgt, γ (u, v) * clipEdgePoint a b u v k =
                (Dpos / Dneg) * (w u * u k) +
                  (w u * (b - dotQ a u) / Dneg) * ∑ v ∈ Vgt, w v * v k := by
            intro u hu
            have hterm : ∀ v ∈ Vgt,
                γ (u, v) * clipEdgePoint a b u v k =
                  (w u * u k / Dneg) * (w v * (dotQ a v - b)) +
                    (w u * (b - dotQ a u) / Dneg) * (w v * v k) := by
              intro v hv
              have hne : dotQ a v - dotQ a u ≠ 0 := by
                linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
              dsimp only [γ]
              unfold clipEdgePoint
              field_simp [hDneg_ne, hne]
              ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            change (w u * u k / Dneg) * Dpos + _ = _
            ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.sum_div]
          change (Dpos / Dneg) * (∑ u ∈ Vlt, w u * u k) + (Dneg / Dneg) * (∑ v ∈ Vgt, w v * v k) = _
          rw [div_self hDneg_ne, one_mul]
        change x k = (∑ u ∈ Vle, c (Sum.inl u) * u k) +
          ∑ p ∈ Vlt ×ˢ Vgt, γ p * clipEdgePoint a b p.1 p.2 k
        rw [hleft, hright, hwx, hpart (fun v => w v * v k)]
        ring
      exact mem_ratConvexHull_of_weighted_sum S c f hc0 hc1 hf hxs

/-- Iterated rational halfspace clipping over a list of halfspaces `(a, b)`. -/
def clipHalfspaces (V : Finset (I → ℚ)) : List ((I → ℚ) × ℚ) → Finset (I → ℚ)
  | [] => V
  | (a, b) :: rest => clipHalfspaces (clipGenerators V a b) rest

/-- **Iterated Halfspace Clipping Exactness:**
Clipping `V` sequentially against a list of halfspaces `H` yields a finite vertex set whose
rational convex hull is identically `ratConvexHull V ∩ {x | ∀ (a, b) ∈ H, dotQ a x ≤ b}`. -/
theorem ratConvexHull_clipHalfspaces_eq (V : Finset (I → ℚ)) (H : List ((I → ℚ) × ℚ)) :
    ratConvexHull (clipHalfspaces V H) =
      ratConvexHull V ∩ {x | ∀ h ∈ H, dotQ h.1 x ≤ h.2} := by
  induction H generalizing V with
  | nil =>
    ext x
    simp [clipHalfspaces]
  | cons h rest ih =>
    rcases h with ⟨a, b⟩
    simp only [clipHalfspaces]
    rw [ih (clipGenerators V a b), ratConvexHull_clipGenerators_eq V a b]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

open Classical in
/-- **Exact `T_i` Single-Component V-Polytope Equivalence (certifies `polytopes.py` `T_i`):**
Let `V` be a nonempty finite vertex set for a continuation component `W_j`. Inserting `quit i`
into `V` and clipping by `x i = 0` (`x i ≤ 0` and `-x i ≤ 0`) and `x k ≥ 0` (`-x k ≤ 0` for all
`k`) yields a finite vertex set whose rational convex hull is EXACTLY the set of nonnegative
mixtures `p * quit i + (1 - p) * y` (`y ∈ ratConvexHull V`, `p ∈ [0, 1]`, `x i = 0`) appearing
in `essentialB`! -/
theorem essentialB_component_eq_ratConvexHull_clip [DecidableEq I]
    (quit : I → I → ℚ) (i : I) (V : Finset (I → ℚ)) (hV : V.Nonempty) :
    let e : I → I → ℚ := fun k m => if m = k then 1 else 0
    let ne : I → I → ℚ := fun k m => if m = k then -1 else 0
    let H : List ((I → ℚ) × ℚ) :=
      (e i, 0) :: (ne i, 0) :: (Finset.univ.toList.map fun k => (ne k, 0))
    ratConvexHull (clipHalfspaces (insert (quit i) V) H) =
      {x | (∀ k, 0 ≤ x k) ∧ x i = 0 ∧
        ∃ y ∈ ratConvexHull V, ∃ p ∈ Set.Icc (0 : ℚ) 1,
          ∀ k, x k = p * quit i k + (1 - p) * y k} := by
  intro e ne H
  rw [ratConvexHull_clipHalfspaces_eq]
  have hdot_e : ∀ (k : I) (x : I → ℚ), dotQ (e k) x = x k := fun k x => by
    unfold dotQ
    dsimp only [e]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hdot_ne : ∀ (k : I) (x : I → ℚ), dotQ (ne k) x = -(x k) := fun k x => by
    unfold dotQ
    dsimp only [ne]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hH_iff : ∀ x : I → ℚ,
      (∀ h ∈ H, dotQ h.1 x ≤ h.2) ↔ (∀ k, 0 ≤ x k) ∧ x i = 0 := by
    intro x
    constructor
    · intro hH
      have h1 : dotQ (e i) x ≤ 0 := hH (e i, 0) (by simp [H])
      have h2 : dotQ (ne i) x ≤ 0 := hH (ne i, 0) (by simp [H])
      rw [hdot_e] at h1
      rw [hdot_ne] at h2
      refine ⟨fun k => ?_, by linarith⟩
      have hk : dotQ (ne k) x ≤ 0 := hH (ne k, 0) (by
        dsimp only [H]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_univ k), rfl⟩)))
      rw [hdot_ne] at hk
      linarith
    · rintro ⟨hnn, hzi⟩ h hh
      dsimp only [H] at hh
      rcases List.mem_cons.mp hh with rfl | hh1
      · rw [hdot_e]; linarith
      · rcases List.mem_cons.mp hh1 with rfl | hh2
        · rw [hdot_ne]; linarith
        · rcases List.mem_map.mp hh2 with ⟨k, _, rfl⟩
          rw [hdot_ne]; linarith [hnn k]
  have hinsert_iff : ∀ x : I → ℚ,
      x ∈ ratConvexHull (insert (quit i) V) ↔
        ∃ y ∈ ratConvexHull V, ∃ p ∈ Set.Icc (0 : ℚ) 1,
          ∀ k, x k = p * quit i k + (1 - p) * y k := by
    intro x
    constructor
    · rintro ⟨w, hw0, hw1, hwx⟩
      by_cases hqV : quit i ∈ V
      · rw [Finset.insert_eq_of_mem hqV] at hw0 hw1 hwx
        exact ⟨x, ⟨w, hw0, hw1, hwx⟩, 0, ⟨le_rfl, zero_le_one⟩, fun k => by ring⟩
      · let p : ℚ := w (quit i)
        have hp0 : 0 ≤ p := hw0 (quit i) (Finset.mem_insert_self _ _)
        have hsum_ins : ∑ v ∈ insert (quit i) V, w v = p + ∑ v ∈ V, w v :=
          Finset.sum_insert hqV
        have hrest_nn : 0 ≤ ∑ v ∈ V, w v :=
          Finset.sum_nonneg fun v hv => hw0 v (Finset.mem_insert_of_mem hv)
        have hp1 : p ≤ 1 := by linarith
        have h1p : 1 - p = ∑ v ∈ V, w v := by linarith
        by_cases h1p0 : 1 - p = 0
        · obtain ⟨v₀, hv₀⟩ := hV
          refine ⟨v₀, mem_ratConvexHull_of_mem hv₀, p, ⟨hp0, hp1⟩, fun k => ?_⟩
          rw [h1p0, zero_mul, add_zero, hwx k, Finset.sum_insert hqV]
          have hv0 : ∀ v ∈ V, w v = 0 := fun v hv => by
            have hle := Finset.single_le_sum (f := w)
              (fun u hu => hw0 u (Finset.mem_insert_of_mem hu)) hv
            have hge := hw0 v (Finset.mem_insert_of_mem hv)
            linarith
          have hsum0 : ∑ v ∈ V, w v * v k = 0 :=
            Finset.sum_eq_zero fun v hv => by rw [hv0 v hv, zero_mul]
          rw [hsum0, add_zero]
        · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (Ne.symm h1p0)
          let y : I → ℚ := fun k => ∑ v ∈ V, (w v / (1 - p)) * v k
          have hy : y ∈ ratConvexHull V := by
            refine ⟨fun v => w v / (1 - p),
              fun v hv => div_nonneg (hw0 v (Finset.mem_insert_of_mem hv)) h1p_pos.le, ?_,
              fun k => rfl⟩
            rw [← Finset.sum_div, ← h1p, div_self (ne_of_gt h1p_pos)]
          refine ⟨y, hy, p, ⟨hp0, hp1⟩, fun k => ?_⟩
          rw [hwx k, Finset.sum_insert hqV]
          dsimp only [y]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          field_simp [ne_of_gt h1p_pos]
    · rintro ⟨y, hy, p, hp, hmix⟩
      have hq : quit i ∈ ratConvexHull (insert (quit i) V) :=
        mem_ratConvexHull_of_mem (Finset.mem_insert_self _ _)
      have hy' : y ∈ ratConvexHull (insert (quit i) V) :=
        ratConvexHull_mono (Finset.subset_insert _ _) hy
      have hconv := ratConvexHull_convex hq hy' hp
      convert hconv using 1
      funext k
      exact hmix k
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    have ⟨hnn, hzi⟩ := (hH_iff x).mp hx2
    exact ⟨hnn, hzi, (hinsert_iff x).mp hx1⟩
  · rintro ⟨hnn, hzi, hmix⟩
    exact ⟨(hinsert_iff x).mpr hmix, (hH_iff x).mpr ⟨hnn, hzi⟩⟩

end PolytopeClipping

end VPolytopeVerification

/-! ## Section 5: Incentive-Compatible Behavioral Promise Realization (`#10` Part B) -/

section BehavioralPromiseRealization

variable [Fintype I] [DecidableEq I]

/-- **Simultaneous-Threat Indifference Probability (Solan–Vieille 2001):**
When `edge i j` provides a threatening player `j` with `quit j i < 0` and player `i` faces
self-quit payoff `quit i i` (`quit j i < quit i i ≤ 0`) against continuation payoff `y i > 0`,
there is a unique rational threat quit probability `q_j ∈ (0, 1)` making player `i` indifferent
between quitting and continuing (`q_j * quit j i + (1 - q_j) * y i = quit i i`). -/
theorem exists_threat_quitProb_indifferent {quit_ji quit_ii y_i : ℚ}
    (hneg : quit_ji < quit_ii) (hy : quit_ii < y_i) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧ q * quit_ji + (1 - q) * y_i = quit_ii := by
  let q : ℚ := (y_i - quit_ii) / (y_i - quit_ji)
  have hden : 0 < y_i - quit_ji := by linarith
  refine ⟨q, div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  dsimp only [q]
  field_simp [ne_of_gt hden]
  ring

/-- State space of an `I`-player finite quitting game:
- `none`: active (non-absorbing) continuation state,
- `some (some i)`: absorbed by solo quit of player `i`,
- `some none`: absorbed by simultaneous quit of two or more players. -/
abbrev QuittingState (I : Type) := Option (Option I)

/-- Binary action space (`false` = continue, `true` = quit) at every state and player. -/
abbrev QuittingAction (I : Type) : QuittingState I → I → Type := fun _ _ => Bool

/-- Exact finite quitting game associated with solo-quit payoff matrix `quit : I → I → ℚ` and
simultaneous multi-quit payoff vector `multiQuit : I → ℚ`. -/
def essentialQuittingGame (quit : I → I → ℚ) (multiQuit : I → ℚ) :
    Game (QuittingAction I) where
  transition s a :=
    match s with
    | some r => FinDist.pure (some r)
    | none =>
      let quitters := Finset.univ.filter (fun j : I => a j = true)
      if h1 : quitters.card = 1 then
        let i := (Finset.card_eq_one.mp h1).choose
        FinDist.pure (some (some i))
      else if quitters.card = 0 then
        FinDist.pure none
      else
        FinDist.pure (some none)
  stageGame s :=
    { payoff := fun k _ =>
        match s with
        | none => 0
        | some (some i) => (quit i k : ℝ)
        | some none => (multiQuit k : ℝ) }

/-- Explicit finite-depth terminating promise tree (in `Type`) terminating at a `leaf` quit
action after finitely many mixing steps. -/
inductive TerminatingPromisePlan (edge : I → I → Prop) (quit : I → I → ℚ) :
    I → (I → ℚ) → Type
  | leaf (i : I) (hnn : ∀ k, 0 ≤ quit i k) :
      TerminatingPromisePlan edge quit i (quit i)
  | step {i j : I} {x y : I → ℚ} {p : ℚ}
      (hnn : ∀ k, 0 ≤ x k) (hz : x i = 0) (he : edge i j)
      (hp : p ∈ Set.Icc (0 : ℚ) 1)
      (hmix : ∀ k, x k = p * quit i k + (1 - p) * y k)
      (cont : TerminatingPromisePlan edge quit j y) :
      TerminatingPromisePlan edge quit i x

/-- Depth (maximum number of stages to guaranteed absorption) of a terminating promise plan. -/
def TerminatingPromisePlan.depth {edge : I → I → Prop} {quit : I → I → ℚ} :
    ∀ {i : I} {x : I → ℚ}, TerminatingPromisePlan edge quit i x → ℕ
  | _, _, .leaf _ _ => 1
  | _, _, .step _ _ _ _ _ cont => cont.depth + 1

/-- Two-point Bernoulli distribution on `Bool` assigning probability `p` to `true` and `1 - p` to
`false`. -/
def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  pmf b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp0, sub_nonneg.mpr hp1]
  sum_one := by simp

/-- Active player and quit probability prescribed at stage `d` of a terminating promise plan. -/
def TerminatingPromisePlan.stageAction {edge : I → I → Prop} {quit : I → I → ℚ} :
    ∀ {i : I} {x : I → ℚ}, TerminatingPromisePlan edge quit i x → ℕ → I × {p : ℝ // 0 ≤ p ∧ p ≤ 1}
  | _, _, .leaf i _, _ => (i, ⟨1, zero_le_one, le_rfl⟩)
  | _, _, .step (i := i) (p := p) _ _ _ hp _ _, 0 =>
      (i, ⟨(p : ℝ), by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩)
  | _, _, .step _ _ _ _ _ cont, d + 1 => cont.stageAction d

/-- Concrete behavioral strategy profile on `essentialQuittingGame` realizing a
`TerminatingPromisePlan`: at stage `d = h.length` in the live state `none`, the active player
mixes with the exact prescribed quit probability `p` while all other players continue (`false`). -/
def promisePlanProfile {edge : I → I → Prop} {quit : I → I → ℚ} {i : I} {x : I → ℚ}
    (T : TerminatingPromisePlan edge quit i x) : Profile (QuittingAction I) :=
  fun k h _s =>
    let act := T.stageAction h.length
    if k = act.1 then
      bernoulliBool act.2.1 act.2.2.1 act.2.2.2
    else
      FinDist.pure false

private lemma essentialQuittingGame_absorbing_stage (quit : I → I → ℚ) (multiQuit : I → ℚ)
    (σ : Profile (QuittingAction I)) (k : I) (r : Option I) :
    ∀ (t : ℕ) (h : History (QuittingAction I)),
      (essentialQuittingGame quit multiQuit).stage σ k t h (some r) =
        match r with
        | some i => (quit i k : ℝ)
        | none => (multiQuit k : ℝ)
  | 0, h => by
    unfold Game.stage
    cases r with
    | none =>
      dsimp only [essentialQuittingGame]
      exact (jointLaw σ h (some none)).expect_const _
    | some i =>
      dsimp only [essentialQuittingGame]
      exact (jointLaw σ h (some (some i))).expect_const _
  | t + 1, h => by
    unfold Game.stage
    cases r with
    | none =>
      have hinner : ∀ a : JointAction (QuittingAction I) (some none),
          ((essentialQuittingGame quit multiQuit).transition (some none) a).expect
            (fun s' => (essentialQuittingGame quit multiQuit).stage σ k t
              (⟨some none, a⟩ :: h) s') = (multiQuit k : ℝ) := by
        intro a
        change (FinDist.pure (some none)).expect
          (fun s' => (essentialQuittingGame quit multiQuit).stage σ k t
            (⟨some none, a⟩ :: h) s') = _
        rw [FinDist.expect_pure]
        exact essentialQuittingGame_absorbing_stage quit multiQuit σ k none t
          (⟨some none, a⟩ :: h)
      simp_rw [hinner]
      exact (jointLaw σ h (some none)).expect_const _
    | some i =>
      have hinner : ∀ a : JointAction (QuittingAction I) (some (some i)),
          ((essentialQuittingGame quit multiQuit).transition (some (some i)) a).expect
            (fun s' => (essentialQuittingGame quit multiQuit).stage σ k t
              (⟨some (some i), a⟩ :: h) s') = (quit i k : ℝ) := by
        intro a
        change (FinDist.pure (some (some i))).expect
          (fun s' => (essentialQuittingGame quit multiQuit).stage σ k t
            (⟨some (some i), a⟩ :: h) s') = _
        rw [FinDist.expect_pure]
        exact essentialQuittingGame_absorbing_stage quit multiQuit σ k (some i) t
          (⟨some (some i), a⟩ :: h)
      simp_rw [hinner]
      exact (jointLaw σ h (some (some i))).expect_const _

private lemma transition_all_false (quit : I → I → ℚ) (multiQuit : I → ℚ) :
    (essentialQuittingGame quit multiQuit).transition none (fun _ => false) =
      FinDist.pure none := by
  dsimp only [essentialQuittingGame]
  have hfilt : Finset.univ.filter (fun j : I => (fun _ : I => false) j = true) = ∅ := by
    ext j; simp
  have hcard0 : (Finset.univ.filter (fun j : I => (fun _ : I => false) j = true)).card = 0 := by
    rw [hfilt, Finset.card_empty]
  have hne1 : ¬ (Finset.univ.filter (fun j : I => (fun _ : I => false) j = true)).card = 1 := by
    omega
  rw [dite_eq_right hne1, ite_eq_left hcard0]

private lemma transition_solo_quit (quit : I → I → ℚ) (multiQuit : I → ℚ) (i : I) :
    (essentialQuittingGame quit multiQuit).transition none
        (Function.update (fun _ : I => false) i true) =
      FinDist.pure (some (some i)) := by
  dsimp only [essentialQuittingGame]
  have hfilt :
      Finset.univ.filter (fun j : I => Function.update (fun _ : I => false) i true j = true) =
        {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]; simp [hji]
  have hcard : (Finset.univ.filter
      (fun j : I => Function.update (fun _ : I => false) i true j = true)).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  rw [dite_eq_left hcard]
  have hchoose : (Finset.card_eq_one.mp hcard).choose = i := by
    have hspec := (Finset.card_eq_one.mp hcard).choose_spec
    exact Finset.singleton_injective (hfilt.symm.trans hspec).symm
  rw [hchoose]

private lemma transition_two_quit (quit : I → I → ℚ) (multiQuit : I → ℚ) {i k : I} (hne : k ≠ i) :
    (essentialQuittingGame quit multiQuit).transition none
        (Function.update (Function.update (fun _ : I => false) i true) k true) =
      FinDist.pure (some none) := by
  dsimp only [essentialQuittingGame]
  let a : I → Bool := Function.update (Function.update (fun _ : I => false) i true) k true
  have hi : i ∈ Finset.univ.filter (fun j : I => a j = true) := by
    simp [a, Function.update_of_ne hne.symm]
  have hk : k ∈ Finset.univ.filter (fun j : I => a j = true) := by
    simp [a]
  have h2 : 2 ≤ (Finset.univ.filter (fun j : I => a j = true)).card := by
    have hsub : ({i, k} : Finset I) ⊆ Finset.univ.filter (fun j : I => a j = true) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hi
      · rw [Finset.mem_singleton.mp hj']; exact hk
    have hcard_pair : ({i, k} : Finset I).card = 2 := Finset.card_pair hne.symm
    linarith [Finset.card_le_card hsub]
  have hne1 : ¬ (Finset.univ.filter (fun j : I => a j = true)).card = 1 := by omega
  have hne0 : ¬ (Finset.univ.filter (fun j : I => a j = true)).card = 0 := by omega
  rw [dite_eq_right hne1, ite_eq_right hne0]

private lemma expect_jointLaw_oneActive {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : I) (f : (I → Bool) → ℝ) :
    (FinDist.productD (fun m : I =>
        if m = i then bernoulliBool p hp0 hp1 else FinDist.pure false)).expect f =
      p * f (Function.update (fun _ => false) i true) + (1 - p) * f (fun _ => false) := by
  let μ : ∀ m : I, FinDist Bool := fun m =>
    if m = i then bernoulliBool p hp0 hp1 else FinDist.pure false
  have hpmf_true :
      (FinDist.productD μ).pmf (Function.update (fun _ => false) i true) = p := by
    unfold FinDist.productD
    dsimp only
    rw [Finset.prod_eq_single i]
    · simp [μ, bernoulliBool]
    · intro m _ hmi
      simp [μ, hmi, FinDist.pure]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hpmf_false : (FinDist.productD μ).pmf (fun _ => false) = 1 - p := by
    unfold FinDist.productD
    dsimp only
    rw [Finset.prod_eq_single i]
    · simp [μ, bernoulliBool]
    · intro m _ hmi
      simp [μ, hmi, FinDist.pure]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hzero : ∀ a : I → Bool,
      a ≠ Function.update (fun _ => false) i true → a ≠ (fun _ => false) →
      (FinDist.productD μ).pmf a = 0 := by
    intro a h1 h2
    have hex : ∃ m : I, m ≠ i ∧ a m = true := by
      by_contra hall
      push Not at hall
      cases hai : a i
      · apply h2
        funext m
        by_cases hmi : m = i
        · subst hmi; exact hai
        · exact Bool.eq_false_iff.mpr (hall m hmi)
      · apply h1
        funext m
        by_cases hmi : m = i
        · subst hmi; simp [hai]
        · simp [Function.update_of_ne hmi, Bool.eq_false_iff.mpr (hall m hmi)]
    obtain ⟨m, hmi, ham⟩ := hex
    unfold FinDist.productD
    dsimp only
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    simp [μ, hmi, ham, FinDist.pure]
  unfold FinDist.expect
  let aT : I → Bool := Function.update (fun _ => false) i true
  let aF : I → Bool := fun _ => false
  have hne : aT ≠ aF := by
    intro heq
    have h := congr_fun heq i
    simp [aT, aF] at h
  rw [← Finset.sum_subset (Finset.subset_univ ({aT, aF} : Finset (I → Bool)))
    (fun a _ ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hzero a ha.1 ha.2, zero_mul])]
  rw [Finset.sum_pair hne, hpmf_true, hpmf_false]

private lemma expect_jointLaw_twoActive {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i k : I} (hki : k ≠ i) (f : (I → Bool) → ℝ) :
    (FinDist.productD (fun m : I =>
        if m = k then bernoulliBool q hq0 hq1
        else if m = i then bernoulliBool p hp0 hp1
        else FinDist.pure false)).expect f =
      q * p * f (Function.update (Function.update (fun _ => false) i true) k true) +
      q * (1 - p) * f (Function.update (fun _ => false) k true) +
      (1 - q) * p * f (Function.update (fun _ => false) i true) +
      (1 - q) * (1 - p) * f (fun _ => false) := by
  let μ : ∀ m : I, FinDist Bool := fun m =>
    if m = k then bernoulliBool q hq0 hq1
    else if m = i then bernoulliBool p hp0 hp1
    else FinDist.pure false
  let aTT : I → Bool := Function.update (Function.update (fun _ => false) i true) k true
  let aTF : I → Bool := Function.update (fun _ => false) k true
  let aFT : I → Bool := Function.update (fun _ => false) i true
  let aFF : I → Bool := fun _ => false
  have hprod_eval : ∀ a : I → Bool, (∀ m, m ≠ k → m ≠ i → a m = false) →
      (FinDist.productD μ).pmf a = (μ k).pmf (a k) * (μ i).pmf (a i) := by
    intro a ha
    unfold FinDist.productD
    dsimp only
    rw [← Finset.prod_subset (Finset.subset_univ ({k, i} : Finset I))
      (fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [μ, hm.1, hm.2, ha m hm.1 hm.2, FinDist.pure])]
    exact Finset.prod_pair hki
  have hzero : ∀ a : I → Bool, a ∉ ({aTT, aTF, aFT, aFF} : Finset (I → Bool)) →
      (FinDist.productD μ).pmf a = 0 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    have hex : ∃ m : I, m ≠ k ∧ m ≠ i ∧ a m = true := by
      by_contra hall
      push Not at hall
      cases hak : a k <;> cases hai : a i
      · apply ha.2.2.2
        funext m
        by_cases hmk : m = k
        · subst hmk; exact hak
        · by_cases hmi : m = i
          · subst hmi; exact hai
          · exact Bool.eq_false_iff.mpr (hall m hmk hmi)
      · apply ha.2.2.1
        funext m
        by_cases hmi : m = i
        · subst hmi; simp [aFT, hai]
        · by_cases hmk : m = k
          · subst hmk; simp [aFT, Function.update_of_ne hki, hak]
          · simp [aFT, Function.update_of_ne hmi, Bool.eq_false_iff.mpr (hall m hmk hmi)]
      · apply ha.2.1
        funext m
        by_cases hmk : m = k
        · subst hmk; simp [aTF, hak]
        · by_cases hmi : m = i
          · subst hmi; simp [aTF, Function.update_of_ne hki.symm, hai]
          · simp [aTF, Function.update_of_ne hmk, Bool.eq_false_iff.mpr (hall m hmk hmi)]
      · apply ha.1
        funext m
        by_cases hmk : m = k
        · subst hmk; simp [aTT, hak]
        · by_cases hmi : m = i
          · subst hmi; simp [aTT, Function.update_of_ne hki.symm, hai]
          · simp [aTT, Function.update_of_ne hmk, Function.update_of_ne hmi,
              Bool.eq_false_iff.mpr (hall m hmk hmi)]
    obtain ⟨m, hmk, hmi, ham⟩ := hex
    unfold FinDist.productD
    dsimp only
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    simp [μ, hmk, hmi, ham, FinDist.pure]
  unfold FinDist.expect
  rw [← Finset.sum_subset (Finset.subset_univ ({aTT, aTF, aFT, aFF} : Finset (I → Bool)))
    (fun a _ ha => by rw [hzero a ha, zero_mul])]
  have h12 : aTT ≠ aTF := fun h => by
    have := congr_fun h i; simp [aTT, aTF, Function.update_of_ne hki.symm] at this
  have h13 : aTT ≠ aFT := fun h => by
    have := congr_fun h k; simp [aTT, aFT, Function.update_of_ne hki] at this
  have h14 : aTT ≠ aFF := fun h => by
    have := congr_fun h k; simp [aTT, aFF] at this
  have h23 : aTF ≠ aFT := fun h => by
    have := congr_fun h k; simp [aTF, aFT, Function.update_of_ne hki] at this
  have h24 : aTF ≠ aFF := fun h => by
    have := congr_fun h k; simp [aTF, aFF] at this
  have h34 : aFT ≠ aFF := fun h => by
    have := congr_fun h i; simp [aFT, aFF] at this
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34]
  have hTT : (FinDist.productD μ).pmf aTT = q * p := by
    rw [hprod_eval aTT (fun m hmk hmi => by
      simp [aTT, Function.update_of_ne hmk, Function.update_of_ne hmi])]
    simp [μ, aTT, hki.symm, bernoulliBool]
  have hTF : (FinDist.productD μ).pmf aTF = q * (1 - p) := by
    rw [hprod_eval aTF (fun m hmk _ => by simp [aTF, Function.update_of_ne hmk])]
    simp [μ, aTF, hki.symm, bernoulliBool]
  have hFT : (FinDist.productD μ).pmf aFT = (1 - q) * p := by
    rw [hprod_eval aFT (fun m _ hmi => by simp [aFT, Function.update_of_ne hmi])]
    simp [μ, aFT, hki, hki.symm, bernoulliBool]
  have hFF : (FinDist.productD μ).pmf aFF = (1 - q) * (1 - p) := by
    rw [hprod_eval aFF (fun _ _ _ => rfl)]
    simp [μ, aFF, hki.symm, bernoulliBool]
  rw [hTT, hTF, hFT, hFF]
  ring

private lemma stage_eq_of_eq_suffix {edge : I → I → Prop} {quit : I → I → ℚ}
    (multiQuit : I → ℚ) {i : I} {x : I → ℚ}
    (T : TerminatingPromisePlan edge quit i x) (k : I) :
    ∀ (t : ℕ) (h : History (QuittingAction I)) (σ : Profile (QuittingAction I)),
      T.depth ≤ t →
      (∀ m h' s, h.length ≤ h'.length →
        σ m h' s = promisePlanProfile T m (List.replicate (h'.length - h.length)
          ⟨none, fun _ => false⟩) s) →
      (essentialQuittingGame quit multiQuit).stage σ k t h none = (x k : ℝ) := by
  induction T with
  | leaf i _ =>
    intro t h σ ht hσ
    cases t with
    | zero => exact absurd ht (by simp [TerminatingPromisePlan.depth])
    | succ t' =>
      unfold Game.stage
      have hlaw :
          jointLaw σ h none =
            FinDist.productD (fun m : I =>
              if m = i then bernoulliBool 1 zero_le_one le_rfl else FinDist.pure false) := by
        unfold jointLaw
        congr 1
        funext m
        rw [hσ m h none le_rfl]
        simp only [promisePlanProfile, TerminatingPromisePlan.stageAction]
        rfl
      rw [hlaw, expect_jointLaw_oneActive zero_le_one le_rfl i]
      rw [transition_solo_quit, FinDist.expect_pure,
        essentialQuittingGame_absorbing_stage quit multiQuit σ k (some i) t']
      dsimp only
      ring
  | @step i j x y p _ _ _ hp hmix cont ih =>
    intro t h σ ht hσ
    cases t with
    | zero => exact absurd ht (by simp [TerminatingPromisePlan.depth])
    | succ t' =>
      unfold Game.stage
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
      have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp.2
      have hlaw :
          jointLaw σ h none =
            FinDist.productD (fun m : I =>
              if m = i then bernoulliBool (p : ℝ) hp0 hp1 else FinDist.pure false) := by
        unfold jointLaw
        congr 1
        funext m
        rw [hσ m h none le_rfl]
        simp [promisePlanProfile, TerminatingPromisePlan.stageAction]
      rw [hlaw, expect_jointLaw_oneActive hp0 hp1 i]
      rw [transition_solo_quit, transition_all_false, FinDist.expect_pure, FinDist.expect_pure,
        essentialQuittingGame_absorbing_stage quit multiQuit σ k (some i) t']
      have ht' : cont.depth ≤ t' := by
        simp [TerminatingPromisePlan.depth] at ht
        omega
      have hcont_stage := ih t' (⟨none, fun _ => false⟩ :: h) σ ht' (fun m h' s hlen => by
        have hlen0 : h.length ≤ h'.length := by simp at hlen; omega
        rw [hσ m h' s hlen0]
        have hsub : h'.length - h.length = (h'.length - (h.length + 1)) + 1 := by
          simp at hlen; omega
        simp only [promisePlanProfile, List.length_replicate, List.length_cons] at hsub ⊢
        rw [hsub]
        rfl)
      rw [hcont_stage]
      have hmixR : (x k : ℝ) = (p : ℝ) * (quit i k : ℝ) + (1 - (p : ℝ)) * (y k : ℝ) := by
        exact_mod_cast hmix k
      linarith

/-- **Exact Behavioral Delivery of Terminating Promise Plans (`#10` Realization Theorem 1):**
For EVERY terminating promise plan `T : TerminatingPromisePlan edge quit i x`, EVERY player `k`,
and EVERY stage `t ≥ T.depth`, the concrete behavioral profile `promisePlanProfile T` delivers
expected stage payoff IDENTICALLY EQUAL to the promised rational vector `(x k : ℝ)`! -/
theorem promisePlanProfile_stream_eq {edge : I → I → Prop} {quit : I → I → ℚ}
    (multiQuit : I → ℚ) {i : I} {x : I → ℚ}
    (T : TerminatingPromisePlan edge quit i x) (k : I) {t : ℕ} (ht : T.depth ≤ t) :
    (essentialQuittingGame quit multiQuit).stream none (promisePlanProfile T) k t = (x k : ℝ) :=
  stage_eq_of_eq_suffix multiQuit T k t [] (promisePlanProfile T) ht (fun m h' s _ => by
    simp [promisePlanProfile])

private lemma stage_deviation_le_of_eq_suffix {edge : I → I → Prop} {quit : I → I → ℚ}
    (multiQuit : I → ℚ)
    (hself : ∀ m, quit m m ≤ 0) (hmulti : ∀ m, multiQuit m ≤ 0)
    {i : I} {x : I → ℚ} (T : TerminatingPromisePlan edge quit i x)
    (hzero_cont : ∀ {i' j' : I} {x' y' : I → ℚ} {p' : ℚ},
      (∀ m, 0 ≤ x' m) → x' i' = 0 → edge i' j' →
      p' ∈ Set.Icc (0 : ℚ) 1 → (∀ m, x' m = p' * quit i' m + (1 - p') * y' m) →
      y' i' ≤ 0)
    (k : I) :
    ∀ (t : ℕ) (h : History (QuittingAction I)) (σ : Profile (QuittingAction I)),
      (∀ m h' s, m ≠ k → h.length ≤ h'.length →
        σ m h' s = promisePlanProfile T m (List.replicate (h'.length - h.length)
          ⟨none, fun _ => false⟩) s) →
      (essentialQuittingGame quit multiQuit).stage σ k t h none ≤ (x k : ℝ) := by
  induction T with
  | leaf i hnn =>
    intro t h σ hσ
    have hnnR : (0 : ℝ) ≤ (quit i k : ℝ) := by exact_mod_cast hnn k
    cases t with
    | zero =>
      unfold Game.stage
      dsimp only [essentialQuittingGame]
      rw [(jointLaw σ h none).expect_const]
      exact hnnR
    | succ t' =>
      unfold Game.stage
      let q : ℝ := (σ k h none).pmf true
      have hq0 : 0 ≤ q := (σ k h none).nonneg true
      have hq1 : q ≤ 1 := by
        have hsum := (σ k h none).sum_one
        have hf : 0 ≤ (σ k h none).pmf false := (σ k h none).nonneg false
        simp only [Fintype.sum_bool] at hsum
        dsimp only [q]
        linarith
      have hσk : σ k h none = bernoulliBool q hq0 hq1 := by
        apply FinDist.ext
        intro b
        cases b
        · have hsum := (σ k h none).sum_one
          simp only [Fintype.sum_bool] at hsum
          simp only [bernoulliBool, Bool.false_eq_true, ↓reduceIte, q]
          linarith
        · simp [bernoulliBool, q]
      by_cases hki : k = i
      · subst hki
        have hlaw :
            jointLaw σ h none =
              FinDist.productD (fun m : I =>
                if m = k then bernoulliBool q hq0 hq1 else FinDist.pure false) := by
          unfold jointLaw
          congr 1
          funext m
          by_cases hmk : m = k
          · subst hmk; simp [hσk]
          · rw [hσ m h none hmk le_rfl]
            simp [promisePlanProfile, TerminatingPromisePlan.stageAction, hmk]
        rw [hlaw, expect_jointLaw_oneActive hq0 hq1 k, transition_solo_quit, transition_all_false,
          FinDist.expect_pure, FinDist.expect_pure,
          essentialQuittingGame_absorbing_stage quit multiQuit σ k (some k) t']
        have hqkk0 : (quit k k : ℝ) = 0 := le_antisymm (by exact_mod_cast hself k) hnnR
        have hcont_le :
            (essentialQuittingGame quit multiQuit).stage σ k t' (⟨none, fun _ => false⟩ :: h) none ≤
              (quit k k : ℝ) := by
          have hself_ih : ∀ (n : ℕ) (h₀ : History (QuittingAction I)),
              h.length ≤ h₀.length →
              (essentialQuittingGame quit multiQuit).stage σ k n h₀ none ≤ (quit k k : ℝ) := by
            intro n
            induction n with
            | zero =>
              intro h₀ _
              unfold Game.stage
              dsimp only [essentialQuittingGame]
              rw [(jointLaw σ h₀ none).expect_const]
              exact hnnR
            | succ n' ihn =>
              intro h₀ hh₀
              unfold Game.stage
              let q₀ : ℝ := (σ k h₀ none).pmf true
              have hq₀0 : 0 ≤ q₀ := (σ k h₀ none).nonneg true
              have hq₀1 : q₀ ≤ 1 := by
                have hsum := (σ k h₀ none).sum_one
                have hf := (σ k h₀ none).nonneg false
                simp only [Fintype.sum_bool] at hsum
                dsimp only [q₀]; linarith
              have hσk₀ : σ k h₀ none = bernoulliBool q₀ hq₀0 hq₀1 := by
                apply FinDist.ext; intro b; cases b
                · have hsum := (σ k h₀ none).sum_one
                  simp only [Fintype.sum_bool] at hsum
                  simp only [bernoulliBool, Bool.false_eq_true, ↓reduceIte, q₀]; linarith
                · simp [bernoulliBool, q₀]
              have hlaw₀ :
                  jointLaw σ h₀ none =
                    FinDist.productD (fun m : I =>
                      if m = k then bernoulliBool q₀ hq₀0 hq₀1 else FinDist.pure false) := by
                unfold jointLaw; congr 1; funext m
                by_cases hmk : m = k
                · subst hmk; simp [hσk₀]
                · rw [hσ m h₀ none hmk hh₀]
                  simp [promisePlanProfile, TerminatingPromisePlan.stageAction, hmk]
              rw [hlaw₀, expect_jointLaw_oneActive hq₀0 hq₀1 k, transition_solo_quit,
                transition_all_false, FinDist.expect_pure, FinDist.expect_pure,
                essentialQuittingGame_absorbing_stage quit multiQuit σ k (some k) n']
              have hrec := ihn (⟨none, fun _ => false⟩ :: h₀) (by simp; omega)
              nlinarith
          exact hself_ih t' (⟨none, fun _ => false⟩ :: h) (by simp)
        nlinarith
      · have hlaw :
            jointLaw σ h none =
              FinDist.productD (fun m : I =>
                if m = k then bernoulliBool q hq0 hq1
                else if m = i then bernoulliBool 1 zero_le_one le_rfl
                else FinDist.pure false) := by
          unfold jointLaw
          congr 1
          funext m
          by_cases hmk : m = k
          · subst hmk; simp [hσk]
          · rw [hσ m h none hmk le_rfl]
            simp only [promisePlanProfile, TerminatingPromisePlan.stageAction, hmk, ↓reduceIte]
            rfl
        rw [hlaw, expect_jointLaw_twoActive zero_le_one le_rfl hq0 hq1 hki]
        simp only [sub_self, mul_zero, zero_mul, add_zero, mul_one]
        rw [transition_two_quit quit multiQuit hki, transition_solo_quit, FinDist.expect_pure,
          FinDist.expect_pure,
          essentialQuittingGame_absorbing_stage quit multiQuit σ k none t',
          essentialQuittingGame_absorbing_stage quit multiQuit σ k (some i) t']
        dsimp only
        have hmk : (multiQuit k : ℝ) ≤ 0 := by exact_mod_cast hmulti k
        nlinarith
  | @step i j x y p hnn hz he hp hmix cont ih =>
    intro t h σ hσ
    have hnnR : (0 : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hnn k
    cases t with
    | zero =>
      unfold Game.stage
      dsimp only [essentialQuittingGame]
      rw [(jointLaw σ h none).expect_const]
      exact hnnR
    | succ t' =>
      unfold Game.stage
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
      have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp.2
      let q : ℝ := (σ k h none).pmf true
      have hq0 : 0 ≤ q := (σ k h none).nonneg true
      have hq1 : q ≤ 1 := by
        have hsum := (σ k h none).sum_one
        have hf := (σ k h none).nonneg false
        simp only [Fintype.sum_bool] at hsum
        dsimp only [q]; linarith
      have hσk : σ k h none = bernoulliBool q hq0 hq1 := by
        apply FinDist.ext; intro b; cases b
        · have hsum := (σ k h none).sum_one
          simp only [Fintype.sum_bool] at hsum
          simp only [bernoulliBool, Bool.false_eq_true, ↓reduceIte, q]; linarith
        · simp [bernoulliBool, q]
      have hcont_le :
          (essentialQuittingGame quit multiQuit).stage σ k t' (⟨none, fun _ => false⟩ :: h) none ≤
            (y k : ℝ) :=
        ih t' (⟨none, fun _ => false⟩ :: h) σ (fun m h' s hmk hlen => by
          have hlen0 : h.length ≤ h'.length := by simp at hlen; omega
          rw [hσ m h' s hmk hlen0]
          have hsub : h'.length - h.length = (h'.length - (h.length + 1)) + 1 := by
            simp at hlen; omega
          simp only [promisePlanProfile, List.length_replicate, List.length_cons] at hsub ⊢
          rw [hsub]
          rfl)
      by_cases hki : k = i
      · subst hki
        have hlaw :
            jointLaw σ h none =
              FinDist.productD (fun m : I =>
                if m = k then bernoulliBool q hq0 hq1 else FinDist.pure false) := by
          unfold jointLaw; congr 1; funext m
          by_cases hmk : m = k
          · subst hmk; simp [hσk]
          · rw [hσ m h none hmk le_rfl]
            simp [promisePlanProfile, TerminatingPromisePlan.stageAction, hmk]
        rw [hlaw, expect_jointLaw_oneActive hq0 hq1 k, transition_solo_quit, transition_all_false,
          FinDist.expect_pure, FinDist.expect_pure,
          essentialQuittingGame_absorbing_stage quit multiQuit σ k (some k) t']
        dsimp only
        have hxk0 : (x k : ℝ) = 0 := by exact_mod_cast hz
        have hqkk : (quit k k : ℝ) ≤ 0 := by exact_mod_cast hself k
        have hyk : (y k : ℝ) ≤ 0 := by exact_mod_cast hzero_cont hnn hz he hp hmix
        nlinarith
      · have hlaw :
            jointLaw σ h none =
              FinDist.productD (fun m : I =>
                if m = k then bernoulliBool q hq0 hq1
                else if m = i then bernoulliBool (p : ℝ) hp0 hp1
                else FinDist.pure false) := by
          unfold jointLaw; congr 1; funext m
          by_cases hmk : m = k
          · subst hmk; simp [hσk]
          · rw [hσ m h none hmk le_rfl]
            simp [promisePlanProfile, TerminatingPromisePlan.stageAction, hmk]
        rw [hlaw, expect_jointLaw_twoActive hp0 hp1 hq0 hq1 hki,
          transition_two_quit quit multiQuit hki, transition_solo_quit, transition_solo_quit,
          transition_all_false, FinDist.expect_pure, FinDist.expect_pure, FinDist.expect_pure,
          FinDist.expect_pure,
          essentialQuittingGame_absorbing_stage quit multiQuit σ k none t',
          essentialQuittingGame_absorbing_stage quit multiQuit σ k (some k) t',
          essentialQuittingGame_absorbing_stage quit multiQuit σ k (some i) t']
        dsimp only
        have hmk : (multiQuit k : ℝ) ≤ 0 := by exact_mod_cast hmulti k
        have hqkk : (quit k k : ℝ) ≤ 0 := by exact_mod_cast hself k
        have hmixR : (x k : ℝ) = (p : ℝ) * (quit i k : ℝ) + (1 - (p : ℝ)) * (y k : ℝ) := by
          exact_mod_cast hmix k
        have h1 : q * (p : ℝ) * (multiQuit k : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq0 hp0) hmk
        have h2 : q * (1 - (p : ℝ)) * (quit k k : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq0 (by linarith)) hqkk
        have h3 : (1 - q) * (1 - (p : ℝ)) *
            (essentialQuittingGame quit multiQuit).stage σ k t' (⟨none, fun _ => false⟩ :: h) none ≤
            (1 - q) * (1 - (p : ℝ)) * (y k : ℝ) :=
          mul_le_mul_of_nonneg_left hcont_le (mul_nonneg (by linarith) (by linarith))
        have h4 : (1 - q) * (p : ℝ) * (quit i k : ℝ) + (1 - q) * (1 - (p : ℝ)) * (y k : ℝ) =
            (1 - q) * (x k : ℝ) := by
          rw [hmixR]; ring
        have h5 : (1 - q) * (x k : ℝ) ≤ (x k : ℝ) := by nlinarith
        linarith

/-- **Incentive-Compatible Unilateral Deviation Control (`#10` Realization Theorem 2):**
Under normalized quitting payoffs (`quit m m ≤ 0`, `multiQuit m ≤ 0`, and nonpositive active-player
continuation at mixing steps — automatic whenever `quit m m = 0` and `p < 1`), NO unilateral
behavioral deviation `τ : Strategy (QuittingAction I) k` by ANY player `k` can exceed the promised
payoff `(x k : ℝ)` at ANY stage `t : ℕ`! -/
theorem promisePlanProfile_incentive_compatible {edge : I → I → Prop} {quit : I → I → ℚ}
    (multiQuit : I → ℚ)
    (hself : ∀ m, quit m m ≤ 0) (hmulti : ∀ m, multiQuit m ≤ 0)
    {i : I} {x : I → ℚ} (T : TerminatingPromisePlan edge quit i x)
    (hzero_cont : ∀ {i' j' : I} {x' y' : I → ℚ} {p' : ℚ},
      (∀ m, 0 ≤ x' m) → x' i' = 0 → edge i' j' →
      p' ∈ Set.Icc (0 : ℚ) 1 → (∀ m, x' m = p' * quit i' m + (1 - p') * y' m) →
      y' i' ≤ 0)
    (k : I) (τ : Strategy (QuittingAction I) k) (t : ℕ) :
    (essentialQuittingGame quit multiQuit).stream none
        (Function.update (promisePlanProfile T) k τ) k t ≤ (x k : ℝ) :=
  stage_deviation_le_of_eq_suffix multiQuit hself hmulti T hzero_cont k t []
    (Function.update (promisePlanProfile T) k τ)
    (fun m h' s hmk _ => by simp [Function.update_of_ne hmk, promisePlanProfile])

/-- **Full Uniform Equilibrium Payoff Realization of Terminating Promise Plans (`#10` Capstone):**
Combining exact behavioral delivery (`promisePlanProfile_stream_eq`) with zero-regret unilateral
deviation control (`promisePlanProfile_incentive_compatible`), the payoff vector
`v none k = (x k : ℝ)`, `v (some (some i)) k = (quit i k : ℝ)`, and
`v (some none) k = (multiQuit k : ℝ)` is a **uniform equilibrium payoff** of
`essentialQuittingGame quit multiQuit`! -/
theorem essentialQuittingGame_isUniformEquilibriumPayoff {edge : I → I → Prop} {quit : I → I → ℚ}
    (multiQuit : I → ℚ)
    (hself : ∀ m, quit m m ≤ 0) (hmulti : ∀ m, multiQuit m ≤ 0)
    {i : I} {x : I → ℚ} (T : TerminatingPromisePlan edge quit i x)
    (hzero_cont : ∀ {i' j' : I} {x' y' : I → ℚ} {p' : ℚ},
      (∀ m, 0 ≤ x' m) → x' i' = 0 → edge i' j' →
      p' ∈ Set.Icc (0 : ℚ) 1 → (∀ m, x' m = p' * quit i' m + (1 - p') * y' m) →
      y' i' ≤ 0) :
    (essentialQuittingGame quit multiQuit).IsUniformEquilibriumPayoff
      (fun s k => match s with
        | none => (x k : ℝ)
        | some (some j) => (quit j k : ℝ)
        | some none => (multiQuit k : ℝ)) := by
  let G := essentialQuittingGame quit multiQuit
  let σ := promisePlanProfile T
  let v : QuittingState I → I → ℝ := fun s k =>
    match s with
    | none => (x k : ℝ)
    | some (some j) => (quit j k : ℝ)
    | some none => (multiQuit k : ℝ)
  let V : ℝ := ∑ k : I, |(x k : ℝ)|
  have hV_ge : ∀ k : I, |(x k : ℝ)| ≤ V := fun k =>
    Finset.single_le_sum (f := fun m => |(x m : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ G.payoffBound := G.payoffBound_nonneg
  let M : ℝ := G.payoffBound + V + 1
  have hM_pos : 0 < M := by positivity
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((T.depth : ℝ) * M / (ε / 2))
  let N : ℕ := max (max N₀ T.depth) 1
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let l₀ : ℝ := min ((1 : ℝ) / 2) ((ε / 2) / ((T.depth : ℝ) * M + 1))
  have hl0_pos : 0 < l₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hl0_lt1 : l₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨σ, N, l₀, hNpos, hl0_pos, hl0_lt1, ?_, ?_⟩
  · intro n hn
    rw [G.delivers_iff]
    intro s k
    cases s with
    | some r =>
      have hconst : ∀ (σ' : Profile (QuittingAction I)) (t : ℕ),
          G.stream (some r) σ' k t = v (some r) k := by
        intro σ' t
        cases r with
        | none => exact essentialQuittingGame_absorbing_stage quit multiQuit σ' k none t []
        | some j => exact essentialQuittingGame_absorbing_stage quit multiQuit σ' k (some j) t []
      have havg_c : ∀ σ', average (G.stream (some r) σ' k) n = v (some r) k := by
        intro σ'
        unfold average
        simp_rw [hconst σ']
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le hNpos hn))
        simp [hn0]
      refine ⟨by rw [havg_c σ, sub_self, abs_zero]; linarith,
        fun τ => by rw [havg_c _, havg_c σ]; linarith⟩
    | none =>
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hNpos hn)
      have hD_le : T.depth ≤ n := le_trans (le_trans (le_max_right N₀ T.depth) (le_max_left _ 1)) hn
      have hacc : |average (G.stream none σ k) n - (x k : ℝ)| ≤ ε / 2 := by
        unfold average
        have hrew :
            (∑ t ∈ Finset.range n, G.stream none σ k t) / (n : ℝ) - (x k : ℝ) =
              (∑ t ∈ Finset.range n, (G.stream none σ k t - (x k : ℝ))) / (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
            mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
        rw [hrew, abs_div, abs_of_nonneg hn_pos.le]
        have hzero_tail : ∀ t ∈ Finset.range n, t ∉ Finset.range T.depth →
            G.stream none σ k t - (x k : ℝ) = 0 := by
          intro t _ ht
          have hge : T.depth ≤ t := not_lt.mp (by simpa [Finset.mem_range] using ht)
          rw [promisePlanProfile_stream_eq multiQuit T k hge, sub_self]
        rw [← Finset.sum_subset (Finset.range_mono hD_le) hzero_tail]
        have hnum :
            |∑ t ∈ Finset.range T.depth, (G.stream none σ k t - (x k : ℝ))| ≤
              (T.depth : ℝ) * M := by
          calc
            |∑ t ∈ Finset.range T.depth, (G.stream none σ k t - (x k : ℝ))|
                ≤ ∑ t ∈ Finset.range T.depth, |G.stream none σ k t - (x k : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ Finset.range T.depth, M := Finset.sum_le_sum fun t _ => by
                have h1 := G.abs_stream_le_payoffBound none σ k t
                have h2 := hV_ge k
                have h3 : |G.stream none σ k t - (x k : ℝ)| ≤
                    |G.stream none σ k t| + |(x k : ℝ)| := abs_sub _ _
                dsimp only [M]
                linarith
            _ = (T.depth : ℝ) * M := by simp
        have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_trans (le_max_left N₀ T.depth) (le_max_left _ 1)) hn
        have hdiv_le : (T.depth : ℝ) * M / (n : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hn_pos]
          have h1 : (T.depth : ℝ) * M < (ε / 2) * (N₀ : ℝ) := by
            have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hN₀
            linarith
          have h2 : (ε / 2) * (N₀ : ℝ) ≤ (ε / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hN₀_le (by linarith)
          linarith
        exact le_trans (div_le_div_of_nonneg_right hnum hn_pos.le) hdiv_le
      refine ⟨by change |average (G.stream none σ k) n - (x k : ℝ)| ≤ ε; linarith, fun τ => ?_⟩
      have hdev_le : average (G.stream none (Function.update σ k τ) k) n ≤ (x k : ℝ) := by
        unfold average
        rw [div_le_iff₀ hn_pos]
        calc
          ∑ t ∈ Finset.range n, G.stream none (Function.update σ k τ) k t
              ≤ ∑ _t ∈ Finset.range n, (x k : ℝ) :=
                Finset.sum_le_sum fun t _ =>
                  promisePlanProfile_incentive_compatible multiQuit hself hmulti T hzero_cont k τ t
          _ = (x k : ℝ) * (n : ℝ) := by simp [mul_comm]
      have hlow := (abs_le.mp hacc).1
      linarith
  · intro l hl0 hll
    have hl1 : l < 1 := lt_of_le_of_lt hll hl0_lt1
    have hgeo : Summable (fun t : ℕ => (1 - l) ^ t) :=
      summable_geometric_of_lt_one (sub_nonneg.mpr hl1.le) (by linarith)
    have hsum_geo : ∑' t : ℕ, (1 - l) ^ t = 1 / l := by
      rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hl1.le) (by linarith)]
      ring
    have hdisc_pull : ∀ a : ℕ → ℝ,
        discounted a l = l * ∑' t : ℕ, (1 - l) ^ t * a t := fun a => by
      unfold discounted
      have hfn : (fun t : ℕ => l * (1 - l) ^ t * a t) = fun t : ℕ => l * ((1 - l) ^ t * a t) := by
        funext t; ring
      rw [hfn, tsum_mul_left]
    rw [G.delivers_iff]
    intro s k
    cases s with
    | some r =>
      have hconst : ∀ (σ' : Profile (QuittingAction I)) (t : ℕ),
          G.stream (some r) σ' k t = v (some r) k := by
        intro σ' t
        cases r with
        | none => exact essentialQuittingGame_absorbing_stage quit multiQuit σ' k none t []
        | some j => exact essentialQuittingGame_absorbing_stage quit multiQuit σ' k (some j) t []
      have hdisc_c : ∀ σ', discounted (G.stream (some r) σ' k) l = v (some r) k := by
        intro σ'
        rw [hdisc_pull]
        simp_rw [hconst σ']
        rw [tsum_mul_right, hsum_geo]
        field_simp [ne_of_gt hl0]
      refine ⟨by rw [hdisc_c σ, sub_self, abs_zero]; linarith,
        fun τ => by rw [hdisc_c _, hdisc_c σ]; linarith⟩
    | none =>
      have hsum_s : Summable (fun t : ℕ => (1 - l) ^ t * G.stream none σ k t) := by
        refine Summable.of_norm_bounded (hgeo.mul_right G.payoffBound) fun t => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hl1.le) t)]
        exact mul_le_mul_of_nonneg_left (G.abs_stream_le_payoffBound none σ k t)
          (pow_nonneg (sub_nonneg.mpr hl1.le) t)
      have hsum_c : Summable (fun t : ℕ => (1 - l) ^ t * (x k : ℝ)) := hgeo.mul_right _
      have hacc : |discounted (G.stream none σ k) l - (x k : ℝ)| ≤ ε / 2 := by
        have hrew :
            discounted (G.stream none σ k) l - (x k : ℝ) =
              l * ∑' t : ℕ, (1 - l) ^ t * (G.stream none σ k t - (x k : ℝ)) := by
          rw [hdisc_pull]
          have hsub := hsum_s.tsum_sub hsum_c
          have hfn :
              (fun t : ℕ => (1 - l) ^ t * G.stream none σ k t - (1 - l) ^ t * (x k : ℝ)) =
                fun t : ℕ => (1 - l) ^ t * (G.stream none σ k t - (x k : ℝ)) := by
            funext t; ring
          rw [← hfn, hsub, tsum_mul_right, hsum_geo]
          field_simp [ne_of_gt hl0]
        rw [hrew, abs_mul, abs_of_nonneg hl0.le]
        rw [tsum_eq_sum (s := Finset.range T.depth) (fun t ht => by
          have hge : T.depth ≤ t := not_lt.mp (by simpa [Finset.mem_range] using ht)
          rw [promisePlanProfile_stream_eq multiQuit T k hge, sub_self, mul_zero])]
        have hfin :
            |∑ t ∈ Finset.range T.depth, (1 - l) ^ t * (G.stream none σ k t - (x k : ℝ))| ≤
              (T.depth : ℝ) * M := by
          calc
            |∑ t ∈ Finset.range T.depth, (1 - l) ^ t * (G.stream none σ k t - (x k : ℝ))|
                ≤ ∑ t ∈ Finset.range T.depth,
                    |(1 - l) ^ t * (G.stream none σ k t - (x k : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ Finset.range T.depth, M := Finset.sum_le_sum fun t _ => by
                rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hl1.le) t)]
                have hpow1 : (1 - l) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hl1.le) (by linarith)
                have hbd : |G.stream none σ k t - (x k : ℝ)| ≤ M := by
                  have h1 := G.abs_stream_le_payoffBound none σ k t
                  have h2 := hV_ge k
                  have h3 := abs_sub (G.stream none σ k t) (x k : ℝ)
                  dsimp only [M]; linarith
                calc
                  (1 - l) ^ t * |G.stream none σ k t - (x k : ℝ)|
                      ≤ 1 * M := mul_le_mul hpow1 hbd (abs_nonneg _) zero_le_one
                  _ = M := one_mul _
            _ = (T.depth : ℝ) * M := by simp
        have hl_bound : l * ((T.depth : ℝ) * M) ≤ ε / 2 := by
          have hl_le : l ≤ (ε / 2) / ((T.depth : ℝ) * M + 1) :=
            le_trans hll (min_le_right _ _)
          have hden_pos : 0 < (T.depth : ℝ) * M + 1 := by positivity
          have h1 := (le_div_iff₀ hden_pos).mp hl_le
          nlinarith
        calc
          l * |∑ t ∈ Finset.range T.depth, (1 - l) ^ t * (G.stream none σ k t - (x k : ℝ))|
              ≤ l * ((T.depth : ℝ) * M) := mul_le_mul_of_nonneg_left hfin hl0.le
          _ ≤ ε / 2 := hl_bound
      refine ⟨by change |discounted (G.stream none σ k) l - (x k : ℝ)| ≤ ε; linarith, fun τ => ?_⟩
      have hsum_dev :
          Summable (fun t : ℕ => (1 - l) ^ t * G.stream none (Function.update σ k τ) k t) := by
        refine Summable.of_norm_bounded (hgeo.mul_right G.payoffBound) fun t => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hl1.le) t)]
        exact mul_le_mul_of_nonneg_left
          (G.abs_stream_le_payoffBound none (Function.update σ k τ) k t)
          (pow_nonneg (sub_nonneg.mpr hl1.le) t)
      have hdev_le : discounted (G.stream none (Function.update σ k τ) k) l ≤ (x k : ℝ) := by
        rw [hdisc_pull]
        have htsum_le :
            ∑' t : ℕ, (1 - l) ^ t * G.stream none (Function.update σ k τ) k t ≤
              ∑' t : ℕ, (1 - l) ^ t * (x k : ℝ) :=
          Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left
            (promisePlanProfile_incentive_compatible multiQuit hself hmulti T hzero_cont k τ t)
            (pow_nonneg (sub_nonneg.mpr hl1.le) t)) hsum_dev hsum_c
        have hrhs : l * ∑' t : ℕ, (1 - l) ^ t * (x k : ℝ) = (x k : ℝ) := by
          rw [tsum_mul_right, hsum_geo]
          field_simp [ne_of_gt hl0]
        calc
          l * ∑' t : ℕ, (1 - l) ^ t * G.stream none (Function.update σ k τ) k t
              ≤ l * ∑' t : ℕ, (1 - l) ^ t * (x k : ℝ) :=
                mul_le_mul_of_nonneg_left htsum_le hl0.le
          _ = (x k : ℝ) := hrhs
      have hlow := (abs_le.mp hacc).1
      linarith

end BehavioralPromiseRealization

end Uniform.Phase12
