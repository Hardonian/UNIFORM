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

end Uniform.Phase12
