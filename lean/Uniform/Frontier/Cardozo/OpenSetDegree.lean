/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.CubeDegree

/-!
# Brouwer degree on bounded open sets

Extends the Kuhn simplicial count `cellDeg` from `BrouwerDegree` and `CubeDegree` to arbitrary
bounded open sets `Ω ⊆ (Fin d → ℝ)` (and finite-index spaces `J → ℝ`) for globally continuous maps
`f` without zeros on `frontier Ω`. Proves stabilization under mesh refinement, vanishing when
zero-free on `closure Ω`, excision, finite disjoint-union additivity, homotopy invariance,
displacement normalization on `(-2, 2)^d`, and `+1` normalization for `u ↦ u - x*` when
`x* ∈ Ω ∩ [0, 1]^d`.
-/

@[expose] public noncomputable section

open Finset Matrix

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section LatticeCubes

variable {d : ℕ}

/-- Closed lattice cube `[z / N, (z + 1) / N]^d` at mesh resolution `N`. -/
def cubeSet (N : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, (z i : ℝ) / (N : ℝ) ≤ x i ∧ x i ≤ ((z i : ℝ) + 1) / (N : ℝ)}

lemma basePt_mem_cubeSet {N : ℕ} (hN : 1 ≤ N) (z : Fin d → ℤ) :
    (fun i : Fin d => (z i : ℝ) / (N : ℝ)) ∈ cubeSet N z := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  intro i
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN0.le⟩

lemma kuhnPt_mem_cubeSet {N : ℕ} (hN : 1 ≤ N) (σ : KuhnSimplex d) (k : Fin (d + 1)) :
    kuhnPt N σ k ∈ cubeSet N σ.1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  intro i
  simp only [kuhnPt, kuhnVertex]
  split_ifs <;> push_cast <;>
    exact ⟨div_le_div_of_nonneg_right (by linarith) hN0.le,
           div_le_div_of_nonneg_right (by linarith) hN0.le⟩

lemma norm_sub_le_of_mem_cubeSet {N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ}
    {x y : Fin d → ℝ} (hx : x ∈ cubeSet N z) (hy : y ∈ cubeSet N z) :
    ‖x - y‖ ≤ 1 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨hx1, hx2⟩ := hx i
  obtain ⟨hy1, hy2⟩ := hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hdiff : ((z i : ℝ) + 1) / (N : ℝ) - (z i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    field_simp [hN0.ne']
    ring
  constructor <;> linarith

lemma dist_le_of_mem_cubeSet {N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ}
    {x y : Fin d → ℝ} (hx : x ∈ cubeSet N z) (hy : y ∈ cubeSet N z) :
    dist x y ≤ 1 / (N : ℝ) := by
  rw [dist_eq_norm]
  exact norm_sub_le_of_mem_cubeSet hN hx hy

/-- Euclidean floor-division parent cube of a `k`-refined lattice index `z'`. -/
def parentCube (k : ℕ) (z' : Fin d → ℤ) : Fin d → ℤ :=
  fun i => z' i / (k : ℤ)

lemma cubeSet_fine_subset_parent {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (z' : Fin d → ℤ) :
    cubeSet (k * N) z' ⊆ cubeSet N (parentCube k z') := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  intro x hx i
  obtain ⟨hlo, hhi⟩ := hx i
  have hdiv : (k : ℤ) * (z' i / (k : ℤ)) + z' i % (k : ℤ) = z' i :=
    Int.mul_ediv_add_emod (z' i) (k : ℤ)
  have hmod0 : 0 ≤ z' i % (k : ℤ) := Int.emod_nonneg (z' i) (by omega)
  have hmod1 : z' i % (k : ℤ) + 1 ≤ (k : ℤ) := Int.add_one_le_iff.mpr (Int.emod_lt_of_pos _ hkZ)
  have h1 : ((k : ℝ) * (parentCube k z' i : ℝ)) ≤ (z' i : ℝ) := by
    have hZ : (k : ℤ) * parentCube k z' i ≤ z' i := by
      unfold parentCube; omega
    exact_mod_cast hZ
  have h2 : (z' i : ℝ) + 1 ≤ (k : ℝ) * ((parentCube k z' i : ℝ) + 1) := by
    have hZ : z' i + 1 ≤ (k : ℤ) * (parentCube k z' i + 1) := by
      unfold parentCube
      have : (k : ℤ) * (z' i / (k : ℤ) + 1) = (k : ℤ) * (z' i / (k : ℤ)) + (k : ℤ) := by ring
      omega
    exact_mod_cast hZ
  have hkN0 : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  constructor
  · calc (parentCube k z' i : ℝ) / (N : ℝ)
        = ((k : ℝ) * (parentCube k z' i : ℝ)) / ((k : ℝ) * (N : ℝ)) := by
            field_simp [hk0.ne', hN0.ne']
      _ ≤ (z' i : ℝ) / ((k * N : ℕ) : ℝ) := by
            push_cast
            exact div_le_div_of_nonneg_right h1 (mul_pos hk0 hN0).le
      _ ≤ x i := hlo
  · calc x i ≤ ((z' i : ℝ) + 1) / ((k * N : ℕ) : ℝ) := hhi
      _ ≤ ((k : ℝ) * ((parentCube k z' i : ℝ) + 1)) / ((k : ℝ) * (N : ℝ)) := by
            push_cast
            exact div_le_div_of_nonneg_right h2 (mul_pos hk0 hN0).le
      _ = ((parentCube k z' i : ℝ) + 1) / (N : ℝ) := by
            field_simp [hk0.ne', hN0.ne']

lemma mem_refineCells_iff_parentCube {k : ℕ} (hk : 1 ≤ k)
    (Z : Finset (Fin d → ℤ)) (z' : Fin d → ℤ) :
    z' ∈ refineCells k Z ↔ parentCube k z' ∈ Z := by
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  simp only [refineCells, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · rintro ⟨z, q, hz, rfl⟩
    have hpeq : parentCube k (fun i => (k : ℤ) * z i + (q i).1) = z := by
      funext i
      unfold parentCube
      rw [Int.mul_add_ediv_left _ _ hkZ.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (q i).2), add_zero]
    rwa [hpeq]
  · intro hp
    let q : Fin d → Fin k := fun i =>
      ⟨(z' i % (k : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (z' i) hkZ.ne'
        have h1 := Int.emod_lt_of_pos (z' i) hkZ
        omega⟩
    refine ⟨parentCube k z', q, hp, ?_⟩
    funext i
    have h0 := Int.emod_nonneg (z' i) hkZ.ne'
    have hq : ((q i).1 : ℤ) = z' i % (k : ℤ) := Int.toNat_of_nonneg h0
    rw [hq]
    exact Int.mul_ediv_add_emod (z' i) (k : ℤ)

/-- Finiteness of lattice cubes inside a bounded set `Ω` at resolution `N ≥ 1`. -/
lemma finite_cubes_subset_of_isBounded {Ω : Set (Fin d → ℝ)} (hbdd : Bornology.IsBounded Ω)
    {N : ℕ} (hN : 1 ≤ N) :
    {z : Fin d → ℤ | cubeSet N z ⊆ Ω}.Finite := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  let M : ℤ := ⌈max R 0 * (N : ℝ)⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M
  refine box.finite_toSet.subset fun z hz => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hu : (fun j : Fin d => (z j : ℝ) / (N : ℝ)) ∈ Metric.closedBall (0 : Fin d → ℝ) R :=
    hR (hz (basePt_mem_cubeSet hN z))
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hi : |(z i : ℝ) / (N : ℝ)| ≤ max R 0 := by
    calc |(z i : ℝ) / (N : ℝ)| = ‖(z i : ℝ) / (N : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fun j : Fin d => (z j : ℝ) / (N : ℝ)‖ :=
          norm_le_pi_norm (fun j : Fin d => (z j : ℝ) / (N : ℝ)) i
      _ ≤ R := hu
      _ ≤ max R 0 := le_max_left _ _
  rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0] at hi
  have hle : |(z i : ℝ)| ≤ (M : ℝ) := by
    calc |(z i : ℝ)| ≤ max R 0 * (N : ℝ) := hi
      _ ≤ (⌈max R 0 * (N : ℝ)⌉ : ℝ) := Int.le_ceil _
      _ ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith
  rw [abs_le] at hle
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

/-- Finite set of integer lattice cubes at mesh `N` whose closed cube lies inside `Ω`. -/
def openCells (Ω : Set (Fin d → ℝ)) (hbdd : Bornology.IsBounded Ω) (N : ℕ) :
    Finset (Fin d → ℤ) :=
  if hN : 1 ≤ N then (finite_cubes_subset_of_isBounded hbdd hN).toFinset else ∅

lemma mem_openCells {Ω : Set (Fin d → ℝ)} {hbdd : Bornology.IsBounded Ω} {N : ℕ} (hN : 1 ≤ N)
    {z : Fin d → ℤ} :
    z ∈ openCells Ω hbdd N ↔ cubeSet N z ⊆ Ω := by
  simp [openCells, hN]

lemma refineCells_openCells_subset {Ω : Set (Fin d → ℝ)} (hbdd : Bornology.IsBounded Ω)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    refineCells k (openCells Ω hbdd N) ⊆ openCells Ω hbdd (k * N) := by
  have hkN : 1 ≤ k * N := Nat.mul_pos (by omega) (by omega)
  intro z' hz'
  rw [mem_openCells hkN]
  rw [mem_refineCells_iff_parentCube hk, mem_openCells hN] at hz'
  exact (cubeSet_fine_subset_parent hN hk z').trans hz'

/-- Every compact subset `K` of an open set `Ω` in a metric space admits a uniform radius `r₀ > 0`
such that `Metric.ball x r₀ ⊆ Ω` for all `x ∈ K`. -/
lemma exists_uniform_ball_subset_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {K Ω : Set X} (hK : IsCompact K) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, Metric.ball x r₀ ⊆ Ω := by
  classical
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ Ω := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x.1 (hsub x.2)
    exact ⟨ε / 2, half_pos hε, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hball⟩
  choose r hr_pos hr_sub using hrad
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hcov
  by_cases hne : s.Nonempty
  · refine ⟨s.inf' hne r, (Finset.lt_inf'_iff _).mpr fun x _ => hr_pos x, fun y hy z hz => ?_⟩
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
    apply hr_sub x
    rw [Metric.mem_ball] at hz hyx ⊢
    have hle : s.inf' hne r ≤ r x := Finset.inf'_le r hxs
    linarith [dist_triangle z y x.1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    exfalso
    simpa using hs hy

/-- Shared face vertices of a prism lateral face lie in both the inner spatial cube and its
spatial neighbor cube. -/
lemma prism_face_spatial_mem_both {N M : ℕ} (hN : 1 ≤ N)
    (t : Fin M) (z : Fin d → ℤ) (π : Equiv.Perm (Fin (d + 1))) (r : Fin (d + 2))
    (j : Fin (d + 1)) :
    let σ : KuhnSimplex (d + 1) := (Fin.cons (t.1 : ℤ) z, π)
    let u : Fin d → ℝ := fun i => (kuhnVertex σ (r.succAbove j) i.succ : ℝ) / (N : ℝ)
    u ∈ cubeSet N z ∧ u ∈ cubeSet N (fun i : Fin d => (kuhnNeighbor σ r).1.1 i.succ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  intro σ u
  constructor
  · intro i
    have hbase : σ.1 i.succ = z i := by simp [σ]
    dsimp only [u, kuhnVertex]
    rw [hbase]
    split_ifs <;> push_cast <;>
      exact ⟨div_le_div_of_nonneg_right (by linarith) hN0.le,
             div_le_div_of_nonneg_right (by linarith) hN0.le⟩
  · intro i
    have hface := congrFun (kuhnNeighbor_face_vertices σ r j) i.succ
    dsimp only [u]
    rw [← hface]
    dsimp only [kuhnVertex]
    split_ifs <;> push_cast <;>
      exact ⟨div_le_div_of_nonneg_right (by linarith) hN0.le,
             div_le_div_of_nonneg_right (by linarith) hN0.le⟩

lemma prism_face_time_mem_Icc {M : ℕ} (hM : 1 ≤ M)
    (t : Fin M) (z : Fin d → ℤ) (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 2)) :
    let σ : KuhnSimplex (d + 1) := (Fin.cons (t.1 : ℤ) z, π)
    let τ : ℝ := (kuhnVertex σ k 0 : ℝ) / (M : ℝ)
    (t.1 : ℝ) / (M : ℝ) ≤ τ ∧ τ ≤ ((t.1 : ℝ) + 1) / (M : ℝ) ∧ τ ∈ Set.Icc (0 : ℝ) 1 := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ht_le : (t.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast t.2
  intro σ τ
  have h0 : σ.1 0 = (t.1 : ℤ) := by simp [σ]
  have hbounds : (t.1 : ℝ) / (M : ℝ) ≤ τ ∧ τ ≤ ((t.1 : ℝ) + 1) / (M : ℝ) := by
    dsimp only [τ, kuhnVertex]
    rw [h0]
    split_ifs <;> push_cast <;>
      exact ⟨div_le_div_of_nonneg_right (by linarith) hM0.le,
             div_le_div_of_nonneg_right (by linarith) hM0.le⟩
  refine ⟨hbounds.1, hbounds.2, ?_, ?_⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hM0.le) hbounds.1
  · exact le_trans hbounds.2 ((div_le_one hM0).mpr ht_le)

/-- **Mesh Stabilization Theorem:**
If `Ω ⊆ (Fin d → ℝ)` is bounded and open, `f` is continuous, and `f` has no zeros on `frontier Ω`,
then there exists `N₀ ≥ 1` such that `cellDeg N (openCells Ω hbdd N) f` is independent of `N ≥ N₀`. -/
theorem cellDeg_openCells_stabilizes {Ω : Set (Fin d → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hfr : ∀ x ∈ frontier Ω, f x ≠ 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      cellDeg N (openCells Ω hbdd N) f = cellDeg N₀ (openCells Ω hbdd N₀) f := by
  classical
  have hcl_comp : IsCompact (closure Ω) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hbdd.closure⟩
  let K₀ : Set (Fin d → ℝ) := {x ∈ closure Ω | f x = 0}
  have hK₀_closed : IsClosed K₀ := isClosed_closure.inter (isClosed_eq hf continuous_const)
  have hK₀_comp : IsCompact K₀ := hcl_comp.of_isClosed_subset hK₀_closed fun _ h => h.1
  have hK₀_sub : K₀ ⊆ Ω := by
    intro x ⟨hxcl, hfx⟩
    by_contra hxnot
    have hxfr : x ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hxcl, hxnot⟩
    exact hfr x hxfr hfx
  obtain ⟨r₀, hr₀, hball_sub⟩ := exists_uniform_ball_subset_of_isCompact hK₀_comp hopen hK₀_sub
  let F_away : Set (Fin d → ℝ) := closure Ω \ (⋃ x ∈ K₀, Metric.ball x (r₀ / 2))
  have hF_closed : IsClosed F_away :=
    isClosed_closure.sdiff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hF_comp : IsCompact F_away := hcl_comp.of_isClosed_subset hF_closed Set.sdiff_subset
  have hF_nz : ∀ y ∈ F_away, f y ≠ 0 := by
    intro y ⟨hycl, hynot⟩ hfy
    apply hynot
    exact Set.mem_biUnion ⟨hycl, hfy⟩ (Metric.mem_ball_self (half_pos hr₀))
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ F_away, c ≤ ‖f y‖ := by
    by_cases hFne : F_away.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hF_comp.exists_isMinOn hFne hf.norm.continuousOn
      exact ⟨‖f y₀‖, norm_pos_iff.mpr (hF_nz y₀ hy₀), fun y hy => hmin hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      exact ⟨1, zero_lt_one, fun y hy => by rw [hFne] at hy; exact hy.elim⟩
  obtain ⟨c, hc_pos, hc_low⟩ := hc_ex
  -- Uniform continuity of `f` on the `1`-thickening `closedBall 0 (R + 2)` of `closure Ω`.
  obtain ⟨R, hR⟩ := hbdd.closure.subset_closedBall (0 : Fin d → ℝ)
  let B_big : Set (Fin d → ℝ) := Metric.closedBall 0 (max R 0 + 2)
  have hB_comp : IsCompact B_big := isCompact_closedBall 0 _
  have hcl_in_B : ∀ u ∈ closure Ω, ∀ v : Fin d → ℝ, ‖v - u‖ ≤ 1 → v ∈ B_big := by
    intro u hu v hvu
    rw [Metric.mem_closedBall, dist_zero_right]
    have huR : ‖u‖ ≤ max R 0 := by
      have h1 := hR hu
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + max R 0 := by linarith
      _ ≤ max R 0 + 2 := by linarith
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_comp.uniformContinuousOn_of_continuous hf.continuousOn) (c / 8) (by positivity)
  let δ₀ : ℝ := min (min δ 1) (r₀ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ_pos zero_lt_one) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ₀_pos
  let N₀ : ℕ := n₀ + 1
  have hN₀ : 1 ≤ N₀ := Nat.succ_pos n₀
  -- Key step: for ANY `N` with `1 / N < δ₀` and ANY `k ≥ 1`,
  -- `cellDeg (k * N) (openCells Ω hbdd (k * N)) f = cellDeg N (openCells Ω hbdd N) f`.
  have hstep : ∀ {N : ℕ} (hN : 1 ≤ N), 1 / (N : ℝ) < δ₀ → ∀ {k : ℕ} (hk : 1 ≤ k),
      cellDeg (k * N) (openCells Ω hbdd (k * N)) f = cellDeg N (openCells Ω hbdd N) f := by
    intro N hN hNδ k hk
    have hkN : 1 ≤ k * N := Nat.mul_pos (by omega) (by omega)
    have hN1 : 1 / (N : ℝ) ≤ 1 :=
      le_trans hNδ.le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hN_δ : 1 / (N : ℝ) < δ :=
      lt_of_lt_of_le hNδ (le_trans (min_le_left _ _) (min_le_left _ _))
    have hN_r : 1 / (N : ℝ) < r₀ / 4 := lt_of_lt_of_le hNδ (min_le_right _ _)
    have hkN_le : 1 / ((k * N : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
      have h1 : (N : ℝ) ≤ ((k * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact one_div_le_one_div_of_le hNpos h1
    -- Any point in `closure Ω` belonging to a coarse cube `z` with `¬ cubeSet N z ⊆ Ω` lies in `F_away`.
    have haway : ∀ (z : Fin d → ℤ) {u : Fin d → ℝ},
        u ∈ closure Ω → u ∈ cubeSet N z → ¬ (cubeSet N z ⊆ Ω) → u ∈ F_away := by
      intro z u hucl hucube hnsub
      refine ⟨hucl, fun hmem => ?_⟩
      obtain ⟨x, hxK, hux⟩ := Set.mem_iUnion₂.mp hmem
      have hex : ∃ p ∈ cubeSet N z, p ∉ Ω := by
        by_contra! hall; exact hnsub hall
      obtain ⟨p, hpcube, hpnot⟩ := hex
      apply hpnot
      apply hball_sub x hxK
      rw [Metric.mem_ball] at hux ⊢
      have hpu := dist_le_of_mem_cubeSet hN hpcube hucube
      linarith [dist_triangle p u x]
    let Z_coarse := openCells Ω hbdd N
    let Z_ref := refineCells k Z_coarse
    let Z_fine := openCells Ω hbdd (k * N)
    -- 1. Subdivision invariance on `Z_coarse`:
    have href_eq : cellDeg N Z_coarse f = cellDeg (k * N) Z_ref (plInterp N f) :=
      (cellDeg_refine_plInterp hN hk Z_coarse f).symm
    -- 2. Homotopy from `plInterp N f` to `f` on `Z_ref` at mesh `k * N`, `M = 1`:
    let H : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t u => (1 - t) • plInterp N f u + t • f u
    have hH1 : H 1 = f := by funext u; simp [H]
    have hH0 : H 0 = plInterp N f := by funext u; simp [H]
    have hhom : cellDeg (k * N) Z_ref f = cellDeg (k * N) Z_ref (plInterp N f) := by
      rw [← hH0, ← hH1]
      refine cellDeg_homotopy_eq (k * N) 1 le_rfl Z_ref H ?_
      intro t z' hz' π r σ hnb
      simp only [Nat.cast_one, div_one]
      let z'_nb : Fin d → ℤ := fun i => (kuhnNeighbor σ r).1.1 i.succ
      let u : Fin (d + 1) → Fin d → ℝ := fun j i =>
        (kuhnVertex σ (r.succAbove j) i.succ : ℝ) / ((k * N : ℕ) : ℝ)
      have hu_both : ∀ j : Fin (d + 1), u j ∈ cubeSet (k * N) z' ∧ u j ∈ cubeSet (k * N) z'_nb :=
        fun j => prism_face_spatial_mem_both hkN t z' π r j
      have hz'_in : cubeSet (k * N) z' ⊆ Ω :=
        (mem_openCells hkN).mp (refineCells_openCells_subset hbdd hN hk hz')
      have hu_cl : ∀ j : Fin (d + 1), u j ∈ closure Ω :=
        fun j => subset_closure (hz'_in (hu_both j).1)
      have hnb_not : ¬ (cubeSet N (parentCube k z'_nb) ⊆ Ω) := by
        intro hsub
        apply hnb
        rw [mem_refineCells_iff_parentCube hk, mem_openCells hN]
        exact hsub
      have hu0_F : u 0 ∈ F_away :=
        haway (parentCube k z'_nb) (hu_cl 0)
          (cubeSet_fine_subset_parent hN hk z'_nb (hu_both 0).2) hnb_not
      refine simplexValDeg_eq_zero_of_ball _ hc_pos (hc_low (u 0) hu0_F) fun j => ?_
      change ‖H (kuhnVertex σ (r.succAbove j) 0 : ℝ) (u j) - f (u 0)‖ ≤ c / 2
      have htime := (prism_face_time_mem_Icc (M := 1) le_rfl t z' π (r.succAbove j)).2.2
      simp only [Nat.cast_one, div_one] at htime
      have hpl_diff : ‖plInterp N f (u j) - f (u j)‖ ≤ c / 8 := by
        refine norm_plInterp_sub_le hN f (u j) (by positivity) fun v hv => ?_
        have hvB : v ∈ B_big := hcl_in_B (u j) (hu_cl j) v (hv.trans hN1)
        have hujB : u j ∈ B_big := hcl_in_B (u j) (hu_cl j) (u j) (by simp)
        exact (huc v hvB (u j) hujB (by rw [dist_eq_norm]; exact hv.trans_lt hN_δ)).le
      have hf_diff : ‖f (u j) - f (u 0)‖ ≤ c / 8 := by
        have hujB : u j ∈ B_big := hcl_in_B (u j) (hu_cl j) (u j) (by simp)
        have hu0B : u 0 ∈ B_big := hcl_in_B (u 0) (hu_cl 0) (u 0) (by simp)
        have hdist : dist (u j) (u 0) < δ :=
          (dist_le_of_mem_cubeSet hkN (hu_both j).1 (hu_both 0).1).trans_lt
            (lt_of_le_of_lt hkN_le hN_δ)
        exact (huc (u j) hujB (u 0) hu0B hdist).le
      have hH_rewrite : H (kuhnVertex σ (r.succAbove j) 0 : ℝ) (u j) - f (u 0) =
          (1 - (kuhnVertex σ (r.succAbove j) 0 : ℝ)) • (plInterp N f (u j) - f (u j)) +
            (f (u j) - f (u 0)) := by
        dsimp only [H]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hH_rewrite]
      calc ‖(1 - (kuhnVertex σ (r.succAbove j) 0 : ℝ)) • (plInterp N f (u j) - f (u j)) +
              (f (u j) - f (u 0))‖
          ≤ ‖(1 - (kuhnVertex σ (r.succAbove j) 0 : ℝ)) • (plInterp N f (u j) - f (u j))‖ +
              ‖f (u j) - f (u 0)‖ := norm_add_le _ _
        _ = (1 - (kuhnVertex σ (r.succAbove j) 0 : ℝ)) * ‖plInterp N f (u j) - f (u j)‖ +
              ‖f (u j) - f (u 0)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htime.2)]
        _ ≤ 1 * (c / 8) + c / 8 := add_le_add
            (mul_le_mul (by linarith [htime.1]) hpl_diff (norm_nonneg _) zero_le_one) hf_diff
        _ ≤ c / 2 := by linarith
    -- 3. Excision of `Z_fine \ Z_ref`:
    have hexc : cellDeg (k * N) Z_fine f = cellDeg (k * N) Z_ref f := by
      unfold cellDeg
      symm
      refine Finset.sum_subset (refineCells_openCells_subset hbdd hN hk) fun z' hz' hnot => ?_
      refine Finset.sum_eq_zero fun π _ => ?_
      have hz'_in : cubeSet (k * N) z' ⊆ Ω := (mem_openCells hkN).mp hz'
      have hpar_not : ¬ (cubeSet N (parentCube k z') ⊆ Ω) := by
        intro hsub
        apply hnot
        rw [mem_refineCells_iff_parentCube hk, mem_openCells hN]
        exact hsub
      have hv0_cl : kuhnPt (k * N) (z', π) 0 ∈ closure Ω :=
        subset_closure (hz'_in (kuhnPt_mem_cubeSet hkN (z', π) 0))
      have hv0_F : kuhnPt (k * N) (z', π) 0 ∈ F_away :=
        haway (parentCube k z') hv0_cl
          (cubeSet_fine_subset_parent hN hk z' (kuhnPt_mem_cubeSet hkN (z', π) 0)) hpar_not
      refine mul_eq_zero_of_right _
        (simplexValDeg_eq_zero_of_ball _ hc_pos (hc_low _ hv0_F) fun m => ?_)
      have hvm_cl : kuhnPt (k * N) (z', π) m ∈ closure Ω :=
        subset_closure (hz'_in (kuhnPt_mem_cubeSet hkN (z', π) m))
      have hvmB : kuhnPt (k * N) (z', π) m ∈ B_big :=
        hcl_in_B _ hvm_cl _ (by simp)
      have hv0B : kuhnPt (k * N) (z', π) 0 ∈ B_big :=
        hcl_in_B _ hv0_cl _ (by simp)
      have hdist : dist (kuhnPt (k * N) (z', π) m) (kuhnPt (k * N) (z', π) 0) < δ :=
        (dist_le_of_mem_cubeSet hkN (kuhnPt_mem_cubeSet hkN (z', π) m)
          (kuhnPt_mem_cubeSet hkN (z', π) 0)).trans_lt (lt_of_le_of_lt hkN_le hN_δ)
      exact (huc _ hvmB _ hv0B hdist).le.trans (by linarith)
    rw [hexc, hhom, ← href_eq]
  have hN₀_δ : 1 / (N₀ : ℝ) < δ₀ := by simpa [N₀] using hn₀
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hN_δ : 1 / (N : ℝ) < δ₀ := by
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
    exact (one_div_le_one_div_of_le hpos hle).trans_lt hN₀_δ
  have h1 := hstep hN1 hN_δ hN₀
  have h2 := hstep hN₀ hN₀_δ hN1
  rw [Nat.mul_comm] at h1
  exact h1.symm.trans h2

end LatticeCubes

/-! ## Bounded Open-Set Brouwer Degree -/

section OpenSetDegree

variable {d : ℕ}

/-- Brouwer degree of a continuous map `f : (Fin d → ℝ) → (Fin d → ℝ)` on a bounded open set `Ω`
with respect to `0` (meaningful when `∀ x ∈ frontier Ω, f x ≠ 0`). -/
def openDeg (Ω : Set (Fin d → ℝ)) (hbdd : Bornology.IsBounded Ω)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) : ℤ := by
  classical
  exact if h : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      cellDeg N (openCells Ω hbdd N) f = cellDeg N₀ (openCells Ω hbdd N₀) f then
    cellDeg h.choose (openCells Ω hbdd h.choose) f
  else 0

/-- For all sufficiently large mesh resolutions `N`, `openDeg Ω hbdd f` agrees with
`cellDeg N (openCells Ω hbdd N) f`. -/
theorem openDeg_eq_eventually {Ω : Set (Fin d → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hfr : ∀ x ∈ frontier Ω, f x ≠ 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      openDeg Ω hbdd f = cellDeg N (openCells Ω hbdd N) f := by
  classical
  have hex := cellDeg_openCells_stabilizes hopen hbdd hf hfr
  obtain ⟨h1, hspec⟩ := hex.choose_spec
  refine ⟨hex.choose, h1, fun N hN => ?_⟩
  unfold openDeg
  simp only [hex, ↓reduceDIte]
  exact (hspec N hN).symm

/-- If `f` has no zeros on `closure Ω`, its Brouwer degree on `Ω` vanishes. -/
theorem openDeg_eq_zero_of_no_zero {Ω : Set (Fin d → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hno : ∀ x ∈ closure Ω, f x ≠ 0) :
    openDeg Ω hbdd f = 0 := by
  have hfr : ∀ x ∈ frontier Ω, f x ≠ 0 := fun x hx => hno x hx.1
  obtain ⟨N₀, hN₀, heq⟩ := openDeg_eq_eventually hopen hbdd hf hfr
  have hcl_comp : IsCompact (closure Ω) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hbdd.closure⟩
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hcl_comp.exists_isMinOn hne hf.norm.continuousOn
    have hc : 0 < ‖f y₀‖ := norm_pos_iff.mpr (hno y₀ hy₀)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcl_comp.uniformContinuousOn_of_continuous hf.continuousOn) (‖f y₀‖ / 2) (half_pos hc)
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hδ
    let N := max N₀ (n₁ + 1)
    have hN1 : 1 ≤ N := le_trans hN₀ (le_max_left _ _)
    have hNδ : 1 / (N : ℝ) < δ := by
      have hle : (n₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ (n₁ + 1)
      have hpos : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
      exact (one_div_le_one_div_of_le hpos hle).trans_lt hn₁
    rw [heq N (le_max_left _ _)]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun π _ => ?_
    have hz_in : cubeSet N z ⊆ Ω := (mem_openCells hN1).mp hz
    have hm_cl : ∀ k, kuhnPt N (z, π) k ∈ closure Ω :=
      fun k => subset_closure (hz_in (kuhnPt_mem_cubeSet hN1 (z, π) k))
    refine mul_eq_zero_of_right _ (simplexValDeg_eq_zero_of_ball _ hc (hmin (hm_cl 0)) fun k => ?_)
    have hdist : dist (kuhnPt N (z, π) k) (kuhnPt N (z, π) 0) < δ :=
      (dist_le_of_mem_cubeSet hN1 (kuhnPt_mem_cubeSet hN1 (z, π) k)
        (kuhnPt_mem_cubeSet hN1 (z, π) 0)).trans_lt hNδ
    rw [← dist_eq_norm]
    exact (huc _ (hm_cl k) _ (hm_cl 0) hdist).le
  · rw [Set.not_nonempty_iff_eq_empty, closure_empty_iff] at hne
    rw [heq N₀ le_rfl]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hz_in : cubeSet N₀ z ⊆ Ω := (mem_openCells hN₀).mp hz
    have := hz_in (basePt_mem_cubeSet hN₀ z)
    rw [hne] at this
    exact this.elim

/-- **Excision Property:**
If `Ω₁ ⊆ Ω` are bounded open sets and `f` has no zeros on `closure Ω \ Ω₁`, then
`openDeg Ω hbdd f = openDeg Ω₁ hbdd₁ f`. -/
theorem openDeg_excision {Ω₁ Ω : Set (Fin d → ℝ)}
    (hopen₁ : IsOpen Ω₁) (hopen : IsOpen Ω)
    (hbdd₁ : Bornology.IsBounded Ω₁) (hbdd : Bornology.IsBounded Ω)
    (hsub : Ω₁ ⊆ Ω) {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hexc : ∀ x ∈ closure Ω \ Ω₁, f x ≠ 0) :
    openDeg Ω hbdd f = openDeg Ω₁ hbdd₁ f := by
  have hfr : ∀ x ∈ frontier Ω, f x ≠ 0 := by
    intro x hx
    rw [frontier, hopen.interior_eq] at hx
    exact hexc x ⟨hx.1, fun hx1 => hx.2 (hsub hx1)⟩
  have hfr₁ : ∀ x ∈ frontier Ω₁, f x ≠ 0 := by
    intro x hx
    rw [frontier, hopen₁.interior_eq] at hx
    exact hexc x ⟨closure_mono hsub hx.1, hx.2⟩
  obtain ⟨N₁, hN₁, heq₁⟩ := openDeg_eq_eventually hopen₁ hbdd₁ hf hfr₁
  obtain ⟨N₂, hN₂, heq₂⟩ := openDeg_eq_eventually hopen hbdd hf hfr
  have hcl_comp : IsCompact (closure Ω) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hbdd.closure⟩
  let F := closure Ω \ Ω₁
  have hF_comp : IsCompact F :=
    hcl_comp.of_isClosed_subset (isClosed_closure.sdiff hopen₁) Set.sdiff_subset
  by_cases hFne : F.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hF_comp.exists_isMinOn hFne hf.norm.continuousOn
    have hc : 0 < ‖f y₀‖ := norm_pos_iff.mpr (hexc y₀ hy₀)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcl_comp.uniformContinuousOn_of_continuous hf.continuousOn) (‖f y₀‖ / 4) (by positivity)
    obtain ⟨n₃, hn₃⟩ := exists_nat_one_div_lt hδ
    let N := max (max N₁ N₂) (n₃ + 1)
    have hN_pos : 1 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hNδ : 1 / (N : ℝ) < δ := by
      have hle : (n₃ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right (max N₁ N₂) (n₃ + 1)
      have hpos : (0 : ℝ) < (n₃ : ℝ) + 1 := by positivity
      exact (one_div_le_one_div_of_le hpos hle).trans_lt hn₃
    rw [heq₂ N (le_trans (le_max_right _ _) (le_max_left _ _)),
        heq₁ N (le_trans (le_max_left _ _) (le_max_left _ _))]
    have hcell_sub : openCells Ω₁ hbdd₁ N ⊆ openCells Ω hbdd N := by
      intro z hz
      rw [mem_openCells hN_pos] at hz ⊢
      exact hz.trans hsub
    symm
    refine Finset.sum_subset hcell_sub fun z hz hnot => Finset.sum_eq_zero fun π _ => ?_
    rw [mem_openCells hN_pos] at hz hnot
    have hex_p : ∃ p ∈ cubeSet N z, p ∉ Ω₁ := by by_contra! h; exact hnot h
    obtain ⟨p, hpcube, hpnot⟩ := hex_p
    have hpF : p ∈ F := ⟨subset_closure (hz hpcube), hpnot⟩
    have hm_cl : ∀ k, kuhnPt N (z, π) k ∈ closure Ω :=
      fun k => subset_closure (hz (kuhnPt_mem_cubeSet hN_pos (z, π) k))
    refine mul_eq_zero_of_right _ (simplexValDeg_eq_zero_of_ball _ hc (hmin hpF) fun k => ?_)
    have hdist : dist (kuhnPt N (z, π) k) p < δ :=
      (dist_le_of_mem_cubeSet hN_pos (kuhnPt_mem_cubeSet hN_pos (z, π) k) hpcube).trans_lt hNδ
    rw [← dist_eq_norm]
    exact (huc _ (hm_cl k) _ hpF.1 hdist).le.trans (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    have hΩeq : Ω = Ω₁ := Set.Subset.antisymm
      (fun x hx => by
        by_contra hnot
        have : x ∈ F := ⟨subset_closure hx, hnot⟩
        rw [hFne] at this
        exact this.elim) hsub
    subst hΩeq
    rfl

/-- **Disjoint-Union Additivity:**
For disjoint bounded open sets `Ω₁, Ω₂`, `openDeg (Ω₁ ∪ Ω₂) = openDeg Ω₁ + openDeg Ω₂`. -/
theorem openDeg_union_disjoint {Ω₁ Ω₂ : Set (Fin d → ℝ)}
    (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂)
    (hbdd₁ : Bornology.IsBounded Ω₁) (hbdd₂ : Bornology.IsBounded Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hfr₁ : ∀ x ∈ frontier Ω₁, f x ≠ 0) (hfr₂ : ∀ x ∈ frontier Ω₂, f x ≠ 0) :
    openDeg (Ω₁ ∪ Ω₂) (hbdd₁.union hbdd₂) f =
      openDeg Ω₁ hbdd₁ f + openDeg Ω₂ hbdd₂ f := by
  have hfrU : ∀ x ∈ frontier (Ω₁ ∪ Ω₂), f x ≠ 0 := by
    intro x hx
    have hsub := frontier_union_subset Ω₁ Ω₂ hx
    rcases hsub with h1 | h2
    · exact hfr₁ x h1.1
    · exact hfr₂ x h2.2
  obtain ⟨N₁, hN₁, heq₁⟩ := openDeg_eq_eventually hopen₁ hbdd₁ hf hfr₁
  obtain ⟨N₂, hN₂, heq₂⟩ := openDeg_eq_eventually hopen₂ hbdd₂ hf hfr₂
  obtain ⟨N₃, hN₃, heqU⟩ := openDeg_eq_eventually (hopen₁.union hopen₂) (hbdd₁.union hbdd₂) hf hfrU
  -- Any connected cube inside `Ω₁ ∪ Ω₂` lies wholly in `Ω₁` or wholly in `Ω₂`!
  have hcube_split : ∀ {N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ},
      cubeSet N z ⊆ Ω₁ ∪ Ω₂ → cubeSet N z ⊆ Ω₁ ∨ cubeSet N z ⊆ Ω₂ := by
    intro N hN z hsub
    have hcube_eq : cubeSet N z =
        Set.univ.pi fun i : Fin d =>
          Set.Icc ((z i : ℝ) / (N : ℝ)) (((z i : ℝ) + 1) / (N : ℝ)) := by
      ext x
      simp only [cubeSet, Set.mem_Icc, Set.mem_univ_pi, forall_and]
      rfl
    have hpre : IsPreconnected (cubeSet N z) := by
      rw [hcube_eq]
      exact isPreconnected_univ_pi fun _ => isPreconnected_Icc
    let p₀ := fun i : Fin d => (z i : ℝ) / (N : ℝ)
    have hp₀ : p₀ ∈ cubeSet N z := basePt_mem_cubeSet hN z
    rcases hsub hp₀ with hp1 | hp2
    · left
      by_contra hnot
      have hex2 : (cubeSet N z ∩ Ω₂).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hnot
        intro x hx
        rcases hsub hx with hx1 | hx2
        · exact hx1
        · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hx2⟩
      obtain ⟨w, _, hw1, hw2⟩ := hpre Ω₁ Ω₂ hopen₁ hopen₂ hsub ⟨p₀, hp₀, hp1⟩ hex2
      exact Set.disjoint_left.mp hdisj hw1 hw2
    · right
      by_contra hnot
      have hex1 : (cubeSet N z ∩ Ω₁).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hnot
        intro x hx
        rcases hsub hx with hx1 | hx2
        · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hx1⟩
        · exact hx2
      obtain ⟨w, _, hw1, hw2⟩ := hpre Ω₁ Ω₂ hopen₁ hopen₂ hsub hex1 ⟨p₀, hp₀, hp2⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
  let N := max (max N₁ N₂) N₃
  have hN : 1 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [heqU N (le_max_right _ _),
      heq₁ N (le_trans (le_max_left _ _) (le_max_left _ _)),
      heq₂ N (le_trans (le_max_right _ _) (le_max_left _ _))]
  have hcells_eq : openCells (Ω₁ ∪ Ω₂) (hbdd₁.union hbdd₂) N =
      openCells Ω₁ hbdd₁ N ∪ openCells Ω₂ hbdd₂ N := by
    ext z
    simp only [Finset.mem_union, mem_openCells hN]
    exact ⟨hcube_split hN, fun h => h.elim (fun h1 => h1.trans Set.subset_union_left)
      (fun h2 => h2.trans Set.subset_union_right)⟩
  have hcells_disj : Disjoint (openCells Ω₁ hbdd₁ N) (openCells Ω₂ hbdd₂ N) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_openCells hN] at hz1 hz2
    let p₀ := fun i : Fin d => (z i : ℝ) / (N : ℝ)
    exact Set.disjoint_left.mp hdisj (hz1 (basePt_mem_cubeSet hN z))
      (hz2 (basePt_mem_cubeSet hN z))
  unfold cellDeg
  rw [hcells_eq, Finset.sum_union hcells_disj]

lemma openDeg_congr_set {Ω₁ Ω₂ : Set (Fin d → ℝ)}
    {hbdd₁ : Bornology.IsBounded Ω₁} {hbdd₂ : Bornology.IsBounded Ω₂}
    (heq : Ω₁ = Ω₂) (f : (Fin d → ℝ) → (Fin d → ℝ)) :
    openDeg Ω₁ hbdd₁ f = openDeg Ω₂ hbdd₂ f := by
  subst heq
  rfl

/-- Finite pairwise-disjoint open union additivity of `openDeg`. -/
theorem openDeg_biUnion_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U : ι → Set (Fin d → ℝ)) (hopen : ∀ i ∈ s, IsOpen (U i))
    (hbdd : ∀ i, Bornology.IsBounded (U i))
    (hdisj : (↑s : Set ι).PairwiseDisjoint U)
    (hbddU : Bornology.IsBounded (⋃ i ∈ s, U i))
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : Continuous f)
    (hfr : ∀ i ∈ s, ∀ x ∈ frontier (U i), f x ≠ 0) :
    openDeg (⋃ i ∈ s, U i) hbddU f =
      ∑ i ∈ s, openDeg (U i) (hbdd i) f := by
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by simp
    have h0 : openDeg (∅ : Set (Fin d → ℝ)) Bornology.isBounded_empty f = 0 :=
      openDeg_eq_zero_of_no_zero isOpen_empty Bornology.isBounded_empty hf (by simp)
    rw [openDeg_congr_set (hbdd₂ := Bornology.isBounded_empty) hemp, h0, Finset.sum_empty]
  | insert a s ha ih =>
    have hsplit : (⋃ i ∈ insert a s, U i) = U a ∪ (⋃ i ∈ s, U i) := by ext x; simp
    have hbdd_rest : Bornology.IsBounded (⋃ i ∈ s, U i) :=
      hbddU.subset (by rw [hsplit]; exact Set.subset_union_right)
    have hopen_rest : IsOpen (⋃ i ∈ s, U i) :=
      isOpen_biUnion fun i hi => hopen i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (U a) (⋃ i ∈ s, U i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq => ha (heq ▸ hi))
    have hfr_rest : ∀ x ∈ frontier (⋃ i ∈ s, U i), f x ≠ 0 := by
      have hfr_sub : ∀ (t : Finset ι), frontier (⋃ i ∈ t, U i) ⊆ ⋃ i ∈ t, frontier (U i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t _ iht =>
          have hsp : (⋃ i ∈ insert b t, U i) = U b ∪ (⋃ i ∈ t, U i) := by ext x; simp
          rw [hsp]
          refine (frontier_union_subset _ _).trans fun x hx => ?_
          simp only [Set.mem_iUnion, Finset.mem_insert]
          rcases hx with h1 | h2
          · exact ⟨b, Or.inl rfl, h1.1⟩
          · obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (iht h2.2)
            exact ⟨i, Or.inr hit, hxi⟩
      intro x hx
      obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hfr_sub s hx)
      exact hfr i (Finset.mem_insert_of_mem his) x hxi
    have heqU : openDeg (⋃ i ∈ insert a s, U i) hbddU f =
        openDeg (U a ∪ ⋃ i ∈ s, U i) ((hbdd a).union hbdd_rest) f :=
      openDeg_congr_set hsplit f
    rw [heqU, openDeg_union_disjoint (hopen a (Finset.mem_insert_self a s)) hopen_rest
      (hbdd a) hbdd_rest hdisj_a hf
      (hfr a (Finset.mem_insert_self a s)) hfr_rest]
    rw [ih (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
           (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))) hbdd_rest
           (fun i hi => hfr i (Finset.mem_insert_of_mem hi))]
    rw [Finset.sum_insert ha]

/-- **Homotopy Invariance:**
If `H : ℝ × (Fin d → ℝ) → (Fin d → ℝ)` is continuous and `H (t, x) ≠ 0` for all `t ∈ [0, 1]` and
`x ∈ frontier Ω`, then `openDeg Ω hbdd (fun x => H (1, x)) = openDeg Ω hbdd (fun x => H (0, x))`. -/
theorem openDeg_homotopy {Ω : Set (Fin d → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {H : ℝ × (Fin d → ℝ) → (Fin d → ℝ)} (hH : Continuous H)
    (hfr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ 0) :
    openDeg Ω hbdd (fun x => H (1, x)) = openDeg Ω hbdd (fun x => H (0, x)) := by
  classical
  have hH1 : Continuous fun x => H (1, x) := hH.comp (continuous_const.prodMk continuous_id)
  have hH0 : Continuous fun x => H (0, x) := hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨N₁, hN₁, heq₁⟩ :=
    openDeg_eq_eventually hopen hbdd hH1 (hfr 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨N₂, hN₂, heq₀⟩ :=
    openDeg_eq_eventually hopen hbdd hH0 (hfr 0 ⟨le_rfl, zero_le_one⟩)
  have hcl_comp : IsCompact (closure Ω) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hbdd.closure⟩
  have hIcc_comp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  let P_box : Set (ℝ × (Fin d → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ closure Ω
  have hP_comp : IsCompact P_box := hIcc_comp.prod hcl_comp
  -- Compact projected zero set `K₀ := {x ∈ closure Ω | ∃ t ∈ [0, 1], H (t, x) = 0} ⊆ Ω`.
  let Z_set : Set (ℝ × (Fin d → ℝ)) := {p ∈ P_box | H p = 0}
  have hZ_closed : IsClosed Z_set :=
    (isClosed_Icc.prod isClosed_closure).inter (isClosed_eq hH continuous_const)
  have hZ_comp : IsCompact Z_set := hP_comp.of_isClosed_subset hZ_closed fun _ h => h.1
  let K₀ : Set (Fin d → ℝ) := Prod.snd '' Z_set
  have hK₀_comp : IsCompact K₀ := hZ_comp.image continuous_snd
  have hK₀_sub : K₀ ⊆ Ω := by
    rintro x ⟨⟨t, y⟩, ⟨⟨ht, hycl⟩, h0⟩, rfl⟩
    by_contra hynot
    have hyfr : y ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hycl, hynot⟩
    exact hfr t ht y hyfr h0
  obtain ⟨r₀, hr₀, hball_sub⟩ := exists_uniform_ball_subset_of_isCompact hK₀_comp hopen hK₀_sub
  let F_away : Set (Fin d → ℝ) := closure Ω \ (⋃ x ∈ K₀, Metric.ball x (r₀ / 2))
  have hF_closed : IsClosed F_away :=
    isClosed_closure.sdiff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hF_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ F_away) :=
    hIcc_comp.prod (hcl_comp.of_isClosed_subset hF_closed Set.sdiff_subset)
  have hF_nz : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ F_away, H p ≠ 0 := by
    rintro ⟨t, y⟩ ⟨ht, hycl, hynot⟩ h0
    apply hynot
    have hyK : y ∈ K₀ := ⟨(t, y), ⟨⟨ht, hycl⟩, h0⟩, rfl⟩
    exact Set.mem_biUnion hyK (Metric.mem_ball_self (half_pos hr₀))
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ F_away, c ≤ ‖H p‖ := by
    by_cases hne : (Set.Icc (0 : ℝ) 1 ×ˢ F_away).Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hF_comp.exists_isMinOn hne hH.norm.continuousOn
      exact ⟨‖H p₀‖, norm_pos_iff.mpr (hF_nz p₀ hp₀), fun p hp => hmin hp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun p hp => by rw [hne] at hp; exact hp.elim⟩
  obtain ⟨c, hc_pos, hc_low⟩ := hc_ex
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hP_comp.uniformContinuousOn_of_continuous hH.continuousOn) (c / 4) (by positivity)
  let δ₀ : ℝ := min δ (r₀ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  obtain ⟨n₃, hn₃⟩ := exists_nat_one_div_lt hδ₀_pos
  let N := max (max N₁ N₂) (n₃ + 1)
  have hN : 1 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hNδ₀ : 1 / (N : ℝ) < δ₀ := by
    have hle : (n₃ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right (max N₁ N₂) (n₃ + 1)
    have hpos : (0 : ℝ) < (n₃ : ℝ) + 1 := by positivity
    exact (one_div_le_one_div_of_le hpos hle).trans_lt hn₃
  have hN_δ : 1 / (N : ℝ) < δ := lt_of_lt_of_le hNδ₀ (min_le_left _ _)
  have hN_r : 1 / (N : ℝ) < r₀ / 4 := lt_of_lt_of_le hNδ₀ (min_le_right _ _)
  let M := n₃ + 1
  have hM : 1 ≤ M := Nat.succ_pos n₃
  have hM_δ : 1 / (M : ℝ) < δ := by
    have hM_eq : (M : ℝ) = (n₃ : ℝ) + 1 := by simp [M]
    rw [hM_eq]
    exact lt_of_lt_of_le hn₃ (min_le_left _ _)
  rw [heq₁ N (le_trans (le_max_left _ _) (le_max_left _ _)),
      heq₀ N (le_trans (le_max_right _ _) (le_max_left _ _))]
  refine cellDeg_homotopy_eq N M hM (openCells Ω hbdd N) (fun t x => H (t, x)) ?_
  intro t z hz π r σ hnb
  let z_nb : Fin d → ℤ := fun i => (kuhnNeighbor σ r).1.1 i.succ
  let u : Fin (d + 1) → Fin d → ℝ := fun j i =>
    (kuhnVertex σ (r.succAbove j) i.succ : ℝ) / (N : ℝ)
  let τ : Fin (d + 1) → ℝ := fun j =>
    (kuhnVertex σ (r.succAbove j) 0 : ℝ) / (M : ℝ)
  have hu_both : ∀ j, u j ∈ cubeSet N z ∧ u j ∈ cubeSet N z_nb :=
    fun j => prism_face_spatial_mem_both hN t z π r j
  have hτ_bnds : ∀ j, (t.1 : ℝ) / (M : ℝ) ≤ τ j ∧ τ j ≤ ((t.1 : ℝ) + 1) / (M : ℝ) ∧
      τ j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j => prism_face_time_mem_Icc hM t z π (r.succAbove j)
  have hz_in : cubeSet N z ⊆ Ω := (mem_openCells hN).mp hz
  have hu_cl : ∀ j, u j ∈ closure Ω := fun j => subset_closure (hz_in (hu_both j).1)
  have hnb_not : ¬ (cubeSet N z_nb ⊆ Ω) := fun hsub => hnb ((mem_openCells hN).mpr hsub)
  have hu0_F : u 0 ∈ F_away := by
    refine ⟨hu_cl 0, fun hmem => ?_⟩
    obtain ⟨x, hxK, hux⟩ := Set.mem_iUnion₂.mp hmem
    have hex : ∃ p ∈ cubeSet N z_nb, p ∉ Ω := by by_contra! h; exact hnb_not h
    obtain ⟨p, hpcube, hpnot⟩ := hex
    apply hpnot
    apply hball_sub x hxK
    rw [Metric.mem_ball] at hux ⊢
    have hpu := dist_le_of_mem_cubeSet hN hpcube (hu_both 0).2
    linarith [dist_triangle p (u 0) x]
  refine simplexValDeg_eq_zero_of_ball _ hc_pos
    (hc_low (τ 0, u 0) ⟨(hτ_bnds 0).2.2, hu0_F⟩) fun j => ?_
  change ‖H (τ j, u j) - H (τ 0, u 0)‖ ≤ c / 2
  have hpj : (τ j, u j) ∈ P_box := ⟨(hτ_bnds j).2.2, hu_cl j⟩
  have hp0 : (τ 0, u 0) ∈ P_box := ⟨(hτ_bnds 0).2.2, hu_cl 0⟩
  have hdist : dist (τ j, u j) (τ 0, u 0) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, (dist_le_of_mem_cubeSet hN (hu_both j).1 (hu_both 0).1).trans_lt hN_δ⟩
    rw [Real.dist_eq, abs_lt]
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hstep_M : ((t.1 : ℝ) + 1) / (M : ℝ) - (t.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
      field_simp [hM0.ne']; ring
    obtain ⟨h1, h2, _⟩ := hτ_bnds j
    obtain ⟨h3, h4, _⟩ := hτ_bnds 0
    constructor <;> linarith
  rw [← dist_eq_norm]
  exact (huc _ hpj _ hp0 hdist).le.trans (by linarith)

/-- If a single coordinate `i` of all vertices `w k` is bounded below by `c > 0`, then
`simplexValDeg w = 0`. -/
lemma simplexValDeg_zero_of_pos_lower (w : Fin (d + 1) → Fin d → ℝ) (i : Fin d)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ w k i) : simplexValDeg w = 0 := by
  obtain ⟨δ, hd, hδ⟩ := simplexValDeg_eq_eventually w
  obtain ⟨ε, he, h⟩ := exists_between (lt_min (lt_min hd zero_lt_one) hc)
  obtain ⟨h12, h3⟩ := lt_min_iff.mp h
  obtain ⟨h1a, h1b⟩ := lt_min_iff.mp h12
  rw [(hδ ε he h1a).2]
  split
  · rename_i hex
    obtain ⟨lam, hl, hp⟩ := hex
    obtain ⟨hsum, hv⟩ := (homMat_mulVec_eq_iff _ _ _).mp hl
    have ht : c ≤ perturbVec d ε i := by
      calc c = (∑ k, lam k) * c := by rw [hsum, one_mul]
        _ = ∑ k, c * lam k := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ ≤ ∑ k, w k i * lam k := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (hlow k) (hp k).le
        _ = perturbVec d ε i := hv i
    have hpow : perturbVec d ε i ≤ ε := by
      unfold perturbVec
      rw [pow_succ]
      exact mul_le_of_le_one_left he.le (pow_le_one₀ he.le h1b.le)
    linarith
  · rfl

/-- Standard open ambient box `(-2, 2)^d` strictly containing the unit cube `[0, 1]^d`. -/
def bigOpenBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioo (-2 : ℝ) 2

lemma isOpen_bigOpenBox (d : ℕ) : IsOpen (bigOpenBox d) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma isBounded_bigOpenBox (d : ℕ) : Bornology.IsBounded (bigOpenBox d) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mpr ⟨2, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  obtain ⟨h1, h2⟩ := hx i trivial
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨h1.le, h2.le⟩

lemma mem_bigOpenBox_of_Icc {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    x ∈ bigOpenBox d :=
  fun i _ => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- **Normalization on `(-2, 2)^d`:**
For any continuous map `f : (Fin d → ℝ) → (Fin d → ℝ)` taking values in `[0, 1]^d`, the
displacement `u ↦ u - f u` has no zeros outside `[0, 1]^d` and `openDeg (-2, 2)^d = 1`. -/
theorem openDeg_displacement_bigBox (d : ℕ)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf_cont : Continuous f)
    (hf_box : ∀ u i, f u i ∈ Set.Icc (0 : ℝ) 1) :
    openDeg (bigOpenBox d) (isBounded_bigOpenBox d) (fun u => u - f u) = 1 := by
  let g := fun u : Fin d → ℝ => u - f u
  have hg_cont : Continuous g := continuous_id.sub hf_cont
  have hzero_in : ∀ u, g u = 0 → ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu i
    have hi : u i = f u i := sub_eq_zero.mp (congrFun hu i)
    rw [hi]
    exact hf_box u i
  have hfr : ∀ u ∈ frontier (bigOpenBox d), g u ≠ 0 := by
    intro u hu h0
    rw [frontier, (isOpen_bigOpenBox d).interior_eq] at hu
    exact hu.2 (mem_bigOpenBox_of_Icc (hzero_in u h0))
  obtain ⟨N₀, hN₀, heq⟩ :=
    openDeg_eq_eventually (isOpen_bigOpenBox d) (isBounded_bigOpenBox d) hg_cont hfr
  let N := max N₀ 2
  have hN1 : 1 ≤ N := le_trans hN₀ (le_max_left _ _)
  have hN2 : 2 ≤ N := le_max_right _ _
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [heq N (le_max_left _ _), ← cellDeg_displacement hN1 f hf_box]
  have hsub : openCells (bigOpenBox d) (isBounded_bigOpenBox d) N ⊆ degreeCells d N := by
    intro z hz
    rw [mem_openCells hN1] at hz
    rw [mem_degreeCells]
    intro i
    have h0 := (hz (basePt_mem_cubeSet hN1 z)) i trivial
    rw [Set.mem_Ioo, lt_div_iff₀ hN0, div_lt_iff₀ hN0] at h0
    have hlo : -(2 * (N : ℤ)) < z i := by exact_mod_cast h0.1
    have hhi : z i < 2 * (N : ℤ) := by exact_mod_cast h0.2
    omega
  unfold cellDeg
  refine Finset.sum_subset hsub fun z hz hnot => Finset.sum_eq_zero fun π _ => ?_
  rw [mem_openCells hN1] at hnot
  have hex : ∃ i : Fin d, ¬ (-2 < (z i : ℝ) / (N : ℝ) ∧ ((z i : ℝ) + 1) / (N : ℝ) < 2) := by
    by_contra! hall
    apply hnot
    intro x hx i _
    exact ⟨lt_of_lt_of_le (hall i).1 (hx i).1, lt_of_le_of_lt (hx i).2 (hall i).2⟩
  obtain ⟨i, hbad⟩ := hex
  have hor : z i ≤ -(2 * (N : ℤ)) ∨ 2 * (N : ℤ) - 1 ≤ z i := by
    by_contra! hmid
    apply hbad
    rw [lt_div_iff₀ hN0, div_lt_iff₀ hN0]
    have h1 : -(2 * (N : ℝ)) < (z i : ℝ) := by exact_mod_cast hmid.1
    have h2 : (z i : ℝ) + 1 < 2 * (N : ℝ) := by
      have : z i + 1 ≤ 2 * (N : ℤ) - 1 := by omega
      have hcast : (z i : ℝ) + 1 ≤ 2 * (N : ℝ) - 1 := by exact_mod_cast this
      linarith
    exact ⟨by linarith, h2⟩
  rcases hor with hlo | hhi
  · refine mul_eq_zero_of_right _ (simplexValDeg_zero_of_sign _ i (Or.inl fun k => ?_))
    have hpt := (kuhnPt_mem_cubeSet hN1 (z, π) k i).2
    have hle : ((z i : ℝ) + 1) / (N : ℝ) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hN0.le
      have hZ : z i + 1 ≤ 0 := by omega
      exact_mod_cast hZ
    have hfb := (hf_box (kuhnPt N (z, π) k) i).1
    change kuhnPt N (z, π) k i - f (kuhnPt N (z, π) k) i ≤ 0
    linarith
  · refine mul_eq_zero_of_right _
      (simplexValDeg_zero_of_pos_lower _ i (c := 1 / 2) (by norm_num) fun k => ?_)
    have hpt := (kuhnPt_mem_cubeSet hN1 (z, π) k i).1
    have hge : (3 : ℝ) / 2 ≤ (z i : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN0]
      have hZ : 3 * (N : ℤ) ≤ (z i) * 2 := by omega
      exact_mod_cast hZ
    have hfb := (hf_box (kuhnPt N (z, π) k) i).2
    change (1 : ℝ) / 2 ≤ kuhnPt N (z, π) k i - f (kuhnPt N (z, π) k) i
    linarith

/-- **Point-Translation `+1` Normalization:**
For any bounded open set `Ω ⊆ (Fin d → ℝ)` and `xStar ∈ Ω` with `xStar ∈ [0, 1]^d`,
`openDeg Ω hbdd (fun u => u - xStar) = 1`. -/
theorem openDeg_sub_const {Ω : Set (Fin d → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {xStar : Fin d → ℝ}
    (hxΩ : xStar ∈ Ω) (hxBox : ∀ i, xStar i ∈ Set.Icc (0 : ℝ) 1) :
    openDeg Ω hbdd (fun u => u - xStar) = 1 := by
  let Ω₀ := Ω ∩ bigOpenBox d
  have hopen₀ : IsOpen Ω₀ := hopen.inter (isOpen_bigOpenBox d)
  have hbdd₀ : Bornology.IsBounded Ω₀ := hbdd.subset Set.inter_subset_left
  have hx₀ : xStar ∈ Ω₀ := ⟨hxΩ, mem_bigOpenBox_of_Icc hxBox⟩
  have hg_cont : Continuous (fun u : Fin d → ℝ => u - xStar) :=
    continuous_id.sub continuous_const
  have hexc1 : openDeg Ω hbdd (fun u => u - xStar) = openDeg Ω₀ hbdd₀ (fun u => u - xStar) :=
    openDeg_excision hopen₀ hopen hbdd₀ hbdd Set.inter_subset_left hg_cont
      fun u ⟨_, hunot⟩ h0 => hunot (sub_eq_zero.mp h0 ▸ hx₀)
  have hexc2 : openDeg (bigOpenBox d) (isBounded_bigOpenBox d) (fun u => u - xStar) =
      openDeg Ω₀ hbdd₀ (fun u => u - xStar) :=
    openDeg_excision hopen₀ (isOpen_bigOpenBox d) hbdd₀ (isBounded_bigOpenBox d)
      Set.inter_subset_right hg_cont
      fun u ⟨_, hunot⟩ h0 => hunot (sub_eq_zero.mp h0 ▸ hx₀)
  rw [hexc1, ← hexc2]
  exact openDeg_displacement_bigBox d continuous_const fun _ => hxBox

end OpenSetDegree

/-! ## Finite-Index Space Wrapper (`J → ℝ`) -/

section FiniteIndexDegree

variable {J : Type*} [Fintype J]

/-- Isometric coordinate homeomorphism `(Fin (Fintype.card J) → ℝ) ≃ₜ (J → ℝ)`. -/
def finToPiHomeomorph (J : Type*) [Fintype J] :
    (Fin (Fintype.card J) → ℝ) ≃ₜ (J → ℝ) where
  toFun x j := x (Fintype.equivFin J j)
  invFun y i := y ((Fintype.equivFin J).symm i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp
  continuous_toFun := continuous_pi fun j => continuous_apply (Fintype.equivFin J j)
  continuous_invFun := continuous_pi fun i => continuous_apply ((Fintype.equivFin J).symm i)

lemma finToPiHomeomorph_apply (x : Fin (Fintype.card J) → ℝ) (j : J) :
    finToPiHomeomorph J x j = x (Fintype.equivFin J j) := rfl

lemma finToPiHomeomorph_symm_apply (y : J → ℝ) (i : Fin (Fintype.card J)) :
    (finToPiHomeomorph J).symm y i = y ((Fintype.equivFin J).symm i) := rfl

lemma norm_finToPiHomeomorph (x : Fin (Fintype.card J) → ℝ) :
    ‖finToPiHomeomorph J x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    rw [finToPiHomeomorph_apply]
    exact norm_le_pi_norm x (Fintype.equivFin J j)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h := norm_le_pi_norm (finToPiHomeomorph J x) ((Fintype.equivFin J).symm i)
    rwa [finToPiHomeomorph_apply, Equiv.apply_symm_apply] at h

lemma dist_finToPiHomeomorph (x₁ x₂ : Fin (Fintype.card J) → ℝ) :
    dist (finToPiHomeomorph J x₁) (finToPiHomeomorph J x₂) = dist x₁ x₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : finToPiHomeomorph J x₁ - finToPiHomeomorph J x₂ = finToPiHomeomorph J (x₁ - x₂) := by
    funext j; simp [finToPiHomeomorph_apply]
  rw [hsub, norm_finToPiHomeomorph]

lemma isBounded_preimage_finToPi {Ω : Set (J → ℝ)} (hbdd : Bornology.IsBounded Ω) :
    Bornology.IsBounded (finToPiHomeomorph J ⁻¹' Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : J → ℝ)
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun x hx => ?_⟩
  have h0 : finToPiHomeomorph J 0 = 0 := by funext j; simp [finToPiHomeomorph_apply]
  have hm := hR hx
  rw [Metric.mem_closedBall, ← h0, dist_finToPiHomeomorph] at hm
  exact hm

/-- Brouwer degree of `f : (J → ℝ) → (J → ℝ)` on a bounded open set `Ω ⊆ (J → ℝ)`. -/
def finiteOpenDeg (Ω : Set (J → ℝ)) (hbdd : Bornology.IsBounded Ω)
    (f : (J → ℝ) → (J → ℝ)) : ℤ :=
  openDeg (finToPiHomeomorph J ⁻¹' Ω) (isBounded_preimage_finToPi hbdd)
    (fun x => (finToPiHomeomorph J).symm (f (finToPiHomeomorph J x)))

lemma symm_zero_iff_finToPi {v : J → ℝ} :
    (finToPiHomeomorph J).symm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    have := congrFun h (Fintype.equivFin J j)
    simpa [finToPiHomeomorph_symm_apply] using this
  · rintro rfl; funext i; simp [finToPiHomeomorph_symm_apply]

theorem finiteOpenDeg_eq_zero_of_no_zero {Ω : Set (J → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {f : (J → ℝ) → (J → ℝ)} (hf : Continuous f)
    (hno : ∀ u ∈ closure Ω, f u ≠ 0) :
    finiteOpenDeg Ω hbdd f = 0 := by
  refine openDeg_eq_zero_of_no_zero (hopen.preimage (finToPiHomeomorph J).continuous)
    (isBounded_preimage_finToPi hbdd)
    ((finToPiHomeomorph J).symm.continuous.comp (hf.comp (finToPiHomeomorph J).continuous)) ?_
  intro x hx h0
  rw [← (finToPiHomeomorph J).preimage_closure] at hx
  exact hno _ hx (symm_zero_iff_finToPi.mp h0)

theorem finiteOpenDeg_excision {Ω₁ Ω : Set (J → ℝ)}
    (hopen₁ : IsOpen Ω₁) (hopen : IsOpen Ω)
    (hbdd₁ : Bornology.IsBounded Ω₁) (hbdd : Bornology.IsBounded Ω)
    (hsub : Ω₁ ⊆ Ω) {f : (J → ℝ) → (J → ℝ)} (hf : Continuous f)
    (hexc : ∀ u ∈ closure Ω \ Ω₁, f u ≠ 0) :
    finiteOpenDeg Ω hbdd f = finiteOpenDeg Ω₁ hbdd₁ f := by
  refine openDeg_excision
    (hopen₁.preimage (finToPiHomeomorph J).continuous)
    (hopen.preimage (finToPiHomeomorph J).continuous)
    (isBounded_preimage_finToPi hbdd₁)
    (isBounded_preimage_finToPi hbdd)
    (Set.preimage_mono hsub)
    ((finToPiHomeomorph J).symm.continuous.comp (hf.comp (finToPiHomeomorph J).continuous)) ?_
  intro x ⟨hxcl, hxnot⟩ h0
  rw [← (finToPiHomeomorph J).preimage_closure] at hxcl
  exact hexc _ ⟨hxcl, hxnot⟩ (symm_zero_iff_finToPi.mp h0)

lemma finiteOpenDeg_congr_set {Ω₁ Ω₂ : Set (J → ℝ)}
    {hbdd₁ : Bornology.IsBounded Ω₁} {hbdd₂ : Bornology.IsBounded Ω₂}
    (heq : Ω₁ = Ω₂) (f : (J → ℝ) → (J → ℝ)) :
    finiteOpenDeg Ω₁ hbdd₁ f = finiteOpenDeg Ω₂ hbdd₂ f := by
  subst heq
  rfl

theorem finiteOpenDeg_union_disjoint {Ω₁ Ω₂ : Set (J → ℝ)}
    (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂)
    (hbdd₁ : Bornology.IsBounded Ω₁) (hbdd₂ : Bornology.IsBounded Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂)
    {f : (J → ℝ) → (J → ℝ)} (hf : Continuous f)
    (hfr₁ : ∀ u ∈ frontier Ω₁, f u ≠ 0) (hfr₂ : ∀ u ∈ frontier Ω₂, f u ≠ 0) :
    finiteOpenDeg (Ω₁ ∪ Ω₂) (hbdd₁.union hbdd₂) f =
      finiteOpenDeg Ω₁ hbdd₁ f + finiteOpenDeg Ω₂ hbdd₂ f := by
  unfold finiteOpenDeg
  have hpre : finToPiHomeomorph J ⁻¹' (Ω₁ ∪ Ω₂) =
      (finToPiHomeomorph J ⁻¹' Ω₁) ∪ (finToPiHomeomorph J ⁻¹' Ω₂) := rfl
  rw [openDeg_congr_set (hbdd₂ := (isBounded_preimage_finToPi hbdd₁).union
    (isBounded_preimage_finToPi hbdd₂)) hpre]
  refine openDeg_union_disjoint
    (hopen₁.preimage (finToPiHomeomorph J).continuous)
    (hopen₂.preimage (finToPiHomeomorph J).continuous)
    (isBounded_preimage_finToPi hbdd₁)
    (isBounded_preimage_finToPi hbdd₂)
    (hdisj.preimage _)
    ((finToPiHomeomorph J).symm.continuous.comp (hf.comp (finToPiHomeomorph J).continuous))
    (fun x hx h0 => by
      rw [← (finToPiHomeomorph J).preimage_frontier] at hx
      exact hfr₁ _ hx (symm_zero_iff_finToPi.mp h0))
    (fun x hx h0 => by
      rw [← (finToPiHomeomorph J).preimage_frontier] at hx
      exact hfr₂ _ hx (symm_zero_iff_finToPi.mp h0))

theorem finiteOpenDeg_biUnion_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U : ι → Set (J → ℝ)) (hopen : ∀ i ∈ s, IsOpen (U i))
    (hbdd : ∀ i, Bornology.IsBounded (U i))
    (hdisj : (↑s : Set ι).PairwiseDisjoint U)
    (hbddU : Bornology.IsBounded (⋃ i ∈ s, U i))
    {f : (J → ℝ) → (J → ℝ)} (hf : Continuous f)
    (hfr : ∀ i ∈ s, ∀ u ∈ frontier (U i), f u ≠ 0) :
    finiteOpenDeg (⋃ i ∈ s, U i) hbddU f =
      ∑ i ∈ s, finiteOpenDeg (U i) (hbdd i) f := by
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by simp
    have h0 : finiteOpenDeg (∅ : Set (J → ℝ)) Bornology.isBounded_empty f = 0 :=
      finiteOpenDeg_eq_zero_of_no_zero isOpen_empty Bornology.isBounded_empty hf (by simp)
    rw [finiteOpenDeg_congr_set (hbdd₂ := Bornology.isBounded_empty) hemp, h0, Finset.sum_empty]
  | insert a s ha ih =>
    have hsplit : (⋃ i ∈ insert a s, U i) = U a ∪ (⋃ i ∈ s, U i) := by ext x; simp
    have hbdd_rest : Bornology.IsBounded (⋃ i ∈ s, U i) :=
      hbddU.subset (by rw [hsplit]; exact Set.subset_union_right)
    have hopen_rest : IsOpen (⋃ i ∈ s, U i) :=
      isOpen_biUnion fun i hi => hopen i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (U a) (⋃ i ∈ s, U i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq => ha (heq ▸ hi))
    have hfr_rest : ∀ u ∈ frontier (⋃ i ∈ s, U i), f u ≠ 0 := by
      have hfr_sub : ∀ (t : Finset ι), frontier (⋃ i ∈ t, U i) ⊆ ⋃ i ∈ t, frontier (U i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t _ iht =>
          have hsp : (⋃ i ∈ insert b t, U i) = U b ∪ (⋃ i ∈ t, U i) := by ext x; simp
          rw [hsp]
          refine (frontier_union_subset _ _).trans fun x hx => ?_
          simp only [Set.mem_iUnion, Finset.mem_insert]
          rcases hx with h1 | h2
          · exact ⟨b, Or.inl rfl, h1.1⟩
          · obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (iht h2.2)
            exact ⟨i, Or.inr hit, hxi⟩
      intro u hu
      obtain ⟨i, his, hui⟩ := Set.mem_iUnion₂.mp (hfr_sub s hu)
      exact hfr i (Finset.mem_insert_of_mem his) u hui
    have heqU : finiteOpenDeg (⋃ i ∈ insert a s, U i) hbddU f =
        finiteOpenDeg (U a ∪ ⋃ i ∈ s, U i) ((hbdd a).union hbdd_rest) f :=
      finiteOpenDeg_congr_set hsplit f
    rw [heqU, finiteOpenDeg_union_disjoint (hopen a (Finset.mem_insert_self a s)) hopen_rest
      (hbdd a) hbdd_rest hdisj_a hf
      (hfr a (Finset.mem_insert_self a s)) hfr_rest]
    rw [ih (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
           (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))) hbdd_rest
           (fun i hi => hfr i (Finset.mem_insert_of_mem hi))]
    rw [Finset.sum_insert ha]

theorem finiteOpenDeg_homotopy {Ω : Set (J → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {H : ℝ × (J → ℝ) → (J → ℝ)} (hH : Continuous H)
    (hfr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier Ω, H (t, u) ≠ 0) :
    finiteOpenDeg Ω hbdd (fun u => H (1, u)) = finiteOpenDeg Ω hbdd (fun u => H (0, u)) := by
  let H' : ℝ × (Fin (Fintype.card J) → ℝ) → (Fin (Fintype.card J) → ℝ) :=
    fun p => (finToPiHomeomorph J).symm (H (p.1, finToPiHomeomorph J p.2))
  have hH' : Continuous H' :=
    (finToPiHomeomorph J).symm.continuous.comp
      (hH.comp (continuous_fst.prodMk ((finToPiHomeomorph J).continuous.comp continuous_snd)))
  change openDeg (finToPiHomeomorph J ⁻¹' Ω) (isBounded_preimage_finToPi hbdd)
      (fun x => H' (1, x)) =
    openDeg (finToPiHomeomorph J ⁻¹' Ω) (isBounded_preimage_finToPi hbdd)
      (fun x => H' (0, x))
  refine openDeg_homotopy (hopen.preimage (finToPiHomeomorph J).continuous)
    (isBounded_preimage_finToPi hbdd) hH' ?_
  intro t ht x hx h0
  rw [← (finToPiHomeomorph J).preimage_frontier] at hx
  exact hfr t ht _ hx (symm_zero_iff_finToPi.mp h0)

/-- Open ambient box `(-2, 2)^J` containing `[0, 1]^J`. -/
def finiteBigOpenBox (J : Type*) : Set (J → ℝ) :=
  Set.univ.pi fun _ : J => Set.Ioo (-2 : ℝ) 2

lemma isOpen_finiteBigOpenBox (J : Type*) [Fintype J] : IsOpen (finiteBigOpenBox J) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma isBounded_finiteBigOpenBox (J : Type*) [Fintype J] :
    Bornology.IsBounded (finiteBigOpenBox J) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : J → ℝ) |>.mpr ⟨2, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  obtain ⟨h1, h2⟩ := hx j trivial
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨h1.le, h2.le⟩

lemma mem_finiteBigOpenBox_of_Icc {x : J → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    x ∈ finiteBigOpenBox J :=
  fun j _ => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

theorem finiteOpenDeg_displacement_bigBox
    {f : (J → ℝ) → (J → ℝ)} (hf_cont : Continuous f)
    (hf_box : ∀ u j, f u j ∈ Set.Icc (0 : ℝ) 1) :
    finiteOpenDeg (finiteBigOpenBox J) (isBounded_finiteBigOpenBox J) (fun u => u - f u) = 1 := by
  unfold finiteOpenDeg
  have hpre : finToPiHomeomorph J ⁻¹' finiteBigOpenBox J = bigOpenBox (Fintype.card J) := by
    ext x
    simp only [Set.mem_preimage, finiteBigOpenBox, bigOpenBox, Set.mem_univ_pi,
      finToPiHomeomorph_apply]
    exact ⟨fun h i => by simpa using h ((Fintype.equivFin J).symm i),
           fun h j => h (Fintype.equivFin J j)⟩
  have hfn : (fun x => (finToPiHomeomorph J).symm
      (finToPiHomeomorph J x - f (finToPiHomeomorph J x))) =
      fun x => x - (finToPiHomeomorph J).symm (f (finToPiHomeomorph J x)) := by
    funext x i
    simp [finToPiHomeomorph_symm_apply, finToPiHomeomorph_apply]
  rw [hfn, openDeg_congr_set (hbdd₂ := isBounded_bigOpenBox (Fintype.card J)) hpre]
  exact openDeg_displacement_bigBox (Fintype.card J)
    ((finToPiHomeomorph J).symm.continuous.comp (hf_cont.comp (finToPiHomeomorph J).continuous))
    fun x i => by
      rw [finToPiHomeomorph_symm_apply]
      exact hf_box _ _

theorem finiteOpenDeg_sub_const {Ω : Set (J → ℝ)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {xStar : J → ℝ}
    (hxΩ : xStar ∈ Ω) (hxBox : ∀ j, xStar j ∈ Set.Icc (0 : ℝ) 1) :
    finiteOpenDeg Ω hbdd (fun u => u - xStar) = 1 := by
  unfold finiteOpenDeg
  have hfn : (fun x => (finToPiHomeomorph J).symm (finToPiHomeomorph J x - xStar)) =
      fun x => x - (finToPiHomeomorph J).symm xStar := by
    funext x i
    simp [finToPiHomeomorph_symm_apply, finToPiHomeomorph_apply]
  rw [hfn]
  refine openDeg_sub_const (hopen.preimage (finToPiHomeomorph J).continuous)
    (isBounded_preimage_finToPi hbdd) ?_ fun i => ?_
  · change finToPiHomeomorph J ((finToPiHomeomorph J).symm xStar) ∈ Ω
    simpa using hxΩ
  · rw [finToPiHomeomorph_symm_apply]
    exact hxBox _

end FiniteIndexDegree

end Uniform.Frontier.Cardozo

