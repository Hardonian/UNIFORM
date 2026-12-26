/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Uniform.Frontier.Cardozo.BrouwerDegree
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Normalization and fixed points for bounded maps

For the equilibrium application it suffices to transport degree on a cube whose
boundary has strict outward signs. Use the same cube at every mesh resolution.
-/

@[expose] public noncomputable section
open Finset Matrix
namespace Uniform.Frontier.Cardozo

variable {d N : ℕ}

/-- The infinitesimal perturbation belongs to just the identity simplex at the origin. -/
lemma simplexValDeg_identity (hN : 1 ≤ N) (z : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    simplexValDeg (kuhnPt N (z, π)) = if z = 0 ∧ π = 1 then 1 else 0 := by
  classical
  obtain ⟨δ, hd, hδ⟩ := simplexValDeg_eq_eventually (kuhnPt N (z, π))
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  obtain ⟨ε, he, hsmall⟩ := exists_between (lt_min hd (one_div_pos.mpr hn0))
  obtain ⟨hed, hen⟩ := lt_min_iff.mp hsmall
  have he1 : ε < 1 := hen.trans_le (by rw [div_le_iff₀ hn0, one_mul]; exact hn)
  let u := perturbVec d ε
  have hu (i : Fin d) : 0 < (N : ℝ) * u i ∧ (N : ℝ) * u i < 1 := by
    refine ⟨mul_pos hn0 (pow_pos he _), ?_⟩
    have hle : u i ≤ ε := by
      unfold u perturbVec
      rw [pow_succ]
      exact mul_le_of_le_one_left he.le (pow_le_one₀ he.le he1.le)
    exact (mul_le_mul_of_nonneg_left hle hn0.le).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hn0).mp hen)
  have ha : StrictAnti (kuhnFrac N (0 : Fin d → ℤ) u) := by
    intro i j hij
    simp only [kuhnFrac, Pi.zero_apply, Int.cast_zero, sub_zero]
    exact mul_lt_mul_of_pos_left (pow_right_strictAnti₀ he he1
      (Nat.succ_lt_succ (show i.val < j.val from hij))) hn0
  have hpos : (∀ k, 0 < kuhnBary N (z, π) u k) ↔ z = 0 ∧ π = 1 := by
    rw [kuhnBary_pos_iff]
    constructor
    · rintro ⟨hb, ho⟩
      have hzero : z = 0 := by
        funext i
        have hi : 0 < (N : ℝ) * u i - z i ∧ (N : ℝ) * u i - z i < 1 := hb i
        have h1 : (-1 : ℤ) < z i := by exact_mod_cast (by linarith [hu i] : (-1 : ℝ) < z i)
        have h2 : z i < (1 : ℤ) := by exact_mod_cast (by linarith [hu i] : (z i : ℝ) < 1)
        change z i = 0
        omega
      subst z
      exact ⟨rfl, perm_eq_of_strictAnti π 1 (kuhnFrac N 0 u) ho (fun _ _ h => ha h)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun i => by simpa [kuhnFrac] using hu i, fun _ _ h => ha h⟩
  rw [(hδ ε he hed).2]
  split_ifs with hroot hpair hpair2
  · rcases hpair with ⟨rfl, rfl⟩
    rw [det_homMat_kuhnPt]
    simp [kuhnSign, sgnZ, pow_pos hn0]
  · obtain ⟨lam, hl, hp⟩ := hroot
    have hi := isUnit_iff_ne_zero.mpr (det_homMat_kuhnPt_ne_zero hN (z, π))
    have heq := congrArg (homMat (kuhnPt N (z, π)))⁻¹.mulVec
      (hl.trans (homMat_kuhnPt_mulVec_kuhnBary hN (z, π) u).symm)
    rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hi, one_mulVec, one_mulVec] at heq
    exact absurd (hpos.mp (heq ▸ hp)) hpair
  · exact absurd ⟨_, homMat_kuhnPt_mulVec_kuhnBary hN (z, π) u, hpos.mpr hpair2⟩ hroot
  · rfl

/-- Normalization requires only the origin cell, regardless of mesh size. -/
theorem cellDeg_identity (hN : 1 ≤ N) (Z : Finset (Fin d → ℤ)) (hz : 0 ∈ Z) :
    cellDeg N Z id = 1 := by
  classical
  unfold cellDeg
  simp only [id_eq, simplexValDeg_identity hN]
  rw [sum_eq_single_of_mem 0 hz]
  · simp [kuhnSign]
  · intro z _ hne
    simp [hne]

/-- A separated coordinate prevents a simplex from contributing. -/
lemma simplexValDeg_zero_of_sign (w : Fin (d + 1) → Fin d → ℝ) (i : Fin d)
    (hs : (∀ k, w k i ≤ 0) ∨ (∀ k, 1 ≤ w k i)) : simplexValDeg w = 0 := by
  obtain ⟨δ, hd, hδ⟩ := simplexValDeg_eq_eventually w
  obtain ⟨ε, he, h⟩ := exists_between (lt_min hd zero_lt_one)
  rw [(hδ ε he (lt_min_iff.mp h).1).2]
  split
  · rename_i hex
    obtain ⟨lam, hl, hp⟩ := hex
    obtain ⟨hsum, hv⟩ := (homMat_mulVec_eq_iff _ _ _).mp hl
    rcases hs with hn | hn
    · have ht : perturbVec d ε i ≤ 0 := by
        rw [← hv i]
        exact sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hn k) (hp k).le
      exact absurd ht (not_le.mpr (pow_pos he _))
    · have ht : 1 ≤ perturbVec d ε i := by
        rw [← hv i, ← hsum]
        exact sum_le_sum fun k _ => le_mul_of_one_le_left (hp k).le (hn k)
      exact absurd ht (not_le.mpr (pow_lt_one₀ he.le (lt_min_iff.mp h).2 (by omega)))
  · rfl

/-- Cubes rooted in the integer box [-3N, 3N]. -/
def degreeCells (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(3 * N : ℤ)) (3 * N)

lemma mem_degreeCells {z : Fin d → ℤ} :
    z ∈ degreeCells d N ↔ ∀ i, -(3 * N : ℤ) ≤ z i ∧ z i ≤ 3 * N := by
  simp [degreeCells, Fintype.mem_piFinset]

lemma kuhnNeighbor_step (σ : KuhnSimplex (d + 1)) (r : Fin (d + 2)) (j : Fin (d + 1)) :
    σ.1 j - 1 ≤ (kuhnNeighbor σ r).1.1 j ∧ (kuhnNeighbor σ r).1.1 j ≤ σ.1 j + 1 := by
  unfold kuhnNeighbor
  split_ifs <;> dsimp only <;> omega

/-- A map into the unit box has degree one for the displacement at every resolution.
On a lateral face the entire prism simplex has an outward coordinate. -/
theorem cellDeg_displacement (hN : 1 ≤ N) (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ x i, f x i ∈ Set.Icc (0 : ℝ) 1) :
    cellDeg N (degreeCells d N) (fun x => x - f x) = 1 := by
  let H := fun (t : ℝ) (x : Fin d → ℝ) => x - t • f x
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have ht : cellDeg N (degreeCells d N) (H 1) = cellDeg N (degreeCells d N) (H 0) := by
    apply cellDeg_homotopy_eq N 1 le_rfl
    intro t z hz π r σ hbad
    rw [mem_degreeCells] at hz hbad
    push Not at hbad
    obtain ⟨i, hi⟩ := hbad
    have hstep := kuhnNeighbor_step σ r i.succ
    have he : σ.1 i.succ = z i := by simp [σ]
    rw [he] at hstep
    have hor : z i = -(3 * N : ℤ) ∨ z i = 3 * N := by
      have := hz i
      omega
    let v := fun k : Fin (d + 2) => fun j : Fin d => (kuhnVertex σ k j.succ : ℝ) / N
    have htime (k : Fin (d + 2)) : (kuhnVertex σ k 0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : σ.1 0 = 0 := by simp [σ, Fin.eq_zero t]
      unfold kuhnVertex
      rw [h0]
      split <;> norm_num
    have hv (k : Fin (d + 2)) : (z i : ℝ) / N ≤ v k i ∧ v k i ≤ (z i + 1 : ℝ) / N := by
      unfold v kuhnVertex
      rw [he]
      split <;> push_cast <;> constructor <;> gcongr <;> linarith
    have hm (k : Fin (d + 2)) :
        H (kuhnVertex σ k 0) (v k) i ∈ Set.Icc (v k i - 1) (v k i) := by
      change v k i - (kuhnVertex σ k 0 : ℝ) * f (v k) i ∈ _
      have h01 := htime k
      have hb := hf (v k) i
      exact ⟨sub_le_sub_left ((mul_le_of_le_one_left hb.1 h01.2).trans hb.2) _,
        sub_le_self _ (mul_nonneg h01.1 hb.1)⟩
    simp only [Nat.cast_one, div_one]
    apply simplexValDeg_zero_of_sign _ i
    rcases hor with hlo | hhi
    · left
      intro j
      refine (hm (r.succAbove j)).2.trans ((hv _).2.trans ?_)
      rw [hlo]
      push_cast
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn0.le
    · right
      intro j
      refine le_trans ?_ (hm (r.succAbove j)).1
      have h3 : (3 : ℝ) ≤ (z i : ℝ) / N := by
        rw [hhi, le_div_iff₀ hn0]
        push_cast
        exact le_rfl
      linarith [(hv (r.succAbove j)).1]
  have hz : (0 : Fin d → ℤ) ∈ degreeCells d N := by
    rw [mem_degreeCells]
    intro i
    simp
  simp only [H, one_smul, zero_smul, sub_zero] at ht
  exact ht.trans (cellDeg_identity hN _ hz)

/-- Mesh vertices stay in a common compact set, with diameter at most 1/N. -/
theorem degreeCells_bounds (hN : 1 ≤ N) {z : Fin d → ℤ} (hz : z ∈ degreeCells d N)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    (∀ i, kuhnPt N (z, π) k i ∈ Set.Icc (-4 : ℝ) 4) ∧
    dist (kuhnPt N (z, π) k) (kuhnPt N (z, π) 0) ≤ 1 / (N : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  constructor
  · intro i
    obtain ⟨hl, hu⟩ := mem_degreeCells.mp hz i
    have hl' : -(3 * (N : ℝ)) ≤ z i := by exact_mod_cast hl
    have hu' : (z i : ℝ) ≤ 3 * N := by exact_mod_cast hu
    rw [Set.mem_Icc, kuhnPt, le_div_iff₀ hn0, div_le_iff₀ hn0]
    simp only [kuhnVertex]
    split <;> push_cast <;> constructor <;> linarith
  · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, kuhnPt, kuhnVertex, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
      add_zero, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn0]
    apply div_le_div_of_nonneg_right _ hn0.le
    split <;> simp

/-- The nonzero mesh degree forces a zero of a continuous displacement. -/
theorem cube_fixedPoint (f : (Fin d → ℝ) → Fin d → ℝ) (hc : Continuous f)
    (hf : ∀ x i, f x i ∈ Set.Icc (0 : ℝ) 1) : ∃ x, x = f x := by
  let K := Set.univ.pi fun _ : Fin d => Set.Icc (-4 : ℝ) 4
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : K.Nonempty := ⟨0, fun _ _ => by simp⟩
  let g := fun x => x - f x
  have hg : Continuous g := continuous_id.sub hc
  obtain ⟨x, _, hx⟩ := hk.exists_isMinOn hne hg.norm.continuousOn
  by_contra! hno
  have hp : 0 < ‖g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hno x))
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hg.continuousOn) _ (half_pos hp)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  let N := n + 1
  have hN : 1 ≤ N := Nat.succ_pos n
  have hδ : 1 / (N : ℝ) < δ := by simpa [N] using hn
  have hz : cellDeg N (degreeCells d N) g = 0 := by
    refine sum_eq_zero fun z hZ => sum_eq_zero fun π _ => ?_
    have hm (k) : kuhnPt N (z, π) k ∈ K :=
      fun i _ => (degreeCells_bounds hN hZ π k).1 i
    refine mul_eq_zero_of_right _ (simplexValDeg_eq_zero_of_ball _ hp (hx (hm 0)) ?_)
    intro k
    rw [← dist_eq_norm]
    exact (hu _ (hm k) _ (hm 0) ((degreeCells_bounds hN hZ π k).2.trans_lt hδ)).le
  exact zero_ne_one (hz.symm.trans (cellDeg_displacement hN f hf))

/-- Reindex the cube by any finite set, including a dependent sum of action sets. -/
theorem finite_fixedPoint {J : Type} [Finite J] (f : (J → ℝ) → J → ℝ) (hc : Continuous f)
    (hf : ∀ x i, f x i ∈ Set.Icc (0 : ℝ) 1) : ∃ x, x = f x := by
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let F := fun x : Fin (Fintype.card J) → ℝ => fun i => f (x ∘ e) (e.symm i)
  have hF : Continuous F := continuous_pi fun i => (continuous_apply (e.symm i)).comp
    (hc.comp (continuous_pi fun j => continuous_apply (e j)))
  obtain ⟨x, hx⟩ := cube_fixedPoint F hF (fun x i => hf _ _)
  refine ⟨x ∘ e, ?_⟩
  funext j
  simpa [F] using congrFun hx (e j)

end Uniform.Frontier.Cardozo
