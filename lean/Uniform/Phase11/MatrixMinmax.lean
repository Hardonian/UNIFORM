/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase10.MertensNeyman1981
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Phase 11 (Track A.1): Finite Matrix Minimax & Shapley Discounted Operator

Establishes:
1. **Von Neumann Minimax Theorem (`exists_saddlePoint`, `matrixVal`)** for arbitrary
   finite matrix games `B : α → β → ℝ` via `geometric_hahn_banach_compact_closed`.
2. **Shapley's Discounted Operator (`shapleyOp`)** for finite two-player zero-sum
   stochastic games on `Uniform.MathEconLib991.Game`:
   - `(1 - λ)`-contraction in the sup metric (`shapleyOp_contractingWith`),
   - unique fixed point `vLam G hl0 hl1 : S → ℝ` (`vLam_fixed`, `vLam_eq_of_fixed`),
   - uniform payoff bound `|vLam s| ≤ G.payoffBound` (`abs_vLam_le`),
   - local Lipschitz continuity in `λ ∈ (0, 1)` (`abs_vLam_sub_le`, `continuousOn_vLam`),
   - stationary optimal mixed actions `optMix0`, `optMix1`,
   - player-swap involution `swapGame` with `vLam (swapGame G) = -vLam G`.
-/

@[expose] public noncomputable section

open Finset Filter Topology
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981

namespace Uniform.Phase11.MatrixMinmax

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Von Neumann Minimax Theorem for Finite Matrix Games -/

section MatrixGame

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The probability simplex in `α → ℝ`. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

lemma simplexSet_nonempty [Nonempty α] : (simplexSet α).Nonempty := by
  classical
  let a₀ : α := Classical.arbitrary α
  refine ⟨(FinDist.pure a₀).pmf, (FinDist.pure a₀).nonneg, (FinDist.pure a₀).sum_one⟩

lemma simplexSet_convex : Convex ℝ (simplexSet α) := by
  intro p hp q hq c d hc hd hcd
  refine ⟨fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hp.1 a)) (mul_nonneg hd (hq.1 a)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
  linarith

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma simplexSet_isCompact : IsCompact (simplexSet α) := by
  let Box : Set (α → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hSub : simplexSet α ⊆ Box := fun p hp a _ =>
    ⟨hp.1 a, by
      have hle := Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
      linarith [hp.2]⟩
  have hClosed : IsClosed (simplexSet α) := by
    have h1 : IsClosed {p : α → ℝ | ∀ a, 0 ≤ p a} := by
      have heq : {p : α → ℝ | ∀ a, 0 ≤ p a} = ⋂ a : α, {p : α → ℝ | 0 ≤ p a} := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {p : α → ℝ | ∑ a, p a = 1} := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_sum Finset.univ (fun a (p : α → ℝ) => p a) fun a _ => continuous_apply a
    exact h1.inter h2
  exact hBox.of_isClosed_subset hClosed hSub

/-- A saddle point `(v, x, y)` of a finite two-player zero-sum matrix game `B : α → β → ℝ`. -/
def IsSaddlePoint (B : α → β → ℝ) (v : ℝ) (x : FinDist α) (y : FinDist β) : Prop :=
  (∀ b : β, v ≤ x.expect (fun a => B a b)) ∧ (∀ a : α, y.expect (fun b => B a b) ≤ v)

/-- Bilinear expectation symmetry `x.expect (fun a => y.expect (fun b => B a b))`. -/
lemma expect_comm_matrix (B : α → β → ℝ) (x : FinDist α) (y : FinDist β) :
    x.expect (fun a => y.expect (fun b => B a b)) =
      y.expect (fun b => x.expect (fun a => B a b)) := by
  unfold FinDist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Uniqueness of the saddle-point value of any finite matrix game. -/
lemma saddlePoint_value_unique {B : α → β → ℝ} {v₁ v₂ : ℝ}
    {x₁ x₂ : FinDist α} {y₁ y₂ : FinDist β}
    (h₁ : IsSaddlePoint B v₁ x₁ y₁) (h₂ : IsSaddlePoint B v₂ x₂ y₂) :
    v₁ = v₂ := by
  have h12 : v₁ ≤ v₂ := by
    have hlo : v₁ ≤ y₂.expect (fun b => x₁.expect (fun a => B a b)) := by
      calc v₁ = y₂.expect (fun _ => v₁) := (y₂.expect_const v₁).symm
        _ ≤ y₂.expect (fun b => x₁.expect (fun a => B a b)) :=
            y₂.expect_mono fun b => h₁.1 b
    have hhi : x₁.expect (fun a => y₂.expect (fun b => B a b)) ≤ v₂ := by
      calc x₁.expect (fun a => y₂.expect (fun b => B a b))
          ≤ x₁.expect (fun _ => v₂) := x₁.expect_mono fun a => h₂.2 a
        _ = v₂ := x₁.expect_const v₂
    rw [expect_comm_matrix] at hhi
    exact le_trans hlo hhi
  have h21 : v₂ ≤ v₁ := by
    have hlo : v₂ ≤ y₁.expect (fun b => x₂.expect (fun a => B a b)) := by
      calc v₂ = y₁.expect (fun _ => v₂) := (y₁.expect_const v₂).symm
        _ ≤ y₁.expect (fun b => x₂.expect (fun a => B a b)) :=
            y₁.expect_mono fun b => h₂.1 b
    have hhi : x₂.expect (fun a => y₁.expect (fun b => B a b)) ≤ v₁ := by
      calc x₂.expect (fun a => y₁.expect (fun b => B a b))
          ≤ x₂.expect (fun _ => v₁) := x₂.expect_mono fun a => h₁.2 a
        _ = v₁ := x₂.expect_const v₁
    rw [expect_comm_matrix] at hhi
    exact le_trans hlo hhi
  exact le_antisymm h12 h21

private lemma continuous_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → X → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x => s.inf' hs (fun i => F i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hrew : (fun x => (Finset.cons a t hat).inf' ⟨a, Finset.mem_cons_self a t⟩
          (fun i => F i x)) =
        fun x => min (F a x) (t.inf' hne (fun i => F i x)) := by
      funext x
      exact Finset.inf'_cons hne _
    rw [hrew]
    exact (hF a (Finset.mem_cons_self a t)).min
      (ih fun i hi => hF i (Finset.mem_cons_of_mem hi))

/-- **Von Neumann Minimax Theorem (1928):**
Every finite two-player zero-sum matrix game `B : α → β → ℝ` with nonempty finite action
spaces possesses a mixed-strategy saddle point `(v, x, y)`. -/
theorem exists_saddlePoint [Nonempty α] [Nonempty β] (B : α → β → ℝ) :
    ∃ (v : ℝ) (x : FinDist α) (y : FinDist β), IsSaddlePoint B v x y := by
  classical
  let payoffMap : (α → ℝ) → (β → ℝ) := fun p b => ∑ a : α, p a * B a b
  have hpay_cont : Continuous payoffMap :=
    continuous_pi fun b => continuous_sum Finset.univ (fun a (p : α → ℝ) => p a * B a b) fun a _ =>
      (continuous_apply a).mul continuous_const
  let minPay : (α → ℝ) → ℝ := fun p =>
    Finset.univ.inf' Finset.univ_nonempty (fun b => payoffMap p b)
  have hmin_cont : Continuous minPay :=
    continuous_inf' Finset.univ Finset.univ_nonempty (fun b p => payoffMap p b)
      fun b _ => (continuous_apply b).comp hpay_cont
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
    simplexSet_isCompact.exists_isMaxOn simplexSet_nonempty hmin_cont.continuousOn
  let v : ℝ := minPay pStar
  let xStar : FinDist α := ⟨pStar, hpStar_mem.1, hpStar_mem.2⟩
  have hxStar : ∀ b : β, v ≤ xStar.expect (fun a => B a b) := fun b =>
    Finset.inf'_le (f := fun b' => payoffMap pStar b') (Finset.mem_univ b)
  -- For every `ε > 0`, Hahn--Banach separation produces a mixed column strategy `y`
  -- holding every row `a` to `y.expect (B a) ≤ v + ε`.
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ q ∈ simplexSet β, ∀ a : α, ∑ b : β, q b * B a b ≤ v + ε := by
    intro ε hε
    let K : Set (β → ℝ) := payoffMap '' simplexSet α
    let Q : Set (β → ℝ) := {z : β → ℝ | ∀ b : β, v + ε ≤ z b}
    have hK_comp : IsCompact K := simplexSet_isCompact.image hpay_cont
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ c d hc hd hcd
      refine ⟨c • p₁ + d • p₂, simplexSet_convex hp₁ hp₂ hc hd hcd, ?_⟩
      ext b
      dsimp only [payoffMap]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hQ_conv : Convex ℝ Q := by
      intro z₁ hz₁ z₂ hz₂ c d hc hd hcd b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc v + ε = (c + d) * (v + ε) := by rw [hcd, one_mul]
        _ = c * (v + ε) + d * (v + ε) := by ring
        _ ≤ c * z₁ b + d * z₂ b :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁ b) hc)
            (mul_le_mul_of_nonneg_left (hz₂ b) hd)
    have hQ_closed : IsClosed Q := by
      have heq : Q = ⋂ b : β, {z : β → ℝ | v + ε ≤ z b} := by ext z; simp [Q]
      rw [heq]
      exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)
    have hDisj : Disjoint K Q := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hQmem
      have hmin_ge : v + ε ≤ minPay p :=
        Finset.le_inf' Finset.univ_nonempty _ fun b _ => hQmem b
      have hmin_le : minPay p ≤ v := hpStar_max hp
      linarith
    obtain ⟨L, u, w, hLu, huw, hLw⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hDisj
    let c : β → ℝ := fun b => L (Pi.single b 1)
    have hL_eq : ∀ z : β → ℝ, L z = ∑ b : β, c b * z b := by
      intro z
      have hz : z = ∑ b : β, z b • Pi.single b (1 : ℝ) := by
        ext b'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [c]; ring
    have hc_nn : ∀ b : β, 0 ≤ c b := by
      intro b
      by_contra hneg
      have hlt : c b < 0 := not_le.mp hneg
      let base : β → ℝ := fun _ => v + ε
      have hbaseQ : base ∈ Q := fun _ => le_rfl
      have hLw_base : w < L base := hLw base hbaseQ
      let r : ℝ := (L base - w + 1) / (-c b)
      have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
      let z : β → ℝ := base + r • Pi.single b 1
      have hzQ : z ∈ Q := by
        intro b'
        dsimp only [z, base]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have hLw_z := hLw z hzQ
      have hLz : L z = L base + r * c b := by
        dsimp only [z]
        rw [map_add, map_smul, smul_eq_mul]
      have hrc : r * c b = -(L base - w + 1) := by
        dsimp only [r]
        have hne : -c b ≠ 0 := by linarith
        have h1 := div_mul_cancel₀ (L base - w + 1) hne
        linarith
      linarith
    let W : ℝ := ∑ b : β, c b
    have hW_pos : 0 < W := by
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun b _ => hc_nn b
      rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
      · exfalso
        have hc0 : ∀ b : β, c b = 0 := fun b =>
          (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hc_nn b').mp hW0.symm b (Finset.mem_univ b)
        have h1 : L (payoffMap pStar) < u := hLu _ ⟨pStar, hpStar_mem, rfl⟩
        have h2 : w < L (fun _ => v + ε) := hLw _ (fun _ => le_rfl)
        rw [hL_eq] at h1
        rw [hL_eq] at h2
        simp [hc0] at h1 h2
        linarith
      · exact hWpos
    let q : β → ℝ := fun b => c b / W
    have hq_mem : q ∈ simplexSet β := by
      refine ⟨fun b => div_nonneg (hc_nn b) hW_pos.le, ?_⟩
      dsimp only [q]
      rw [← Finset.sum_div, div_self (ne_of_gt hW_pos)]
    refine ⟨q, hq_mem, fun a => ?_⟩
    let pa : α → ℝ := (FinDist.pure a).pmf
    have hpa_mem : pa ∈ simplexSet α := ⟨(FinDist.pure a).nonneg, (FinDist.pure a).sum_one⟩
    have hpay_pa : payoffMap pa = fun b => B a b := by
      ext b
      exact FinDist.expect_pure a (fun a' => B a' b)
    have h1 : L (payoffMap pa) < u := hLu _ ⟨pa, hpa_mem, rfl⟩
    have h2 : w < L (fun _ => v + ε) := hLw _ (fun _ => le_rfl)
    rw [hpay_pa, hL_eq] at h1
    rw [hL_eq] at h2
    have hsum_const : ∑ b : β, c b * (v + ε) = W * (v + ε) := by
      rw [← Finset.sum_mul]
    rw [hsum_const] at h2
    have hlt_sum : ∑ b : β, c b * B a b < W * (v + ε) := by linarith
    have hdiv : (∑ b : β, c b * B a b) / W < v + ε := (div_lt_iff₀ hW_pos).mpr (by linarith)
    have hq_eq : ∑ b : β, q b * B a b = (∑ b : β, c b * B a b) / W := by
      dsimp only [q]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  -- Pass to a cluster point `qStar ∈ simplexSet β` as `ε_n = 1 / (n + 1) → 0`.
  have hseq : ∀ n : ℕ, ∃ q ∈ simplexSet β,
      ∀ a : α, ∑ b : β, q b * B a b ≤ v + 1 / ((n : ℝ) + 1) :=
    fun n => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  choose qSeq hqSeq_mem hqSeq_le using hseq
  obtain ⟨qStar, hqStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    simplexSet_isCompact.tendsto_subseq hqSeq_mem
  let yStar : FinDist β := ⟨qStar, hqStar_mem.1, hqStar_mem.2⟩
  refine ⟨v, xStar, yStar, hxStar, fun a => ?_⟩
  have h_lhs : Tendsto (fun n => ∑ b : β, qSeq (φ n) b * B a b) atTop
      (𝓝 (yStar.expect (fun b => B a b))) := by
    have hcont : Continuous fun q : β → ℝ => ∑ b : β, q b * B a b :=
      continuous_sum Finset.univ (fun b (q : β → ℝ) => q b * B a b) fun b _ =>
        (continuous_apply b).mul continuous_const
    exact (hcont.tendsto qStar).comp hφ_tend
  have h_rhs : Tendsto (fun n => v + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.add h1
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Eventually.of_forall fun n => hqSeq_le (φ n) a)

/-- The unique minimax value of a finite matrix game `B : α → β → ℝ`. -/
def matrixVal [Nonempty α] [Nonempty β] (B : α → β → ℝ) : ℝ :=
  (exists_saddlePoint B).choose

lemma matrixVal_spec [Nonempty α] [Nonempty β] (B : α → β → ℝ) :
    ∃ (x : FinDist α) (y : FinDist β), IsSaddlePoint B (matrixVal B) x y :=
  (exists_saddlePoint B).choose_spec

lemma matrixVal_eq_of_isSaddlePoint [Nonempty α] [Nonempty β] {B : α → β → ℝ} {v : ℝ}
    {x : FinDist α} {y : FinDist β} (h : IsSaddlePoint B v x y) :
    matrixVal B = v := by
  obtain ⟨x', y', h'⟩ := matrixVal_spec B
  exact saddlePoint_value_unique h' h

/-- Nonexpansiveness of the matrix minimax value in the sup norm. -/
lemma abs_matrixVal_sub_le [Nonempty α] [Nonempty β] (B₁ B₂ : α → β → ℝ) {δ : ℝ}
    (hδ : ∀ a b, |B₁ a b - B₂ a b| ≤ δ) :
    |matrixVal B₁ - matrixVal B₂| ≤ δ := by
  obtain ⟨x₁, y₁, h₁⟩ := matrixVal_spec B₁
  obtain ⟨x₂, y₂, h₂⟩ := matrixVal_spec B₂
  have h12 : matrixVal B₁ - matrixVal B₂ ≤ δ := by
    have hlo : matrixVal B₁ ≤ y₂.expect (fun b => x₁.expect (fun a => B₁ a b)) := by
      calc matrixVal B₁ = y₂.expect (fun _ => matrixVal B₁) := (y₂.expect_const _).symm
        _ ≤ y₂.expect (fun b => x₁.expect (fun a => B₁ a b)) := y₂.expect_mono h₁.1
    have hhi : x₁.expect (fun a => y₂.expect (fun b => B₂ a b)) ≤ matrixVal B₂ := by
      calc x₁.expect (fun a => y₂.expect (fun b => B₂ a b))
          ≤ x₁.expect (fun _ => matrixVal B₂) := x₁.expect_mono h₂.2
        _ = matrixVal B₂ := x₁.expect_const _
    have hdiff : x₁.expect (fun a => y₂.expect (fun b => B₁ a b)) -
        x₁.expect (fun a => y₂.expect (fun b => B₂ a b)) ≤ δ := by
      have hpoint : ∀ a, y₂.expect (fun b => B₁ a b) ≤ y₂.expect (fun b => B₂ a b) + δ := by
        intro a
        calc y₂.expect (fun b => B₁ a b)
            ≤ y₂.expect (fun b => B₂ a b + δ) :=
              y₂.expect_mono fun b => by linarith [(abs_le.mp (hδ a b)).2]
          _ = y₂.expect (fun b => B₂ a b) + δ := by
              rw [y₂.expect_add, y₂.expect_const]
      have htot := x₁.expect_mono hpoint
      rw [x₁.expect_add, x₁.expect_const] at htot
      linarith
    rw [expect_comm_matrix] at hlo
    linarith
  have h21 : matrixVal B₂ - matrixVal B₁ ≤ δ := by
    have hlo : matrixVal B₂ ≤ y₁.expect (fun b => x₂.expect (fun a => B₂ a b)) := by
      calc matrixVal B₂ = y₁.expect (fun _ => matrixVal B₂) := (y₁.expect_const _).symm
        _ ≤ y₁.expect (fun b => x₂.expect (fun a => B₂ a b)) := y₁.expect_mono h₂.1
    have hhi : x₂.expect (fun a => y₁.expect (fun b => B₁ a b)) ≤ matrixVal B₁ := by
      calc x₂.expect (fun a => y₁.expect (fun b => B₁ a b))
          ≤ x₂.expect (fun _ => matrixVal B₁) := x₂.expect_mono h₁.2
        _ = matrixVal B₁ := x₂.expect_const _
    have hdiff : x₂.expect (fun a => y₁.expect (fun b => B₂ a b)) -
        x₂.expect (fun a => y₁.expect (fun b => B₁ a b)) ≤ δ := by
      have hpoint : ∀ a, y₁.expect (fun b => B₂ a b) ≤ y₁.expect (fun b => B₁ a b) + δ := by
        intro a
        calc y₁.expect (fun b => B₂ a b)
            ≤ y₁.expect (fun b => B₁ a b + δ) :=
              y₁.expect_mono fun b => by linarith [(abs_le.mp (hδ a b)).1]
          _ = y₁.expect (fun b => B₁ a b) + δ := by
              rw [y₁.expect_add, y₁.expect_const]
      have htot := x₂.expect_mono hpoint
      rw [x₂.expect_add, x₂.expect_const] at htot
      linarith
    rw [expect_comm_matrix] at hlo
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

lemma abs_matrixVal_le [Nonempty α] [Nonempty β] (B : α → β → ℝ) {M : ℝ}
    (hM : ∀ a b, |B a b| ≤ M) : |matrixVal B| ≤ M := by
  have hzero : matrixVal (fun (_ : α) (_ : β) => (0 : ℝ)) = 0 := by
    let x₀ : FinDist α := by classical exact FinDist.pure (Classical.arbitrary α)
    let y₀ : FinDist β := by classical exact FinDist.pure (Classical.arbitrary β)
    refine matrixVal_eq_of_isSaddlePoint (x := x₀) (y := y₀) ⟨?_, ?_⟩
    · intro b; rw [x₀.expect_const]
    · intro a; rw [y₀.expect_const]
  have h := abs_matrixVal_sub_le B (fun _ _ => 0) (fun a b => by simpa using hM a b)
  rwa [hzero, sub_zero] at h

lemma matrixVal_neg_transpose [Nonempty α] [Nonempty β] (B : α → β → ℝ) :
    matrixVal (fun b a => -B a b) = -matrixVal B := by
  obtain ⟨x, y, hxy⟩ := matrixVal_spec B
  refine matrixVal_eq_of_isSaddlePoint (x := y) (y := x) ⟨?_, ?_⟩
  · intro a
    have hneg : y.expect (fun b => -B a b) = -y.expect (fun b => B a b) := by
      unfold FinDist.expect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hneg]
    linarith [hxy.2 a]
  · intro b
    have hneg : x.expect (fun a => -B a b) = -x.expect (fun a => B a b) := by
      unfold FinDist.expect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hneg]
    linarith [hxy.1 b]

end MatrixGame

/-! ## Section 2: Shapley Discounted Operator & Value Function `v_λ` -/

section ShapleyOperator

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Assemble a two-player joint action at state `s` from actions `a₀` and `a₁`. -/
def twoAct {s : S} (a₀ : A s 0) (a₁ : A s 1) : JointAction A s
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

@[simp] lemma twoAct_zero {s : S} (a₀ : A s 0) (a₁ : A s 1) : twoAct a₀ a₁ 0 = a₀ := rfl
@[simp] lemma twoAct_one {s : S} (a₀ : A s 0) (a₁ : A s 1) : twoAct a₀ a₁ 1 = a₁ := rfl

lemma twoAct_eta {s : S} (a : JointAction A s) : twoAct (a 0) (a 1) = a := by
  funext i; fin_cases i <;> rfl

/-- Equivalence between `JointAction A s` and `A s 0 × A s 1`. -/
def jointActionEquiv (s : S) : JointAction A s ≃ A s 0 × A s 1 where
  toFun a := (a 0, a 1)
  invFun p := twoAct p.1 p.2
  left_inv a := twoAct_eta a
  right_inv p := by rcases p with ⟨a₀, a₁⟩; rfl

/-- Decompose a product-law expectation on `JointAction A s` into iterated expectations. -/
lemma expect_jointLaw_twoPlayer (σ₀ : Strategy A 0) (σ₁ : Strategy A 1)
    (h : History A) (s : S) (f : JointAction A s → ℝ) :
    (jointLaw (twoPlayerProfile σ₀ σ₁) h s).expect f =
      (σ₁ h s).expect fun a₁ => (σ₀ h s).expect fun a₀ => f (twoAct a₀ a₁) := by
  unfold jointLaw FinDist.expect FinDist.productD
  dsimp only
  rw [← Equiv.sum_comp (jointActionEquiv (A := A) s).symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have hprod : (∏ i : Fin 2, (twoPlayerProfile σ₀ σ₁ i h s).pmf (twoAct a₀ a₁ i)) =
      (σ₀ h s).pmf a₀ * (σ₁ h s).pmf a₁ := by
    rw [Fin.prod_univ_two]; rfl
  change (∏ i : Fin 2, (twoPlayerProfile σ₀ σ₁ i h s).pmf (twoAct a₀ a₁ i)) *
      f (twoAct a₀ a₁) = (σ₁ h s).pmf a₁ * ((σ₀ h s).pmf a₀ * f (twoAct a₀ a₁))
  rw [hprod]
  ring

/-- The one-stage Shapley matrix at state `s`, discount weight `l`, and continuation `w`. -/
def shapleyMatrix (G : Game (I := Fin 2) (S := S) A) (l : ℝ) (w : S → ℝ) (s : S)
    (a₀ : A s 0) (a₁ : A s 1) : ℝ :=
  l * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
    (1 - l) * (G.transition s (twoAct a₀ a₁)).expect w

/-- Shapley's `λ`-normalized discounted value operator `Φ_λ : (S → ℝ) → (S → ℝ)`. -/
def shapleyOp (G : Game (I := Fin 2) (S := S) A) (l : ℝ) (w : S → ℝ) (s : S) : ℝ :=
  matrixVal (shapleyMatrix G l w s)

lemma dist_shapleyOp_le (G : Game (I := Fin 2) (S := S) A) {l : ℝ}
    (_hl0 : 0 ≤ l) (hl1 : l ≤ 1) (w w' : S → ℝ) :
    dist (shapleyOp G l w) (shapleyOp G l w') ≤ (1 - l) * dist w w' := by
  have h1ml : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  rw [dist_pi_le_iff (mul_nonneg h1ml dist_nonneg)]
  intro s
  rw [Real.dist_eq]
  refine abs_matrixVal_sub_le (shapleyMatrix G l w s) (shapleyMatrix G l w' s) fun a₀ a₁ => ?_
  unfold shapleyMatrix
  have hsub :
      (l * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
          (1 - l) * (G.transition s (twoAct a₀ a₁)).expect w) -
        (l * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
          (1 - l) * (G.transition s (twoAct a₀ a₁)).expect w') =
        (1 - l) * (G.transition s (twoAct a₀ a₁)).expect (fun s' => w s' - w' s') := by
    have hdiff : (G.transition s (twoAct a₀ a₁)).expect w -
        (G.transition s (twoAct a₀ a₁)).expect w' =
        (G.transition s (twoAct a₀ a₁)).expect (fun s' => w s' - w' s') := by
      unfold FinDist.expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ => by ring
    linear_combination (1 - l) * hdiff
  rw [hsub, abs_mul, abs_of_nonneg h1ml]
  refine mul_le_mul_of_nonneg_left ?_ h1ml
  refine (G.transition s (twoAct a₀ a₁)).abs_expect_le fun s' => ?_
  have hcoord := (dist_pi_le_iff dist_nonneg (f := w) (g := w')).mp le_rfl s'
  simpa [Real.dist_eq] using hcoord

lemma shapleyOp_contractingWith (G : Game (I := Fin 2) (S := S) A) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) :
    ContractingWith (⟨1 - l, sub_nonneg.mpr hl1.le⟩ : NNReal) (shapleyOp G l) := by
  refine ⟨NNReal.coe_lt_coe.mp (show 1 - l < 1 by linarith), ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro w w'
  change dist (shapleyOp G l w) (shapleyOp G l w') ≤ (1 - l) * dist w w'
  exact dist_shapleyOp_le G hl0.le hl1.le w w'

lemma abs_shapleyOp_le (G : Game (I := Fin 2) (S := S) A) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (w : S → ℝ) {B : ℝ}
    (hr : ∀ s a, |(G.stageGame s).payoff 0 a| ≤ B) (hw : ∀ s, |w s| ≤ B) (s : S) :
    |shapleyOp G l w s| ≤ B := by
  refine abs_matrixVal_le (shapleyMatrix G l w s) fun a₀ a₁ => ?_
  unfold shapleyMatrix
  have h1 := hr s (twoAct a₀ a₁)
  have h2 := (G.transition s (twoAct a₀ a₁)).abs_expect_le hw
  calc |l * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
          (1 - l) * (G.transition s (twoAct a₀ a₁)).expect w|
      ≤ |l * (G.stageGame s).payoff 0 (twoAct a₀ a₁)| +
          |(1 - l) * (G.transition s (twoAct a₀ a₁)).expect w| := abs_add_le _ _
    _ = l * |(G.stageGame s).payoff 0 (twoAct a₀ a₁)| +
          (1 - l) * |(G.transition s (twoAct a₀ a₁)).expect w| := by
        rw [abs_mul, abs_of_nonneg hl0, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl1)]
    _ ≤ l * B + (1 - l) * B :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hl0)
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hl1))
    _ = B := by ring

theorem exists_unique_shapleyFixedPoint (G : Game (I := Fin 2) (S := S) A) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) :
    ∃! v : S → ℝ, shapleyOp G l v = v := by
  have hc := shapleyOp_contractingWith G hl0 hl1
  obtain ⟨v, hv, -, -⟩ := hc.exists_fixedPoint (0 : S → ℝ) (edist_ne_top _ _)
  refine ⟨v, hv, fun w hw => ?_⟩
  have hdist := dist_shapleyOp_le G hl0.le hl1.le w v
  rw [hw, hv] at hdist
  have hnn : 0 ≤ dist w v := dist_nonneg
  have hzero : dist w v = 0 := by nlinarith
  exact dist_eq_zero.mp hzero

/-- The unique Shapley `λ`-discounted value function `v_λ : S → ℝ`. -/
def vLam (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) : S → ℝ :=
  (exists_unique_shapleyFixedPoint G hl0 hl1).choose

lemma vLam_fixed (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    shapleyOp G l (vLam G hl0 hl1) = vLam G hl0 hl1 :=
  (exists_unique_shapleyFixedPoint G hl0 hl1).choose_spec.1

lemma vLam_eq_of_fixed (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {w : S → ℝ} (hw : shapleyOp G l w = w) : w = vLam G hl0 hl1 :=
  (exists_unique_shapleyFixedPoint G hl0 hl1).choose_spec.2 w hw

lemma abs_vLam_le (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    |vLam G hl0 hl1 s| ≤ G.payoffBound := by
  let B := G.payoffBound
  let Sset : Set (S → ℝ) := {w | ∀ s', |w s'| ≤ B}
  have hclosed : IsClosed Sset := by
    have heq : Sset = ⋂ s', {w : S → ℝ | |w s'| ≤ B} := by ext w; simp [Sset]
    rw [heq]
    exact isClosed_iInter fun s' => isClosed_le (continuous_abs.comp (continuous_apply s'))
      continuous_const
  have hmaps : Set.MapsTo (shapleyOp G l) Sset Sset := fun w hw s' =>
    abs_shapleyOp_le G hl0.le hl1.le w (fun s'' a => G.abs_payoff_le_payoffBound 0 s'' a) hw s'
  have h0 : (fun _ : S => (0 : ℝ)) ∈ Sset := fun _ => by simp [B, G.payoffBound_nonneg]
  have hrestr : ContractingWith (⟨1 - l, sub_nonneg.mpr hl1.le⟩ : NNReal)
      (Set.MapsTo.restrict (shapleyOp G l) Sset Sset hmaps) := by
    refine ⟨(shapleyOp_contractingWith G hl0 hl1).1, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (shapleyOp G l x.1) (shapleyOp G l y.1) ≤ (1 - l) * dist x y
    rw [Subtype.dist_eq]
    exact dist_shapleyOp_le G hl0.le hl1.le x.1 y.1
  obtain ⟨w, hwmem, hwfix, -, -⟩ := hrestr.exists_fixedPoint' hclosed.isComplete hmaps
    (x := fun _ => 0) (hxs := h0) (hx := edist_ne_top _ _)
  have heq : w = vLam G hl0 hl1 := vLam_eq_of_fixed G hl0 hl1 hwfix
  rw [← heq]
  exact hwmem s

/-- Total real-extended discounted value function `vLamReal G l s` (equals `vLam` on `(0, 1)`
and `0` outside). -/
def vLamReal (G : Game (I := Fin 2) (S := S) A) (l : ℝ) (s : S) : ℝ :=
  if h : 0 < l ∧ l < 1 then vLam G h.1 h.2 s else 0

lemma vLamReal_eq (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    vLamReal G l s = vLam G hl0 hl1 s := by
  unfold vLamReal
  exact dite_eq_left ⟨hl0, hl1⟩

/-- Local Lipschitz continuity of `λ ↦ v_λ` on `(0, 1)`:
`|v_{l₁}(s) - v_{l₂}(s)| ≤ (2 * M / l₁) * |l₁ - l₂|`. -/
lemma dist_vLam_le (G : Game (I := Fin 2) (S := S) A) {l₁ l₂ : ℝ}
    (hl10 : 0 < l₁) (hl11 : l₁ < 1) (hl20 : 0 < l₂) (hl21 : l₂ < 1) :
    dist (vLam G hl10 hl11) (vLam G hl20 hl21) ≤ (2 * G.payoffBound / l₁) * |l₁ - l₂| := by
  let v₁ := vLam G hl10 hl11
  let v₂ := vLam G hl20 hl21
  have hstep : dist (shapleyOp G l₁ v₂) v₂ ≤ 2 * G.payoffBound * |l₁ - l₂| := by
    conv_lhs => arg 2; rw [show v₂ = shapleyOp G l₂ v₂ from (vLam_fixed G hl20 hl21).symm]
    rw [dist_pi_le_iff (mul_nonneg (mul_nonneg (by norm_num) G.payoffBound_nonneg) (abs_nonneg _))]
    intro s
    rw [Real.dist_eq]
    refine abs_matrixVal_sub_le (shapleyMatrix G l₁ v₂ s) (shapleyMatrix G l₂ v₂ s) fun a₀ a₁ => ?_
    unfold shapleyMatrix
    have hsub :
        (l₁ * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
            (1 - l₁) * (G.transition s (twoAct a₀ a₁)).expect v₂) -
          (l₂ * (G.stageGame s).payoff 0 (twoAct a₀ a₁) +
            (1 - l₂) * (G.transition s (twoAct a₀ a₁)).expect v₂) =
          (l₁ - l₂) * ((G.stageGame s).payoff 0 (twoAct a₀ a₁) -
            (G.transition s (twoAct a₀ a₁)).expect v₂) := by ring
    rw [hsub, abs_mul]
    have h1 := G.abs_payoff_le_payoffBound 0 s (twoAct a₀ a₁)
    have h2 := (G.transition s (twoAct a₀ a₁)).abs_expect_le (abs_vLam_le G hl20 hl21)
    have h3 : |(G.stageGame s).payoff 0 (twoAct a₀ a₁) -
        (G.transition s (twoAct a₀ a₁)).expect v₂| ≤ 2 * G.payoffBound := by
      calc |(G.stageGame s).payoff 0 (twoAct a₀ a₁) -
              (G.transition s (twoAct a₀ a₁)).expect v₂|
          ≤ |(G.stageGame s).payoff 0 (twoAct a₀ a₁)| +
              |(G.transition s (twoAct a₀ a₁)).expect v₂| := abs_sub _ _
        _ ≤ G.payoffBound + G.payoffBound := add_le_add h1 h2
        _ = 2 * G.payoffBound := by ring
    calc |l₁ - l₂| * |(G.stageGame s).payoff 0 (twoAct a₀ a₁) -
            (G.transition s (twoAct a₀ a₁)).expect v₂|
        ≤ |l₁ - l₂| * (2 * G.payoffBound) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 2 * G.payoffBound * |l₁ - l₂| := by ring
  have htri : dist v₁ v₂ ≤ dist (shapleyOp G l₁ v₁) (shapleyOp G l₁ v₂) +
      dist (shapleyOp G l₁ v₂) v₂ := by
    conv_lhs => rw [show v₁ = shapleyOp G l₁ v₁ from (vLam_fixed G hl10 hl11).symm]
    exact dist_triangle _ _ _
  have hcon := dist_shapleyOp_le G hl10.le hl11.le v₁ v₂
  have hmul : l₁ * dist v₁ v₂ ≤ 2 * G.payoffBound * |l₁ - l₂| := by linarith
  have hdiv : dist v₁ v₂ ≤ (2 * G.payoffBound * |l₁ - l₂|) / l₁ := (le_div_iff₀' hl10).mpr hmul
  simpa [div_mul_eq_mul_div] using hdiv

lemma abs_vLam_sub_le (G : Game (I := Fin 2) (S := S) A) {l₁ l₂ : ℝ}
    (hl10 : 0 < l₁) (hl11 : l₁ < 1) (hl20 : 0 < l₂) (hl21 : l₂ < 1) (s : S) :
    |vLam G hl10 hl11 s - vLam G hl20 hl21 s| ≤ (2 * G.payoffBound / l₁) * |l₁ - l₂| := by
  have hcoord : |vLam G hl10 hl11 s - vLam G hl20 hl21 s| ≤
      dist (vLam G hl10 hl11) (vLam G hl20 hl21) := by
    simpa [Real.dist_eq] using
      (dist_pi_le_iff dist_nonneg (f := vLam G hl10 hl11) (g := vLam G hl20 hl21)).mp le_rfl s
  exact le_trans hcoord (dist_vLam_le G hl10 hl11 hl20 hl21)

lemma continuousOn_vLamReal (G : Game (I := Fin 2) (S := S) A) (s : S) :
    ContinuousOn (fun l => vLamReal G l s) (Set.Ioo 0 1) := by
  rw [Metric.continuousOn_iff]
  intro l₁ hl₁ ε hε
  let K : ℝ := 2 * G.payoffBound / l₁ + 1
  have hK : 0 < K := by
    have hnn : 0 ≤ 2 * G.payoffBound / l₁ :=
      div_nonneg (mul_nonneg (by norm_num) G.payoffBound_nonneg) hl₁.1.le
    linarith
  refine ⟨ε / K, div_pos hε hK, fun l₂ hl₂ hdist => ?_⟩
  rw [Real.dist_eq, vLamReal_eq G hl₂.1 hl₂.2 s, vLamReal_eq G hl₁.1 hl₁.2 s, abs_sub_comm]
  have hlip := abs_vLam_sub_le G hl₁.1 hl₁.2 hl₂.1 hl₂.2 s
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have hle : (2 * G.payoffBound / l₁) * |l₁ - l₂| < K * (ε / K) := by
    have h1 : (2 * G.payoffBound / l₁) * |l₁ - l₂| ≤ K * |l₁ - l₂| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [K]; linarith
    have h2 : K * |l₁ - l₂| < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    linarith
  have hKmul : K * (ε / K) = ε := mul_div_cancel₀ ε (ne_of_gt hK)
  linarith

/-- Optimal stationary mixed action for Player `0` in the `l`-discounted game at state `s`. -/
def optMix0 (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    FinDist (A s 0) :=
  (matrixVal_spec (shapleyMatrix G l (vLam G hl0 hl1) s)).choose

/-- Optimal stationary mixed action for Player `1` in the `l`-discounted game at state `s`. -/
def optMix1 (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    FinDist (A s 1) :=
  (matrixVal_spec (shapleyMatrix G l (vLam G hl0 hl1) s)).choose_spec.choose

lemma optMix0_ge (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (s : S) (a₁ : A s 1) :
    vLam G hl0 hl1 s ≤
      (optMix0 G hl0 hl1 s).expect (fun a₀ => shapleyMatrix G l (vLam G hl0 hl1) s a₀ a₁) := by
  have hsp := (matrixVal_spec (shapleyMatrix G l (vLam G hl0 hl1) s)).choose_spec.choose_spec
  have hfix : matrixVal (shapleyMatrix G l (vLam G hl0 hl1) s) = vLam G hl0 hl1 s :=
    congrFun (vLam_fixed G hl0 hl1) s
  rw [← hfix]
  exact hsp.1 a₁

lemma optMix1_le (G : Game (I := Fin 2) (S := S) A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (s : S) (a₀ : A s 0) :
    (optMix1 G hl0 hl1 s).expect (fun a₁ => shapleyMatrix G l (vLam G hl0 hl1) s a₀ a₁) ≤
      vLam G hl0 hl1 s := by
  have hsp := (matrixVal_spec (shapleyMatrix G l (vLam G hl0 hl1) s)).choose_spec.choose_spec
  have hfix : matrixVal (shapleyMatrix G l (vLam G hl0 hl1) s) = vLam G hl0 hl1 s :=
    congrFun (vLam_fixed G hl0 hl1) s
  rw [← hfix]
  exact hsp.2 a₀

/-! ## Section 3: Player-Swap Symmetry for Two-Player Zero-Sum Games -/

/-- Swap player `0` and player `1` on `Fin 2`. -/
abbrev swapIdx : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

@[simp] lemma swapIdx_zero : swapIdx 0 = 1 := rfl
@[simp] lemma swapIdx_one : swapIdx 1 = 0 := rfl
@[simp] lemma swapIdx_swapIdx (i : Fin 2) : swapIdx (swapIdx i) = i := by fin_cases i <;> rfl

/-- Swapped action family `(swapAct A) s 0 = A s 1` and `(swapAct A) s 1 = A s 0`. -/
abbrev swapAct (A : S → Fin 2 → Type*) (s : S) : Fin 2 → Type _
  | ⟨0, _⟩ => A s 1
  | ⟨1, _⟩ => A s 0

instance swapAct_fintype (s : S) : ∀ i : Fin 2, Fintype (swapAct A s i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (A s 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (A s 0))

instance swapAct_nonempty (s : S) : ∀ i : Fin 2, Nonempty (swapAct A s i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (A s 1))
  | ⟨1, _⟩ => inferInstanceAs (Nonempty (A s 0))

/-- Map a joint action of `swapAct A` back to `JointAction A s`. -/
def unswapJoint {s : S} (a : JointAction (swapAct A) s) : JointAction A s
  | ⟨0, _⟩ => a 1
  | ⟨1, _⟩ => a 0

/-- Map a joint action of `A` forward to `JointAction (swapAct A) s`. -/
def swapJoint {s : S} (a : JointAction A s) : JointAction (swapAct A) s
  | ⟨0, _⟩ => a 1
  | ⟨1, _⟩ => a 0

lemma unswapJoint_twoAct {s : S} (a₁ : A s 1) (a₀ : A s 0) :
    unswapJoint (A := A) (twoAct (A := swapAct A) a₁ a₀) = twoAct a₀ a₁ := by
  funext i; fin_cases i <;> rfl

lemma unswapJoint_swapJoint {s : S} (a : JointAction A s) :
    unswapJoint (swapJoint a) = a := by
  funext i; fin_cases i <;> rfl

/-- The player-swapped stochastic game `swapGame G`. -/
def swapGame (G : Game (I := Fin 2) (S := S) A) : Game (I := Fin 2) (S := S) (swapAct A) where
  transition s a := G.transition s (unswapJoint a)
  stageGame s := ⟨fun i a => (G.stageGame s).payoff (swapIdx i) (unswapJoint a)⟩

lemma swapGame_isZeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G) :
    IsZeroSum (swapGame G) := by
  intro s a
  change (G.stageGame s).payoff 1 (unswapJoint a) + (G.stageGame s).payoff 0 (unswapJoint a) = 0
  linarith [hZ s (unswapJoint a)]

lemma vLam_swapGame {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    vLam (swapGame G) hl0 hl1 s = -vLam G hl0 hl1 s := by
  have hfix : shapleyOp (swapGame G) l (fun s' => -vLam G hl0 hl1 s') =
      fun s' => -vLam G hl0 hl1 s' := by
    funext s'
    unfold shapleyOp
    have hmat : shapleyMatrix (swapGame G) l (fun s'' => -vLam G hl0 hl1 s'') s' =
        fun (a₁ : A s' 1) (a₀ : A s' 0) => -shapleyMatrix G l (vLam G hl0 hl1) s' a₀ a₁ := by
      funext a₁ a₀
      unfold shapleyMatrix swapGame
      dsimp only
      rw [unswapJoint_twoAct]
      have hpay : (G.stageGame s').payoff 1 (twoAct a₀ a₁) =
          -(G.stageGame s').payoff 0 (twoAct a₀ a₁) := by
        linarith [hZ s' (twoAct a₀ a₁)]
      have hexp : (G.transition s' (twoAct a₀ a₁)).expect (fun s'' => -vLam G hl0 hl1 s'') =
          -(G.transition s' (twoAct a₀ a₁)).expect (vLam G hl0 hl1) := by
        unfold FinDist.expect
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s'' _ => by ring
      rw [hpay, hexp]
      ring
    rw [hmat, matrixVal_neg_transpose]
    exact congrArg Neg.neg (congrFun (vLam_fixed G hl0 hl1) s')
  have heq := vLam_eq_of_fixed (swapGame G) hl0 hl1 hfix
  exact (congrFun heq s).symm

/-- Swap a history of `swapAct A` to a history of `A`. -/
def unswapHistory (h : History (swapAct A)) : History A :=
  h.map fun x => ⟨x.1, unswapJoint x.2⟩

/-- Swap a history of `A` to a history of `swapAct A`. -/
def swapHistory (h : History A) : History (swapAct A) :=
  h.map fun x => ⟨x.1, swapJoint x.2⟩

lemma unswapHistory_swapHistory (h : History A) : unswapHistory (swapHistory h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [swapHistory, unswapHistory, List.map_cons]
    congr 1
    exact Sigma.ext rfl (heq_of_eq (unswapJoint_swapJoint a))

/-- Transport a Player `0` strategy of `swapGame G` to a Player `1` strategy of `G`. -/
def strat1OfSwap0 (σ₀ : Strategy (swapAct A) 0) : Strategy A 1 :=
  fun h s => σ₀ (swapHistory h) s

/-- Transport a Player `0` strategy of `G` to a Player `1` strategy of `swapGame G`. -/
def swapStrat1Of0 (τ₀ : Strategy A 0) : Strategy (swapAct A) 1 :=
  fun h s => τ₀ (unswapHistory h) s

lemma stage_swapGame_eq (G : Game (I := Fin 2) (S := S) A)
    (σ₀ : Strategy (swapAct A) 0) (τ₀ : Strategy A 0) :
    ∀ (t : ℕ) (h : History A) (s : S),
      (swapGame G).stage (twoPlayerProfile σ₀ (swapStrat1Of0 τ₀)) 0 t (swapHistory h) s =
        G.stage (twoPlayerProfile τ₀ (strat1OfSwap0 σ₀)) 1 t h s
  | 0, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer, expect_jointLaw_twoPlayer]
    simp only [swapStrat1Of0, unswapHistory_swapHistory, strat1OfSwap0, swapGame]
    have hfun : ∀ (a₀ : A s 0) (a₁ : A s 1),
        (G.stageGame s).payoff 1 (unswapJoint (twoAct (A := swapAct A) a₁ a₀)) =
          (G.stageGame s).payoff 1 (twoAct a₀ a₁) := fun a₀ a₁ => by
      rw [unswapJoint_twoAct]
    simp_rw [hfun]
    exact expect_comm_matrix
      (B := fun a₀ a₁ => (G.stageGame s).payoff 1 (twoAct a₀ a₁))
      (τ₀ h s) (σ₀ (swapHistory h) s)
  | t + 1, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer, expect_jointLaw_twoPlayer]
    simp only [swapStrat1Of0, unswapHistory_swapHistory, strat1OfSwap0]
    rw [expect_comm_matrix
      (B := fun (a₀ : A s 0) (a₁ : A s 1) =>
        ((swapGame G).transition s (twoAct (A := swapAct A) a₁ a₀)).expect fun s' =>
          (swapGame G).stage (twoPlayerProfile σ₀ (swapStrat1Of0 τ₀)) 0 t
            (⟨s, twoAct (A := swapAct A) a₁ a₀⟩ :: swapHistory h) s')
      (τ₀ h s) (σ₀ (swapHistory h) s)]
    refine FinDist.expect_congr _ fun a₁ => FinDist.expect_congr _ fun a₀ => ?_
    change (G.transition s (unswapJoint (twoAct (A := swapAct A) a₁ a₀))).expect _ = _
    rw [unswapJoint_twoAct]
    refine FinDist.expect_congr _ fun s' => ?_
    have hcons : (⟨s, twoAct (A := swapAct A) a₁ a₀⟩ :: swapHistory h) =
        swapHistory (⟨s, twoAct a₀ a₁⟩ :: h) := by
      simp only [swapHistory, List.map_cons]
      refine congrArg (· :: swapHistory h) (Sigma.ext rfl (heq_of_eq ?_))
      funext i; fin_cases i <;> rfl
    rw [hcons]
    exact stage_swapGame_eq G σ₀ τ₀ t (⟨s, twoAct a₀ a₁⟩ :: h) s'

lemma stream_swapGame_eq (G : Game (I := Fin 2) (S := S) A)
    (σ₀ : Strategy (swapAct A) 0) (τ₀ : Strategy A 0) (s : S) (t : ℕ) :
    (swapGame G).stream s (twoPlayerProfile σ₀ (swapStrat1Of0 τ₀)) 0 t =
      G.stream s (twoPlayerProfile τ₀ (strat1OfSwap0 σ₀)) 1 t :=
  stage_swapGame_eq G σ₀ τ₀ t [] s

end ShapleyOperator

end Uniform.Phase11.MatrixMinmax
