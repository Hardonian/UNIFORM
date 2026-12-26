/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.PerturbedGame

/-!
# Target-Group Degree Excision & First-Loss Comparison (Cardozo, §8)

Formalizes Section 8 of Marcos Cardozo (Dec 2026, `arXiv:2612.27766v1`):
1. Global degree `+1` of `perturbedMap` on `finiteBigOpenBox (AmbIdx A s₀)`,
2. Clamped auxiliary output map `outMap`, target-component degree `degInto`, local constancy,
   and evaluation `degInto = (strictLabels ... u_H).card` at every `MinComponent` minimizer `u_H`,
3. Nonemptiness `0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card` at a global `PriceMinimum`,
4. Mountain-pass wall lower bound `L v + wallDecrease G h ≤ b` and excised residual-degree
   comparison proving `FirstLossComparison` at uniform step `Δ = wallDecrease G h > 0`.
-/

@[expose] public noncomputable section

open Finset Filter Topology Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section FirstLossSection

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-! ## 1. Global Degree `+1` & Nonregularity of Component Minimizers -/

/-- Global degree of `perturbedMap` on `finiteBigOpenBox (AmbIdx A s₀)` equals `1` for every
`D' : I → ℝ` and `δ ≠ 0`. -/
theorem global_perturbedMap_degree_one
    (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    finiteOpenDeg (finiteBigOpenBox (AmbIdx A s₀))
      (isBounded_finiteBigOpenBox (AmbIdx A s₀))
      (perturbedMap G s₀ ℓ D' h δ) = 1 := by
  let f : AmbVec A s₀ → AmbVec A s₀ := fun u =>
    rowToAmb (fun i =>
      simplexProj (fun a => (rowProj u i).pmf a +
        perturbedScore G s₀ ℓ D' h δ (rowProj u) i a))
  have hf_eq : f = fun u => u - perturbedMap G s₀ ℓ D' h δ u := by
    funext u; unfold perturbedMap f; abel
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact continuous_id.sub (continuous_perturbedMap G s₀ ℓ D' h hδ)
  have hmap_eq : perturbedMap G s₀ ℓ D' h δ = fun u => u - f u := rfl
  rw [hmap_eq]
  exact finiteOpenDeg_displacement_bigBox hf_cont fun u p => rowToAmb_mem_Icc _ p

/-- Any minimizer `u_H` of a `MinComponent P L H u_H` (`P` convex, `L` continuous) is nonregular. -/
lemma minComponent_not_priceDescentAt
    {P : Set (I → ℝ)} (hP_conv : Convex ℝ P) {L : (I → ℝ) → ℝ} (hL_cont : Continuous L)
    {H : Set (I → ℝ)} {u_H : I → ℝ} (hmin : MinComponent P L H u_H) :
    ¬ PriceDescentAt P L u_H := by
  obtain ⟨huH, hHP, hmin_L, c, hH_eq⟩ := hmin
  have hu_Ω : u_H ∈ {z ∈ P | L z < c} := by
    rw [hH_eq] at huH
    exact connectedComponentIn_subset _ _ huH
  obtain ⟨r, hr_pos, hball_sub⟩ := sublevel_ball_subset_component hP_conv hL_cont hu_Ω
  rw [← hH_eq] at hball_sub
  rintro ⟨U, hUo, huU, τ, hτ_pos, Y, hYc, hY_sp⟩
  have hpath_c : Continuous fun t : ℝ => Y (u_H, t) :=
    hYc.comp (continuous_const.prodMk continuous_id)
  have h0_ball : (0 : ℝ) ∈ (fun t : ℝ => Y (u_H, t)) ⁻¹' Metric.ball u_H r := by
    change Y (u_H, 0) ∈ Metric.ball u_H r
    rw [(hY_sp u_H ⟨hHP huH, huU⟩).1]
    exact Metric.mem_ball_self hr_pos
  obtain ⟨δ_t, hδt_pos, hδt_sub⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hpath_c) 0 h0_ball
  let t₁ := min (δ_t / 2) τ
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hδt_pos) hτ_pos
  have hY_ball : Y (u_H, t₁) ∈ Metric.ball u_H r := hδt_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδt_pos))
  obtain ⟨hYP, hYL⟩ := (hY_sp u_H ⟨hHP huH, huU⟩).2 t₁ ⟨ht₁_pos, min_le_right _ _⟩
  have hYH : Y (u_H, t₁) ∈ H := hball_sub ⟨hYP, hY_ball⟩
  linarith [hmin_L (Y (u_H, t₁)) hYH]

/-! ## 2. Clamped Auxiliary Output Map & Compactness of Limiting Graph Slices -/

/-- Clamped one-step auxiliary output map `outMap G s₀ ℓ h z u ∈ priceBox G ℓ h`. -/
def outMap (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (z : I → ℝ) (u : AmbVec A s₀) : I → ℝ :=
  fun i => min (G.payoffBound + 1)
    (max (ℓ i - h / 2) (oneStepAux G s₀ (rowProj u) z i))

lemma continuous_outMap (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) :
    Continuous fun q : (I → ℝ) × AmbVec A s₀ => outMap G s₀ ℓ h q.1 q.2 := by
  unfold outMap oneStepAux
  refine continuous_pi fun i => continuous_const.min (continuous_const.max ?_)
  have hQ (k : I) (d : A s₀ k) : Continuous fun q : (I → ℝ) × AmbVec A s₀ =>
      (rowProj q.2 k).pmf d :=
    (continuous_rowProj_pmf k d).comp continuous_snd
  have hqi : Continuous fun q : (I → ℝ) × AmbVec A s₀ => q.1 i :=
    (continuous_apply i).comp continuous_fst
  have hexp : Continuous fun q : (I → ℝ) × AmbVec A s₀ =>
      (FinDist.productD (rowProj q.2)).expect
        (fun b => exitReward G s₀ i b - exitProb G s₀ b * q.1 i) :=
    continuous_productD_expect (X := (I → ℝ) × AmbVec A s₀) s₀
      (fun q : (I → ℝ) × AmbVec A s₀ => rowProj q.2) hQ
      (fun q b => exitReward G s₀ i b - exitProb G s₀ b * q.1 i)
      (fun _ => continuous_const.sub (continuous_const.mul hqi))
  exact hqi.add hexp

lemma outMap_mem_priceBox {G : Game A} {s₀ : S} {ℓ : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    (z : I → ℝ) (u : AmbVec A s₀) :
    outMap G s₀ ℓ h z u ∈ priceBox G ℓ h := by
  have hfl_le : ∀ i, ℓ i - h / 2 ≤ G.payoffBound + 1 := fun i => by
    have := (abs_le.mp (hl i).1).2; linarith
  refine ⟨fun i => le_min (hfl_le i) (le_max_left _ _), fun i => min_le_left _ _⟩

lemma outMap_of_isSafeProduct {G : Game A} {s₀ : S} {ℓ z : I → ℝ} {h : ℝ}
    (hz : z ∈ priceBox G ℓ h) {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x) :
    outMap G s₀ ℓ h z (rowToAmb x) = z := by
  funext i
  unfold outMap
  rw [rowProj_rowToAmb, oneStepAux_linear,
    expectedExitReward_eq_zero_of_isSafeProduct hx i, hx]
  have h1 : 0 + (1 - (0 : ℝ)) * z i = z i := by ring
  rw [h1, max_eq_right (hz.1 i), min_eq_right (hz.2 i)]

lemma outMap_at_inLimitingGraph
    {G : Game A} {s₀ : S} {ℓ D z : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (hm : PriceMinimum G s₀ ℓ h W D)
    {x : MixedRow A s₀} (hlim : InLimitingGraph G s₀ ℓ h z x) :
    (IsSafeProduct G s₀ x ∧ outMap G s₀ ℓ h z (rowToAmb x) = z) ∨
    (0 < hazard G s₀ x ∧
      outMap G s₀ ℓ h z (rowToAmb x) = oneStepAux G s₀ x z ∧
      treePrice G s₀ ℓ (outMap G s₀ ℓ h z (rowToAmb x)) h W +
        2 * h * hazard G s₀ x ≤ treePrice G s₀ ℓ z h W) := by
  rcases (hazard_nonneg G s₀ x).eq_or_lt with h0 | hpos
  · have hsafe : IsSafeProduct G s₀ x := h0.symm
    exact Or.inl ⟨hsafe, outMap_of_isSafeProduct hlim.1 hsafe⟩
  · right
    have haux := auxNash_of_inLimitingGraph_of_pos_hazard hl hh hsmall hlim hpos
    have hbox := haux.maps_box hl hh hlim.1
    have hout : outMap G s₀ ℓ h z (rowToAmb x) = oneStepAux G s₀ x z := by
      funext i
      unfold outMap
      rw [rowProj_rowToAmb, max_eq_right (hbox.1 i), min_eq_right (hbox.2 i)]
    refine ⟨hpos, hout, ?_⟩
    rw [hout]
    exact hm.descent z hlim.1 x haux

/-- Ambient limiting-graph fiber `{u | ∃ x, InLimitingGraph G s₀ ℓ h z x ∧ u = rowToAmb x}`. -/
def limitingGraphAmb (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) (z : I → ℝ) :
    Set (AmbVec A s₀) :=
  {u | ∃ x : MixedRow A s₀, InLimitingGraph G s₀ ℓ h z x ∧ u = rowToAmb x}

/-- Every fiber `limitingGraphAmb G s₀ ℓ h z` is compact (diagonal extraction in `[0, 1]^J`). -/
lemma isCompact_limitingGraphAmb (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) (z : I → ℝ) :
    IsCompact (limitingGraphAmb G s₀ ℓ h z) := by
  let boxAmb : Set (AmbVec A s₀) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact boxAmb := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : limitingGraphAmb G s₀ ℓ h z ⊆ boxAmb := by
    rintro _ ⟨x, _, rfl⟩ p _
    exact rowToAmb_mem_Icc x p
  refine hbox_comp.of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro uSeq uLim hu_mem hu_tend
  by_cases hz : z ∈ priceBox G ℓ h
  · -- For each `k : ℕ`, choose a root step within `1 / (k + 1)` of `(z, 0, uSeq k)`.
    have hex_step : ∀ k : ℕ, ∃ (Dk : I → ℝ) (δk : ℝ) (yk : MixedRow A s₀),
        (Dk ∈ priceBox G ℓ h ∧ 0 < δk ∧ δk < 1 / 2 ∧
          IsScoreRoot (perturbedScore G s₀ ℓ Dk h δk yk) yk) ∧
        dist Dk z < 1 / ((k : ℝ) + 1) ∧
        δk < 1 / ((k : ℝ) + 1) ∧
        dist (rowToAmb yk) (uSeq k) < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨xk, ⟨_, DSeq, δSeq, ySeq, hseq, hDt, hδt, hyt⟩, hux⟩ := hu_mem k
      have heps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hy_amb : Tendsto (fun n => rowToAmb (ySeq n)) atTop (nhds (uSeq k)) := by
        rw [hux]; exact tendsto_pi_nhds.mpr fun p => hyt p.1 p.2
      have hevD := (tendsto_iff_dist_tendsto_zero.mp hDt).eventually (gt_mem_nhds heps)
      have hevδ := hδt.eventually (gt_mem_nhds heps)
      have hevy := (tendsto_iff_dist_tendsto_zero.mp hy_amb).eventually (gt_mem_nhds heps)
      obtain ⟨n, hdD, hdδ, hdy⟩ := (hevD.and (hevδ.and hevy)).exists
      exact ⟨DSeq n, δSeq n, ySeq n, hseq n, hdD, hdδ, hdy⟩
    let DDiag (k : ℕ) := (hex_step k).choose
    let δDiag (k : ℕ) := (hex_step k).choose_spec.choose
    let yDiag (k : ℕ) := (hex_step k).choose_spec.choose_spec.choose
    have hspec := fun k => (hex_step k).choose_spec.choose_spec.choose_spec
    have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hD_tend : Tendsto DDiag atTop (nhds z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.1.le) hinv_t
    have hδ_tend : Tendsto δDiag atTop (nhds 0) :=
      squeeze_zero (fun k => (hspec k).1.2.1.le) (fun k => (hspec k).2.2.1.le) hinv_t
    have hy_amb_tend : Tendsto (fun k => rowToAmb (yDiag k)) atTop (nhds uLim) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hu_d := tendsto_iff_dist_tendsto_zero.mp hu_tend
      refine squeeze_zero (fun _ => dist_nonneg)
        (fun k => (dist_triangle (rowToAmb (yDiag k)) (uSeq k) uLim).trans
          (add_le_add (hspec k).2.2.2.le le_rfl)) ?_
      simpa using hinv_t.add hu_d
    obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
      exists_inLimitingGraph_subseq (fun k => (hspec k).1) hD_tend hδ_tend
    have hu_eq : uLim = rowToAmb xLim := by
      funext p
      exact tendsto_nhds_unique
        (((tendsto_pi_nhds.mp hy_amb_tend) p).comp hφ_mono.tendsto_atTop)
        (hcoord p.1 p.2)
    exact ⟨xLim, hlim_x, hu_eq⟩
  · obtain ⟨x0, hlim0, _⟩ := hu_mem 0
    exact absurd hlim0.1 hz

/-! ## 3. Sublevel Components & Target-Group Degree `degInto` (Cardozo §8.1) -/

/-- Structural properties of any sublevel component `H = connectedComponentIn {w ∈ P | L w < c} q₀`
(`q₀ ∈ {w ∈ P | L w < c}`):
1. `closure H ∩ {w ∈ P | L w < c} = H` (`H` is clopen in `{w ∈ P | L w < c}`),
2. `∃ U_H : Set (I → ℝ), IsOpen U_H ∧ P ∩ U_H = H` (`H` is relatively open in `P`),
3. `∃ u_H ∈ H, MinComponent P L H u_H` (`L` attains its minimum on `H` in the interior of `H`). -/
lemma sublevelComponent_clopen_open_and_min
    {P : Set (I → ℝ)} (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {c : ℝ} {q₀ : I → ℝ}
    (hq₀ : q₀ ∈ {w ∈ P | L w < c}) :
    let Ω_c := {w ∈ P | L w < c}
    let H := connectedComponentIn Ω_c q₀
    (closure H ∩ Ω_c = H) ∧
    (∃ U_H : Set (I → ℝ), IsOpen U_H ∧ P ∩ U_H = H) ∧
    (∃ u_H ∈ H, MinComponent P L H u_H) := by
  intro Ω_c H
  have hH_sub_Ω : H ⊆ Ω_c := connectedComponentIn_subset _ _
  have hH_sub_P : H ⊆ P := fun w hw => (hH_sub_Ω hw).1
  have hcl_inter : closure H ∩ Ω_c = H := by
    refine Set.Subset.antisymm ?_ (fun w hw => ⟨subset_closure hw, hH_sub_Ω hw⟩)
    rintro w ⟨hw_cl, hw_Ω⟩
    obtain ⟨r, hr_pos, hball⟩ := sublevel_ball_subset_component hP_conv hL_cont hw_Ω
    obtain ⟨q, hqH, hqw⟩ := Metric.mem_closure_iff.mp hw_cl r hr_pos
    rw [dist_comm] at hqw
    have hq_in_w := hball ⟨hH_sub_P hqH, hqw⟩
    have heq_comp : connectedComponentIn Ω_c w = H :=
      (connectedComponentIn_eq hq_in_w).trans
        (connectedComponentIn_eq (show q ∈ connectedComponentIn Ω_c q₀ from hqH)).symm
    rw [← heq_comp]
    exact mem_connectedComponentIn hw_Ω
  have hball_H : ∀ q ∈ H, ∃ r : ℝ, 0 < r ∧ P ∩ Metric.ball q r ⊆ H := fun q hq => by
    obtain ⟨r, hr, hsub⟩ := sublevel_ball_subset_component hP_conv hL_cont (hH_sub_Ω hq)
    have hcv : connectedComponentIn Ω_c q = H :=
      (connectedComponentIn_eq (show q ∈ connectedComponentIn Ω_c q₀ from hq)).symm
    rw [hcv] at hsub
    exact ⟨r, hr, hsub⟩
  let U_H : Set (I → ℝ) := ⋃ (q : I → ℝ) (hq : q ∈ H), Metric.ball q (hball_H q hq).choose
  have hUH_o : IsOpen U_H := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hPU_eq : P ∩ U_H = H := by
    refine Set.Subset.antisymm ?_ (fun q hq => ⟨hH_sub_P hq,
      Set.mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (hball_H q hq).choose_spec.1⟩⟩)
    rintro w ⟨hwP, hwU⟩
    obtain ⟨q, hqH, hwq⟩ := Set.mem_iUnion₂.mp hwU
    exact (hball_H q hqH).choose_spec.2 ⟨hwP, hwq⟩
  -- Compact `closure H ⊆ P` has a minimizer `u_H`, and `L u_H ≤ L q₀ < c` forces `u_H ∈ H`!
  have hclH_comp : IsCompact (closure H) :=
    hP_comp.of_isClosed_subset isClosed_closure (hP_comp.isClosed.closure_subset_iff.mpr hH_sub_P)
  have hq₀_H : q₀ ∈ H := mem_connectedComponentIn hq₀
  obtain ⟨u_H, hu_cl, hu_min⟩ :=
    hclH_comp.exists_isMinOn ⟨q₀, subset_closure hq₀_H⟩ hL_cont.continuousOn
  have hu_lt_c : L u_H < c :=
    (isMinOn_iff.mp hu_min q₀ (subset_closure hq₀_H)).trans_lt hq₀.2
  have hu_P : u_H ∈ P :=
    (hP_comp.isClosed.closure_subset_iff.mpr hH_sub_P) hu_cl
  have hu_H : u_H ∈ H := by
    rw [← hcl_inter]; exact ⟨hu_cl, hu_P, hu_lt_c⟩
  have hH_eq_u : H = connectedComponentIn Ω_c u_H :=
    connectedComponentIn_eq (show u_H ∈ connectedComponentIn Ω_c q₀ from hu_H)
  exact ⟨hcl_inter, ⟨U_H, hUH_o, hPU_eq⟩,
    ⟨u_H, hu_H, hu_H, hH_sub_P,
      fun z hz => isMinOn_iff.mp hu_min z (subset_closure hz), c, hH_eq_u⟩⟩

/-- Ambient open target region `{u ∈ finiteBigOpenBox | outMap G s₀ ℓ h z u ∈ H}`. -/
def targetOpen (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (H : Set (I → ℝ)) (z : I → ℝ) : Set (AmbVec A s₀) :=
  finiteBigOpenBox (AmbIdx A s₀) ∩ {u | outMap G s₀ ℓ h z u ∈ H}

lemma isBounded_targetOpen (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (H : Set (I → ℝ)) (z : I → ℝ) :
    Bornology.IsBounded (targetOpen G s₀ ℓ h H z) :=
  (isBounded_finiteBigOpenBox (AmbIdx A s₀)).subset Set.inter_subset_left

lemma isOpen_targetOpen {G : Game A} {s₀ : S} {ℓ : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    {H : Set (I → ℝ)} (hH_rel : ∃ U_H : Set (I → ℝ), IsOpen U_H ∧ priceBox G ℓ h ∩ U_H = H)
    (z : I → ℝ) :
    IsOpen (targetOpen G s₀ ℓ h H z) := by
  obtain ⟨U_H, hUH_o, hPU⟩ := hH_rel
  have hpre : {u : AmbVec A s₀ | outMap G s₀ ℓ h z u ∈ H} =
      (fun u => outMap G s₀ ℓ h z u) ⁻¹' U_H := by
    ext u
    change outMap G s₀ ℓ h z u ∈ H ↔ outMap G s₀ ℓ h z u ∈ U_H
    rw [← hPU]
    exact ⟨fun h1 => h1.2, fun h2 => ⟨outMap_mem_priceBox hl hh z u, h2⟩⟩
  unfold targetOpen
  rw [hpre]
  exact (isOpen_finiteBigOpenBox _).inter
    (hUH_o.preimage ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id)))

/-- If `A` and `B` are disjoint open sets, `frontier A` is disjoint from `A ∪ B`. -/
lemma disjoint_frontier_union_of_disjoint_open {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAo : IsOpen A) (hBo : IsOpen B) (hdisj : Disjoint A B) :
    Disjoint (frontier A) (A ∪ B) := by
  rw [Set.disjoint_left]
  intro x hxfr hxAB
  rw [hAo.frontier_eq] at hxfr
  rcases hxAB with hxA | hxB
  · exact hxfr.2 hxA
  · have hsub : closure A ⊆ Bᶜ :=
      hBo.isClosed_compl.closure_subset_iff.mpr (Set.disjoint_left.mp hdisj)
    exact (hsub hxfr.1) hxB

/-- Small-`δ` target-component degree `degInto G s₀ ℓ h H z : ℤ`. -/
def degInto (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (H : Set (I → ℝ)) (z : I → ℝ) : ℤ := by
  classical
  let P_ok (δ₀ : ℝ) : Prop :=
    0 < δ₀ ∧ δ₀ < 1 / 2 ∧
    ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ u ∈ frontier (targetOpen G s₀ ℓ h H z), perturbedMap G s₀ ℓ z h δ u ≠ 0
  exact if he : ∃ δ₀ : ℝ, P_ok δ₀ then
    finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
      (perturbedMap G s₀ ℓ z h (he.choose / 2))
  else 0

lemma ambBall_subset_ambClosedBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) :
    ambBall x r ⊆ ambClosedBall x r :=
  fun _ hu p _ => ⟨(hu p trivial).1.le, (hu p trivial).2.le⟩

/-- Helper equating `degInto G s₀ ℓ h H z` to `finiteOpenDeg` at any `δ ∈ (0, δ₀)` once
`frontier (targetOpen G s₀ ℓ h H z)` is root-free across `(0, δ₀)`. -/
private lemma degInto_eq_of_frontier_no_zero
    {G : Game A} {s₀ : S} {ℓ z : I → ℝ} {h : ℝ} {H : Set (I → ℝ)}
    (hTo_o : IsOpen (targetOpen G s₀ ℓ h H z))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2)
    (hfr : ∀ δ' ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ u ∈ frontier (targetOpen G s₀ ℓ h H z), perturbedMap G s₀ ℓ z h δ' u ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) δ₀) :
    degInto G s₀ ℓ h H z =
      finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
        (perturbedMap G s₀ ℓ z h δ) := by
  have hex_ok : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 / 2 ∧
      ∀ δ' ∈ Set.Ioo (0 : ℝ) δ₁,
        ∀ u ∈ frontier (targetOpen G s₀ ℓ h H z), perturbedMap G s₀ ℓ z h δ' u ≠ 0 :=
    ⟨δ₀, hδ₀_pos, hδ₀_half, hfr⟩
  unfold degInto
  dsimp only
  rw [dite_eq_left hex_ok]
  obtain ⟨hch_pos, _, hch_fr⟩ := hex_ok.choose_spec
  let δ_mid := min (hex_ok.choose / 2) δ / 2
  have hmid_pos : 0 < δ_mid := half_pos (lt_min (half_pos hch_pos) hδ.1)
  have hmid_δ₀ : δ_mid < δ₀ :=
    (half_lt_self (lt_min (half_pos hch_pos) hδ.1)).trans_le ((min_le_right _ _).trans hδ.2.le)
  have hmid_ch : δ_mid < hex_ok.choose :=
    (half_lt_self (lt_min (half_pos hch_pos) hδ.1)).trans_le
      ((min_le_left _ _).trans (half_lt_self hch_pos).le)
  have hlin_hom : ∀ {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
      (hfr_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ u ∈ frontier (targetOpen G s₀ ℓ h H z),
          perturbedMap G s₀ ℓ z h ((1 - t) * a₁ + t * a₂) u ≠ 0),
      finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
        (perturbedMap G s₀ ℓ z h a₂) =
      finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
        (perturbedMap G s₀ ℓ z h a₁) := by
    intro a₁ a₂ ha₁ ha₂ hfr_seg
    let δ_s (t : ℝ) : ℝ := (1 - max 0 (min 1 t)) * a₁ + (max 0 (min 1 t)) * a₂
    have hs_pos : ∀ t, 0 < δ_s t := fun t => by
      have hc0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
      have hc1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      dsimp only [δ_s]
      rcases eq_or_lt_of_le hc1 with heq | hlt
      · rw [heq]; simpa using ha₂
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha₁) (mul_nonneg hc0 ha₂.le)
    let Hs : ℝ × AmbVec A s₀ → AmbVec A s₀ :=
      fun tu => perturbedMap G s₀ ℓ z h (δ_s tu.1) tu.2
    have hδs_1d : Continuous δ_s := by
      have hcl : Continuous fun t : ℝ => max (0 : ℝ) (min 1 t) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((continuous_const.sub hcl).mul continuous_const).add (hcl.mul continuous_const)
    have hHs_c : Continuous Hs :=
      continuous_perturbedMap_on (X := ℝ × AmbVec A s₀) G s₀ ℓ h
        (fun _ : ℝ × AmbVec A s₀ => z) continuous_const
        (fun tu : ℝ × AmbVec A s₀ => δ_s tu.1) (hδs_1d.comp continuous_fst)
        (fun tu => (hs_pos tu.1).ne') Prod.snd continuous_snd
    have hh_eq := finiteOpenDeg_homotopy hTo_o (isBounded_targetOpen G s₀ ℓ h H z) hHs_c
      fun t ht u hu => by
        have hcl : max 0 (min 1 t) = t :=
          (max_eq_right (ht.1.trans (min_eq_right ht.2).ge)).trans (min_eq_right ht.2)
        dsimp only [Hs, δ_s]; rw [hcl]
        exact hfr_seg t ht u hu
    have h1s : (fun u => Hs (1, u)) = perturbedMap G s₀ ℓ z h a₂ := by
      funext u; dsimp only [Hs, δ_s]; norm_num
    have h0s : (fun u => Hs (0, u)) = perturbedMap G s₀ ℓ z h a₁ := by
      funext u; dsimp only [Hs, δ_s]; norm_num
    rwa [h1s, h0s] at hh_eq
  have hseg_ioo : ∀ {a₁ a₂ c₀ t : ℝ},
      a₁ ∈ Set.Ioo (0 : ℝ) c₀ → a₂ ∈ Set.Ioo (0 : ℝ) c₀ → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * a₁ + t * a₂ ∈ Set.Ioo (0 : ℝ) c₀ := by
    intro a₁ a₂ c₀ t ha₁ ha₂ ht
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simpa using ha₂.1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha₁.1)
          (mul_nonneg ht.1 ha₂.1.le)
    · calc (1 - t) * a₁ + t * a₂
          ≤ (1 - t) * max a₁ a₂ + t * max a₁ a₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = max a₁ a₂ := by ring
        _ < c₀ := max_lt ha₁.2 ha₂.2
  have heq1 := hlin_hom hmid_pos (half_pos hch_pos) fun t ht u hu =>
    hch_fr _ (hseg_ioo ⟨hmid_pos, hmid_ch⟩ ⟨half_pos hch_pos, half_lt_self hch_pos⟩ ht) u hu
  have heq2 := hlin_hom hmid_pos hδ.1 fun t ht u hu =>
    hfr _ (hseg_ioo ⟨hmid_pos, hmid_δ₀⟩ hδ ht) u hu
  exact heq1.trans heq2.symm

/-- **Cardozo Section 8.1 (`degInto_local_const`):**
For any sublevel component `H = connectedComponentIn {w ∈ P | L w < c} q₀`
and any `z ∈ P` satisfying `L z ≤ c` and `z ∉ closure H \ H`, there exist `r_z > 0` and
`δ_z ∈ (0, 1 / 2)` such that:
1. For all `0 < δ < δ_z`, `degInto G s₀ ℓ h H z` equals `finiteOpenDeg` on `targetOpen H z`
   and no root of `perturbedMap G s₀ ℓ z h δ` lies on `frontier (targetOpen G s₀ ℓ h H z)`.
2. For all `z' ∈ P ∩ Metric.ball z r_z` with `L z' ≤ c` and `z' ∉ closure H \ H`,
   `degInto G s₀ ℓ h H z' = degInto G s₀ ℓ h H z`. -/
theorem degInto_local_const
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W c : ℝ} {q₀ z : I → ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (hm : PriceMinimum G s₀ ℓ h W D)
    (hq₀ : q₀ ∈ {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c})
    (hz_P : z ∈ priceBox G ℓ h)
    (hz_le : treePrice G s₀ ℓ z h W ≤ c)
    (hz_nbdry : z ∉ closure (connectedComponentIn
      {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c} q₀) \
        connectedComponentIn {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c} q₀) :
    let H := connectedComponentIn {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c} q₀
    ∃ (r_z δ_z : ℝ), 0 < r_z ∧ 0 < δ_z ∧ δ_z < 1 / 2 ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) δ_z,
        (∀ u ∈ frontier (targetOpen G s₀ ℓ h H z), perturbedMap G s₀ ℓ z h δ u ≠ 0) ∧
        degInto G s₀ ℓ h H z =
          finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
            (perturbedMap G s₀ ℓ z h δ)) ∧
      (∀ z' ∈ priceBox G ℓ h ∩ Metric.ball z r_z,
        treePrice G s₀ ℓ z' h W ≤ c → z' ∉ closure H \ H →
        degInto G s₀ ℓ h H z' = degInto G s₀ ℓ h H z) := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun w => treePrice G s₀ ℓ w h W
  let Ω_c := {w ∈ P | L w < c}
  let H := connectedComponentIn Ω_c q₀
  intro H'
  change ∃ (r_z δ_z : ℝ), 0 < r_z ∧ 0 < δ_z ∧ δ_z < 1 / 2 ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) δ_z,
      (∀ u ∈ frontier (targetOpen G s₀ ℓ h H z), perturbedMap G s₀ ℓ z h δ u ≠ 0) ∧
      degInto G s₀ ℓ h H z =
        finiteOpenDeg (targetOpen G s₀ ℓ h H z) (isBounded_targetOpen G s₀ ℓ h H z)
          (perturbedMap G s₀ ℓ z h δ)) ∧
    (∀ z' ∈ P ∩ Metric.ball z r_z, L z' ≤ c → z' ∉ closure H \ H →
      degInto G s₀ ℓ h H z' = degInto G s₀ ℓ h H z)
  obtain ⟨hcl_inter, hH_rel, _⟩ := sublevelComponent_clopen_open_and_min
    (P := P) (L := L) isCompact_Icc (convex_Icc _ _) hm.continuous hq₀
  change closure H ∩ Ω_c = H at hcl_inter
  change ∃ U_H, IsOpen U_H ∧ P ∩ U_H = H at hH_rel
  -- Every `(z, x) ∈ Γ` maps either into `H` or outside `closure H`!
  have hlim_dichot : ∀ x : MixedRow A s₀, InLimitingGraph G s₀ ℓ h z x →
      outMap G s₀ ℓ h z (rowToAmb x) ∈ H ∨ outMap G s₀ ℓ h z (rowToAmb x) ∉ closure H := by
    intro x hlim
    rcases outMap_at_inLimitingGraph hl hh hsmall hm hlim with ⟨_, hout⟩ | ⟨hq_pos, _, hdec⟩
    · rw [hout]
      by_cases hzH : z ∈ H
      · exact Or.inl hzH
      · exact Or.inr fun hz_cl => hz_nbdry ⟨hz_cl, hzH⟩
    · have hlt_c : L (outMap G s₀ ℓ h z (rowToAmb x)) < c := by
        have : 0 < 2 * h * hazard G s₀ x := by positivity
        linarith
      have hmem_Ω : outMap G s₀ ℓ h z (rowToAmb x) ∈ Ω_c :=
        ⟨outMap_mem_priceBox hl hh z (rowToAmb x), hlt_c⟩
      by_cases hin_cl : outMap G s₀ ℓ h z (rowToAmb x) ∈ closure H
      · left; rw [← hcl_inter]; exact ⟨hin_cl, hmem_Ω⟩
      · exact Or.inr hin_cl
  let A_z := targetOpen G s₀ ℓ h H z
  let B_z : Set (AmbVec A s₀) :=
    finiteBigOpenBox (AmbIdx A s₀) ∩ {u | outMap G s₀ ℓ h z u ∉ closure H}
  have hAz_o : IsOpen A_z := isOpen_targetOpen hl hh hH_rel z
  have hBz_o : IsOpen B_z := (isOpen_finiteBigOpenBox _).inter
    (isClosed_closure.isOpen_compl.preimage
      ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id)))
  have hAB_disj : Disjoint A_z B_z := by
    rw [Set.disjoint_left]
    exact fun u huA huB => huB.2 (subset_closure huA.2)
  have hex_unif : ∃ k : ℕ,
      ∀ z' ∈ P ∩ Metric.ball z ((1 : ℝ) / ((k : ℝ) + 3)),
        ∀ δ ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / ((k : ℝ) + 3)), ∀ u : AmbVec A s₀,
          perturbedMap G s₀ ℓ z' h δ u = 0 →
            (u ∈ A_z ∧ u ∈ targetOpen G s₀ ℓ h H z') ∨
            (u ∈ B_z ∧ outMap G s₀ ℓ h z' u ∉ closure H) := by
    by_contra! hfail
    choose zSeq hzSeq δSeq hδSeq uSeq hrootSeq hbadSeq using hfail
    have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      refine h1.congr fun k => ?_
      push_cast; ring
    have hz_t : Tendsto zSeq atTop (nhds z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun k => (Metric.mem_ball.mp (hzSeq k).2).le) hinv_t
    have hδ_t : Tendsto δSeq atTop (nhds 0) :=
      squeeze_zero (fun k => (hδSeq k).1.le) (fun k => (hδSeq k).2.le) hinv_t
    have hy_ex : ∀ k : ℕ, ∃ y : MixedRow A s₀,
        uSeq k = rowToAmb y ∧
        IsScoreRoot (perturbedScore G s₀ ℓ (zSeq k) h (δSeq k) y) y :=
      fun k => (ambEq_zero_iff_isScoreRoot _ (uSeq k)).mp (hrootSeq k)
    choose ySeq hu_eq_y hroot_y using hy_ex
    have hseq : ∀ k : ℕ, zSeq k ∈ P ∧ 0 < δSeq k ∧ δSeq k < 1 / 2 ∧
        IsScoreRoot (perturbedScore G s₀ ℓ (zSeq k) h (δSeq k) (ySeq k)) (ySeq k) := fun k =>
      ⟨(hzSeq k).1, (hδSeq k).1,
       (hδSeq k).2.trans_le (by
         have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
         have h1 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
           one_div_le_one_div_of_le (by norm_num) (by linarith)
         linarith),
       hroot_y k⟩
    obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
      exists_inLimitingGraph_subseq hseq hz_t hδ_t
    have hu_tend : Tendsto (fun m => uSeq (φ m)) atTop (nhds (rowToAmb xLim)) := by
      simp_rw [hu_eq_y]
      exact tendsto_pi_nhds.mpr fun p => hcoord p.1 p.2
    have hu_in_big : ∀ m, uSeq (φ m) ∈ finiteBigOpenBox (AmbIdx A s₀) := fun m => by
      rw [hu_eq_y (φ m)]
      exact mem_finiteBigOpenBox_of_Icc (rowToAmb_mem_Icc _)
    obtain ⟨U_H, hUH_o, hPU⟩ := hH_rel
    have hout_z_t : Tendsto (fun m => outMap G s₀ ℓ h z (uSeq (φ m))) atTop
        (nhds (outMap G s₀ ℓ h z (rowToAmb xLim))) :=
      ((continuous_outMap G s₀ ℓ h).comp
        (continuous_const.prodMk continuous_id)).tendsto _ |>.comp hu_tend
    have hout_z'_t : Tendsto (fun m => outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m))) atTop
        (nhds (outMap G s₀ ℓ h z (rowToAmb xLim))) :=
      ((continuous_outMap G s₀ ℓ h).tendsto (z, rowToAmb xLim)).comp
        ((hz_t.comp hφ_mono.tendsto_atTop).prodMk_nhds hu_tend)
    rcases hlim_dichot xLim hlim_x with hinH | hnotCl
    · have hin_UH : outMap G s₀ ℓ h z (rowToAmb xLim) ∈ U_H := by
        rw [← hPU] at hinH; exact hinH.2
      obtain ⟨m, hm1, hm2⟩ :=
        ((hout_z_t.eventually (hUH_o.mem_nhds hin_UH)).and
          (hout_z'_t.eventually (hUH_o.mem_nhds hin_UH))).exists
      have h1 : outMap G s₀ ℓ h z (uSeq (φ m)) ∈ H := by
        rw [← hPU]; exact ⟨outMap_mem_priceBox hl hh _ _, hm1⟩
      have h2 : outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∈ H := by
        rw [← hPU]; exact ⟨outMap_mem_priceBox hl hh _ _, hm2⟩
      exact (hbadSeq (φ m)).1 ⟨hu_in_big m, h1⟩ ⟨hu_in_big m, h2⟩
    · have hcl_o : IsOpen (closure H)ᶜ := isClosed_closure.isOpen_compl
      obtain ⟨m, hm1, hm2⟩ :=
        ((hout_z_t.eventually (hcl_o.mem_nhds hnotCl)).and
          (hout_z'_t.eventually (hcl_o.mem_nhds hnotCl))).exists
      exact hm2 ((hbadSeq (φ m)).2 ⟨hu_in_big m, hm1⟩)
  obtain ⟨k₀, hk₀⟩ := hex_unif
  let r_z : ℝ := (1 : ℝ) / ((k₀ : ℝ) + 3)
  have hrz_pos : 0 < r_z := by dsimp [r_z]; positivity
  have hrz_half : r_z < 1 / 2 := by
    dsimp only [r_z]
    have hk_nn : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
    have h1 : (1 : ℝ) / ((k₀ : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hfr_disj := disjoint_frontier_union_of_disjoint_open hAz_o hBz_o hAB_disj
  have hfr_z' : ∀ z' ∈ P ∩ Metric.ball z r_z, ∀ δ ∈ Set.Ioo (0 : ℝ) r_z,
      ∀ u ∈ frontier A_z, perturbedMap G s₀ ℓ z' h δ u ≠ 0 := by
    intro z' hz' δ hδ u hu_fr h0
    rcases hk₀ z' hz' δ hδ u h0 with ⟨huA, _⟩ | ⟨huB, _⟩
    · exact Set.disjoint_left.mp hfr_disj hu_fr (Or.inl huA)
    · exact Set.disjoint_left.mp hfr_disj hu_fr (Or.inr huB)
  have hdeg_z_eq : ∀ δ ∈ Set.Ioo (0 : ℝ) r_z,
      degInto G s₀ ℓ h H z =
        finiteOpenDeg A_z (isBounded_targetOpen G s₀ ℓ h H z) (perturbedMap G s₀ ℓ z h δ) :=
    fun _ hδ => degInto_eq_of_frontier_no_zero hAz_o hrz_pos hrz_half
      (fun δ' hδ' => hfr_z' z ⟨hz_P, Metric.mem_ball_self hrz_pos⟩ δ' hδ') hδ
  refine ⟨r_z, r_z, hrz_pos, hrz_pos, hrz_half,
    fun δ hδ => ⟨hfr_z' z ⟨hz_P, Metric.mem_ball_self hrz_pos⟩ δ hδ, hdeg_z_eq δ hδ⟩,
    fun z' hz' _ _ => ?_⟩
  let A_z' := targetOpen G s₀ ℓ h H z'
  let B_z' : Set (AmbVec A s₀) :=
    finiteBigOpenBox (AmbIdx A s₀) ∩ {u | outMap G s₀ ℓ h z' u ∉ closure H}
  have hAz'_o : IsOpen A_z' := isOpen_targetOpen hl hh hH_rel z'
  have hBz'_o : IsOpen B_z' := (isOpen_finiteBigOpenBox _).inter
    (isClosed_closure.isOpen_compl.preimage
      ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id)))
  have hAB'_disj : Disjoint A_z' B_z' := by
    rw [Set.disjoint_left]; exact fun u huA huB => huB.2 (subset_closure huA.2)
  have hfr'_disj := disjoint_frontier_union_of_disjoint_open hAz'_o hBz'_o hAB'_disj
  have hfr_on_z' : ∀ δ ∈ Set.Ioo (0 : ℝ) r_z,
      ∀ u ∈ frontier A_z', perturbedMap G s₀ ℓ z' h δ u ≠ 0 := by
    intro δ hδ u hu_fr h0
    rcases hk₀ z' hz' δ hδ u h0 with ⟨_, huA'⟩ | ⟨huB, hnotCl'⟩
    · exact Set.disjoint_left.mp hfr'_disj hu_fr (Or.inl huA')
    · exact Set.disjoint_left.mp hfr'_disj hu_fr (Or.inr ⟨huB.1, hnotCl'⟩)
  let δSt := r_z / 2
  have hδSt_pos : 0 < δSt := half_pos hrz_pos
  have hδSt_rz : δSt < r_z := half_lt_self hrz_pos
  have hdeg_z'_eq : degInto G s₀ ℓ h H z' =
      finiteOpenDeg A_z' (isBounded_targetOpen G s₀ ℓ h H z')
        (perturbedMap G s₀ ℓ z' h δSt) :=
    degInto_eq_of_frontier_no_zero hAz'_o hrz_pos hrz_half hfr_on_z' ⟨hδSt_pos, hδSt_rz⟩
  -- Excision at `(z', δSt)` between `A_z'` and `A_z ∩ A_z'` and `A_z`:
  have hbdd_inter : Bornology.IsBounded (A_z ∩ A_z') :=
    (isBounded_targetOpen G s₀ ℓ h H z).subset Set.inter_subset_left
  have hexc1 : finiteOpenDeg A_z' (isBounded_targetOpen G s₀ ℓ h H z')
      (perturbedMap G s₀ ℓ z' h δSt) =
      finiteOpenDeg (A_z ∩ A_z') hbdd_inter (perturbedMap G s₀ ℓ z' h δSt) := by
    refine finiteOpenDeg_excision (hAz_o.inter hAz'_o) hAz'_o
      hbdd_inter (isBounded_targetOpen G s₀ ℓ h H z') Set.inter_subset_right
      (continuous_perturbedMap G s₀ ℓ z' h hδSt_pos.ne') fun u ⟨hu_cl, hunot⟩ h0 => ?_
    rcases hk₀ z' hz' δSt ⟨hδSt_pos, hδSt_rz⟩ u h0 with ⟨huA, huA'⟩ | ⟨_, hnotCl'⟩
    · exact hunot ⟨huA, huA'⟩
    · have hcl_sub : closure A_z' ⊆ {w | outMap G s₀ ℓ h z' w ∈ closure H} :=
        (isClosed_closure.preimage
          ((continuous_outMap G s₀ ℓ h).comp
            (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
          fun w hw => subset_closure hw.2
      exact hnotCl' (hcl_sub hu_cl)
  have hexc2 : finiteOpenDeg A_z (isBounded_targetOpen G s₀ ℓ h H z)
      (perturbedMap G s₀ ℓ z' h δSt) =
      finiteOpenDeg (A_z ∩ A_z') hbdd_inter (perturbedMap G s₀ ℓ z' h δSt) := by
    refine finiteOpenDeg_excision (hAz_o.inter hAz'_o) hAz_o
      hbdd_inter (isBounded_targetOpen G s₀ ℓ h H z) Set.inter_subset_left
      (continuous_perturbedMap G s₀ ℓ z' h hδSt_pos.ne') fun u ⟨hu_cl, hunot⟩ h0 => ?_
    rcases hk₀ z' hz' δSt ⟨hδSt_pos, hδSt_rz⟩ u h0 with ⟨huA, huA'⟩ | ⟨huB, _⟩
    · exact hunot ⟨huA, huA'⟩
    · have hcl_sub : closure A_z ⊆ {w | outMap G s₀ ℓ h z w ∈ closure H} :=
        (isClosed_closure.preimage
          ((continuous_outMap G s₀ ℓ h).comp
            (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
          fun w hw => subset_closure hw.2
      exact huB.2 (hcl_sub hu_cl)
  -- Homotopy along segment `z_t = (1 - t) • z + t • z' ∈ P ∩ Metric.ball z r_z` on `A_z`:
  have hseg_hom : finiteOpenDeg A_z (isBounded_targetOpen G s₀ ℓ h H z)
      (perturbedMap G s₀ ℓ z' h δSt) =
      finiteOpenDeg A_z (isBounded_targetOpen G s₀ ℓ h H z)
        (perturbedMap G s₀ ℓ z h δSt) := by
    let z_seg (t : ℝ) : I → ℝ := (1 - t) • z + t • z'
    let Hz_map : ℝ × AmbVec A s₀ → AmbVec A s₀ :=
      fun tu => perturbedMap G s₀ ℓ (z_seg tu.1) h δSt tu.2
    have hzseg_1d : Continuous z_seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hHz_c : Continuous Hz_map :=
      continuous_perturbedMap_on (X := ℝ × AmbVec A s₀) G s₀ ℓ h
        (fun tu : ℝ × AmbVec A s₀ => z_seg tu.1) (hzseg_1d.comp continuous_fst)
        (fun _ : ℝ × AmbVec A s₀ => δSt) continuous_const (fun _ => hδSt_pos.ne')
        Prod.snd continuous_snd
    have hconv_pb : Convex ℝ (P ∩ Metric.ball z r_z) :=
      (convex_Icc _ _).inter (convex_ball z r_z)
    have hh_z := finiteOpenDeg_homotopy hAz_o (isBounded_targetOpen G s₀ ℓ h H z) hHz_c
      fun t ht u hu => by
        have hzt_in : z_seg t ∈ P ∩ Metric.ball z r_z :=
          hconv_pb ⟨hz_P, Metric.mem_ball_self hrz_pos⟩ hz'
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
        exact hfr_z' (z_seg t) hzt_in δSt ⟨hδSt_pos, hδSt_rz⟩ u hu
    have h1z : (fun u => Hz_map (1, u)) = perturbedMap G s₀ ℓ z' h δSt := by
      funext u; dsimp only [Hz_map, z_seg]; simp
    have h0z : (fun u => Hz_map (0, u)) = perturbedMap G s₀ ℓ z h δSt := by
      funext u; dsimp only [Hz_map, z_seg]; simp
    rwa [h1z, h0z] at hh_z
  rw [hdeg_z'_eq, hexc1, ← hexc2, hseg_hom, ← hdeg_z_eq δSt ⟨hδSt_pos, hδSt_rz⟩]

/-- `degInto G s₀ ℓ h H` is constant across the connected component `H`. -/
theorem degInto_const_on_component
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W c : ℝ} {q₀ : I → ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (hm : PriceMinimum G s₀ ℓ h W D)
    (hq₀ : q₀ ∈ {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c}) :
    let H := connectedComponentIn {w ∈ priceBox G ℓ h | treePrice G s₀ ℓ w h W < c} q₀
    ∀ z₁ ∈ H, ∀ z₂ ∈ H, degInto G s₀ ℓ h H z₁ = degInto G s₀ ℓ h H z₂ := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun w => treePrice G s₀ ℓ w h W
  let Ω_c := {w ∈ P | L w < c}
  intro H z₁ hz₁ z₂ hz₂
  have hloc : ∀ z ∈ H, ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ H ∩ Metric.ball z r, degInto G s₀ ℓ h H z' = degInto G s₀ ℓ h H z := by
    intro z hz
    have hz_Ω := connectedComponentIn_subset _ _ hz
    obtain ⟨r_z, _, hrz_pos, _, _, _, hloc_z⟩ :=
      degInto_local_const hl hh hsmall hm hq₀ hz_Ω.1 hz_Ω.2.le (fun hbd => hbd.2 hz)
    exact ⟨r_z, hrz_pos, fun z' ⟨hz'H, hz'B⟩ =>
      hloc_z z' ⟨(connectedComponentIn_subset _ _ hz'H).1, hz'B⟩
        (connectedComponentIn_subset _ _ hz'H).2.le (fun hbd => hbd.2 hz'H)⟩
  let d₁ := degInto G s₀ ℓ h H z₁
  let U_eq : Set (I → ℝ) :=
    ⋃ (z : I → ℝ) (hz : z ∈ H ∧ degInto G s₀ ℓ h H z = d₁),
      Metric.ball z (hloc z hz.1).choose
  let U_ne : Set (I → ℝ) :=
    ⋃ (z : I → ℝ) (hz : z ∈ H ∧ degInto G s₀ ℓ h H z ≠ d₁),
      Metric.ball z (hloc z hz.1).choose
  have hUeq_o : IsOpen U_eq := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUne_o : IsOpen U_ne := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  by_contra hne
  have hcov : H ⊆ U_eq ∪ U_ne := fun z hz => by
    by_cases hdz : degInto G s₀ ℓ h H z = d₁
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, ⟨hz, hdz⟩,
        Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨hz, hdz⟩,
        Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
  have hne1 : (H ∩ U_eq).Nonempty :=
    ⟨z₁, hz₁, Set.mem_iUnion₂.mpr ⟨z₁, ⟨hz₁, rfl⟩,
      Metric.mem_ball_self (hloc z₁ hz₁).choose_spec.1⟩⟩
  have hne2 : (H ∩ U_ne).Nonempty :=
    ⟨z₂, hz₂, Set.mem_iUnion₂.mpr ⟨z₂, ⟨hz₂, Ne.symm hne⟩,
      Metric.mem_ball_self (hloc z₂ hz₂).choose_spec.1⟩⟩
  obtain ⟨w, hwH, hw1, hw2⟩ :=
    isPreconnected_connectedComponentIn U_eq U_ne hUeq_o hUne_o hcov hne1 hne2
  obtain ⟨q₁, ⟨hq₁H, hq₁_eq⟩, hwq₁⟩ := Set.mem_iUnion₂.mp hw1
  obtain ⟨q₂, ⟨hq₂H, hq₂_ne⟩, hwq₂⟩ := Set.mem_iUnion₂.mp hw2
  have he1 := (hloc q₁ hq₁H).choose_spec.2 w ⟨hwH, hwq₁⟩
  have he2 := (hloc q₂ hq₂H).choose_spec.2 w ⟨hwH, hwq₂⟩
  exact hq₂_ne (he2.symm.trans (he1.trans hq₁_eq))

/-- **Cardozo Section 8.1 (`degInto_at_minComponent`):**
At any component minimizer `MinComponent P L H u_H`, `degInto G s₀ ℓ h H u_H` equals the number
of strict safe labels `((strictLabels G s₀ (safeLabels G s₀ ℓ) u_H).card : ℤ)`. -/
theorem degInto_at_minComponent
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j)
    {H : Set (I → ℝ)} {u_H : I → ℝ}
    (hmin : MinComponent (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) H u_H) :
    degInto G s₀ ℓ h H u_H =
      ((strictLabels G s₀ (safeLabels G s₀ ℓ) u_H).card : ℤ) := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  obtain ⟨huH, hHP, hmin_L, c, hH_eq⟩ := hmin
  have hu_Ω : u_H ∈ {w ∈ P | L w < c} := by
    rw [hH_eq] at huH; exact connectedComponentIn_subset _ _ huH
  have hnd_u : ¬ PriceDescentAt P L u_H :=
    minComponent_not_priceDescentAt (convex_Icc _ _) hm.continuous ⟨huH, hHP, hmin_L, c, hH_eq⟩
  obtain ⟨_, hH_rel, _⟩ := sublevelComponent_clopen_open_and_min
    (P := P) (L := L) isCompact_Icc (convex_Icc _ _) hm.continuous hu_Ω
  rw [← hH_eq] at hH_rel
  have hTo_open : IsOpen (targetOpen G s₀ ℓ h H u_H) := isOpen_targetOpen hl hh hH_rel u_H
  let S_u := strictLabels G s₀ (safeLabels G s₀ ℓ) u_H
  -- For each `x* ∈ S_u`, `rowToAmb x* ∈ targetOpen G s₀ ℓ h H u_H`, so choose `r_in x*`
  -- with `ambClosedBall x* (r_in x*) ⊆ targetOpen G s₀ ℓ h H u_H` and apply
  -- `strictLabel_isolator_degree_one`!
  have hex_iso : ∀ xStar ∈ S_u, ∃ (rStar δStar : ℝ),
      0 < rStar ∧ rStar ≤ safeSepRadius G s₀ ℓ ∧
      0 < δStar ∧ δStar < 1 / 2 ∧
      ambClosedBall xStar rStar ⊆ targetOpen G s₀ ℓ h H u_H ∧
      ∀ δ : ℝ, 0 < δ → δ < δStar →
        (∀ u ∈ frontier (ambBall xStar rStar), perturbedMap G s₀ ℓ u_H h δ u ≠ 0) ∧
        finiteOpenDeg (ambBall xStar rStar) (isBounded_ambBall xStar rStar)
          (perturbedMap G s₀ ℓ u_H h δ) = 1 := by
    intro xStar hxStar
    have hx_safe : IsSafeProduct G s₀ xStar :=
      (mem_safeLabels_cases (Finset.mem_filter.mp hxStar).1).1
    have hu_in_To : rowToAmb xStar ∈ targetOpen G s₀ ℓ h H u_H :=
      ⟨mem_finiteBigOpenBox_of_Icc (rowToAmb_mem_Icc xStar),
       by
         change outMap G s₀ ℓ h u_H (rowToAmb xStar) ∈ H
         rw [outMap_of_isSafeProduct (hHP huH) hx_safe]; exact huH⟩
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp hTo_open (rowToAmb xStar) hu_in_To
    let r_cap := min (safeSepRadius G s₀ ℓ) (r_b / 2)
    have hrcap_pos : 0 < r_cap :=
      lt_min (safeSepRadius_pos_and_le G s₀ ℓ).1 (half_pos hrb_pos)
    obtain ⟨rStar, U_D, δStar, hr_pos, hr_le, _, hu_UD, hδ_pos, hδ_half, hdeg_sp⟩ :=
      strictLabel_isolator_degree_one (h := h) hxStar hrcap_pos (min_le_left _ _)
    have hsub_To : ambClosedBall xStar rStar ⊆ targetOpen G s₀ ℓ h H u_H := by
      intro u hu
      refine hrb_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hlt_rb : rStar < r_b :=
        hr_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrb_pos))
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr_pos.le).mpr fun p => ?_) hlt_rb
      obtain ⟨h1, h2⟩ := hu p trivial
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      exact ⟨by linarith, by linarith⟩
    refine ⟨rStar, δStar, hr_pos, hr_le.trans (min_le_left _ _), hδ_pos, hδ_half, hsub_To,
      fun δ hδ0 hδ_lt => ?_⟩
    obtain ⟨_, hfr, hdeg1⟩ := (hdeg_sp u_H hu_UD).2 δ hδ0 hδ_lt
    exact ⟨hfr, hdeg1⟩
  let r_of (x : MixedRow A s₀) : ℝ := if hx : x ∈ S_u then (hex_iso x hx).choose else 1
  let δ_of (x : MixedRow A s₀) : ℝ :=
    if hx : x ∈ S_u then (hex_iso x hx).choose_spec.choose else 1 / 4
  have hr_spec : ∀ x (hx : x ∈ S_u),
      0 < r_of x ∧ r_of x ≤ safeSepRadius G s₀ ℓ ∧
      0 < δ_of x ∧ δ_of x < 1 / 2 ∧
      ambClosedBall x (r_of x) ⊆ targetOpen G s₀ ℓ h H u_H ∧
      ∀ δ : ℝ, 0 < δ → δ < δ_of x →
        (∀ u ∈ frontier (ambBall x (r_of x)), perturbedMap G s₀ ℓ u_H h δ u ≠ 0) ∧
        finiteOpenDeg (ambBall x (r_of x)) (isBounded_ambBall x (r_of x))
          (perturbedMap G s₀ ℓ u_H h δ) = 1 := fun x hx => by
    dsimp only [r_of, δ_of]; simp only [hx, ↓reduceDIte]
    exact (hex_iso x hx).choose_spec.choose_spec
  -- By `degInto_local_const` at `u_H`, obtain `δ_loc > 0` where `degInto H u_H` stabilizes:
  have hu_loc := degInto_local_const hl hh hsmall hm hu_Ω (hHP huH) hu_Ω.2.le
    (fun hbd => hbd.2 (hH_eq ▸ huH))
  rw [← hH_eq] at hu_loc
  obtain ⟨_, δ_loc, _, hδloc_pos, _, hdeg_loc, _⟩ := hu_loc
  -- Compactness: for small `δ > 0`, NO root of `perturbedMap G s₀ ℓ u_H h δ` in
  -- `closure (targetOpen G s₀ ℓ h H u_H)` lies outside `⋃ x ∈ S_u, ambBall x (r_of x)`!
  let B_iso : Set (AmbVec A s₀) := ⋃ x ∈ S_u, ambBall x (r_of x)
  have hex_exc_δ : ∃ k : ℕ,
      ∀ δ ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / ((k : ℝ) + 3)),
        ∀ u ∈ closure (targetOpen G s₀ ℓ h H u_H) \ B_iso,
          perturbedMap G s₀ ℓ u_H h δ u ≠ 0 := by
    by_contra! hfail
    choose δSeq hδSeq uSeq huSeq hrootSeq using hfail
    have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      refine h1.congr fun k => ?_; push_cast; ring
    have hδ_t : Tendsto δSeq atTop (nhds 0) :=
      squeeze_zero (fun k => (hδSeq k).1.le) (fun k => (hδSeq k).2.le) hinv_t
    have hy_ex : ∀ k, ∃ y, uSeq k = rowToAmb y ∧
        IsScoreRoot (perturbedScore G s₀ ℓ u_H h (δSeq k) y) y :=
      fun k => (ambEq_zero_iff_isScoreRoot _ (uSeq k)).mp (hrootSeq k)
    choose ySeq hu_eq_y hroot_y using hy_ex
    have hseq : ∀ k, u_H ∈ P ∧ 0 < δSeq k ∧ δSeq k < 1 / 2 ∧
        IsScoreRoot (perturbedScore G s₀ ℓ u_H h (δSeq k) (ySeq k)) (ySeq k) := fun k =>
      ⟨hHP huH, (hδSeq k).1,
       (hδSeq k).2.trans_le (by
         have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
         have h1 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
           one_div_le_one_div_of_le (by norm_num) (by linarith)
         linarith),
       hroot_y k⟩
    obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
      exists_inLimitingGraph_subseq hseq tendsto_const_nhds hδ_t
    have hu_tend : Tendsto (fun m => uSeq (φ m)) atTop (nhds (rowToAmb xLim)) := by
      simp_rw [hu_eq_y]; exact tendsto_pi_nhds.mpr fun p => hcoord p.1 p.2
    -- `rowToAmb xLim` lies in `closure (targetOpen H u_H)`, so `outMap u_H _ ∈ closure H`:
    have huLim_cl : rowToAmb xLim ∈ closure (targetOpen G s₀ ℓ h H u_H) :=
      isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall fun m => (huSeq (φ m)).1)
    have hout_clH : outMap G s₀ ℓ h u_H (rowToAmb xLim) ∈ closure H := by
      have hsub : closure (targetOpen G s₀ ℓ h H u_H) ⊆
          {w | outMap G s₀ ℓ h u_H w ∈ closure H} :=
        (isClosed_closure.preimage
          ((continuous_outMap G s₀ ℓ h).comp
            (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
          fun w hw => subset_closure hw.2
      exact hsub huLim_cl
    -- Hence `L u_H ≤ L (outMap u_H (rowToAmb xLim))`, ruling out `0 < hazard G s₀ xLim`!
    have hL_ge : L u_H ≤ L (outMap G s₀ ℓ h u_H (rowToAmb xLim)) := by
      have hcl_L : closure H ⊆ {w : I → ℝ | L u_H ≤ L w} :=
        (isClosed_le continuous_const hm.continuous).closure_subset_iff.mpr hmin_L
      exact hcl_L hout_clH
    rcases outMap_at_inLimitingGraph hl hh hsmall hm hlim_x with ⟨hx_safe, _⟩ | ⟨hq_pos, _, hdec⟩
    · have hx_Su : xLim ∈ S_u :=
        safe_inLimitingGraph_mem_strictLabels hl hh hsmall gap hm.weight hm.large
          hsingle (hHP huH) hnd_u hlim_x hx_safe
      have hin_B : rowToAmb xLim ∈ B_iso :=
        Set.mem_biUnion hx_Su (mem_ambBall_self xLim (hr_spec xLim hx_Su).1)
      have hB_open : IsOpen B_iso := isOpen_biUnion fun x _ => isOpen_ambBall x (r_of x)
      obtain ⟨m, hm_in⟩ := (hu_tend.eventually (hB_open.mem_nhds hin_B)).exists
      exact (huSeq (φ m)).2 hm_in
    · have : 0 < 2 * h * hazard G s₀ xLim := by positivity
      linarith
  obtain ⟨k_e, hk_e⟩ := hex_exc_δ
  -- Pick `δ` smaller than `δ_loc`, `1 / (k_e + 3)`, and `δ_of x` for all `x ∈ S_u`:
  let δ_min_Su : ℝ := if hne : S_u.Nonempty then S_u.inf' hne δ_of else 1 / 4
  have hδSu_pos : 0 < δ_min_Su := by
    dsimp only [δ_min_Su]; split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun x hx => (hr_spec x hx).2.2.1
    · norm_num
  let δ := min δ_loc (min ((1 : ℝ) / ((k_e : ℝ) + 3)) δ_min_Su) / 2
  have hδ_pos : 0 < δ :=
    half_pos (lt_min hδloc_pos (lt_min (by positivity) hδSu_pos))
  have hδ_lt_loc : δ < δ_loc :=
    (half_lt_self (lt_min hδloc_pos (lt_min (by positivity) hδSu_pos))).trans_le
      (min_le_left _ _)
  have hδ_lt_ke : δ < (1 : ℝ) / ((k_e : ℝ) + 3) :=
    (half_lt_self (lt_min hδloc_pos (lt_min (by positivity) hδSu_pos))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_Su : ∀ x ∈ S_u, δ < δ_of x := fun x hx => by
    have hne : S_u.Nonempty := ⟨x, hx⟩
    have hle : δ_min_Su ≤ δ_of x := by
      dsimp only [δ_min_Su]; simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le δ_of hx
    exact ((half_lt_self (lt_min hδloc_pos (lt_min (by positivity) hδSu_pos))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))).trans_le hle
  rw [(hdeg_loc δ ⟨hδ_pos, hδ_lt_loc⟩).2]
  have hB_open : IsOpen B_iso := isOpen_biUnion fun x _ => isOpen_ambBall x (r_of x)
  have hB_sub : B_iso ⊆ targetOpen G s₀ ℓ h H u_H := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu
    exact (hr_spec x hx).2.2.2.2.1 (fun p _ => ⟨(hux p trivial).1.le, (hux p trivial).2.le⟩)
  have hB_bdd : Bornology.IsBounded B_iso :=
    (isBounded_targetOpen G s₀ ℓ h H u_H).subset hB_sub
  rw [finiteOpenDeg_excision hB_open hTo_open hB_bdd
    (isBounded_targetOpen G s₀ ℓ h H u_H) hB_sub
    (continuous_perturbedMap G s₀ ℓ u_H h hδ_pos.ne')
    (hk_e δ ⟨hδ_pos, hδ_lt_ke⟩)]
  have hdisj : (↑S_u : Set (MixedRow A s₀)).PairwiseDisjoint (fun x => ambBall x (r_of x)) := by
    intro x₁ hx₁ x₂ hx₂ hne
    exact (disjoint_ambClosedBall_of_ne
      (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 hne
      (hr_spec x₁ hx₁).2.1 (hr_spec x₂ hx₂).2.1).mono
      (ambBall_subset_ambClosedBall _ _) (ambBall_subset_ambClosedBall _ _)
  rw [finiteOpenDeg_biUnion_disjoint S_u (fun x => ambBall x (r_of x))
    (fun x _ => isOpen_ambBall x (r_of x))
    (fun x => isBounded_ambBall x (r_of x))
    hdisj hB_bdd
    (continuous_perturbedMap G s₀ ℓ u_H h hδ_pos.ne')
    (fun x hx => (hr_spec x hx).2.2.2.2.2 δ hδ_pos (hδ_lt_Su x hx) |>.1)]
  calc ∑ x ∈ S_u, finiteOpenDeg (ambBall x (r_of x)) (isBounded_ambBall x (r_of x))
          (perturbedMap G s₀ ℓ u_H h δ)
      = ∑ _x ∈ S_u, (1 : ℤ) := Finset.sum_congr rfl fun x hx =>
          (hr_spec x hx).2.2.2.2.2 δ hδ_pos (hδ_lt_Su x hx) |>.2
    _ = (S_u.card : ℤ) := by simp

/-- **Part 1 of `local_label_degree_comparison` (`strictLabels_card_pos_of_priceMinimum`):**
At a global `PriceMinimum`, `0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card` (in fact `= 1`). -/
theorem strictLabels_card_pos_of_priceMinimum
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card := by
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  have htop : MinComponent P L P D :=
    top_minComponent isCompact_Icc (convex_Icc _ _).isPreconnected
      hm.continuous.continuousOn hm.mem hm.min
  have hdeg_card := degInto_at_minComponent hl hh hsmall gap hm hsingle htop
  -- Since `outMap G s₀ ℓ h D u ∈ P` for all `u`, `targetOpen G s₀ ℓ h P D = finiteBigOpenBox`!
  have hTo_eq : targetOpen G s₀ ℓ h P D = finiteBigOpenBox (AmbIdx A s₀) := by
    ext u
    exact ⟨fun hu => hu.1, fun hu => ⟨hu, outMap_mem_priceBox hl hh D u⟩⟩
  obtain ⟨_, _, _, c, hP_eq⟩ := htop
  have hD_Ω : D ∈ {w ∈ P | L w < c} := by
    have hD_P : D ∈ P := hm.mem
    rw [hP_eq] at hD_P
    exact connectedComponentIn_subset _ _ hD_P
  have hloc := degInto_local_const hl hh hsmall hm hD_Ω hm.mem hD_Ω.2.le
    (fun hbd => hbd.2 (hP_eq ▸ hm.mem))
  rw [← hP_eq] at hloc
  obtain ⟨_, δ_z, _, hδ_pos, _, hdeg_eq, _⟩ := hloc
  have hhalf_in : δ_z / 2 ∈ Set.Ioo (0 : ℝ) δ_z := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hdeg1 : degInto G s₀ ℓ h P D = 1 := by
    rw [(hdeg_eq (δ_z / 2) hhalf_in).2,
      finiteOpenDeg_congr_set (hbdd₂ := isBounded_finiteBigOpenBox _) hTo_eq]
    exact global_perturbedMap_degree_one G s₀ ℓ D h (half_pos hδ_pos).ne'
  rw [hdeg1] at hdeg_card
  omega

/-! ## 4. Cardozo Sections 8.2–8.3: First-Loss Mountain-Pass & Residual Excision -/

/-- **Cardozo Section 8.2 (`wallDecrease_le_sInf_connectLevels`):**
Every continuum `C ⊆ V` connecting `v` (`x₀ ∈ strictLabels ... v`) to `E_loss` (`x₀` not strict)
crosses the wall of `x₀` inside `V`, where `wall_descent_and_uniform_decrease` lowers `L` by at
least `wallDecrease G h` inside `V`; hence `L v + wallDecrease G h ≤ sInf (connectLevels ...)`. -/
lemma wallDecrease_le_sInf_connectLevels
    {G : Game A} {s₀ : S} {ℓ : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    {V : Set (I → ℝ)} {v : I → ℝ} {a : ℝ}
    (hv_Ω : v ∈ {z ∈ priceBox G ℓ h | treePrice G s₀ ℓ z h W < a})
    (hV_eq : V = connectedComponentIn {z ∈ priceBox G ℓ h | treePrice G s₀ ℓ z h W < a} v)
    (hv_min : ∀ z ∈ V, treePrice G s₀ ℓ v h W ≤ treePrice G s₀ ℓ z h W)
    {x₀ : MixedRow A s₀} (hx₀ : x₀ ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) v)
    {O_amb : Set (I → ℝ)} (hO_open : IsOpen O_amb)
    (hPO_eq : priceBox G ℓ h ∩ O_amb = strictRegion G s₀ ℓ h x₀)
    (hVE_ne : (V ∩ (priceBox G ℓ h ∩ O_ambᶜ)).Nonempty) :
    treePrice G s₀ ℓ v h W + wallDecrease G h ≤
      sInf (connectLevels (fun z => treePrice G s₀ ℓ z h W) V (priceBox G ℓ h ∩ O_ambᶜ) v) := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  let E_loss := P ∩ O_ambᶜ
  have hL_cont : Continuous L := continuous_treePrice G s₀ ℓ h hW
  have hVE_ne' : (connectedComponentIn {z ∈ P | L z < a} v ∩ E_loss).Nonempty := by
    rwa [← hV_eq]
  obtain ⟨hne_lvl, _, _, _, _⟩ :=
    connectLevels_sInf_props (P := P) (L := L) isCompact_Icc (convex_Icc _ _) hL_cont hv_Ω hVE_ne'
  rw [← hV_eq] at hne_lvl
  have hx₀_lbl : x₀ ∈ safeLabels G s₀ ℓ := (Finset.mem_filter.mp hx₀).1
  have hprot₀ := safeLabels_protected hl hx₀_lbl hh
  have hv_O : v ∈ O_amb := by
    have hv_st : v ∈ P ∩ O_amb := by
      rw [hPO_eq]; exact ⟨hv_Ω.1, (Finset.mem_filter.mp hx₀).2⟩
    exact hv_st.2
  refine le_csInf hne_lvl ?_
  rintro c ⟨_, C, _, hC_pre, hC_sub, hvC, ⟨w₁, hw₁C, hw₁E⟩⟩
  -- `C` meets `closure (C ∩ O_amb) \ O_amb` at some wall point `z_w ∈ C`!
  have hex_wall : ∃ z_w ∈ C, z_w ∈ closure (C ∩ O_amb) ∧ z_w ∉ O_amb := by
    by_contra! hno
    let U₁ := O_amb
    let U₂ := (closure (C ∩ O_amb))ᶜ
    have hcov : C ⊆ U₁ ∪ U₂ := fun z hzC => by
      by_cases hzO : z ∈ O_amb
      · exact Or.inl hzO
      · exact Or.inr fun hz_cl => hzO (hno z hzC hz_cl)
    have hne1 : (C ∩ U₁).Nonempty := ⟨v, hvC, hv_O⟩
    have hne2 : (C ∩ U₂).Nonempty :=
      ⟨w₁, hw₁C, fun hw_cl => hw₁E.2 (hno w₁ hw₁C hw_cl)⟩
    obtain ⟨q, hqC, hq1, hq2⟩ :=
      hC_pre U₁ U₂ hO_open isClosed_closure.isOpen_compl hcov hne1 hne2
    exact hq2 (subset_closure ⟨hqC, hq1⟩)
  obtain ⟨z_w, hzw_C, hzw_cl, hzw_notO⟩ := hex_wall
  have hzw_V : z_w ∈ V := (hC_sub hzw_C).1
  have hzw_L_le : L z_w ≤ c := (hC_sub hzw_C).2
  have hzw_Ω : z_w ∈ {z ∈ P | L z < a} := by
    rw [hV_eq] at hzw_V
    exact connectedComponentIn_subset _ _ hzw_V
  have hCO_sub : C ∩ O_amb ⊆ strictRegion G s₀ ℓ h x₀ := fun q ⟨hqC, hqO⟩ => by
    rw [← hPO_eq]
    have hqV : q ∈ V := (hC_sub hqC).1
    rw [hV_eq] at hqV
    exact ⟨(connectedComponentIn_subset _ _ hqV).1, hqO⟩
  obtain ⟨_, hzw_le⟩ := mem_closure_strictRegion_le (closure_mono hCO_sub hzw_cl)
  have hzw_not_st : ¬ ∀ i, bestSoloReceiptLt G s₀ x₀ i (z_w i) := fun hst => by
    have h1 : z_w ∈ P ∩ O_amb := by rw [hPO_eq]; exact ⟨hzw_Ω.1, hst⟩
    exact hzw_notO h1.2
  obtain ⟨_, Y_path, hYp_c, hYp_0, hYp_box, hYp_dec, hYp_tau⟩ :=
    wall_descent_and_uniform_decrease hl hh hsmall gap hW hw1 hzw_Ω.1 hprot₀ hzw_le hzw_not_st
  let τ₀ := motionStepScale G h
  have hτ₀_pos : 0 < τ₀ := motionStepScale_pos G hh
  -- `Y_path '' [0, τ₀] ⊆ {z ∈ P | L z < a}`, so `Y_path τ₀ ∈ V`!
  have harc_sub : Y_path '' Set.Icc (0 : ℝ) τ₀ ⊆ {z ∈ P | L z < a} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hYp_0]; exact hzw_Ω
    · exact ⟨(hYp_box t ht).1,
        (hYp_dec t ⟨ht_pos, ht.2⟩).trans_lt (by linarith [mul_pos hh ht_pos, hzw_Ω.2])⟩
  have hpre_arc : IsPreconnected (Y_path '' Set.Icc (0 : ℝ) τ₀) :=
    isPreconnected_Icc.image Y_path hYp_c.continuousOn
  have hzw_comp : z_w ∈ connectedComponentIn {z ∈ P | L z < a} v := by rwa [← hV_eq]
  have hsub_V := hpre_arc.subset_connectedComponentIn
    ⟨0, ⟨le_rfl, hτ₀_pos.le⟩, hYp_0⟩ harc_sub
  rw [(connectedComponentIn_eq hzw_comp).symm, ← hV_eq] at hsub_V
  have hYtau_V : Y_path τ₀ ∈ V := hsub_V ⟨τ₀, ⟨hτ₀_pos.le, le_rfl⟩, rfl⟩
  linarith [hv_min (Y_path τ₀) hYtau_V, hYp_tau]

/-- **Reusable Finite Occupied-Components Extraction (`badComps_finite_occupied`):**
Given a family `badComps` of connected components of `Ω_b = {z ∈ P | L z < b}` and ANY compact set
`C_out ⊆ P` such that `C_out ∩ closure (⋃ H ∈ badComps, H) ⊆ Ω_b`, there exists a FINITE subset
`occ : Finset (Set (I → ℝ))` (`∀ H ∈ occ, H ∈ badComps`) such that `C_out` is completely disjoint
from `closure (⋃ (H ∈ badComps) (_ : H ∉ occ), H)`. -/
lemma badComps_finite_occupied
    {P : Set (I → ℝ)} (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {b : ℝ}
    {badComps : Set (Set (I → ℝ))}
    (hbad_spec : ∀ H ∈ badComps,
      ∃ q ∈ {z ∈ P | L z < b}, H = connectedComponentIn {z ∈ P | L z < b} q)
    {C_out : Set (I → ℝ)} (hC_comp : IsCompact C_out)
    (hC_in_Ω : C_out ∩ closure (⋃ H ∈ badComps, H) ⊆ {z ∈ P | L z < b}) :
    ∃ occ : Finset (Set (I → ℝ)),
      (∀ H ∈ occ, H ∈ badComps) ∧
      Disjoint C_out (closure (⋃ (H ∈ badComps) (_ : H ∉ occ), H)) := by
  classical
  let Ω_b := {z ∈ P | L z < b}
  let B_union := ⋃ H ∈ badComps, H
  let C_hit := C_out ∩ closure B_union
  have hChit_comp : IsCompact C_hit := hC_comp.inter_right isClosed_closure
  -- Each `w ∈ C_hit` lies in `Ω_b` and has a ball `Metric.ball w r_w` with
  -- `P ∩ Metric.ball w r_w ⊆ H_w` for a unique `H_w ∈ badComps`!
  have hw_comp : ∀ w ∈ C_hit, ∃ (r : ℝ) (H_w : Set (I → ℝ)),
      0 < r ∧ H_w ∈ badComps ∧ P ∩ Metric.ball w r ⊆ H_w := by
    intro w hw
    have hw_Ω : w ∈ Ω_b := hC_in_Ω hw
    obtain ⟨r, hr_pos, hball⟩ := sublevel_ball_subset_component hP_conv hL_cont hw_Ω
    obtain ⟨q, hqB, hqw⟩ := Metric.mem_closure_iff.mp hw.2 r hr_pos
    rw [dist_comm] at hqw
    obtain ⟨H_w, hHw_bad, hqHw⟩ := Set.mem_iUnion₂.mp hqB
    obtain ⟨q₀, _, hHw_eq⟩ := hbad_spec H_w hHw_bad
    have hqP : q ∈ P := by
      rw [hHw_eq] at hqHw; exact (connectedComponentIn_subset _ _ hqHw).1
    have hq_in_w := hball ⟨hqP, hqw⟩
    have heq_H : connectedComponentIn Ω_b w = H_w := by
      rw [hHw_eq] at hqHw ⊢
      exact (connectedComponentIn_eq hq_in_w).trans (connectedComponentIn_eq hqHw).symm
    rw [heq_H] at hball
    exact ⟨r, H_w, hr_pos, hHw_bad, hball⟩
  -- Cover compact `C_hit` by finitely many such balls!
  let r_w (w : I → ℝ) : ℝ := if hw : w ∈ C_hit then (hw_comp w hw).choose else 1
  let H_of (w : I → ℝ) : Set (I → ℝ) :=
    if hw : w ∈ C_hit then (hw_comp w hw).choose_spec.choose else ∅
  have hrw_sp : ∀ w (hw : w ∈ C_hit),
      0 < r_w w ∧ H_of w ∈ badComps ∧ P ∩ Metric.ball w (r_w w) ⊆ H_of w := fun w hw => by
    dsimp only [r_w, H_of]; simp only [hw, ↓reduceDIte]
    exact (hw_comp w hw).choose_spec.choose_spec
  obtain ⟨F_sub, hF_cov_sub⟩ :=
    hChit_comp.elim_finite_subcover (fun p : C_hit => Metric.ball p.1 (r_w p.1))
      (fun _ => Metric.isOpen_ball)
      (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrw_sp w hw).1⟩)
  let occ : Finset (Set (I → ℝ)) := F_sub.image fun p => H_of p.1
  have hocc_bad : ∀ H ∈ occ, H ∈ badComps := by
    intro H hH
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hH
    exact (hrw_sp p.1 p.2).2.1
  refine ⟨occ, hocc_bad, ?_⟩
  let B_rest := ⋃ (H ∈ badComps) (_ : H ∉ occ), H
  rw [Set.disjoint_left]
  intro w hw_Cout hw_cl_rest
  have hBrest_sub_B : B_rest ⊆ B_union := by
    intro z hz
    obtain ⟨H, hH_bad, hz1⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨_, hzH⟩ := Set.mem_iUnion.mp hz1
    exact Set.mem_biUnion hH_bad hzH
  have hw_Chit : w ∈ C_hit := ⟨hw_Cout, closure_mono hBrest_sub_B hw_cl_rest⟩
  obtain ⟨p, hpF, hwp⟩ := Set.mem_iUnion₂.mp (hF_cov_sub hw_Chit)
  have hHp_occ : H_of p.1 ∈ occ := Finset.mem_image_of_mem _ hpF
  -- `Metric.ball p.1 (r_w p.1)` is an open neighborhood of `w`, so it meets `B_rest`!
  obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hwp
  obtain ⟨q, hq_rest, hqw⟩ := Metric.mem_closure_iff.mp hw_cl_rest r_b hrb_pos
  rw [dist_comm] at hqw
  obtain ⟨H_q, hHq_bad, hq1⟩ := Set.mem_iUnion₂.mp hq_rest
  obtain ⟨hHq_not_occ, hqHq⟩ := Set.mem_iUnion.mp hq1
  obtain ⟨q₀, _, hHq_eq⟩ := hbad_spec H_q hHq_bad
  have hqP : q ∈ P := by
    rw [hHq_eq] at hqHq; exact (connectedComponentIn_subset _ _ hqHq).1
  have hq_in_Hp : q ∈ H_of p.1 := (hrw_sp p.1 p.2).2.2 ⟨hqP, hrb_sub hqw⟩
  obtain ⟨p₀, _, hHp_eq⟩ := hbad_spec (H_of p.1) (hrw_sp p.1 p.2).2.1
  have hHq_eq_Hp : H_q = H_of p.1 := by
    rw [hHq_eq] at hqHq ⊢
    rw [hHp_eq] at hq_in_Hp ⊢
    exact (connectedComponentIn_eq hqHq).trans (connectedComponentIn_eq hq_in_Hp).symm
  exact hHq_not_occ (hHq_eq_Hp ▸ hHp_occ)

/-- Algebraic isolator-plus-residual decomposition of `finiteOpenDeg (targetOpen G s₀ ℓ h H z')`
at fixed `(z', δ)`: when `S_y ⊆ safeLabels G s₀ ℓ` has pairwise-disjoint isolator balls
`ambClosedBall x (r_iso x)` (`r_iso x ∈ (0, safeSepRadius G s₀ ℓ]`) inside which `rowToAmb x` is
the unique zero of `perturbedMap G s₀ ℓ z' h δ` (with degree `1` on `ambBall x (r_iso x)`), and
`frontier (targetOpen G s₀ ℓ h H z')` contains no zeros:
1. If `z' ∉ closure H`, `finiteOpenDeg (targetOpen ...) = finiteOpenDeg (Ω_res ∩ targetOpen ...)`.
2. If `z' ∈ H`, `finiteOpenDeg (targetOpen ...)` adds `(S_y.card : ℤ)`. -/
private lemma targetOpen_deg_decomp_isolators
    {G : Game A} {s₀ : S} {ℓ z' : I → ℝ} {h δ : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hδ_pos : 0 < δ)
    {H : Set (I → ℝ)}
    (hH_rel : ∃ U_H : Set (I → ℝ), IsOpen U_H ∧ priceBox G ℓ h ∩ U_H = H)
    (hz'_P : z' ∈ priceBox G ℓ h)
    {S_y : Finset (MixedRow A s₀)} (hSy_sub : ∀ x ∈ S_y, x ∈ safeLabels G s₀ ℓ)
    {r_iso : MixedRow A s₀ → ℝ}
    (hr_pos : ∀ x ∈ S_y, 0 < r_iso x)
    (hr_le : ∀ x ∈ S_y, r_iso x ≤ safeSepRadius G s₀ ℓ)
    (hiso_zero : ∀ x ∈ S_y,
      (∀ u ∈ ambClosedBall x (r_iso x),
        perturbedMap G s₀ ℓ z' h δ u = 0 ↔ u = rowToAmb x) ∧
      finiteOpenDeg (ambBall x (r_iso x)) (isBounded_ambBall x (r_iso x))
        (perturbedMap G s₀ ℓ z' h δ) = 1)
    (hfr_no0 : ∀ u ∈ frontier (targetOpen G s₀ ℓ h H z'), perturbedMap G s₀ ℓ z' h δ u ≠ 0) :
    let B_closed : Set (AmbVec A s₀) := ⋃ x ∈ S_y, ambClosedBall x (r_iso x)
    let Ω_res : Set (AmbVec A s₀) := finiteBigOpenBox (AmbIdx A s₀) \ B_closed
    let hbdd_res : Bornology.IsBounded (Ω_res ∩ targetOpen G s₀ ℓ h H z') :=
      (isBounded_targetOpen G s₀ ℓ h H z').subset Set.inter_subset_right
    (z' ∉ closure H →
      finiteOpenDeg (targetOpen G s₀ ℓ h H z') (isBounded_targetOpen G s₀ ℓ h H z')
        (perturbedMap G s₀ ℓ z' h δ) =
      finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H z') hbdd_res
        (perturbedMap G s₀ ℓ z' h δ)) ∧
    (z' ∈ H →
      finiteOpenDeg (targetOpen G s₀ ℓ h H z') (isBounded_targetOpen G s₀ ℓ h H z')
        (perturbedMap G s₀ ℓ z' h δ) =
      finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H z') hbdd_res
        (perturbedMap G s₀ ℓ z' h δ) + (S_y.card : ℤ)) := by
  classical
  intro B_closed Ω_res hbdd_res
  have hBcl_cl : IsClosed B_closed :=
    isClosed_biUnion_finset fun x _ => isClosed_ambClosedBall x (r_iso x)
  have hΩres_o : IsOpen Ω_res := (isOpen_finiteBigOpenBox _).sdiff hBcl_cl
  have hTo_o : IsOpen (targetOpen G s₀ ℓ h H z') := isOpen_targetOpen hl hh hH_rel z'
  have hA₁_o : IsOpen (Ω_res ∩ targetOpen G s₀ ℓ h H z') := hΩres_o.inter hTo_o
  have hf_cont : Continuous (perturbedMap G s₀ ℓ z' h δ) :=
    continuous_perturbedMap G s₀ ℓ z' h hδ_pos.ne'
  have hcl_To : closure (targetOpen G s₀ ℓ h H z') ⊆
      {u | outMap G s₀ ℓ h z' u ∈ closure H} :=
    (isClosed_closure.preimage
      ((continuous_outMap G s₀ ℓ h).comp
        (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
      fun w hw => subset_closure hw.2
  refine ⟨fun hz'_ncl => ?_, fun hz'_H => ?_⟩
  · refine finiteOpenDeg_excision hA₁_o hTo_o hbdd_res
      (isBounded_targetOpen G s₀ ℓ h H z') Set.inter_subset_right hf_cont ?_
    intro u ⟨hu_cl, hunot⟩ h0
    have hu_To : u ∈ targetOpen G s₀ ℓ h H z' := by
      by_contra hnot
      exact hfr_no0 u (by rw [hTo_o.frontier_eq]; exact ⟨hu_cl, hnot⟩) h0
    have hu_Bcl : u ∈ B_closed := by
      by_contra hnotB
      exact hunot ⟨⟨hu_To.1, hnotB⟩, hu_To⟩
    obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu_Bcl
    have hu_eq : u = rowToAmb x := (hiso_zero x hx).1 u hux |>.mp h0
    have hx_safe : IsSafeProduct G s₀ x := (mem_safeLabels_cases (hSy_sub x hx)).1
    have hout_eq := outMap_of_isSafeProduct hz'_P hx_safe
    rw [← hu_eq] at hout_eq
    exact hz'_ncl (hout_eq ▸ hcl_To hu_cl)
  · let W_of (x : MixedRow A s₀) : Set (AmbVec A s₀) :=
      ambBall x (r_iso x) ∩ targetOpen G s₀ ℓ h H z'
    have hW_o : ∀ x, IsOpen (W_of x) := fun x => (isOpen_ambBall x (r_iso x)).inter hTo_o
    have hW_bdd : ∀ x, Bornology.IsBounded (W_of x) :=
      fun x => (isBounded_ambBall x (r_iso x)).subset Set.inter_subset_left
    let A₁ := Ω_res ∩ targetOpen G s₀ ℓ h H z'
    let A₂ := ⋃ x ∈ S_y, W_of x
    have hA₂_o : IsOpen A₂ := isOpen_biUnion fun x _ => hW_o x
    have hA₂_sub : A₂ ⊆ targetOpen G s₀ ℓ h H z' := by
      intro u hu; obtain ⟨x, _, hux⟩ := Set.mem_iUnion₂.mp hu; exact hux.2
    have hA₂_bdd : Bornology.IsBounded A₂ :=
      (isBounded_targetOpen G s₀ ℓ h H z').subset hA₂_sub
    have hdisj_12 : Disjoint A₁ A₂ := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu2
      exact hu1.1.2 (Set.mem_biUnion hx
        (fun p _ => ⟨(hux.1 p trivial).1.le, (hux.1 p trivial).2.le⟩))
    -- Every zero of `perturbedMap z' δ` in `closure (targetOpen H z')` lies in `A₁ ∪ A₂`!
    have hroot_in_U : ∀ u ∈ closure (targetOpen G s₀ ℓ h H z'),
        perturbedMap G s₀ ℓ z' h δ u = 0 → u ∈ A₁ ∪ A₂ := by
      intro u hu_cl h0
      have hu_To : u ∈ targetOpen G s₀ ℓ h H z' := by
        by_contra hnot
        exact hfr_no0 u (by rw [hTo_o.frontier_eq]; exact ⟨hu_cl, hnot⟩) h0
      by_cases hu_B : u ∈ B_closed
      · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu_B
        have hu_eq : u = rowToAmb x := (hiso_zero x hx).1 u hux |>.mp h0
        exact Or.inr (Set.mem_biUnion hx
          ⟨hu_eq ▸ mem_ambBall_self x (hr_pos x hx), hu_To⟩)
      · exact Or.inl ⟨⟨hu_To.1, hu_B⟩, hu_To⟩
    have hU_sub : A₁ ∪ A₂ ⊆ targetOpen G s₀ ℓ h H z' :=
      Set.union_subset Set.inter_subset_right hA₂_sub
    rw [finiteOpenDeg_excision (hA₁_o.union hA₂_o) hTo_o (hbdd_res.union hA₂_bdd)
      (isBounded_targetOpen G s₀ ℓ h H z') hU_sub hf_cont
      (fun u ⟨hu_cl, hunot⟩ h0 => hunot (hroot_in_U u hu_cl h0))]
    have hfr1 : ∀ u ∈ frontier A₁, perturbedMap G s₀ ℓ z' h δ u ≠ 0 := by
      intro u hu h0
      have hu_cl : u ∈ closure (targetOpen G s₀ ℓ h H z') :=
        closure_mono Set.inter_subset_right hu.1
      exact Set.disjoint_left.mp
        (disjoint_frontier_union_of_disjoint_open hA₁_o hA₂_o hdisj_12) hu
        (hroot_in_U u hu_cl h0)
    have hfr2 : ∀ u ∈ frontier A₂, perturbedMap G s₀ ℓ z' h δ u ≠ 0 := by
      intro u hu h0
      have hu_cl : u ∈ closure (targetOpen G s₀ ℓ h H z') :=
        closure_mono hA₂_sub hu.1
      have hin := (Set.union_comm A₁ A₂) ▸ (hroot_in_U u hu_cl h0)
      exact Set.disjoint_left.mp
        (disjoint_frontier_union_of_disjoint_open hA₂_o hA₁_o hdisj_12.symm) hu hin
    rw [finiteOpenDeg_union_disjoint hA₁_o hA₂_o hbdd_res hA₂_bdd hdisj_12 hf_cont hfr1 hfr2]
    congr 1
    -- Compute `finiteOpenDeg A₂ _ = S_y.card`:
    have hW_sub_cball : ∀ x, W_of x ⊆ ambClosedBall x (r_iso x) :=
      fun x => Set.inter_subset_left.trans (ambBall_subset_ambClosedBall x (r_iso x))
    have hdisj_W : (↑S_y : Set (MixedRow A s₀)).PairwiseDisjoint W_of := by
      intro x₁ hx₁ x₂ hx₂ hne
      exact (disjoint_ambClosedBall_of_ne (hSy_sub x₁ hx₁) (hSy_sub x₂ hx₂) hne
        (hr_le x₁ hx₁) (hr_le x₂ hx₂)).mono (hW_sub_cball x₁) (hW_sub_cball x₂)
    have hx_in_W : ∀ x ∈ S_y, rowToAmb x ∈ W_of x := fun x hx =>
      ⟨mem_ambBall_self x (hr_pos x hx),
       mem_finiteBigOpenBox_of_Icc (rowToAmb_mem_Icc x),
       by
         have hx_s : IsSafeProduct G s₀ x := (mem_safeLabels_cases (hSy_sub x hx)).1
         change outMap G s₀ ℓ h z' (rowToAmb x) ∈ H
         rw [outMap_of_isSafeProduct hz'_P hx_s]; exact hz'_H⟩
    have hcl_W_sub : ∀ x ∈ S_y, closure (W_of x) ⊆ ambClosedBall x (r_iso x) := fun x _ =>
      (isClosed_ambClosedBall x (r_iso x)).closure_subset_iff.mpr fun u hu p _ =>
        ⟨(hu.1 p trivial).1.le, (hu.1 p trivial).2.le⟩
    have hfr_W : ∀ x ∈ S_y, ∀ u ∈ frontier (W_of x), perturbedMap G s₀ ℓ z' h δ u ≠ 0 := by
      intro x hx u hu h0
      rw [(hW_o x).frontier_eq] at hu
      have heq := (hiso_zero x hx).1 u (hcl_W_sub x hx hu.1) |>.mp h0
      exact hu.2 (heq ▸ hx_in_W x hx)
    rw [finiteOpenDeg_biUnion_disjoint S_y W_of (fun x _ => hW_o x) hW_bdd hdisj_W hA₂_bdd
      hf_cont hfr_W]
    calc ∑ x ∈ S_y, finiteOpenDeg (W_of x) (hW_bdd x) (perturbedMap G s₀ ℓ z' h δ)
        = ∑ x ∈ S_y, finiteOpenDeg (ambBall x (r_iso x))
            (isBounded_ambBall x (r_iso x)) (perturbedMap G s₀ ℓ z' h δ) := by
          refine Finset.sum_congr rfl fun x hx => (finiteOpenDeg_excision (hW_o x)
            (isOpen_ambBall x (r_iso x)) (hW_bdd x) (isBounded_ambBall x (r_iso x))
            Set.inter_subset_left hf_cont fun u ⟨hu_cl, hunot⟩ h0 => ?_).symm
          have hu_cball : u ∈ ambClosedBall x (r_iso x) :=
            ((isClosed_ambClosedBall x (r_iso x)).closure_subset_iff.mpr
              fun w hw p _ => ⟨(hw p trivial).1.le, (hw p trivial).2.le⟩) hu_cl
          have heq := (hiso_zero x hx).1 u hu_cball |>.mp h0
          exact hunot (heq ▸ hx_in_W x hx)
      _ = ∑ _x ∈ S_y, (1 : ℤ) :=
          Finset.sum_congr rfl fun x hx => (hiso_zero x hx).2
      _ = (S_y.card : ℤ) := by simp

/-- **Cardozo Section 8.3 Excised Comparison (`nonregular_boundary_produces_witness`):**
At a nonregular boundary point `y ∈ K` (`L y = b`, `¬ PriceDescentAt P L y`) with
`y ∈ closure SigSet` and `y ∈ closure (⋃ H ∈ badComps, H)`, excising the strict-label isolators at
`y` leaves residual outputs strictly below `b` (with residual degree `0` from `y ∈ closure SigSet`),
producing `H ∈ badComps`, `u_H ∈ H`, and `z ∈ H` satisfying the `FirstLossComparison` conclusion! -/
private lemma nonregular_boundary_produces_witness
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W b : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j)
    {V : Set (I → ℝ)} (hVP : V ⊆ priceBox G ℓ h) {v y : I → ℝ} {x₀ : MixedRow A s₀}
    {O_amb : Set (I → ℝ)} (hPO_eq : priceBox G ℓ h ∩ O_amb = strictRegion G s₀ ℓ h x₀)
    (hx₀_lbl : x₀ ∈ safeLabels G s₀ ℓ)
    {badComps : Set (Set (I → ℝ))}
    (hbad_def : badComps =
      {H | ∃ q ∈ {z ∈ priceBox G ℓ h | treePrice G s₀ ℓ z h W < b},
        H = connectedComponentIn {z ∈ priceBox G ℓ h | treePrice G s₀ ℓ z h W < b} q ∧
        H ⊆ V ∧ (H ∩ (priceBox G ℓ h ∩ O_ambᶜ)).Nonempty})
    (hv_not_H : ∀ H ∈ badComps, v ∉ H)
    {SigSet : Set (I → ℝ)}
    (hSig_spec : ∀ q ∈ SigSet, q ∈ V ∧ treePrice G s₀ ℓ q h W ≤ b ∧
      q ∉ (priceBox G ℓ h ∩ O_ambᶜ) ∧ q ∉ closure (⋃ H ∈ badComps, H) ∧
      ∀ H ∈ badComps, degInto G s₀ ℓ h H q = 0)
    (hy_P : y ∈ priceBox G ℓ h)
    (hy_Lb : treePrice G s₀ ℓ y h W = b)
    (hnd_y : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) y)
    (hy_clSig : y ∈ closure SigSet)
    (hy_clB : y ∈ closure (⋃ H ∈ badComps, H)) :
    ∃ (H : Set (I → ℝ)) (u_H : I → ℝ),
      MinComponent (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) H u_H ∧
      H ⊆ V ∧
      H = connectedComponentIn {z ∈ priceBox G ℓ h | treePrice G s₀ ℓ z h W < b} u_H ∧
      v ∉ H ∧
      (∃ y_m ∈ H, x₀ ∉ strictLabels G s₀ (safeLabels G s₀ ℓ) y_m) ∧
      ∃ z ∈ H, x₀ ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) z ∧
        (strictLabels G s₀ (safeLabels G s₀ ℓ) z).card ≤
          (strictLabels G s₀ (safeLabels G s₀ ℓ) u_H).card := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  let Ω_b := {z ∈ P | L z < b}
  let E_loss := P ∩ O_ambᶜ
  let B_union := ⋃ H ∈ badComps, H
  have hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by
      have := G.payoffBound_nonneg; positivity
    linarith [hm.large]
  let S_y := strictLabels G s₀ (safeLabels G s₀ ℓ) y
  -- 1. `x₀ ∈ S_y`, and an open neighborhood `U_Sy` of `y` on which `strictLabels ... z' = S_y`:
  have hy_cl_st : y ∈ closure (strictRegion G s₀ ℓ h x₀) :=
    closure_mono (fun q hq => by
      obtain ⟨hqV, _, hq_notE, _, _⟩ := hSig_spec q hq
      have hqP : q ∈ P := hVP hqV
      have hqO : q ∈ O_amb := by by_contra hnotO; exact hq_notE ⟨hqP, hnotO⟩
      exact hPO_eq ▸ ⟨hqP, hqO⟩) hy_clSig
  have hx₀_Sy : x₀ ∈ S_y := by
    obtain ⟨_, hyv₀⟩ := mem_closure_strictRegion_le hy_cl_st
    have hst₀ : ∀ i, bestSoloReceiptLt G s₀ x₀ i (y i) := by
      by_contra hnot_st
      exact hnd_y (wall_descent_and_uniform_decrease hl hh hsmall gap hm.weight hw1
        hy_P (safeLabels_protected hl hx₀_lbl hh) hyv₀ hnot_st).1
    exact Finset.mem_filter.mpr ⟨hx₀_lbl, hst₀⟩
  have hnot_cl_other : ∀ x' ∈ safeLabels G s₀ ℓ \ S_y,
      y ∉ closure (strictRegion G s₀ ℓ h x') := by
    intro x' hx' hy_cl'
    obtain ⟨hx'_lbl, hx'_notSy⟩ := Finset.mem_sdiff.mp hx'
    obtain ⟨_, hyv'⟩ := mem_closure_strictRegion_le hy_cl'
    have hnot_st' : ¬ ∀ i, bestSoloReceiptLt G s₀ x' i (y i) := fun hst =>
      hx'_notSy (Finset.mem_filter.mpr ⟨hx'_lbl, hst⟩)
    exact hnd_y (wall_descent_and_uniform_decrease hl hh hsmall gap hm.weight hw1
      hy_P (safeLabels_protected hl hx'_lbl hh) hyv' hnot_st').1
  let O_st (x : MixedRow A s₀) := (exists_isOpen_inter_strictRegion G s₀ ℓ h x).choose
  have hOst_sp : ∀ x, IsOpen (O_st x) ∧ P ∩ O_st x = strictRegion G s₀ ℓ h x :=
    fun x => (exists_isOpen_inter_strictRegion G s₀ ℓ h x).choose_spec
  let U_Sy : Set (I → ℝ) :=
    (⋂ x ∈ S_y, O_st x) ∩
      (⋂ x' ∈ safeLabels G s₀ ℓ \ S_y, (closure (strictRegion G s₀ ℓ h x'))ᶜ)
  have hUSy_o : IsOpen U_Sy :=
    (isOpen_biInter_finset fun x _ => (hOst_sp x).1).inter
      (isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl)
  have hy_USy : y ∈ U_Sy :=
    ⟨Set.mem_iInter₂.mpr fun x hx => by
       have h1 : y ∈ P ∩ O_st x := by
         rw [(hOst_sp x).2]; exact ⟨hy_P, (Finset.mem_filter.mp hx).2⟩
       exact h1.2,
     Set.mem_iInter₂.mpr fun x' hx' => hnot_cl_other x' hx'⟩
  have hSy_eq_on : ∀ z' ∈ P ∩ U_Sy, strictLabels G s₀ (safeLabels G s₀ ℓ) z' = S_y := by
    rintro z' ⟨hz'P, hz'1, hz'2⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hx_lbl, hx_st⟩ := Finset.mem_filter.mp hx
      by_contra hx_notSy
      have hmem_sdiff : x ∈ safeLabels G s₀ ℓ \ S_y :=
        Finset.mem_sdiff.mpr ⟨hx_lbl, hx_notSy⟩
      exact (Set.mem_iInter₂.mp hz'2 x hmem_sdiff) (subset_closure ⟨hz'P, hx_st⟩)
    · intro hx
      have hz'_O : z' ∈ O_st x := Set.mem_iInter₂.mp hz'1 x hx
      have hz'_st : z' ∈ strictRegion G s₀ ℓ h x := (hOst_sp x).2 ▸ ⟨hz'P, hz'_O⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hz'_st.2⟩
  -- 2. Apply `strictLabel_isolator_degree_one` to each `x* ∈ S_y` at `y`:
  have hex_iso : ∀ x ∈ S_y, ∃ (rStar : ℝ) (U_D : Set (I → ℝ)) (δStar : ℝ),
      0 < rStar ∧ rStar ≤ safeSepRadius G s₀ ℓ ∧
      IsOpen U_D ∧ y ∈ U_D ∧ 0 < δStar ∧ δStar < 1 / 2 ∧
      ∀ D' ∈ U_D, ∀ δ : ℝ, 0 < δ → δ < δStar →
        (∀ u ∈ ambClosedBall x rStar,
          perturbedMap G s₀ ℓ D' h δ u = 0 ↔ u = rowToAmb x) ∧
        finiteOpenDeg (ambBall x rStar) (isBounded_ambBall x rStar)
          (perturbedMap G s₀ ℓ D' h δ) = 1 := by
    intro x hx
    obtain ⟨rStar, U_D, δStar, hr_p, hr_l, hUD_o, hy_UD, hδ_p, hδ_h, hsp⟩ :=
      strictLabel_isolator_degree_one (h := h) hx
        (safeSepRadius_pos_and_le G s₀ ℓ).1 le_rfl
    exact ⟨rStar, U_D, δStar, hr_p, hr_l, hUD_o, hy_UD, hδ_p, hδ_h, fun D' hD' δ hδ0 hδ1 =>
      ⟨((hsp D' hD').2 δ hδ0 hδ1).1, ((hsp D' hD').2 δ hδ0 hδ1).2.2⟩⟩
  let r_iso (x : MixedRow A s₀) : ℝ := if hx : x ∈ S_y then (hex_iso x hx).choose else 1
  let U_iso (x : MixedRow A s₀) : Set (I → ℝ) :=
    if hx : x ∈ S_y then (hex_iso x hx).choose_spec.choose else Set.univ
  let δ_iso (x : MixedRow A s₀) : ℝ :=
    if hx : x ∈ S_y then (hex_iso x hx).choose_spec.choose_spec.choose else 1 / 4
  have hiso_sp : ∀ x (hx : x ∈ S_y),
      0 < r_iso x ∧ r_iso x ≤ safeSepRadius G s₀ ℓ ∧
      IsOpen (U_iso x) ∧ y ∈ U_iso x ∧ 0 < δ_iso x ∧ δ_iso x < 1 / 2 ∧
      ∀ D' ∈ U_iso x, ∀ δ : ℝ, 0 < δ → δ < δ_iso x →
        (∀ u ∈ ambClosedBall x (r_iso x),
          perturbedMap G s₀ ℓ D' h δ u = 0 ↔ u = rowToAmb x) ∧
        finiteOpenDeg (ambBall x (r_iso x)) (isBounded_ambBall x (r_iso x))
          (perturbedMap G s₀ ℓ D' h δ) = 1 := fun x hx => by
    dsimp only [r_iso, U_iso, δ_iso]; simp only [hx, ↓reduceDIte]
    exact (hex_iso x hx).choose_spec.choose_spec.choose_spec
  let B_open : Set (AmbVec A s₀) := ⋃ x ∈ S_y, ambBall x (r_iso x)
  let B_closed : Set (AmbVec A s₀) := ⋃ x ∈ S_y, ambClosedBall x (r_iso x)
  let Ω_res : Set (AmbVec A s₀) := finiteBigOpenBox (AmbIdx A s₀) \ B_closed
  have hBopen_o : IsOpen B_open := isOpen_biUnion fun x _ => isOpen_ambBall x (r_iso x)
  have hBcl_cl : IsClosed B_closed :=
    isClosed_biUnion_finset fun x _ => isClosed_ambClosedBall x (r_iso x)
  have hΩres_o : IsOpen Ω_res := (isOpen_finiteBigOpenBox _).sdiff hBcl_cl
  have hclΩ_disj_Bo : Disjoint (closure Ω_res) B_open := by
    rw [Set.disjoint_left]
    have hsub : closure Ω_res ⊆ B_openᶜ :=
      hBopen_o.isClosed_compl.closure_subset_iff.mpr fun u hu hu_Bo => by
        obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu_Bo
        exact hu.2 (Set.mem_biUnion hx fun p _ => ⟨(hux p trivial).1.le, (hux p trivial).2.le⟩)
    exact fun u hu => hsub hu
  -- 3. Every residual limit `u ∈ limitingGraphAmb y ∩ closure Ω_res` has `outMap y u ∈ Ω_b`:
  have hres_in_Ωb : ∀ u ∈ limitingGraphAmb G s₀ ℓ h y ∩ closure Ω_res,
      outMap G s₀ ℓ h y u ∈ Ω_b := by
    rintro u ⟨⟨x, hlim_x, rfl⟩, hu_clΩ⟩
    rcases outMap_at_inLimitingGraph hl hh hsmall hm hlim_x with ⟨hx_safe, _⟩ | ⟨hq_pos, _, hdec⟩
    · exfalso
      have hx_Sy : x ∈ S_y :=
        safe_inLimitingGraph_mem_strictLabels hl hh hsmall gap hm.weight hm.large
          hsingle hy_P hnd_y hlim_x hx_safe
      exact Set.disjoint_left.mp hclΩ_disj_Bo hu_clΩ
        (Set.mem_biUnion hx_Sy (mem_ambBall_self x (hiso_sp x hx_Sy).1))
    · refine ⟨outMap_mem_priceBox hl hh y (rowToAmb x), ?_⟩
      have : 0 < 2 * h * hazard G s₀ x := by positivity
      linarith [hy_Lb]
  -- 4. Extract finite `occ ⊆ badComps` via `badComps_finite_occupied`:
  have hbad_spec : ∀ H ∈ badComps, ∃ q ∈ Ω_b, H = connectedComponentIn Ω_b q := by
    intro H hH; rw [hbad_def] at hH
    obtain ⟨q, hqΩ, hHeq, _, _⟩ := hH; exact ⟨q, hqΩ, hHeq⟩
  let C_res_out := (outMap G s₀ ℓ h y) '' (limitingGraphAmb G s₀ ℓ h y ∩ closure Ω_res)
  have hCres_comp : IsCompact C_res_out :=
    ((isCompact_limitingGraphAmb G s₀ ℓ h y).inter_right isClosed_closure).image
      ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id))
  obtain ⟨occ, hocc_bad, hCres_disj⟩ :=
    badComps_finite_occupied (convex_Icc _ _) hm.continuous hbad_spec hCres_comp
      (by rintro _ ⟨⟨u, hu, rfl⟩, _⟩; exact hres_in_Ωb u hu)
  let B_rest := ⋃ (H ∈ badComps) (_ : H ∉ occ), H
  -- 5. Uniform compactness radius `r_res` around `(y, 0)` on `closure Ω_res`:
  have hex_res_unif : ∃ k : ℕ,
      ∀ z' ∈ P ∩ Metric.ball y ((1 : ℝ) / ((k : ℝ) + 3)),
        ∀ δ ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / ((k : ℝ) + 3)),
          ∀ u ∈ closure Ω_res, perturbedMap G s₀ ℓ z' h δ u = 0 →
            outMap G s₀ ℓ h z' u ∉ closure B_rest ∧
            ∀ H ∈ occ,
              (outMap G s₀ ℓ h y u ∈ H ∧ outMap G s₀ ℓ h z' u ∈ H) ∨
              (outMap G s₀ ℓ h y u ∉ closure H ∧ outMap G s₀ ℓ h z' u ∉ closure H) := by
    by_contra! hfail
    choose zSeq hzSeq δSeq hδSeq uSeq huSeq hrootSeq hbadSeq using hfail
    have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      refine h1.congr fun k => ?_; push_cast; ring
    have hz_t : Tendsto zSeq atTop (nhds y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun k => (Metric.mem_ball.mp (hzSeq k).2).le) hinv_t
    have hδ_t : Tendsto δSeq atTop (nhds 0) :=
      squeeze_zero (fun k => (hδSeq k).1.le) (fun k => (hδSeq k).2.le) hinv_t
    have hy_ex : ∀ k, ∃ yk, uSeq k = rowToAmb yk ∧
        IsScoreRoot (perturbedScore G s₀ ℓ (zSeq k) h (δSeq k) yk) yk :=
      fun k => (ambEq_zero_iff_isScoreRoot _ (uSeq k)).mp (hrootSeq k)
    choose ySeq hu_eq_y hroot_y using hy_ex
    have hseq : ∀ k, zSeq k ∈ P ∧ 0 < δSeq k ∧ δSeq k < 1 / 2 ∧
        IsScoreRoot (perturbedScore G s₀ ℓ (zSeq k) h (δSeq k) (ySeq k)) (ySeq k) := fun k =>
      ⟨(hzSeq k).1, (hδSeq k).1,
       (hδSeq k).2.trans_le (by
         have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
         have h1 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
           one_div_le_one_div_of_le (by norm_num) (by linarith)
         linarith),
       hroot_y k⟩
    obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
      exists_inLimitingGraph_subseq hseq hz_t hδ_t
    have hu_tend : Tendsto (fun m => uSeq (φ m)) atTop (nhds (rowToAmb xLim)) := by
      simp_rw [hu_eq_y]; exact tendsto_pi_nhds.mpr fun p => hcoord p.1 p.2
    have huLim_clΩ : rowToAmb xLim ∈ closure Ω_res :=
      isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall fun m => huSeq (φ m))
    have huLim_mem : rowToAmb xLim ∈ limitingGraphAmb G s₀ ℓ h y ∩ closure Ω_res :=
      ⟨⟨xLim, hlim_x, rfl⟩, huLim_clΩ⟩
    have hout_Ωb : outMap G s₀ ℓ h y (rowToAmb xLim) ∈ Ω_b := hres_in_Ωb _ huLim_mem
    have hout_nrest : outMap G s₀ ℓ h y (rowToAmb xLim) ∉ closure B_rest :=
      Set.disjoint_left.mp hCres_disj ⟨rowToAmb xLim, huLim_mem, rfl⟩
    have hout_y_t : Tendsto (fun m => outMap G s₀ ℓ h y (uSeq (φ m))) atTop
        (nhds (outMap G s₀ ℓ h y (rowToAmb xLim))) :=
      ((continuous_outMap G s₀ ℓ h).comp
        (continuous_const.prodMk continuous_id)).tendsto _ |>.comp hu_tend
    have hout_z'_t : Tendsto (fun m => outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m))) atTop
        (nhds (outMap G s₀ ℓ h y (rowToAmb xLim))) :=
      ((continuous_outMap G s₀ ℓ h).tendsto (y, rowToAmb xLim)).comp
        ((hz_t.comp hφ_mono.tendsto_atTop).prodMk_nhds hu_tend)
    have hev_nrest : ∀ᶠ m in atTop,
        outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∉ closure B_rest :=
      hout_z'_t.eventually (isClosed_closure.isOpen_compl.mem_nhds hout_nrest)
    have hev_per_H : ∀ H ∈ occ, ∀ᶠ m in atTop,
        (outMap G s₀ ℓ h y (uSeq (φ m)) ∈ H ∧
          outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∈ H) ∨
        (outMap G s₀ ℓ h y (uSeq (φ m)) ∉ closure H ∧
          outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∉ closure H) := by
      intro H hH_occ
      obtain ⟨q₀, hq₀, hHeq⟩ := hbad_spec H (hocc_bad H hH_occ)
      obtain ⟨hcl_i, ⟨U_H, hUH_o, hPU⟩, _⟩ :=
        sublevelComponent_clopen_open_and_min (P := P) (L := L)
          isCompact_Icc (convex_Icc _ _) hm.continuous hq₀
      rw [← hHeq] at hcl_i hPU
      by_cases hin_cl : outMap G s₀ ℓ h y (rowToAmb xLim) ∈ closure H
      · have hin_H : outMap G s₀ ℓ h y (rowToAmb xLim) ∈ H := by
          rw [← hcl_i]; exact ⟨hin_cl, hout_Ωb⟩
        have hin_UH : outMap G s₀ ℓ h y (rowToAmb xLim) ∈ U_H := by
          rw [← hPU] at hin_H; exact hin_H.2
        refine ((hout_y_t.eventually (hUH_o.mem_nhds hin_UH)).and
          (hout_z'_t.eventually (hUH_o.mem_nhds hin_UH))).mono fun m ⟨h1, h2⟩ => Or.inl
            ⟨by rw [← hPU]; exact ⟨outMap_mem_priceBox hl hh _ _, h1⟩,
             by rw [← hPU]; exact ⟨outMap_mem_priceBox hl hh _ _, h2⟩⟩
      · refine ((hout_y_t.eventually (isClosed_closure.isOpen_compl.mem_nhds hin_cl)).and
          (hout_z'_t.eventually (isClosed_closure.isOpen_compl.mem_nhds hin_cl))).mono
          fun m ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩
    have hev_all : ∀ᶠ m in atTop, ∀ H ∈ occ,
        (outMap G s₀ ℓ h y (uSeq (φ m)) ∈ H ∧
          outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∈ H) ∨
        (outMap G s₀ ℓ h y (uSeq (φ m)) ∉ closure H ∧
          outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∉ closure H) := by
      have hind : ∀ (s : Finset (Set (I → ℝ))), s ⊆ occ →
          ∀ᶠ m in atTop, ∀ H ∈ s,
            (outMap G s₀ ℓ h y (uSeq (φ m)) ∈ H ∧
              outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∈ H) ∨
            (outMap G s₀ ℓ h y (uSeq (φ m)) ∉ closure H ∧
              outMap G s₀ ℓ h (zSeq (φ m)) (uSeq (φ m)) ∉ closure H) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact Eventually.of_forall fun _ _ h => absurd h (Finset.notMem_empty _)
        | insert H₀ s₀_f _ ih =>
          intro hsub
          have h1 := hev_per_H H₀ (hsub (Finset.mem_insert_self H₀ s₀_f))
          have h2 := ih ((Finset.subset_insert H₀ s₀_f).trans hsub)
          refine (h1.and h2).mono fun m ⟨hm1, hm2⟩ H hH => ?_
          rcases Finset.mem_insert.mp hH with rfl | hHs
          · exact hm1
          · exact hm2 H hHs
      exact hind occ Finset.Subset.rfl
    obtain ⟨m, hm_rest, hm_occ⟩ := (hev_nrest.and hev_all).exists
    obtain ⟨H_b, hHb_occ, hb1, hb2⟩ := hbadSeq (φ m) hm_rest
    rcases hm_occ H_b hHb_occ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hb1 h1 h2
    · exact h2 (hb2 h1)
  obtain ⟨k_res, hk_res⟩ := hex_res_unif
  let r_res : ℝ := (1 : ℝ) / ((k_res : ℝ) + 3)
  have hrres_pos : 0 < r_res := by dsimp [r_res]; positivity
  -- 6. Combine neighborhoods `U_Sy`, `⋂ x ∈ S_y, U_iso x`, and `Metric.ball y r_res`:
  let U_comb : Set (I → ℝ) :=
    U_Sy ∩ (⋂ x ∈ S_y, U_iso x) ∩ Metric.ball y r_res
  have hUcomb_o : IsOpen U_comb :=
    (hUSy_o.inter (isOpen_biInter_finset fun x hx => (hiso_sp x hx).2.2.1)).inter
      Metric.isOpen_ball
  have hy_Ucomb : y ∈ U_comb :=
    ⟨⟨hy_USy, Set.mem_iInter₂.mpr fun x hx => (hiso_sp x hx).2.2.2.1⟩,
     Metric.mem_ball_self hrres_pos⟩
  obtain ⟨r_unif, hrunif_pos, hball_Ucomb⟩ := Metric.isOpen_iff.mp hUcomb_o y hy_Ucomb
  let δ_iso_min : ℝ := if hne : S_y.Nonempty then S_y.inf' hne δ_iso else 1 / 4
  have hδiso_pos : 0 < δ_iso_min := by
    dsimp only [δ_iso_min]; split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun x hx => (hiso_sp x hx).2.2.2.2.1
    · norm_num
  let δ_unif : ℝ := min r_res δ_iso_min
  have hδunif_pos : 0 < δ_unif := lt_min hrres_pos hδiso_pos
  -- 7. Pick `z ∈ H ∈ badComps` and `q ∈ SigSet` inside `Metric.ball y r_unif`:
  obtain ⟨z, hz_B, hzy⟩ := Metric.mem_closure_iff.mp hy_clB r_unif hrunif_pos
  rw [dist_comm] at hzy
  obtain ⟨H, hH_bad, hz_H⟩ := Set.mem_iUnion₂.mp hz_B
  obtain ⟨q, hq_Sig, hqy⟩ := Metric.mem_closure_iff.mp hy_clSig r_unif hrunif_pos
  rw [dist_comm] at hqy
  have hH_mem := hH_bad
  rw [hbad_def] at hH_mem
  obtain ⟨q₀, hq₀_Ω, hH_eq_q₀, hH_sub_V, ⟨y_m, hym_H, hym_E⟩⟩ := hH_mem
  obtain ⟨_, hH_rel_q₀, ⟨u_H, hu_H_in, hmin_u⟩⟩ :=
    sublevelComponent_clopen_open_and_min (P := P) (L := L)
      isCompact_Icc (convex_Icc _ _) hm.continuous hq₀_Ω
  rw [← hH_eq_q₀] at hH_rel_q₀ hu_H_in hmin_u
  have hz_P : z ∈ P := hVP (hH_sub_V hz_H)
  have hz_Ω : z ∈ Ω_b := by rw [hH_eq_q₀] at hz_H; exact connectedComponentIn_subset _ _ hz_H
  obtain ⟨hq_V, hq_Lb, _, hq_nclB, hq_deg0⟩ := hSig_spec q hq_Sig
  have hq_P : q ∈ P := hVP hq_V
  have hq_nclH : q ∉ closure H :=
    fun hcl => hq_nclB (closure_mono (Set.subset_biUnion_of_mem hH_bad) hcl)
  -- 8. Choose ONE `δSt < min δ_unif (min δ_loc_z δ_loc_q)` and evaluate `degInto H z = S_y.card`:
  have hloc_z := degInto_local_const hl hh hsmall hm hq₀_Ω hz_P hz_Ω.2.le
    (fun hbd => hbd.2 (hH_eq_q₀ ▸ hz_H))
  have hloc_q := degInto_local_const hl hh hsmall hm hq₀_Ω hq_P hq_Lb
    (fun hbd => hq_nclH (hH_eq_q₀ ▸ hbd.1))
  rw [← hH_eq_q₀] at hloc_z hloc_q
  obtain ⟨_, δ_lz, _, hδlz_pos, _, hdeg_z_sp, _⟩ := hloc_z
  obtain ⟨_, δ_lq, _, hδlq_pos, _, hdeg_q_sp, _⟩ := hloc_q
  let δSt : ℝ := min δ_unif (min δ_lz δ_lq) / 2
  have hδSt_pos : 0 < δSt := half_pos (lt_min hδunif_pos (lt_min hδlz_pos hδlq_pos))
  have hδSt_unif : δSt < δ_unif :=
    (half_lt_self (lt_min hδunif_pos (lt_min hδlz_pos hδlq_pos))).trans_le (min_le_left _ _)
  have hδSt_lz : δSt < δ_lz :=
    (half_lt_self (lt_min hδunif_pos (lt_min hδlz_pos hδlq_pos))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hδSt_lq : δSt < δ_lq :=
    (half_lt_self (lt_min hδunif_pos (lt_min hδlz_pos hδlq_pos))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hδSt_iso : ∀ x ∈ S_y, δSt < δ_iso x := fun x hx => by
    have hne : S_y.Nonempty := ⟨x, hx⟩
    have hle : δ_iso_min ≤ δ_iso x := by
      dsimp only [δ_iso_min]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le δ_iso hx
    exact hδSt_unif.trans_le ((min_le_right _ _).trans hle)
  have hδSt_res : δSt < r_res := hδSt_unif.trans_le (min_le_left _ _)
  have hiso_at : ∀ z' ∈ Metric.ball y r_unif, ∀ x ∈ S_y,
      (∀ u ∈ ambClosedBall x (r_iso x),
        perturbedMap G s₀ ℓ z' h δSt u = 0 ↔ u = rowToAmb x) ∧
      finiteOpenDeg (ambBall x (r_iso x)) (isBounded_ambBall x (r_iso x))
        (perturbedMap G s₀ ℓ z' h δSt) = 1 := fun z' hz' x hx =>
    (hiso_sp x hx).2.2.2.2.2.2 z'
      (Set.mem_iInter₂.mp (hball_Ucomb hz').1.2 x hx) δSt hδSt_pos (hδSt_iso x hx)
  have hSy_lbl : ∀ x ∈ S_y, x ∈ safeLabels G s₀ ℓ :=
    fun _ hx => (Finset.mem_filter.mp hx).1
  have hbdd_res_z : Bornology.IsBounded (Ω_res ∩ targetOpen G s₀ ℓ h H z) :=
    (isBounded_targetOpen G s₀ ℓ h H z).subset Set.inter_subset_right
  have hbdd_res_q : Bornology.IsBounded (Ω_res ∩ targetOpen G s₀ ℓ h H q) :=
    (isBounded_targetOpen G s₀ ℓ h H q).subset Set.inter_subset_right
  have hdecomp_z := (targetOpen_deg_decomp_isolators hl hh hδSt_pos hH_rel_q₀ hz_P
    hSy_lbl (fun x hx => (hiso_sp x hx).1) (fun x hx => (hiso_sp x hx).2.1)
    (hiso_at z hzy) (hdeg_z_sp δSt ⟨hδSt_pos, hδSt_lz⟩).1).2 hz_H
  have hdecomp_q := (targetOpen_deg_decomp_isolators hl hh hδSt_pos hH_rel_q₀ hq_P
    hSy_lbl (fun x hx => (hiso_sp x hx).1) (fun x hx => (hiso_sp x hx).2.1)
    (hiso_at q hqy) (hdeg_q_sp δSt ⟨hδSt_pos, hδSt_lq⟩).1).1 hq_nclH
  -- Show `finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H z) hbdd_res_z (perturbedMap z δSt) = 0`:
  have hres_z_zero : finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H z) hbdd_res_z
      (perturbedMap G s₀ ℓ z h δSt) = 0 := by
    by_cases hH_occ : H ∈ occ
    · -- Residual degree at any `z' ∈ P ∩ Metric.ball y r_unif` equals that at `y`!
      let A_y := Ω_res ∩ targetOpen G s₀ ℓ h H y
      let B_y := Ω_res ∩ {u | outMap G s₀ ℓ h y u ∉ closure H}
      have hAy_o : IsOpen A_y := hΩres_o.inter (isOpen_targetOpen hl hh hH_rel_q₀ y)
      have hBy_o : IsOpen B_y := hΩres_o.inter
        (isClosed_closure.isOpen_compl.preimage
          ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id)))
      have hABy_disj : Disjoint A_y B_y := by
        rw [Set.disjoint_left]; exact fun u huA huB => huB.2 (subset_closure huA.2.2)
      have hfr_Ay_disj := disjoint_frontier_union_of_disjoint_open hAy_o hBy_o hABy_disj
      have hbdd_Ay : Bornology.IsBounded A_y :=
        (isBounded_targetOpen G s₀ ℓ h H y).subset Set.inter_subset_right
      -- Every root `u ∈ closure Ω_res` at `z' ∈ P ∩ Metric.ball y r_unif` lies in `Ω_res`!
      have hroot_in_Ωres : ∀ z' ∈ P ∩ Metric.ball y r_unif, ∀ u ∈ closure Ω_res,
          perturbedMap G s₀ ℓ z' h δSt u = 0 → u ∈ Ω_res := by
        rintro z' ⟨_, hz'B⟩ u hu_cl h0
        obtain ⟨y_r, rfl, _⟩ := (ambEq_zero_iff_isScoreRoot _ u).mp h0
        refine ⟨mem_finiteBigOpenBox_of_Icc (rowToAmb_mem_Icc y_r), fun hu_Bcl => ?_⟩
        obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu_Bcl
        have heq := (hiso_at z' hz'B x hx).1 (rowToAmb y_r) hux |>.mp h0
        exact Set.disjoint_left.mp hclΩ_disj_Bo hu_cl
          (Set.mem_biUnion hx (heq ▸ mem_ambBall_self x (hiso_sp x hx).1))
      have hfr_Ay : ∀ z' ∈ P ∩ Metric.ball y r_unif,
          ∀ u ∈ frontier A_y, perturbedMap G s₀ ℓ z' h δSt u ≠ 0 := by
        rintro z' ⟨hz'P, hz'B⟩ u hu_fr h0
        have hu_clΩ : u ∈ closure Ω_res := closure_mono Set.inter_subset_left hu_fr.1
        have hu_Ω : u ∈ Ω_res := hroot_in_Ωres z' ⟨hz'P, hz'B⟩ u hu_clΩ h0
        have hzr : z' ∈ P ∩ Metric.ball y r_res := ⟨hz'P, (hball_Ucomb hz'B).2⟩
        rcases (hk_res z' hzr δSt ⟨hδSt_pos, hδSt_res⟩ u hu_clΩ h0).2 H hH_occ with
          ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Set.disjoint_left.mp hfr_Ay_disj hu_fr (Or.inl ⟨hu_Ω, hu_Ω.1, h1⟩)
        · exact Set.disjoint_left.mp hfr_Ay_disj hu_fr (Or.inr ⟨hu_Ω, h1⟩)
      have hres_eq_y : ∀ (z' : I → ℝ) (hz'P : z' ∈ P) (hz'B : z' ∈ Metric.ball y r_unif)
          (hbdd' : Bornology.IsBounded (Ω_res ∩ targetOpen G s₀ ℓ h H z')),
          finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H z') hbdd'
            (perturbedMap G s₀ ℓ z' h δSt) =
          finiteOpenDeg A_y hbdd_Ay (perturbedMap G s₀ ℓ y h δSt) := by
        intro z' hz'P hz'B hbdd'
        let A_z' := Ω_res ∩ targetOpen G s₀ ℓ h H z'
        have hAz'_o : IsOpen A_z' := hΩres_o.inter (isOpen_targetOpen hl hh hH_rel_q₀ z')
        have hbdd_i : Bornology.IsBounded (A_y ∩ A_z') := hbdd_Ay.subset Set.inter_subset_left
        have hzr : z' ∈ P ∩ Metric.ball y r_res := ⟨hz'P, (hball_Ucomb hz'B).2⟩
        have he1 : finiteOpenDeg A_z' hbdd' (perturbedMap G s₀ ℓ z' h δSt) =
            finiteOpenDeg (A_y ∩ A_z') hbdd_i (perturbedMap G s₀ ℓ z' h δSt) := by
          refine finiteOpenDeg_excision (hAy_o.inter hAz'_o) hAz'_o hbdd_i hbdd'
            Set.inter_subset_right (continuous_perturbedMap G s₀ ℓ z' h hδSt_pos.ne')
            fun u ⟨hu_cl, hunot⟩ h0 => ?_
          have hu_clΩ : u ∈ closure Ω_res := closure_mono Set.inter_subset_left hu_cl
          have hu_Ω := hroot_in_Ωres z' ⟨hz'P, hz'B⟩ u hu_clΩ h0
          rcases (hk_res z' hzr δSt ⟨hδSt_pos, hδSt_res⟩ u hu_clΩ h0).2 H hH_occ with
            ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact hunot ⟨⟨hu_Ω, hu_Ω.1, h1⟩, ⟨hu_Ω, hu_Ω.1, h2⟩⟩
          · have hsub : closure A_z' ⊆ {w | outMap G s₀ ℓ h z' w ∈ closure H} :=
              (isClosed_closure.preimage
                ((continuous_outMap G s₀ ℓ h).comp
                  (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
                fun w hw => subset_closure hw.2.2
            exact h2 (hsub hu_cl)
        have he2 : finiteOpenDeg A_y hbdd_Ay (perturbedMap G s₀ ℓ z' h δSt) =
            finiteOpenDeg (A_y ∩ A_z') hbdd_i (perturbedMap G s₀ ℓ z' h δSt) := by
          refine finiteOpenDeg_excision (hAy_o.inter hAz'_o) hAy_o hbdd_i hbdd_Ay
            Set.inter_subset_left (continuous_perturbedMap G s₀ ℓ z' h hδSt_pos.ne')
            fun u ⟨hu_cl, hunot⟩ h0 => ?_
          have hu_clΩ : u ∈ closure Ω_res := closure_mono Set.inter_subset_left hu_cl
          have hu_Ω := hroot_in_Ωres z' ⟨hz'P, hz'B⟩ u hu_clΩ h0
          rcases (hk_res z' hzr δSt ⟨hδSt_pos, hδSt_res⟩ u hu_clΩ h0).2 H hH_occ with
            ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hunot ⟨⟨hu_Ω, hu_Ω.1, h1⟩, ⟨hu_Ω, hu_Ω.1, h2⟩⟩
          · have hsub : closure A_y ⊆ {w | outMap G s₀ ℓ h y w ∈ closure H} :=
              (isClosed_closure.preimage
                ((continuous_outMap G s₀ ℓ h).comp
                  (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
                fun w hw => subset_closure hw.2.2
            exact h1 (hsub hu_cl)
        have hseg : finiteOpenDeg A_y hbdd_Ay (perturbedMap G s₀ ℓ z' h δSt) =
            finiteOpenDeg A_y hbdd_Ay (perturbedMap G s₀ ℓ y h δSt) := by
          let z_seg (t : ℝ) : I → ℝ := (1 - t) • y + t • z'
          let Hz_m : ℝ × AmbVec A s₀ → AmbVec A s₀ :=
            fun tu => perturbedMap G s₀ ℓ (z_seg tu.1) h δSt tu.2
          have hzseg_1d : Continuous z_seg :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hHz_c : Continuous Hz_m :=
            continuous_perturbedMap_on (X := ℝ × AmbVec A s₀) G s₀ ℓ h
              (fun tu : ℝ × AmbVec A s₀ => z_seg tu.1) (hzseg_1d.comp continuous_fst)
              (fun _ : ℝ × AmbVec A s₀ => δSt) continuous_const (fun _ => hδSt_pos.ne')
              Prod.snd continuous_snd
          have hconv : Convex ℝ (P ∩ Metric.ball y r_unif) :=
            (convex_Icc _ _).inter (convex_ball y r_unif)
          have hh_z := finiteOpenDeg_homotopy hAy_o hbdd_Ay hHz_c fun t ht u hu =>
            hfr_Ay (z_seg t)
              (hconv ⟨hy_P, Metric.mem_ball_self hrunif_pos⟩ ⟨hz'P, hz'B⟩
                (sub_nonneg.mpr ht.2) ht.1 (by ring)) u hu
          have h1z : (fun u => Hz_m (1, u)) = perturbedMap G s₀ ℓ z' h δSt := by
            funext u; dsimp only [Hz_m, z_seg]; simp
          have h0z : (fun u => Hz_m (0, u)) = perturbedMap G s₀ ℓ y h δSt := by
            funext u; dsimp only [Hz_m, z_seg]; simp
          rwa [h1z, h0z] at hh_z
        rw [he1, ← he2, hseg]
      have hres_q_zero : finiteOpenDeg (Ω_res ∩ targetOpen G s₀ ℓ h H q) hbdd_res_q
          (perturbedMap G s₀ ℓ q h δSt) = 0 := by
        rw [← hdecomp_q, ← (hdeg_q_sp δSt ⟨hδSt_pos, hδSt_lq⟩).2, hq_deg0 H hH_bad]
      rw [hres_eq_y z hz_P hzy hbdd_res_z, ← hres_eq_y q hq_P hqy hbdd_res_q, hres_q_zero]
    · -- `H ∉ occ`: `perturbedMap z δSt` has NO zeros on `closure (Ω_res ∩ targetOpen H z)`:
      refine finiteOpenDeg_eq_zero_of_no_zero
        (hΩres_o.inter (isOpen_targetOpen hl hh hH_rel_q₀ z)) hbdd_res_z
        (continuous_perturbedMap G s₀ ℓ z h hδSt_pos.ne') fun u hu_cl h0 => ?_
      have hu_clΩ : u ∈ closure Ω_res := closure_mono Set.inter_subset_left hu_cl
      have hzr : z ∈ P ∩ Metric.ball y r_res := ⟨hz_P, (hball_Ucomb hzy).2⟩
      have hnrest := (hk_res z hzr δSt ⟨hδSt_pos, hδSt_res⟩ u hu_clΩ h0).1
      have hsub : closure (Ω_res ∩ targetOpen G s₀ ℓ h H z) ⊆
          {w | outMap G s₀ ℓ h z w ∈ closure B_rest} :=
        (isClosed_closure.preimage
          ((continuous_outMap G s₀ ℓ h).comp
            (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
          fun w hw => subset_closure (Set.mem_biUnion hH_bad (Set.mem_iUnion.mpr ⟨hH_occ, hw.2.2⟩))
      exact hnrest (hsub hu_cl)
  -- 9. Assemble the `FirstLossComparison` witness `(H, u_H)` with `y_m ∈ H` and `z ∈ H`!
  have hdeg_z_Sy : degInto G s₀ ℓ h H z = (S_y.card : ℤ) := by
    rw [(hdeg_z_sp δSt ⟨hδSt_pos, hδSt_lz⟩).2, hdecomp_z, hres_z_zero, zero_add]
  have hSz_eq_Sy : strictLabels G s₀ (safeLabels G s₀ ℓ) z = S_y :=
    hSy_eq_on z ⟨hz_P, (hball_Ucomb hzy).1.1⟩
  have hdeg_z_eq_u : degInto G s₀ ℓ h H z = degInto G s₀ ℓ h H u_H := by
    have hconst := degInto_const_on_component hl hh hsmall hm hq₀_Ω
    rw [← hH_eq_q₀] at hconst
    exact hconst z hz_H u_H hu_H_in
  have hdeg_u_card := degInto_at_minComponent hl hh hsmall gap hm hsingle hmin_u
  have hcard_eq : (S_y.card : ℤ) =
      ((strictLabels G s₀ (safeLabels G s₀ ℓ) u_H).card : ℤ) := by
    rw [← hdeg_z_Sy, hdeg_z_eq_u, hdeg_u_card]
  have hH_eq_u : H = connectedComponentIn Ω_b u_H := by
    change H = connectedComponentIn Ω_b q₀ at hH_eq_q₀
    have hu_q₀ : u_H ∈ connectedComponentIn Ω_b q₀ := hH_eq_q₀ ▸ hu_H_in
    exact hH_eq_q₀.trans (connectedComponentIn_eq hu_q₀)
  have hx₀_not_ym : x₀ ∉ strictLabels G s₀ (safeLabels G s₀ ℓ) y_m := by
    intro hmem
    have hym_st : y_m ∈ P ∩ O_amb := by
      rw [hPO_eq]; exact ⟨hym_E.1, (Finset.mem_filter.mp hmem).2⟩
    exact hym_E.2 hym_st.2
  refine ⟨H, u_H, hmin_u, hH_sub_V, hH_eq_u, hv_not_H H hH_bad,
    ⟨y_m, hym_H, hx₀_not_ym⟩, z, hz_H, hSz_eq_Sy ▸ hx₀_Sy, ?_⟩
  rw [hSz_eq_Sy]
  omega

/-- **Part 2 of `local_label_degree_comparison` (`firstLossComparison_of_priceMinimum`):**
Proves `FirstLossComparison` on `priceBox G ℓ h` for `treePrice G s₀ ℓ · h W` and
`strictLabels G s₀ (safeLabels G s₀ ℓ)` at uniform decrease step `Δ = wallDecrease G h > 0`. -/
theorem firstLossComparison_of_priceMinimum
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
      (strictLabels G s₀ (safeLabels G s₀ ℓ)) := by
  classical
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  have hP_comp : IsCompact P := isCompact_Icc
  have hP_conv : Convex ℝ P := convex_Icc _ _
  have hL_cont : Continuous L := hm.continuous
  have hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by
      have := G.payoffBound_nonneg; positivity
    linarith [hm.large]
  refine ⟨wallDecrease G h, wallDecrease_pos G hh, ?_⟩
  intro V v hV_min x₀ hx₀_v ⟨w_loss, hw_V, hx₀_not_w⟩
  obtain ⟨hvV, hVP, hv_min, a, hV_eq⟩ := hV_min
  have hv_Ωa : v ∈ {z ∈ P | L z < a} := by
    rw [hV_eq] at hvV; exact connectedComponentIn_subset _ _ hvV
  have hx₀_lbl : x₀ ∈ safeLabels G s₀ ℓ := (Finset.mem_filter.mp hx₀_v).1
  have hprot₀ := safeLabels_protected hl hx₀_lbl hh
  obtain ⟨O_amb, hO_open, hPO_eq⟩ := exists_isOpen_inter_strictRegion G s₀ ℓ h x₀
  let E_loss : Set (I → ℝ) := P ∩ O_ambᶜ
  have hE_closed : IsClosed E_loss := hP_comp.isClosed.inter hO_open.isClosed_compl
  have hE_sub : E_loss ⊆ P := Set.inter_subset_left
  have hw_E : w_loss ∈ E_loss :=
    ⟨hVP hw_V, fun hwO => by
      have hw_st : w_loss ∈ strictRegion G s₀ ℓ h x₀ := hPO_eq ▸ ⟨hVP hw_V, hwO⟩
      exact hx₀_not_w (Finset.mem_filter.mpr ⟨hx₀_lbl, hw_st.2⟩)⟩
  have hVE_ne : (V ∩ E_loss).Nonempty := ⟨w_loss, hw_V, hw_E⟩
  have hVE_ne' : (connectedComponentIn {z ∈ P | L z < a} v ∩ E_loss).Nonempty := by
    rwa [← hV_eq]
  let b := sInf (connectLevels L V E_loss v)
  obtain ⟨hne_lvl, hbdd_lvl, _, hb_lt_a, hK_comp'⟩ :=
    connectLevels_sInf_props (P := P) (L := L) hP_comp hP_conv hL_cont hv_Ωa hVE_ne'
  rw [← hV_eq] at hne_lvl hbdd_lvl hb_lt_a hK_comp'
  have hb_ge : L v + wallDecrease G h ≤ b :=
    wallDecrease_le_sInf_connectLevels hl hh hsmall gap hm.weight hw1 hv_Ωa hV_eq hv_min
      hx₀_v hO_open hPO_eq hVE_ne
  have hLv_lt_b : L v < b := by linarith [wallDecrease_pos G hh, hb_ge]
  have hv_Ωb : v ∈ {z ∈ P | L z < b} := ⟨hVP hvV, hLv_lt_b⟩
  -- Suppose for contradiction no witness exists!
  by_contra hno_witness
  let Ω_b := {z ∈ P | L z < b}
  let K := {z ∈ V | L z ≤ b}
  have hK_comp : IsCompact K := hK_comp'
  let badComps : Set (Set (I → ℝ)) :=
    {H | ∃ q ∈ Ω_b, H = connectedComponentIn Ω_b q ∧ H ⊆ V ∧ (H ∩ E_loss).Nonempty}
  let B_union := ⋃ H ∈ badComps, H
  let SigSet : Set (I → ℝ) :=
    {q ∈ K | q ∉ E_loss ∧ q ∉ closure B_union ∧ ∀ H ∈ badComps, degInto G s₀ ℓ h H q = 0}
  have hbad_spec : ∀ H ∈ badComps, ∃ q ∈ Ω_b, H = connectedComponentIn Ω_b q := by
    rintro H ⟨q, hq, hHeq, _, _⟩; exact ⟨q, hq, hHeq⟩
  have hcomp_sub_V : ∀ q ∈ V, q ∈ Ω_b → connectedComponentIn Ω_b q ⊆ V := by
    intro q hqV hqΩ
    have hsub_a : connectedComponentIn Ω_b q ⊆ {z ∈ P | L z < a} := fun z hz =>
      ⟨(connectedComponentIn_subset _ _ hz).1,
       (connectedComponentIn_subset _ _ hz).2.trans hb_lt_a⟩
    have h1 := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hqΩ) hsub_a
    have hq_comp : q ∈ connectedComponentIn {z ∈ P | L z < a} v := hV_eq ▸ hqV
    rwa [(connectedComponentIn_eq hq_comp).symm, ← hV_eq] at h1
  -- 1. `∀ H ∈ badComps, v ∉ H`, `v ∉ closure B_union`, and `v ∈ SigSet`:
  have hv_not_H : ∀ H ∈ badComps, v ∉ H := by
    rintro H ⟨q₀, hq₀, hHeq, hH_V, ⟨w₁, hw₁H, hw₁E⟩⟩ hvH
    have hv_q₀ : v ∈ connectedComponentIn Ω_b q₀ := by rwa [← hHeq]
    have hH_eq_v : H = connectedComponentIn Ω_b v :=
      hHeq.trans (connectedComponentIn_eq hv_q₀)
    have hw₁_v : w₁ ∈ connectedComponentIn Ω_b v := by rwa [← hH_eq_v]
    obtain ⟨γ, hγ_c, hγ0, hγ1, hγH⟩ :=
      sublevelComponent_pathConnected hP_conv hL_cont hv_Ωb w₁ hw₁_v
    let Cw := γ '' Set.Icc (0 : ℝ) 1
    have hCw_comp : IsCompact Cw := isCompact_Icc.image hγ_c
    obtain ⟨zm, ⟨tm, htm, rfl⟩, hzm_max⟩ :=
      hCw_comp.exists_isMaxOn ⟨v, 0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ hL_cont.continuousOn
    have hLzm_lt : L (γ tm) < b := (connectedComponentIn_subset _ _ (hγH tm htm)).2
    have hmem_lvl : L (γ tm) ∈ connectLevels L V E_loss v :=
      ⟨hzm_max ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩, Cw, hCw_comp,
        isPreconnected_Icc.image γ hγ_c.continuousOn,
        fun q hq => ⟨by
          obtain ⟨t, ht, rfl⟩ := hq
          have hgt : γ t ∈ H := by rw [hH_eq_v]; exact hγH t ht
          exact hH_V hgt, hzm_max hq⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩,
        ⟨w₁, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, hw₁E⟩⟩
    exact not_lt_of_ge (csInf_le hbdd_lvl hmem_lvl) hLzm_lt
  have hv_not_clB : v ∉ closure B_union := by
    intro hv_cl
    obtain ⟨r_v, hrv_pos, hball_v⟩ :=
      sublevel_ball_subset_component hP_conv hL_cont hv_Ωb
    obtain ⟨q, hqB, hqv⟩ := Metric.mem_closure_iff.mp hv_cl r_v hrv_pos
    rw [dist_comm] at hqv
    obtain ⟨H, hH_bad, hqH⟩ := Set.mem_iUnion₂.mp hqB
    obtain ⟨q₀, _, hHeq⟩ := hbad_spec H hH_bad
    have hqP : q ∈ P := by rw [hHeq] at hqH; exact (connectedComponentIn_subset _ _ hqH).1
    have hq_in_v : q ∈ connectedComponentIn Ω_b v := hball_v ⟨hqP, hqv⟩
    have hH_eq_v : H = connectedComponentIn Ω_b v := by
      rw [hHeq] at hqH ⊢
      exact (connectedComponentIn_eq hqH).trans (connectedComponentIn_eq hq_in_v).symm
    exact hv_not_H H hH_bad (hH_eq_v.symm ▸ mem_connectedComponentIn hv_Ωb)
  have hv_deg0 : ∀ H ∈ badComps, degInto G s₀ ℓ h H v = 0 := by
    intro H hH_bad
    have hH_mem := hH_bad
    obtain ⟨q₀, hq₀, hHeq, hH_V, _⟩ := hH_mem
    have hcl_Lv : ∀ z ∈ closure H, L v ≤ L z :=
      (isClosed_le continuous_const hL_cont).closure_subset_iff.mpr
        fun z hz => hv_min z (hH_V hz)
    have hv_nclH : v ∉ closure H :=
      fun hcl => hv_not_clB
        (closure_mono (Set.subset_biUnion_of_mem hH_bad) hcl)
    have hex_no0 : ∃ k : ℕ,
        ∀ δ ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / ((k : ℝ) + 3)),
          ∀ u ∈ closure (targetOpen G s₀ ℓ h H v),
            perturbedMap G s₀ ℓ v h δ u ≠ 0 := by
      by_contra! hfail
      choose δSeq hδSeq uSeq huSeq hrootSeq using hfail
      have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
        refine h1.congr fun k => ?_; push_cast; ring
      have hδ_t : Tendsto δSeq atTop (nhds 0) :=
        squeeze_zero (fun k => (hδSeq k).1.le) (fun k => (hδSeq k).2.le) hinv_t
      have hy_ex : ∀ k, ∃ yk, uSeq k = rowToAmb yk ∧
          IsScoreRoot (perturbedScore G s₀ ℓ v h (δSeq k) yk) yk :=
        fun k => (ambEq_zero_iff_isScoreRoot _ (uSeq k)).mp (hrootSeq k)
      choose ySeq hu_eq_y hroot_y using hy_ex
      have hseq : ∀ k, v ∈ P ∧ 0 < δSeq k ∧ δSeq k < 1 / 2 ∧
          IsScoreRoot (perturbedScore G s₀ ℓ v h (δSeq k) (ySeq k)) (ySeq k) := fun k =>
        ⟨hVP hvV, (hδSeq k).1,
         (hδSeq k).2.trans_le (by
           have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
           have h1 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
             one_div_le_one_div_of_le (by norm_num) (by linarith)
           linarith),
         hroot_y k⟩
      obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
        exists_inLimitingGraph_subseq hseq tendsto_const_nhds hδ_t
      have hu_tend : Tendsto (fun m => uSeq (φ m)) atTop (nhds (rowToAmb xLim)) := by
        simp_rw [hu_eq_y]; exact tendsto_pi_nhds.mpr fun p => hcoord p.1 p.2
      have hu_cl : rowToAmb xLim ∈ closure (targetOpen G s₀ ℓ h H v) :=
        isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall fun m => huSeq (φ m))
      have hout_clH : outMap G s₀ ℓ h v (rowToAmb xLim) ∈ closure H := by
        have hsub : closure (targetOpen G s₀ ℓ h H v) ⊆
            {w | outMap G s₀ ℓ h v w ∈ closure H} :=
          (isClosed_closure.preimage
            ((continuous_outMap G s₀ ℓ h).comp
              (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
            fun w hw => subset_closure hw.2
        exact hsub hu_cl
      rcases outMap_at_inLimitingGraph hl hh hsmall hm hlim_x with ⟨_, hout⟩ | ⟨_, _, hdec⟩
      · exact hv_nclH (hout ▸ hout_clH)
      · have : 0 < 2 * h * hazard G s₀ xLim := by positivity
        linarith [hcl_Lv _ hout_clH]
    obtain ⟨kv, hkv⟩ := hex_no0
    have hloc_v := degInto_local_const hl hh hsmall hm hq₀ (hVP hvV) hLv_lt_b.le
      (fun hbd => hv_nclH (hHeq ▸ hbd.1))
    rw [← hHeq] at hloc_v
    obtain ⟨_, δ_lv, _, hδlv_pos, _, hdeg_v_sp, _⟩ := hloc_v
    obtain ⟨_, hH_rel_v, _⟩ :=
      sublevelComponent_clopen_open_and_min (P := P) (L := L) hP_comp hP_conv hm.continuous hq₀
    rw [← hHeq] at hH_rel_v
    let δv := min δ_lv ((1 : ℝ) / ((kv : ℝ) + 3)) / 2
    have hδv_pos : 0 < δv := half_pos (lt_min hδlv_pos (by positivity))
    have hδv_lv : δv < δ_lv :=
      (half_lt_self (lt_min hδlv_pos (by positivity))).trans_le (min_le_left _ _)
    have hδv_kv : δv < (1 : ℝ) / ((kv : ℝ) + 3) :=
      (half_lt_self (lt_min hδlv_pos (by positivity))).trans_le (min_le_right _ _)
    rw [(hdeg_v_sp δv ⟨hδv_pos, hδv_lv⟩).2]
    exact finiteOpenDeg_eq_zero_of_no_zero (isOpen_targetOpen hl hh hH_rel_v v)
      (isBounded_targetOpen G s₀ ℓ h H v) (continuous_perturbedMap G s₀ ℓ v h hδv_pos.ne')
      (hkv δv ⟨hδv_pos, hδv_kv⟩)
  have hv_not_E : v ∉ E_loss := fun hvE => by
    have hv_st : v ∈ P ∩ O_amb := by
      rw [hPO_eq]; exact ⟨hVP hvV, (Finset.mem_filter.mp hx₀_v).2⟩
    exact hvE.2 hv_st.2
  have hv_Sig : v ∈ SigSet := ⟨⟨hvV, hLv_lt_b.le⟩, hv_not_E, hv_not_clB, hv_deg0⟩
  have hSig_sub : SigSet ⊆ K := fun _ hq => hq.1
  have hSigE_disj : Disjoint SigSet E_loss := by
    rw [Set.disjoint_left]; exact fun _ hq hqE => hq.2.1 hqE
  -- 2. `SigSet` is relatively open in `K`:
  have hSig_rel_open : ∀ q ∈ SigSet, ∃ W_q : Set (I → ℝ),
      IsOpen W_q ∧ q ∈ W_q ∧ K ∩ W_q ⊆ SigSet := by
    rintro q ⟨⟨hqV, hqLb⟩, hq_nE, hq_nclB, hq_deg0⟩
    have hqP : q ∈ P := hVP hqV
    have hqO : q ∈ O_amb := by by_contra hnotO; exact hq_nE ⟨hqP, hnotO⟩
    let C_q := (outMap G s₀ ℓ h q) '' limitingGraphAmb G s₀ ℓ h q
    have hCq_comp : IsCompact C_q :=
      (isCompact_limitingGraphAmb G s₀ ℓ h q).image
        ((continuous_outMap G s₀ ℓ h).comp (continuous_const.prodMk continuous_id))
    have hCq_in_Ω : C_q ∩ closure B_union ⊆ Ω_b := by
      rintro w ⟨⟨u, ⟨x, hlim_x, rfl⟩, rfl⟩, hw_clB⟩
      rcases outMap_at_inLimitingGraph hl hh hsmall hm hlim_x with ⟨_, hout⟩ | ⟨_, _, hdec⟩
      · exact absurd (hout ▸ hw_clB) hq_nclB
      · refine ⟨outMap_mem_priceBox hl hh q (rowToAmb x), ?_⟩
        have : 0 < 2 * h * hazard G s₀ x := by positivity
        linarith
    obtain ⟨occ_q, hocc_q_bad, hCq_disj⟩ :=
      badComps_finite_occupied hP_conv hm.continuous hbad_spec hCq_comp hCq_in_Ω
    let B_rest_q := ⋃ (H ∈ badComps) (_ : H ∉ occ_q), H
    have hex_rest_q : ∃ k : ℕ,
        ∀ q' ∈ P ∩ Metric.ball q ((1 : ℝ) / ((k : ℝ) + 3)),
          ∀ δ ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / ((k : ℝ) + 3)), ∀ u : AmbVec A s₀,
            perturbedMap G s₀ ℓ q' h δ u = 0 → outMap G s₀ ℓ h q' u ∉ closure B_rest_q := by
      by_contra! hfail
      choose qSeq hqSeq δSeq hδSeq uSeq hrootSeq hbadSeq using hfail
      have hinv_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
        refine h1.congr fun k => ?_; push_cast; ring
      have hq_t : Tendsto qSeq atTop (nhds q) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun k => (Metric.mem_ball.mp (hqSeq k).2).le) hinv_t
      have hδ_t : Tendsto δSeq atTop (nhds 0) :=
        squeeze_zero (fun k => (hδSeq k).1.le) (fun k => (hδSeq k).2.le) hinv_t
      have hy_ex : ∀ k, ∃ yk, uSeq k = rowToAmb yk ∧
          IsScoreRoot (perturbedScore G s₀ ℓ (qSeq k) h (δSeq k) yk) yk :=
        fun k => (ambEq_zero_iff_isScoreRoot _ (uSeq k)).mp (hrootSeq k)
      choose ySeq hu_eq_y hroot_y using hy_ex
      have hseq : ∀ k, qSeq k ∈ P ∧ 0 < δSeq k ∧ δSeq k < 1 / 2 ∧
          IsScoreRoot (perturbedScore G s₀ ℓ (qSeq k) h (δSeq k) (ySeq k)) (ySeq k) := fun k =>
        ⟨(hqSeq k).1, (hδSeq k).1,
         (hδSeq k).2.trans_le (by
           have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
           have h1 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
             one_div_le_one_div_of_le (by norm_num) (by linarith)
           linarith),
         hroot_y k⟩
      obtain ⟨xLim, φ, hφ_mono, hlim_x, hcoord⟩ :=
        exists_inLimitingGraph_subseq hseq hq_t hδ_t
      have hu_tend : Tendsto (fun m => uSeq (φ m)) atTop (nhds (rowToAmb xLim)) := by
        simp_rw [hu_eq_y]; exact tendsto_pi_nhds.mpr fun p => hcoord p.1 p.2
      have hout_t : Tendsto (fun m => outMap G s₀ ℓ h (qSeq (φ m)) (uSeq (φ m))) atTop
          (nhds (outMap G s₀ ℓ h q (rowToAmb xLim))) :=
        ((continuous_outMap G s₀ ℓ h).tendsto (q, rowToAmb xLim)).comp
          ((hq_t.comp hφ_mono.tendsto_atTop).prodMk_nhds hu_tend)
      have hnrest : outMap G s₀ ℓ h q (rowToAmb xLim) ∉ closure B_rest_q :=
        Set.disjoint_left.mp hCq_disj ⟨rowToAmb xLim, ⟨xLim, hlim_x, rfl⟩, rfl⟩
      obtain ⟨m, hm_out⟩ :=
        (hout_t.eventually (isClosed_closure.isOpen_compl.mem_nhds hnrest)).exists
      exact hm_out (hbadSeq (φ m))
    obtain ⟨kq, hkq⟩ := hex_rest_q
    let r_rq : ℝ := (1 : ℝ) / ((kq : ℝ) + 3)
    have hrrq_pos : 0 < r_rq := by dsimp [r_rq]; positivity
    have hper_occ : ∀ H ∈ occ_q, ∃ r_H : ℝ, 0 < r_H ∧
        ∀ q' ∈ P ∩ Metric.ball q r_H, L q' ≤ b → q' ∉ closure B_union →
          degInto G s₀ ℓ h H q' = 0 := by
      intro H hH_occ
      have hH_bad := hocc_q_bad H hH_occ
      obtain ⟨q₀, hq₀, hHeq⟩ := hbad_spec H hH_bad
      have hloc_H := degInto_local_const hl hh hsmall hm hq₀ hqP hqLb (fun hbd =>
        hq_nclB (closure_mono (Set.subset_biUnion_of_mem hH_bad) (hHeq ▸ hbd.1)))
      rw [← hHeq] at hloc_H
      obtain ⟨r_H, _, hrH_pos, _, _, _, hconst_H⟩ := hloc_H
      refine ⟨r_H, hrH_pos, fun q' hq' hq'L hq'nB => ?_⟩
      rw [hconst_H q' hq' hq'L fun hbd =>
        hq'nB (closure_mono (Set.subset_biUnion_of_mem hH_bad) hbd.1)]
      exact hq_deg0 H hH_bad
    let r_of_H (H : Set (I → ℝ)) : ℝ := if hH : H ∈ occ_q then (hper_occ H hH).choose else 1
    let W_q : Set (I → ℝ) :=
      O_amb ∩ (closure B_union)ᶜ ∩ Metric.ball q r_rq ∩
        (⋂ H ∈ occ_q, Metric.ball q (r_of_H H))
    have hWq_o : IsOpen W_q :=
      ((hO_open.inter isClosed_closure.isOpen_compl).inter Metric.isOpen_ball).inter
        (isOpen_biInter_finset fun _ _ => Metric.isOpen_ball)
    have hq_Wq : q ∈ W_q :=
      ⟨⟨⟨hqO, hq_nclB⟩, Metric.mem_ball_self hrrq_pos⟩,
       Set.mem_iInter₂.mpr fun H hH => by
         dsimp only [r_of_H]; simp only [hH, ↓reduceDIte]
         exact Metric.mem_ball_self (hper_occ H hH).choose_spec.1⟩
    refine ⟨W_q, hWq_o, hq_Wq, ?_⟩
    rintro q' ⟨⟨hq'V, hq'L⟩, ⟨⟨hq'O, hq'nB⟩, hq'rq⟩, hq'occ⟩
    have hq'P : q' ∈ P := hVP hq'V
    refine ⟨⟨hq'V, hq'L⟩, fun hE => hE.2 hq'O, hq'nB, fun H hH_bad => ?_⟩
    by_cases hH_occ : H ∈ occ_q
    · have hmem_b := Set.mem_iInter₂.mp hq'occ H hH_occ
      dsimp only [r_of_H] at hmem_b; simp only [hH_occ, ↓reduceDIte] at hmem_b
      exact (hper_occ H hH_occ).choose_spec.2 q' ⟨hq'P, hmem_b⟩ hq'L hq'nB
    · obtain ⟨q₀, hq₀, hHeq⟩ := hbad_spec H hH_bad
      have hloc' := degInto_local_const hl hh hsmall hm hq₀ hq'P hq'L (fun hbd =>
        hq'nB (closure_mono (Set.subset_biUnion_of_mem hH_bad) (hHeq ▸ hbd.1)))
      rw [← hHeq] at hloc'
      obtain ⟨_, δ_lq', _, hδlq'_pos, _, hdeg_q', _⟩ := hloc'
      obtain ⟨_, hH_rel', _⟩ :=
        sublevelComponent_clopen_open_and_min (P := P) (L := L) hP_comp hP_conv hm.continuous hq₀
      rw [← hHeq] at hH_rel'
      let δ' := min δ_lq' r_rq / 2
      have hδ'_pos : 0 < δ' := half_pos (lt_min hδlq'_pos hrrq_pos)
      have hδ'_lq' : δ' < δ_lq' :=
        (half_lt_self (lt_min hδlq'_pos hrrq_pos)).trans_le (min_le_left _ _)
      have hδ'_rq : δ' < r_rq :=
        (half_lt_self (lt_min hδlq'_pos hrrq_pos)).trans_le (min_le_right _ _)
      rw [(hdeg_q' δ' ⟨hδ'_pos, hδ'_lq'⟩).2]
      refine finiteOpenDeg_eq_zero_of_no_zero (isOpen_targetOpen hl hh hH_rel' q')
        (isBounded_targetOpen G s₀ ℓ h H q') (continuous_perturbedMap G s₀ ℓ q' h hδ'_pos.ne')
        fun u hu_cl h0 => ?_
      have hnrest := hkq q' ⟨hq'P, hq'rq⟩ δ' ⟨hδ'_pos, hδ'_rq⟩ u h0
      have hsub : closure (targetOpen G s₀ ℓ h H q') ⊆
          {w | outMap G s₀ ℓ h q' w ∈ closure B_rest_q} :=
        (isClosed_closure.preimage
          ((continuous_outMap G s₀ ℓ h).comp
            (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
          fun w hw => subset_closure (Set.mem_biUnion hH_bad (Set.mem_iUnion.mpr ⟨hH_occ, hw.2⟩))
      exact hnrest (hsub hu_cl)
  let U_op : Set (I → ℝ) := ⋃ (q : I → ℝ) (hq : q ∈ SigSet), (hSig_rel_open q hq).choose
  have hU_op : IsOpen U_op :=
    isOpen_iUnion fun q => isOpen_iUnion fun hq => (hSig_rel_open q hq).choose_spec.1
  have hKU_eq : K ∩ U_op = SigSet := by
    refine Set.Subset.antisymm ?_ (fun q hq => ⟨hq.1,
      Set.mem_iUnion₂.mpr ⟨q, hq, (hSig_rel_open q hq).choose_spec.2.1⟩⟩)
    rintro z ⟨hzK, hzU⟩
    obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hzU
    exact (hSig_rel_open q hq).choose_spec.2.2 ⟨hzK, hzq⟩
  -- 3. `SigSet` is closed via `regular_incidence` + `nonregular_boundary_produces_witness`:
  have hSig_closed : IsClosed SigSet := by
    rw [← closure_subset_iff_isClosed]
    intro y hy_clSig
    have hyK : y ∈ K := hK_comp.isClosed.closure_subset_iff.mpr hSig_sub hy_clSig
    have hyP : y ∈ P := hVP hyK.1
    have hy_cl_st : y ∈ closure (strictRegion G s₀ ℓ h x₀) :=
      closure_mono (fun q (hq : q ∈ SigSet) => by
        have hqP : q ∈ P := hVP hq.1.1
        have hqO : q ∈ O_amb := by by_contra hnotO; exact hq.2.1 ⟨hqP, hnotO⟩
        exact hPO_eq ▸ ⟨hqP, hqO⟩) hy_clSig
    obtain ⟨_, hyv₀⟩ := mem_closure_strictRegion_le hy_cl_st
    -- First rule out `y ∈ E_loss`:
    have hy_nE : y ∉ E_loss := by
      intro hyE
      have hnot_st : ¬ ∀ i, bestSoloReceiptLt G s₀ x₀ i (y i) := fun hst => by
        have h1 : y ∈ P ∩ O_amb := by rw [hPO_eq]; exact ⟨hyP, hst⟩
        exact hyE.2 h1.2
      obtain ⟨hreg_y, Y_path, hYp_c, hYp_0, hYp_out, hYp_dec, _⟩ :=
        wall_descent_and_uniform_decrease hl hh hsmall gap hm.weight hw1 hyP hprot₀ hyv₀ hnot_st
      have hcase : L y < b ∨ (L y = b ∧ PriceDescentAt P L y) :=
        hyK.2.lt_or_eq.imp_right fun heq => ⟨heq, hreg_y⟩
      obtain ⟨w₀, W_y, hw₀_Ω, hWy_o, hy_Wy, _, _, hWy_le_clC, hpath_C⟩ :=
        regular_incidence hP_conv hL_cont hyP hcase
      let τ₀ := motionStepScale G h
      have hτ₀_pos : 0 < τ₀ := motionStepScale_pos G hh
      have hpath_Ω : ∀ t ∈ Set.Ioc 0 τ₀, Y_path t ∈ Ω_b := fun t ht =>
        ⟨(hYp_out t ⟨ht.1.le, ht.2⟩).1,
         by linarith [hYp_dec t ht, mul_pos hh ht.1, hyK.2]⟩
      have hYtau_C := hpath_C Y_path τ₀ hYp_c hτ₀_pos hYp_0 hpath_Ω τ₀ ⟨hτ₀_pos, le_rfl⟩
      -- `Y_path '' [0, τ₀] ⊆ {z ∈ P | L z < a}`, so `Y_path τ₀ ∈ V`, hence `C_y ⊆ V`!
      have harc_a : Y_path '' Set.Icc (0 : ℝ) τ₀ ⊆ {z ∈ P | L z < a} := by
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · rw [hYp_0]; exact ⟨hyP, hyK.2.trans_lt hb_lt_a⟩
        · exact ⟨(hYp_out t ht).1, (hpath_Ω t ⟨ht_pos, ht.2⟩).2.trans hb_lt_a⟩
      have hsub_Va :=
        (isPreconnected_Icc.image Y_path hYp_c.continuousOn).subset_connectedComponentIn
          ⟨0, ⟨le_rfl, hτ₀_pos.le⟩, hYp_0⟩ harc_a
      have hy_Va : y ∈ connectedComponentIn {z ∈ P | L z < a} v := hV_eq ▸ hyK.1
      rw [(connectedComponentIn_eq hy_Va).symm, ← hV_eq] at hsub_Va
      have hYtau_V : Y_path τ₀ ∈ V := hsub_Va ⟨τ₀, ⟨hτ₀_pos.le, le_rfl⟩, rfl⟩
      have hCy_eq : connectedComponentIn Ω_b w₀ = connectedComponentIn Ω_b (Y_path τ₀) :=
        connectedComponentIn_eq hYtau_C
      have hCy_V : connectedComponentIn Ω_b w₀ ⊆ V := by
        rw [hCy_eq]; exact hcomp_sub_V _ hYtau_V (hpath_Ω τ₀ ⟨hτ₀_pos, le_rfl⟩)
      have hYtau_E : Y_path τ₀ ∈ E_loss :=
        ⟨(hYp_out τ₀ ⟨hτ₀_pos.le, le_rfl⟩).1, fun hO =>
          (hYp_out τ₀ ⟨hτ₀_pos.le, le_rfl⟩).2
            (hPO_eq ▸ ⟨(hYp_out τ₀ ⟨hτ₀_pos.le, le_rfl⟩).1, hO⟩)⟩
      have hCy_bad : connectedComponentIn Ω_b w₀ ∈ badComps :=
        ⟨w₀, hw₀_Ω, rfl, hCy_V, ⟨Y_path τ₀, hYtau_C, hYtau_E⟩⟩
      obtain ⟨r_y, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hWy_o y hy_Wy
      obtain ⟨q, hqSig, hqy⟩ := Metric.mem_closure_iff.mp hy_clSig r_y hry_pos
      rw [dist_comm] at hqy
      have hq_clC := hWy_le_clC q ⟨hry_sub hqy, hVP hqSig.1.1, hqSig.1.2⟩
      exact hqSig.2.2.1 (closure_mono (Set.subset_biUnion_of_mem hCy_bad) hq_clC)
    -- Next rule out `y ∈ closure B_union`:
    have hy_nclB : y ∉ closure B_union := by
      intro hy_clB
      by_cases hcase : L y < b ∨ (L y = b ∧ PriceDescentAt P L y)
      · obtain ⟨w₀, W_y, _, hWy_o, hy_Wy, _, hWy_Ω_C, hWy_le_clC, _⟩ :=
          regular_incidence hP_conv hL_cont hyP hcase
        obtain ⟨r_y, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hWy_o y hy_Wy
        obtain ⟨z_B, hz_B, hzy⟩ := Metric.mem_closure_iff.mp hy_clB r_y hry_pos
        rw [dist_comm] at hzy
        obtain ⟨H_z, hHz_bad, hz_Hz⟩ := Set.mem_iUnion₂.mp hz_B
        obtain ⟨q₀, _, hHz_eq⟩ := hbad_spec H_z hHz_bad
        have hz_Ω : z_B ∈ Ω_b := by
          rw [hHz_eq] at hz_Hz; exact connectedComponentIn_subset _ _ hz_Hz
        have hz_C := hWy_Ω_C z_B ⟨hry_sub hzy, hz_Ω⟩
        have hC_eq_Hz : connectedComponentIn Ω_b w₀ = H_z := by
          rw [hHz_eq] at hz_Hz ⊢
          exact (connectedComponentIn_eq hz_C).trans (connectedComponentIn_eq hz_Hz).symm
        obtain ⟨q, hqSig, hqy⟩ := Metric.mem_closure_iff.mp hy_clSig r_y hry_pos
        rw [dist_comm] at hqy
        have hq_clC := hWy_le_clC q ⟨hry_sub hqy, hVP hqSig.1.1, hqSig.1.2⟩
        rw [hC_eq_Hz] at hq_clC
        exact hqSig.2.2.1 (closure_mono (Set.subset_biUnion_of_mem hHz_bad) hq_clC)
      · have hy_Lb : L y = b := le_antisymm hyK.2 (not_lt.mp fun hlt => hcase (Or.inl hlt))
        have hnd_y : ¬ PriceDescentAt P L y := fun hreg => hcase (Or.inr ⟨hy_Lb, hreg⟩)
        obtain ⟨H, u_H, hmin_u, hH_V, hH_eq_u, hv_nH, hym, hz⟩ :=
          nonregular_boundary_produces_witness (SigSet := SigSet)
            hl hh hsmall gap hm hsingle hVP hPO_eq hx₀_lbl
            rfl hv_not_H
            (fun q hq => ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2.1, hq.2.2.2⟩)
            hyP hy_Lb hnd_y hy_clSig hy_clB
        exact hno_witness ⟨b, H, u_H, hb_ge, hmin_u, hH_V, hH_eq_u, hv_nH, hym, hz⟩
    -- Finally, `degInto G s₀ ℓ h H y = 0` for all `H ∈ badComps` by `degInto_local_const`!
    refine ⟨hyK, hy_nE, hy_nclB, fun H hH_bad => ?_⟩
    obtain ⟨q₀, hq₀, hHeq⟩ := hbad_spec H hH_bad
    have hloc_y := degInto_local_const hl hh hsmall hm hq₀ hyP hyK.2 (fun hbd =>
      hy_nclB (closure_mono (Set.subset_biUnion_of_mem hH_bad) (hHeq ▸ hbd.1)))
    rw [← hHeq] at hloc_y
    obtain ⟨r_y, _, hry_pos, _, _, _, hconst_y⟩ := hloc_y
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ :=
      Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl.inter Metric.isOpen_ball) y
        ⟨hy_nclB, Metric.mem_ball_self hry_pos⟩
    obtain ⟨q, hqSig, hqy⟩ := Metric.mem_closure_iff.mp hy_clSig r_b hrb_pos
    rw [dist_comm] at hqy
    obtain ⟨hq_nB, hq_ry⟩ := hrb_sub hqy
    rw [← hconst_y q ⟨hVP hqSig.1.1, hq_ry⟩ hqSig.1.2 fun hbd =>
      hq_nB (closure_mono (Set.subset_biUnion_of_mem hH_bad) hbd.1)]
    exact hqSig.2.2.2 H hH_bad
  -- Contradiction with `clopen_contradicts_sInf_connect`!
  have hK_eq' : {z ∈ connectedComponentIn {z ∈ P | L z < a} v |
      L z ≤ sInf (connectLevels L (connectedComponentIn {z ∈ P | L z < a} v) E_loss v)} = K := by
    dsimp only [K, b]; rw [← hV_eq]
  exact clopen_contradicts_sInf_connect (P := P) (L := L) hP_comp hP_conv hL_cont hv_Ωa
    hE_closed hE_sub hVE_ne' (by rw [hK_eq']; exact hSig_sub) hv_Sig hSigE_disj
    ⟨SigSet, hSig_closed, by rw [hK_eq']; exact Set.inter_eq_right.mpr hSig_sub⟩
    ⟨U_op, hU_op, by rw [hK_eq']; exact hKU_eq⟩

/-- **Combined Cardozo Local Label Degree Comparison (`cardozo_local_label_degree_comparison`):**
Eliminates the final proof hole in `CardozoAbsorbing2026.lean` (`arXiv:2612.27766v1`). -/
theorem cardozo_local_label_degree_comparison
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card ∧
      FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
        (strictLabels G s₀ (safeLabels G s₀ ℓ)) :=
  ⟨strictLabels_card_pos_of_priceMinimum hl hh hsmall gap hm hsingle,
   firstLossComparison_of_priceMinimum hl hh hsmall gap hm hsingle⟩

end FirstLossSection

end Uniform.Frontier.Cardozo
