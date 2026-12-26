/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.PerturbedField

/-!
# Limiting Graph, Binding-Floor Rate, & Safe Limit Identification (Cardozo, §§6–7.2)

Formalizes the limiting graph `Γ` of Section 6 and Sections 7.1–7.2 of Marcos Cardozo
(Dec 2026, `arXiv:2612.27766v1`):
1. `InLimitingGraph` (`Γ_D`), subsequence extraction from roots as `δ → 0⁺`, and
   `auxNash_of_inLimitingGraph_of_pos_hazard` (`0 < hazard x → AuxNash G s₀ x D`).
2. **Section 7.1**: Binding-floor score estimate (8) in both inactive-line and active-line
   regimes, yielding `q = O(δ^4)` and `e_i^2 = O(δ^3)` (Eq. (9)) at nonregular `D`.
3. **Section 7.2**: Safe limit identification (`safe_inLimitingGraph_mem_strictLabels`),
   showing every safe `x ∈ Γ_D` at nonregular `D` satisfies `q = O(δ^4)` and `e_i^2 = O(δ^3)`.
-/

@[expose] public noncomputable section

open Finset Filter Topology Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section LimitingGraph

private lemma finset_tendsto_sum {α β : Type*} {l : Filter α}
    (s : Finset β) {f : β → α → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => ∑ b ∈ s, f b a) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s₀ hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s₀)).add
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private lemma finset_tendsto_prod {α β : Type*} {l : Filter α}
    (s : Finset β) {f : β → α → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => ∏ b ∈ s, f b a) l (nhds (∏ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s₀ hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s₀)).mul
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private lemma finset_tendsto_inf' {α β : Type*} {l : Filter α}
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => s.inf' hs (fun b => f b a)) l (nhds (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b =>
    simp only [Finset.inf'_singleton]
    exact h b (Finset.mem_singleton_self b)
  | cons b t hbt hne ih =>
    simp_rw [Finset.inf'_cons hne]
    exact (h b (Finset.mem_cons_self b t)).min
      (ih fun b' hb' => h b' (Finset.mem_cons.mpr (Or.inr hb')))

private lemma eventually_all_finset {α β : Type*} {l : Filter α}
    (s : Finset β) {p : β → α → Prop}
    (h : ∀ b ∈ s, ∀ᶠ a in l, p b a) :
    ∀ᶠ a in l, ∀ b ∈ s, p b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hb => absurd hb (Finset.notMem_empty _)
  | insert b s₀ hb ih =>
    filter_upwards [h b (Finset.mem_insert_self b s₀),
      ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb')] with a h1 h2 b' hb'
    rcases Finset.mem_insert.mp hb' with rfl | hbs
    · exact h1
    · exact h2 b' hbs

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- `(D, x) ∈ Γ`: `x` is a sequential limit of roots `y_n` of `perturbedScore` at
`(D_n, δ_n) → (D, 0⁺)` with `D_n ∈ priceBox G ℓ h` and `0 < δ_n < 1 / 2`. -/
def InLimitingGraph (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (D : I → ℝ) (x : MixedRow A s₀) : Prop :=
  D ∈ priceBox G ℓ h ∧
  ∃ (DSeq : ℕ → I → ℝ) (δSeq : ℕ → ℝ) (ySeq : ℕ → MixedRow A s₀),
    (∀ n, DSeq n ∈ priceBox G ℓ h ∧ 0 < δSeq n ∧ δSeq n < 1 / 2 ∧
      IsScoreRoot (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n)) (ySeq n)) ∧
    Tendsto DSeq atTop (nhds D) ∧
    Tendsto δSeq atTop (nhds 0) ∧
    ∀ i a, Tendsto (fun n => (ySeq n i).pmf a) atTop (nhds ((x i).pmf a))

/-- Compactness extraction: any sequence of roots `y_n` at `(D_n, δ_n) → (D, 0⁺)` admits a
convergent subsequence whose limit `x` lies in `InLimitingGraph G s₀ ℓ h D x`. -/
theorem exists_inLimitingGraph_subseq {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h : ℝ}
    {DSeq : ℕ → I → ℝ} {δSeq : ℕ → ℝ} {ySeq : ℕ → MixedRow A s₀}
    (hseq : ∀ n, DSeq n ∈ priceBox G ℓ h ∧ 0 < δSeq n ∧ δSeq n < 1 / 2 ∧
      IsScoreRoot (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n)) (ySeq n))
    (hD_tend : Tendsto DSeq atTop (nhds D))
    (hδ_tend : Tendsto δSeq atTop (nhds 0)) :
    ∃ (x : MixedRow A s₀) (φ : ℕ → ℕ),
      StrictMono φ ∧ InLimitingGraph G s₀ ℓ h D x ∧
      ∀ i a, Tendsto (fun m => (ySeq (φ m) i).pmf a) atTop (nhds ((x i).pmf a)) := by
  have hD_mem : D ∈ priceBox G ℓ h :=
    (isCompact_Icc : IsCompact (priceBox G ℓ h)).isClosed.mem_of_tendsto hD_tend
      (Eventually.of_forall fun n => (hseq n).1)
  let boxAmb : Set (AmbVec A s₀) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact boxAmb := isCompact_univ_pi fun _ => isCompact_Icc
  have hin_box : ∀ n, rowToAmb (ySeq n) ∈ boxAmb :=
    fun n p _ => rowToAmb_mem_Icc (ySeq n) p
  obtain ⟨u_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hbox_comp.tendsto_subseq hin_box
  have hcoord : ∀ (i : I) (a : A s₀ i),
      Tendsto (fun m => (ySeq (φ m) i).pmf a) atTop (nhds (u_lim ⟨i, a⟩)) :=
    fun i a => (tendsto_pi_nhds.mp hφ_tend) ⟨i, a⟩
  let x : MixedRow A s₀ := fun i =>
    { pmf := fun a => u_lim ⟨i, a⟩
      nonneg := fun a => ge_of_tendsto (hcoord i a)
        (Eventually.of_forall fun m => (ySeq (φ m) i).nonneg a)
      sum_one := tendsto_nhds_unique (finset_tendsto_sum _ fun a _ => hcoord i a)
        (by simp [FinDist.sum_one]) }
  refine ⟨x, φ, hφ_mono, ⟨hD_mem, fun m => DSeq (φ m), fun m => δSeq (φ m),
    fun m => ySeq (φ m), fun m => hseq (φ m),
    hD_tend.comp hφ_mono.tendsto_atTop,
    hδ_tend.comp hφ_mono.tendsto_atTop, hcoord⟩, hcoord⟩

/-- Zero `lineDepart` implies `x` is safe, opponents play pure `bg_{-i}`, `x i` is supported on
`lineMenu`, and `IsController G s₀ x i`. -/
lemma isSafe_and_controller_of_lineDepart_eq_zero {G : Game A} {s₀ : S} {ℓ : I → ℝ}
    {x : MixedRow A s₀} {i : I} {bg : JointAction A s₀}
    (hbg : bg ∈ validLines G s₀ ℓ i) (hdep0 : lineDepart G s₀ x i bg = 0) :
    IsSafeProduct G s₀ x ∧
    (∀ j ≠ i, x j = by classical exact FinDist.pure (bg j)) ∧
    (∀ a, 0 < (x i).pmf a → a ∈ lineMenu G s₀ i bg) ∧
    IsController G s₀ x i := by
  classical
  unfold lineDepart at hdep0
  have hm_le := sub_nonneg.mpr (menuMass_le_one G s₀ x i bg)
  have hop_nn : ∀ j ∈ Finset.univ.erase i, 0 ≤ 1 - (x j).pmf (bg j) :=
    fun j _ => sub_nonneg.mpr
      ((Finset.single_le_sum (fun b _ => (x j).nonneg b) (Finset.mem_univ _)).trans
        (x j).sum_one.le)
  have hsum_op := Finset.sum_nonneg hop_nn
  have hm_eq1 : menuMass G s₀ x i bg = 1 := by linarith
  have hop_sum0 : ∑ j ∈ Finset.univ.erase i, (1 - (x j).pmf (bg j)) = 0 := by linarith
  have hop_pure : ∀ j ≠ i, x j = FinDist.pure (bg j) := fun j hji => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hop_nn).mp hop_sum0 j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact eq_pure_of_pmf_eq_one (x j) (by linarith)
  have hsupp_menu : ∀ a, 0 < (x i).pmf a → a ∈ lineMenu G s₀ i bg := by
    intro a ha_pos
    by_contra hanot
    have htot := (x i).sum_one
    have hle : menuMass G s₀ x i bg + (x i).pmf a ≤ 1 := by
      rw [← htot]
      unfold menuMass
      have hsub : insert a (lineMenu G s₀ i bg) ⊆ Finset.univ := Finset.subset_univ _
      have hp := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => (x i).nonneg b
      rw [Finset.sum_insert hanot] at hp
      linarith
    linarith
  have hsolo_eq : ∀ a : A s₀ i, soloRow x i a = soloRow (canonBg s₀ i bg) i a := fun a => by
    funext k; unfold soloRow canonBg
    by_cases hki : k = i
    · subst hki; simp
    · simp only [Function.update_of_ne hki]; exact hop_pure k hki
  have hx_safe : IsSafeProduct G s₀ x := by
    unfold IsSafeProduct
    rw [← expect_soloHazard_eq_hazard G s₀ x i]
    unfold FinDist.expect
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases ((x i).nonneg a).eq_or_lt with ha0 | hap
    · rw [← ha0, zero_mul]
    · have hm := (Finset.mem_filter.mp (hsupp_menu a hap)).2
      have hsh : soloHazard G s₀ x i a = soloHazard G s₀ (canonBg s₀ i bg) i a := by
        unfold soloHazard; rw [hsolo_eq a]
      rw [hsh, hm, mul_zero]
  have hcard2 := (Finset.mem_filter.mp hbg).2.2.1
  obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (lineMenu G s₀ i bg).card)
  have hci : IsController G s₀ x i := by
    refine ⟨a₁, a₂, hne12, ?_, ?_⟩
    · unfold soloHazard; rw [hsolo_eq a₁]; exact (Finset.mem_filter.mp ha₁).2
    · unfold soloHazard; rw [hsolo_eq a₂]; exact (Finset.mem_filter.mp ha₂).2
  exact ⟨hx_safe, hop_pure, hsupp_menu, hci⟩

/-- Continuity of multilinear expectations along a sequence `ySeq n → x`. -/
lemma tendsto_productD_expect_of_pmf {s₀ : S} {ySeq : ℕ → MixedRow A s₀} {x : MixedRow A s₀}
    (hy : ∀ i a, Tendsto (fun n => (ySeq n i).pmf a) atTop (nhds ((x i).pmf a)))
    (f : JointAction A s₀ → ℝ) :
    Tendsto (fun n => (FinDist.productD (ySeq n)).expect f) atTop
      (nhds ((FinDist.productD x).expect f)) := by
  unfold FinDist.expect FinDist.productD
  dsimp only
  exact finset_tendsto_sum _ fun b _ =>
    (finset_tendsto_prod _ fun i _ => hy i (b i)).mul tendsto_const_nhds

lemma tendsto_soloRow_pmf_of_pmf {s₀ : S} {ySeq : ℕ → MixedRow A s₀} {x : MixedRow A s₀}
    (hy : ∀ i a, Tendsto (fun n => (ySeq n i).pmf a) atTop (nhds ((x i).pmf a)))
    (i : I) (a : A s₀ i) :
    ∀ j b, Tendsto (fun n => (soloRow (ySeq n) i a j).pmf b) atTop
      (nhds ((soloRow x i a j).pmf b)) := by
  classical
  intro j b
  by_cases hji : j = i
  · subst hji; simp [soloRow]
  · simp only [soloRow, Function.update_of_ne hji]; exact hy j b

/-- Uniform bound on `|testScore|` and `errSq` along any `y : MixedRow A s₀`. -/
lemma abs_testScore_and_errSq_le (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (y : MixedRow A s₀) (i : I) :
    let M_t := 2 * G.payoffBound + 1
    let N_t := 1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)
    errSq G s₀ ℓ h y i ≤ N_t * M_t ^ 2 ∧
    ∀ a : A s₀ i, |testScore G s₀ ℓ h y i a| ≤ N_t * M_t ^ 2 := by
  intro M_t N_t
  have hB_nn := G.payoffBound_nonneg
  have hℓ_abs := (hl i).1
  have hz_abs : |ℓ i - h / 4| ≤ G.payoffBound + 1 := by
    rw [abs_le] at hℓ_abs ⊢
    exact ⟨by linarith, by linarith⟩
  have hlive_bnd : ∀ d : MixedRow A s₀, |liveMean G s₀ d i - (ℓ i - h / 4)| ≤ M_t := fun d => by
    have h1 := abs_liveMean_le_payoffBound G s₀ d i
    dsimp only [M_t]
    calc |liveMean G s₀ d i - (ℓ i - h / 4)|
        ≤ |liveMean G s₀ d i| + |ℓ i - h / 4| := abs_sub _ _
      _ ≤ G.payoffBound + (G.payoffBound + 1) := add_le_add h1 hz_abs
      _ = 2 * G.payoffBound + 1 := by ring
  have hsw_bnd : ∀ d : MixedRow A s₀,
      |(FinDist.productD d).expect
        (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4))| ≤ M_t := fun d => by
    refine (FinDist.productD d).abs_expect_le fun b => ?_
    dsimp only [M_t]
    calc |exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)|
        ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * (ℓ i - h / 4)| := abs_sub _ _
      _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * (G.payoffBound + 1) := by
          refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
          rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
          exact mul_le_mul_of_nonneg_left hz_abs (exitProb_nonneg G s₀ b)
      _ ≤ 1 * G.payoffBound + 1 * (G.payoffBound + 1) := add_le_add
          (mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) hB_nn)
          (mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) (by positivity))
      _ = 2 * G.payoffBound + 1 := by ring
  have hwl_le : liveTestWeight G s₀ ℓ h y i ≤ M_t := by
    unfold liveTestWeight liveTestMean
    exact max_le (by linarith [(abs_le.mp (hlive_bnd y)).1]) (by dsimp [M_t]; positivity)
  have hwsw_le : ∀ j c, swTestWeight G s₀ ℓ h y i j c ≤ M_t := fun j c => by
    unfold swTestWeight swTestMean
    split_ifs
    · dsimp [M_t]; positivity
    · exact max_le (by linarith [(abs_le.mp (hsw_bnd (soloRow y j c))).1])
        (by dsimp [M_t]; positivity)
  have herr : errSq G s₀ ℓ h y i ≤ N_t * M_t ^ 2 := by
    unfold errSq
    dsimp only [N_t]
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add (pow_le_pow_left₀ (le_max_right _ _) hwl_le 2)
      (Finset.sum_le_sum fun j _ => ?_)
    calc ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c ^ 2
        ≤ ∑ _c : A s₀ j, M_t ^ 2 := Finset.sum_le_sum fun c _ =>
            pow_le_pow_left₀ (by unfold swTestWeight; split_ifs <;>
              [exact le_rfl; exact le_max_right _ _]) (hwsw_le j c) 2
      _ = (Fintype.card (A s₀ j) : ℝ) * M_t ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨herr, fun a => ?_⟩
  unfold testScore
  dsimp only [N_t]
  rw [add_mul, one_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (le_max_right _ _), sq]
    exact mul_le_mul hwl_le (hlive_bnd (soloRow y i a)) (abs_nonneg _) (by dsimp [M_t]; positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    calc |∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c * swTestVal G s₀ ℓ h y i j c a|
        ≤ ∑ c : A s₀ j, |swTestWeight G s₀ ℓ h y i j c * swTestVal G s₀ ℓ h y i j c a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : A s₀ j, M_t ^ 2 := Finset.sum_le_sum fun c _ => by
          have hw_nn : 0 ≤ swTestWeight G s₀ ℓ h y i j c := by
            unfold swTestWeight; split_ifs <;> [exact le_rfl; exact le_max_right _ _]
          rw [abs_mul, abs_of_nonneg hw_nn, sq]
          exact mul_le_mul (hwsw_le j c) (hsw_bnd (soloRow (soloRow y i a) j c))
            (abs_nonneg _) (by dsimp [M_t]; positivity)
      _ = (Fintype.card (A s₀ j) : ℝ) * M_t ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Any positive-hazard limit `(D, x) ∈ Γ` is an ordinary auxiliary Nash equilibrium at `D`. -/
theorem auxNash_of_inLimitingGraph_of_pos_hazard
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    {x : MixedRow A s₀} (hlim : InLimitingGraph G s₀ ℓ h D x)
    (hq_pos : 0 < hazard G s₀ x) :
    AuxNash G s₀ x D := by
  obtain ⟨_, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ := hlim
  -- Every canonical line `(i, bg) ∈ validLines` has `0 < lineDepart G s₀ x i bg`
  -- (since `lineDepart = 0` would force `hazard G s₀ x = 0`)!
  have hdep_pos : ∀ (i : I) (bg : JointAction A s₀),
      bg ∈ validLines G s₀ ℓ i → 0 < lineDepart G s₀ x i bg := by
    intro i bg hbg
    refine lt_of_le_of_ne (lineDepart_nonneg G s₀ x i bg) fun h0 => ?_
    have hsafe := (isSafe_and_controller_of_lineDepart_eq_zero hbg h0.symm).1
    exact hq_pos.ne' hsafe
  -- Hence eventually for all `(i, bg) ∈ validLines`, `δSeq n ^ 2 ≤ lineDepart (ySeq n) i bg`,
  -- so `perturbedScore (ySeq n) i a = prelimScore (ySeq n) i a`!
  have hev_noline : ∀ (i : I) (bg : JointAction A s₀), bg ∈ validLines G s₀ ℓ i →
      ∀ᶠ n in atTop, ∀ a, singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i bg a = 0 := by
    intro i bg hbg
    have hdt : Tendsto (fun n => lineDepart G s₀ (ySeq n) i bg) atTop
        (nhds (lineDepart G s₀ x i bg)) := by
      unfold lineDepart menuMass
      exact (tendsto_const_nhds.sub (finset_tendsto_sum _ fun a _ => hy_t i a)).add
        (finset_tendsto_sum _ fun j _ => tendsto_const_nhds.sub (hy_t j (bg j)))
    have hδ2_t : Tendsto (fun n => δSeq n ^ 2) atTop (nhds 0) := by
      simpa using hδ_t.pow 2
    have hpos := hdep_pos i bg hbg
    filter_upwards [hdt.eventually (le_mem_nhds (half_lt_self hpos)),
      hδ2_t.eventually (ge_mem_nhds (half_pos hpos))] with n h1 h2 a
    have hlam0 : lineLambda G s₀ (δSeq n) (ySeq n) i bg = 0 := by
      unfold lineLambda
      have hsq_pos : 0 < δSeq n ^ 2 := sq_pos_of_pos (hseq n).2.1
      have hdiv : 1 ≤ lineDepart G s₀ (ySeq n) i bg / δSeq n ^ 2 :=
        (one_le_div hsq_pos).mpr (h2.trans h1)
      exact max_eq_right (by linarith)
    unfold singleLineCorr
    split_ifs <;> simp [hlam0]
  intro i
  -- Bound `soloScore G s₀ x i a (D i) ≤ expectedExitReward G s₀ x i - hazard G s₀ x * D i`:
  have hle_mean : ∀ a : A s₀ i,
      soloScore G s₀ x i a (D i) ≤ expectedExitReward G s₀ x i - hazard G s₀ x * D i := by
    intro a
    have hev_all : ∀ᶠ n in atTop,
        ∑ bg ∈ validLines G s₀ ℓ i, singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i bg a = 0 := by
      have hall : ∀ᶠ n in atTop, ∀ bg ∈ validLines G s₀ ℓ i,
          singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i bg a = 0 :=
        eventually_all_finset (validLines G s₀ ℓ i) fun bg hbg =>
          (hev_noline i bg hbg).mono fun n hn => hn a
      exact hall.mono fun n hn => Finset.sum_eq_zero hn
    -- `perturbedScore (ySeq n) i a → soloScore G s₀ x i a (D i)`
    have hsc_t : Tendsto (fun n => soloScore G s₀ (ySeq n) i a (DSeq n i)) atTop
        (nhds (soloScore G s₀ x i a (D i))) := by
      simp_rw [soloScore_eq_sub]
      have hrew := tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i a)
        (exitReward G s₀ i)
      have hhaz := tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i a)
        (exitProb G s₀)
      exact hrew.sub (hhaz.mul ((tendsto_pi_nhds.mp hD_t) i))
    let C_err := (1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * (2 * G.payoffBound + 1) ^ 2
    have htest_zero : Tendsto
        (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * testScore G s₀ ℓ h (ySeq n) i a)
        atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_ ?_
      · filter_upwards with n
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hseq n).2.1, abs_of_nonneg (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).1]
        calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * |testScore G s₀ ℓ h (ySeq n) i a|
            ≤ δSeq n * 1 * C_err := mul_le_mul
                (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).2 (hseq n).2.1.le)
                ((abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i).2 a)
                (abs_nonneg _) (mul_nonneg (hseq n).2.1.le zero_le_one)
          _ = δSeq n * C_err := by ring
      · simpa using hδ_t.mul_const C_err
    have hS_t : Tendsto (fun n => perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i a)
        atTop (nhds (soloScore G s₀ x i a (D i))) := by
      refine ((hsc_t.add htest_zero).congr' ?_) |> fun ht => by simpa using ht
      filter_upwards [hev_all] with n hn
      unfold perturbedScore prelimScore
      rw [hn, add_zero]
    -- RHS `max_b S (ySeq n) i b` tends to `expectedExitReward x i - hazard x * D i` by Eq. (6)!
    have hmax_t : Tendsto
        (fun n => Finset.univ.sup' Finset.univ_nonempty
          (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i))
        atTop (nhds (expectedExitReward G s₀ x i - hazard G s₀ x * D i)) := by
      have hrew : Tendsto (fun n => expectedExitReward G s₀ (ySeq n) i) atTop
          (nhds (expectedExitReward G s₀ x i)) :=
        tendsto_productD_expect_of_pmf hy_t (exitReward G s₀ i)
      have hhaz : Tendsto (fun n => hazard G s₀ (ySeq n)) atTop
          (nhds (hazard G s₀ x)) :=
        tendsto_productD_expect_of_pmf hy_t (exitProb G s₀)
      have herr_zero : Tendsto
          (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i)
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_
          (by simpa using hδ_t.mul_const C_err)
        filter_upwards with n
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg (hseq n).2.1.le (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).1)
          (errSq_nonneg G s₀ ℓ h (ySeq n) i))]
        calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * errSq G s₀ ℓ h (ySeq n) i
            ≤ δSeq n * 1 * C_err := mul_le_mul
                (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).2 (hseq n).2.1.le)
                (abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i).1
                (errSq_nonneg G s₀ ℓ h (ySeq n) i) (mul_nonneg (hseq n).2.1.le zero_le_one)
          _ = δSeq n * C_err := by ring
      have hdiff := (hrew.sub (hhaz.mul ((tendsto_pi_nhds.mp hD_t) i))).sub herr_zero
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards with n
      obtain ⟨h1, h2⟩ := root_max_perturbedScore_eq (hseq n).2.1 (hseq n).2.2.1 (hseq n).2.2.2 i
      exact (h1.trans h2).symm
    exact le_of_tendsto_of_tendsto hS_t hmax_t
      (Eventually.of_forall fun n => Finset.le_sup' _ (Finset.mem_univ a))
  -- Deduce `oneStepResp G s₀ x i (D i) = oneStepAux G s₀ x D i`:
  apply le_antisymm
  · rw [oneStepResp_eq_sup'_linear, oneStepAux_linear]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have h1 := hle_mean a
    rw [soloScore_eq_sub] at h1
    linarith
  · rw [oneStepResp_eq_sup'_linear, oneStepAux_linear]
    have hexp : expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * D i =
        (x i).expect (fun a => soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * D i) := by
      have h1 := expect_soloScore_eq G s₀ x i (D i)
      simp_rw [soloScore_eq_sub] at h1
      have h2 : (x i).expect (fun a =>
          soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * D i) =
          D i + (x i).expect (fun a =>
            soloExitReward G s₀ x i a - soloHazard G s₀ x i a * D i) := by
        have hcongr : (x i).expect (fun a =>
            soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * D i) =
            (x i).expect (fun a =>
              D i + (soloExitReward G s₀ x i a - soloHazard G s₀ x i a * D i)) :=
          FinDist.expect_congr _ fun a => by ring
        rw [hcongr, FinDist.expect_add, FinDist.expect_const]
      rw [h2, h1]
      ring
    rw [hexp]
    exact (x i).expect_le_const fun a => Finset.le_sup'
      (f := fun b => soloExitReward G s₀ x i b + (1 - soloHazard G s₀ x i b) * D i)
      (Finset.mem_univ a)

/-! ## 2. Safe Limit Owner Tie & Section 7.1 Binding-Floor Estimate (8) & Rate (9) -/

/-- At a safe limit `x` (`hazard G s₀ x = 0`), every action with `0 < soloHazard G s₀ x i a` is
eventually free of line corrections, giving `bestSoloReceiptLe G s₀ x i (D i)` and `= 0` whenever
`0 < (ySeq n i).pmf a` frequently! -/
lemma safe_limit_soloScore_le_and_owner_tie
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    {DSeq : ℕ → I → ℝ} {δSeq : ℕ → ℝ} {ySeq : ℕ → MixedRow A s₀} {x : MixedRow A s₀}
    (hseq : ∀ n, DSeq n ∈ priceBox G ℓ h ∧ 0 < δSeq n ∧ δSeq n < 1 / 2 ∧
      IsScoreRoot (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n)) (ySeq n))
    (hD_t : Tendsto DSeq atTop (nhds D))
    (hδ_t : Tendsto δSeq atTop (nhds 0))
    (hy_t : ∀ i a, Tendsto (fun n => (ySeq n i).pmf a) atTop (nhds ((x i).pmf a)))
    (hx_safe : IsSafeProduct G s₀ x) :
    (∀ i, bestSoloReceiptLe G s₀ x i (D i)) ∧
    (∀ (i : I) (a : A s₀ i), 0 < soloHazard G s₀ x i a →
      (∃ᶠ n in atTop, 0 < (ySeq n i).pmf a) →
      soloScore G s₀ x i a (D i) = 0) := by
  let C_err := (1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * (2 * G.payoffBound + 1) ^ 2
  -- First show `max_b S (ySeq n) i b → 0` for every player `i`!
  have hmax_zero : ∀ i : I, Tendsto
      (fun n => Finset.univ.sup' Finset.univ_nonempty
        (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i))
      atTop (nhds 0) := by
    intro i
    have hrew : Tendsto (fun n => expectedExitReward G s₀ (ySeq n) i) atTop
        (nhds (expectedExitReward G s₀ x i)) :=
      tendsto_productD_expect_of_pmf hy_t (exitReward G s₀ i)
    have hhaz : Tendsto (fun n => hazard G s₀ (ySeq n)) atTop
        (nhds (hazard G s₀ x)) :=
      tendsto_productD_expect_of_pmf hy_t (exitProb G s₀)
    have herr_zero : Tendsto
        (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i)
        atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_
        (by simpa using hδ_t.mul_const C_err)
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (hseq n).2.1.le (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).1)
        (errSq_nonneg G s₀ ℓ h (ySeq n) i))]
      calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * errSq G s₀ ℓ h (ySeq n) i
          ≤ δSeq n * 1 * C_err := mul_le_mul
              (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).2 (hseq n).2.1.le)
              (abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i).1
              (errSq_nonneg G s₀ ℓ h (ySeq n) i) (mul_nonneg (hseq n).2.1.le zero_le_one)
        _ = δSeq n * C_err := by ring
    have hlim0 : expectedExitReward G s₀ x i - hazard G s₀ x * D i - 0 = 0 := by
      rw [expectedExitReward_eq_zero_of_isSafeProduct hx_safe i, hx_safe]
      ring
    have hdiff := ((hrew.sub (hhaz.mul ((tendsto_pi_nhds.mp hD_t) i))).sub herr_zero)
    rw [hlim0] at hdiff
    refine hdiff.congr' ?_
    filter_upwards with n
    obtain ⟨h1, h2⟩ := root_max_perturbedScore_eq (hseq n).2.1 (hseq n).2.2.1 (hseq n).2.2.2 i
    exact (h1.trans h2).symm
  -- Whenever `0 < soloHazard G s₀ x i a`, `perturbedScore (ySeq n) i a → soloScore x i a (D i)`.
  have hS_tend : ∀ (i : I) (a : A s₀ i), 0 < soloHazard G s₀ x i a →
      Tendsto (fun n => perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i a)
        atTop (nhds (soloScore G s₀ x i a (D i))) := by
    intro i a hsh_pos
    have hev_bg : ∀ bg ∈ validLines G s₀ ℓ i,
        ∀ᶠ n in atTop, singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i bg a = 0 := by
      intro bg hbg
      by_cases ha_m : a ∈ lineMenu G s₀ i bg
      · -- If `lineDepart G s₀ x i bg = 0`, then `x_{-i} = bg_{-i}`, forcing `soloHazard x i a = 0`!
        have hdep_pos : 0 < lineDepart G s₀ x i bg := by
          refine lt_of_le_of_ne (lineDepart_nonneg G s₀ x i bg) fun h0 => ?_
          obtain ⟨_, hop_pure, _, _⟩ := isSafe_and_controller_of_lineDepart_eq_zero hbg h0.symm
          have hsr : soloRow x i a = soloRow (canonBg s₀ i bg) i a := by
            classical
            funext k; unfold soloRow canonBg
            by_cases hki : k = i
            · subst hki; simp
            · simp only [Function.update_of_ne hki]; exact hop_pure k hki
          have hm0 := (Finset.mem_filter.mp ha_m).2
          unfold soloHazard at hsh_pos hm0
          rw [hsr] at hsh_pos
          exact hsh_pos.ne' hm0
        have hdt : Tendsto (fun n => lineDepart G s₀ (ySeq n) i bg) atTop
            (nhds (lineDepart G s₀ x i bg)) := by
          unfold lineDepart menuMass
          exact (tendsto_const_nhds.sub (finset_tendsto_sum _ fun b _ => hy_t i b)).add
            (finset_tendsto_sum _ fun j _ => tendsto_const_nhds.sub (hy_t j (bg j)))
        have hδ2_t : Tendsto (fun n => δSeq n ^ 2) atTop (nhds 0) := by simpa using hδ_t.pow 2
        filter_upwards [hdt.eventually (le_mem_nhds (half_lt_self hdep_pos)),
          hδ2_t.eventually (ge_mem_nhds (half_pos hdep_pos))] with n h1 h2
        have hlam0 : lineLambda G s₀ (δSeq n) (ySeq n) i bg = 0 := by
          unfold lineLambda
          have hdiv : 1 ≤ lineDepart G s₀ (ySeq n) i bg / δSeq n ^ 2 :=
            (one_le_div (sq_pos_of_pos (hseq n).2.1)).mpr (h2.trans h1)
          exact max_eq_right (by linarith)
        unfold singleLineCorr
        by_cases ha_m : a ∈ lineMenu G s₀ i bg <;> simp [ha_m, hlam0]
      · exact Eventually.of_forall fun n => by unfold singleLineCorr; simp [ha_m]
    have hev_sum0 : ∀ᶠ n in atTop,
        ∑ bg ∈ validLines G s₀ ℓ i, singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i bg a = 0 :=
      (eventually_all_finset _ hev_bg).mono fun n hn => Finset.sum_eq_zero hn
    have hsc_t : Tendsto (fun n => soloScore G s₀ (ySeq n) i a (DSeq n i)) atTop
        (nhds (soloScore G s₀ x i a (D i))) := by
      simp_rw [soloScore_eq_sub]
      exact (tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i a)
        (exitReward G s₀ i)).sub
        ((tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i a)
          (exitProb G s₀)).mul ((tendsto_pi_nhds.mp hD_t) i))
    have htest_zero : Tendsto
        (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * testScore G s₀ ℓ h (ySeq n) i a)
        atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_
        (by simpa using hδ_t.mul_const C_err)
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hseq n).2.1,
        abs_of_nonneg (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).1]
      calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * |testScore G s₀ ℓ h (ySeq n) i a|
          ≤ δSeq n * 1 * C_err := mul_le_mul
              (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ (ySeq n)).2 (hseq n).2.1.le)
              ((abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i).2 a)
              (abs_nonneg _) (mul_nonneg (hseq n).2.1.le zero_le_one)
        _ = δSeq n * C_err := by ring
    refine (by simpa using hsc_t.add htest_zero : Tendsto _ atTop _).congr' ?_
    filter_upwards [hev_sum0] with n hn
    unfold perturbedScore prelimScore
    rw [hn, add_zero]
  refine ⟨fun i a hsh_pos => ?_, fun i a hsh_pos hfreq => ?_⟩
  · exact le_of_tendsto_of_tendsto (hS_tend i a hsh_pos) (hmax_zero i)
      (Eventually.of_forall fun n => Finset.le_sup' _ (Finset.mem_univ a))
  · apply le_antisymm
    · exact le_of_tendsto_of_tendsto (hS_tend i a hsh_pos) (hmax_zero i)
        (Eventually.of_forall fun n => Finset.le_sup' _ (Finset.mem_univ a))
    · -- Along `0 < (ySeq n i).pmf a`, `perturbedScore n i a = max_b S n i b`, so limits agree!
      by_contra! hlt
      have hneg : soloScore G s₀ x i a (D i) / 2 < 0 := by linarith
      have hhalf : soloScore G s₀ x i a (D i) < soloScore G s₀ x i a (D i) / 2 := by linarith
      have hev1 := (hS_tend i a hsh_pos).eventually (gt_mem_nhds hhalf)
      have hev2 := (hmax_zero i).eventually (lt_mem_nhds hneg)
      obtain ⟨n, hpos_n, hs_lt, hm_gt⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
      have heq := (isScoreRoot_max_eq_expect (hseq n).2.2.2 i).2 a hpos_n
      linarith

/-- Elementary finite-product linear-approximation bound: for `0 ≤ u_j ≤ 1`,
`0 ≤ (∏ j ∈ s, (1 - u_j)) - (1 - ∑ j ∈ s, u_j)` and
`|(∏ j ∈ s, (1 - u_j)) - (1 - ∑ j ∈ s, u_j)| ≤ (∑ j ∈ s, u_j) ^ 2`, and
`|1 - ∏ j ∈ s, (1 - u_j)| ≤ ∑ j ∈ s, u_j`. -/
lemma prod_one_sub_approx {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {u : ι → ℝ} (hu0 : ∀ j ∈ s, 0 ≤ u j) (hu1 : ∀ j ∈ s, u j ≤ 1) :
    (0 ≤ (∏ j ∈ s, (1 - u j)) - (1 - ∑ j ∈ s, u j)) ∧
    ((∏ j ∈ s, (1 - u j)) - (1 - ∑ j ∈ s, u j) ≤ (∑ j ∈ s, u j) ^ 2) ∧
    (0 ≤ 1 - ∏ j ∈ s, (1 - u j)) ∧
    (1 - ∏ j ∈ s, (1 - u j) ≤ ∑ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hu0_t : ∀ j ∈ t, 0 ≤ u j := fun j hj => hu0 j (Finset.mem_insert_of_mem hj)
    have hu1_t : ∀ j ∈ t, u j ≤ 1 := fun j hj => hu1 j (Finset.mem_insert_of_mem hj)
    obtain ⟨h1, h2, h3, h4⟩ := ih hu0_t hu1_t
    have ha0 := hu0 a (Finset.mem_insert_self a t)
    have ha1 := hu1 a (Finset.mem_insert_self a t)
    have hP_nn : 0 ≤ ∏ j ∈ t, (1 - u j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hu1_t j hj)
    have hP_le1 : ∏ j ∈ t, (1 - u j) ≤ 1 := by linarith
    have hS_nn : 0 ≤ ∑ j ∈ t, u j := Finset.sum_nonneg hu0_t
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    let P := ∏ j ∈ t, (1 - u j)
    let S_t := ∑ j ∈ t, u j
    change (0 ≤ (1 - u a) * P - (1 - (u a + S_t))) ∧
      ((1 - u a) * P - (1 - (u a + S_t)) ≤ (u a + S_t) ^ 2) ∧
      (0 ≤ 1 - (1 - u a) * P) ∧
      (1 - (1 - u a) * P ≤ u a + S_t)
    have hid : (1 - u a) * P - (1 - (u a + S_t)) =
        (1 - u a) * (P - (1 - S_t)) + u a * S_t := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) h1) (mul_nonneg ha0 hS_nn)
    · rw [hid]
      have hterm1 : (1 - u a) * (P - (1 - S_t)) ≤ S_t ^ 2 :=
        calc (1 - u a) * (P - (1 - S_t)) ≤ 1 * S_t ^ 2 :=
              mul_le_mul (by linarith) h2 h1 zero_le_one
          _ = S_t ^ 2 := one_mul _
      nlinarith [sq_nonneg (u a), mul_nonneg ha0 hS_nn]
    · nlinarith
    · have : 1 - (1 - u a) * P = (1 - P) + u a * P := by ring
      nlinarith

/-- Multilinear expansion over `Finset.univ.erase i` for opponent perturbation
`y'_j(c) = α_j * y_j(c) + β_{j, c}`. -/
lemma expect_opponent_perturbation {s₀ : S} (y y' : MixedRow A s₀) (i : I) (a : A s₀ i)
    (α : I → ℝ) (β : ∀ j : I, A s₀ j → ℝ)
    (hy' : ∀ j ≠ i, ∀ c : A s₀ j, (y' j).pmf c = α j * (y j).pmf c + β j c)
    (f : JointAction A s₀ → ℝ) :
    (FinDist.productD (soloRow y' i a)).expect f =
      ∑ T ∈ (Finset.univ.erase i).powerset,
        (∏ j ∈ (Finset.univ.erase i) \ T, α j) *
          ∑ b : JointAction A s₀,
            (soloRow y' i a i).pmf (b i) *
              (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
              (∏ j ∈ T, β j (b j)) * f b := by
  classical
  unfold FinDist.expect FinDist.productD
  dsimp only
  have hprod : ∀ b : JointAction A s₀,
      (∏ j : I, (soloRow y' i a j).pmf (b j)) * f b =
        ∑ T ∈ (Finset.univ.erase i).powerset,
          (∏ j ∈ (Finset.univ.erase i) \ T, α j) *
            ((soloRow y' i a i).pmf (b i) *
              (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
              (∏ j ∈ T, β j (b j)) * f b) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, (soloRow y' i a j).pmf (b j) =
        ∏ j ∈ Finset.univ.erase i, (β j (b j) + α j * (y j).pmf (b j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [soloRow, Function.update_of_ne hji]
      rw [hy' j hji (b j), add_comm]
    rw [hrest, Finset.prod_add]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum]

/-- Inactive-line step bound for `binding_floor_score_ge` (Cardozo §7.1, Subcase A). -/
private lemma binding_floor_inactive_step
    {G : Game A} {s₀ : S} {ℓ Dn : I → ℝ} {h δ u₀ : ℝ} {y : MixedRow A s₀} {i : I}
    (hh : 0 < h)
    (hlow_mm : ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → ∀ x' : MixedRow A s₀,
      ∃ a, 0 ≤ soloScore G s₀ x' i a (ℓ i - h / 4) +
        u * (soloLiveMean G s₀ x' i a - (ℓ i - h / 4)))
    (hz_abs : G.payoffBound + |ℓ i - h / 4| ≤ 2 * G.payoffBound + 2)
    (hf_z_le : ∀ b, |exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)| ≤
      2 * G.payoffBound + 2)
    (hDn_le : Dn i ≤ ℓ i - 3 * h / 8)
    (hδn_pos : 0 < δ) (hδn_half : δ < 1 / 2)
    (hδn_lt : δ < min (min (1 / 2) u₀ /
        ((1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * (2 * G.payoffBound + 2)))
      (min ((h / 16) /
        ((1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * (2 * G.payoffBound + 2) ^ 2))
        ((1 / 2) / (6 * (2 * G.payoffBound + 2) *
          (1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) ^ 2))))
    (hroot_n : IsScoreRoot (perturbedScore G s₀ ℓ Dn h δ y) y)
    (hex_act : ∀ bg ∈ validLines G s₀ ℓ i, δ ^ 2 ≤ lineDepart G s₀ y i bg) :
    (1 / 2) * (δ * chiCutoff G s₀ ℓ y) * errSq G s₀ ℓ h y i ≤
      expectedExitReward G s₀ y i - hazard G s₀ y * Dn i := by
  classical
  have hB_nn := G.payoffBound_nonneg
  let z_i : ℝ := ℓ i - h / 4
  let M_t : ℝ := 2 * G.payoffBound + 2
  have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
  let N_t : ℝ := 1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)
  have hNt_pos : 0 < N_t := by dsimp [N_t]; positivity
  let θ := δ * chiCutoff G s₀ ℓ y
  have hθ_nn : 0 ≤ θ := mul_nonneg hδn_pos.le (chiCutoff_mem_Icc G s₀ ℓ y).1
  have hθ_le_δ : θ ≤ δ := by
    calc θ ≤ δ * 1 := mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ y).2 hδn_pos.le
      _ = δ := mul_one δ
  let e_sq := errSq G s₀ ℓ h y i
  have he_nn : 0 ≤ e_sq := errSq_nonneg G s₀ ℓ h y i
  have hw_tot_le : liveTestWeight G s₀ ℓ h y i +
      (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤ N_t * Real.sqrt e_sq :=
    sum_testWeights_le_mul_sqrt_errSq G s₀ ℓ h y i
  have hw_tot_M : liveTestWeight G s₀ ℓ h y i +
      (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤ N_t * M_t := by
    have hwl_le : liveTestWeight G s₀ ℓ h y i ≤ M_t := by
      unfold liveTestWeight liveTestMean
      have h1 := abs_liveMean_le_payoffBound G s₀ y i
      have : |liveMean G s₀ y i - z_i| ≤ M_t :=
        (abs_sub _ _).trans ((add_le_add h1 le_rfl).trans hz_abs)
      dsimp only [z_i] at this
      exact max_le (by linarith [(abs_le.mp this).1]) hMt_pos.le
    have hwsw_le : ∀ j c, swTestWeight G s₀ ℓ h y i j c ≤ M_t := fun j c => by
      unfold swTestWeight swTestMean
      split_ifs
      · exact hMt_pos.le
      · have h1 := (FinDist.productD (soloRow y j c)).abs_expect_le hf_z_le
        exact max_le (by linarith [(abs_le.mp h1).1]) hMt_pos.le
    dsimp only [N_t]
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add hwl_le (Finset.sum_le_sum fun j _ => ?_)
    calc ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c
        ≤ ∑ _c : A s₀ j, M_t := Finset.sum_le_sum fun c _ => hwsw_le j c
      _ = (Fintype.card (A s₀ j) : ℝ) * M_t := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨hmax_eq1, hmax_eq2⟩ := root_max_perturbedScore_eq hδn_pos hδn_half hroot_n i
  have hS_prelim : ∀ a : A s₀ i,
      perturbedScore G s₀ ℓ Dn h δ y i a = prelimScore G s₀ ℓ Dn h δ y i a := by
    intro a
    unfold perturbedScore
    have h0 : ∑ bg ∈ validLines G s₀ ℓ i, singleLineCorr G s₀ ℓ δ y i bg a = 0 := by
      refine Finset.sum_eq_zero fun bg hbg => ?_
      have hlam0 : lineLambda G s₀ δ y i bg = 0 := by
        unfold lineLambda
        have hdiv : 1 ≤ lineDepart G s₀ y i bg / δ ^ 2 :=
          (one_le_div (sq_pos_of_pos hδn_pos)).mpr (hex_act bg hbg)
        exact max_eq_right (by linarith)
      unfold singleLineCorr
      by_cases ha_m : a ∈ lineMenu G s₀ i bg <;> simp [ha_m, hlam0]
    rw [h0, add_zero]
  let w_g := liveTestWeight G s₀ ℓ h y i
  let w_sw (j : I) (c : A s₀ j) := swTestWeight G s₀ ℓ h y i j c
  let W_j (j : I) : ℝ := ∑ c : A s₀ j, w_sw j c
  let W₀ : ℝ := ∑ j ∈ Finset.univ.erase i, W_j j
  have hW_j_nn : ∀ j, 0 ≤ W_j j := fun j => Finset.sum_nonneg fun c _ => by
    dsimp only [w_sw]; unfold swTestWeight; split_ifs <;> [exact le_rfl; exact le_max_right _ _]
  have hW₀_le_tot : w_g + W₀ ≤ N_t * Real.sqrt e_sq := by
    refine le_trans ?_ hw_tot_le
    refine add_le_add le_rfl ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun j _ _ => hW_j_nn j
  have hW₀_le_M : w_g + W₀ ≤ N_t * M_t := by
    refine le_trans ?_ hw_tot_M
    refine add_le_add le_rfl ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun j _ _ => hW_j_nn j
  have hθ_WM : θ * (N_t * M_t) ≤ min (1 / 2) u₀ := by
    have h1 : δ < min (1 / 2) u₀ / (N_t * M_t) := hδn_lt.trans_le (min_le_left _ _)
    have h2 : δ * (N_t * M_t) ≤ min (1 / 2) u₀ :=
      ((lt_div_iff₀ (mul_pos hNt_pos hMt_pos)).mp h1).le
    exact (mul_le_mul_of_nonneg_right hθ_le_δ (mul_nonneg hNt_pos.le hMt_pos.le)).trans h2
  have hθWj_le1 : ∀ j ≠ i, θ * W_j j ≤ 1 := fun j hji => by
    have hWj_le : W_j j ≤ w_g + W₀ := by
      have h1 : W_j j ≤ W₀ :=
        Finset.single_le_sum (fun k _ => hW_j_nn k)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hwg_nn : 0 ≤ w_g := le_max_right _ _
      linarith
    calc θ * W_j j ≤ θ * (N_t * M_t) :=
          mul_le_mul_of_nonneg_left (hWj_le.trans hW₀_le_M) hθ_nn
      _ ≤ 1 / 2 := hθ_WM.trans (min_le_left _ _)
      _ ≤ 1 := by norm_num
  have hθwg_le_u₀ : θ * w_g ≤ u₀ := by
    have hwg_le : w_g ≤ N_t * M_t := by
      have hW₀_nn : 0 ≤ W₀ := Finset.sum_nonneg fun k _ => hW_j_nn k
      linarith
    exact (mul_le_mul_of_nonneg_left hwg_le hθ_nn).trans (hθ_WM.trans (min_le_right _ _))
  have hex_y' : ∃ y' : MixedRow A s₀,
      ∀ j ≠ i, ∀ c : A s₀ j,
        (y' j).pmf c = (1 - θ * W_j j) * (y j).pmf c + θ * w_sw j c := by
    refine ⟨fun j => if hji : j = i then y j else
      { pmf := fun c => (1 - θ * W_j j) * (y j).pmf c + θ * w_sw j c
        nonneg := fun c => add_nonneg
          (mul_nonneg (sub_nonneg.mpr (hθWj_le1 j hji)) ((y j).nonneg c))
          (mul_nonneg hθ_nn (by
            dsimp only [w_sw]; unfold swTestWeight
            simp only [hji, ↓reduceIte]; exact le_max_right _ _))
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (y j).sum_one]
          dsimp only [W_j]
          ring }, fun j hji c => by simp [hji]⟩
  obtain ⟨y', hy'_ne⟩ := hex_y'
  obtain ⟨a, ha_mm⟩ := hlow_mm (θ * w_g)
    (mul_nonneg hθ_nn (le_max_right _ _)) hθwg_le_u₀ y'
  let f_z (b : JointAction A s₀) : ℝ := exitReward G s₀ i b - exitProb G s₀ b * z_i
  have hexp_y' := expect_opponent_perturbation y y' i a
    (fun j => 1 - θ * W_j j) (fun j c => θ * w_sw j c) hy'_ne f_z
  let termT (T : Finset I) : ℝ :=
    (∏ j ∈ (Finset.univ.erase i) \ T, (1 - θ * W_j j)) *
      ∑ b : JointAction A s₀,
        (soloRow y' i a i).pmf (b i) *
          (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
          (∏ j ∈ T, (θ * w_sw j (b j))) * f_z b
  have hpow_split : ∑ T ∈ (Finset.univ.erase i).powerset, termT T =
      termT ∅ +
      (∑ j ∈ Finset.univ.erase i, termT {j}) +
      (∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), termT T) := by
    have hp_eq : (Finset.univ.erase i).powerset =
        ({∅} : Finset (Finset I)) ∪
        (((Finset.univ.erase i).image fun j => ({j} : Finset I)) ∪
         ((Finset.univ.erase i).powerset.filter fun T => 2 ≤ T.card)) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hsub
        rcases Nat.lt_trichotomy T.card 1 with h0 | h1 | h2
        · exact Or.inl (Finset.card_eq_zero.mp (by omega))
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          exact Or.inr (Or.inl ⟨j, Finset.singleton_subset_iff.mp hsub, rfl⟩)
        · exact Or.inr (Or.inr ⟨hsub, h2⟩)
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨hsub, _⟩)
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr hj
        · exact hsub
    conv_lhs => rw [hp_eq]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, not_or]
      refine ⟨?_, by simp⟩
      rintro ⟨j, _, heq⟩
      exact Finset.singleton_ne_empty j heq)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
      have := (Finset.mem_filter.mp h2).2
      simp at this)]
    rw [Finset.sum_singleton,
      Finset.sum_image fun j₁ _ j₂ _ h => Finset.singleton_injective h]
    ring
  have hterm_emp : termT ∅ =
      (∏ j ∈ Finset.univ.erase i, (1 - θ * W_j j)) * soloScore G s₀ y i a z_i := by
    dsimp only [termT]
    rw [Finset.sdiff_empty]
    congr 1
    unfold soloScore FinDist.expect FinDist.productD
    dsimp only
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_empty, mul_one]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_eq : (soloRow y i a i).pmf (b i) = (soloRow y' i a i).pmf (b i) := by
      simp [soloRow]
    have hrest_eq : ∏ j ∈ Finset.univ.erase i, (soloRow y i a j).pmf (b j) =
        ∏ j ∈ Finset.univ.erase i, (y j).pmf (b j) :=
      Finset.prod_congr rfl fun j hj => by
        simp [soloRow, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hi_eq, hrest_eq]
  have hterm_sing : ∀ j ∈ Finset.univ.erase i,
      termT {j} =
        (∏ k ∈ (Finset.univ.erase i).erase j, (1 - θ * W_j k)) *
          (θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp only [termT]
    have hsdiff : (Finset.univ.erase i) \ {j} = (Finset.univ.erase i).erase j :=
      Finset.sdiff_singleton_eq_erase j _
    rw [hsdiff]
    congr 1
    rw [Finset.mul_sum]
    have hpart_c : ∑ b : JointAction A s₀,
        (soloRow y' i a i).pmf (b i) *
          (∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (b k)) *
          (∏ k ∈ ({j} : Finset I), (θ * w_sw k (b k))) * f_z b =
        ∑ c : A s₀ j, ∑ b ∈ Finset.univ.filter (fun b : JointAction A s₀ => b j = c),
          (soloRow y' i a i).pmf (b i) *
            (∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (b k)) *
            (θ * w_sw j c) * f_z b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : JointAction A s₀ => b j)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.prod_singleton, (Finset.mem_filter.mp hb).2]
    rw [hpart_c]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold swTestVal FinDist.expect FinDist.productD
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsub : ∑ b ∈ Finset.univ.filter (fun b : JointAction A s₀ => b j = c),
        θ * (w_sw j c * ((∏ k : I, (soloRow (soloRow y i a) j c k).pmf (b k)) *
          (exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)))) =
        ∑ b : JointAction A s₀,
          θ * (w_sw j c * ((∏ k : I, (soloRow (soloRow y i a) j c k).pmf (b k)) *
            (exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)))) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnot => ?_
      have hne : b j ≠ c := fun h => hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      have h0 : (∏ k : I, (soloRow (soloRow y i a) j c k).pmf (b k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [soloRow, FinDist.pure, Ne.symm hne])
      rw [h0, zero_mul, mul_zero, mul_zero]
    rw [← hsub]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbc : b j = c := (Finset.mem_filter.mp hb).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
    have hi_eq : (soloRow (soloRow y i a) j c i).pmf (b i) =
        (soloRow y' i a i).pmf (b i) := by
      simp [soloRow, Function.update_of_ne hji.symm]
    have hj_eq : (soloRow (soloRow y i a) j c j).pmf (b j) = 1 := by
      rw [hbc]; simp [soloRow, FinDist.pure]
    have hrest_eq : ∏ k ∈ (Finset.univ.erase i).erase j,
        (soloRow (soloRow y i a) j c k).pmf (b k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (b k) :=
      Finset.prod_congr rfl fun k hk => by
        obtain ⟨hkj, hk_er⟩ := Finset.mem_erase.mp hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
        simp [soloRow, Function.update_of_ne hkj, Function.update_of_ne hki]
    rw [hi_eq, hj_eq, hrest_eq]
    dsimp only [f_z, z_i]
    ring
  have hu0_er : ∀ j ∈ Finset.univ.erase i, 0 ≤ θ * W_j j :=
    fun j _ => mul_nonneg hθ_nn (hW_j_nn j)
  have hu1_er : ∀ j ∈ Finset.univ.erase i, θ * W_j j ≤ 1 :=
    fun j hj => hθWj_le1 j (Finset.mem_erase.mp hj).1
  have hsum_θW : ∑ j ∈ Finset.univ.erase i, θ * W_j j = θ * W₀ :=
    (Finset.mul_sum _ _ _).symm
  have happr_all := prod_one_sub_approx (Finset.univ.erase i) hu0_er hu1_er
  rw [hsum_θW] at happr_all
  have hsc_y_abs : |soloScore G s₀ y i a z_i| ≤ M_t :=
    (FinDist.productD _).abs_expect_le hf_z_le
  have herr_emp : |termT ∅ - (1 - θ * W₀) * soloScore G s₀ y i a z_i| ≤
      M_t * θ ^ 2 * W₀ ^ 2 := by
    rw [hterm_emp, ← sub_mul, abs_mul, abs_of_nonneg happr_all.1]
    calc ((∏ j ∈ Finset.univ.erase i, (1 - θ * W_j j)) - (1 - θ * W₀)) *
            |soloScore G s₀ y i a z_i|
        ≤ (θ * W₀) ^ 2 * M_t :=
          mul_le_mul happr_all.2.1 hsc_y_abs (abs_nonneg _) (sq_nonneg _)
      _ = M_t * θ ^ 2 * W₀ ^ 2 := by ring
  have herr_sing : |(∑ j ∈ Finset.univ.erase i, termT {j}) -
      θ * ∑ j : I, ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a| ≤
      M_t * θ ^ 2 * W₀ ^ 2 := by
    have hi_sw0 : ∑ c : A s₀ i, w_sw i c * swTestVal G s₀ ℓ h y i i c a = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp only [w_sw]; unfold swTestWeight; simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi_sw0, zero_add,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ j ∈ Finset.univ.erase i,
        |termT {j} - θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a| ≤
          M_t * θ ^ 2 * W₀ * W_j j := by
      intro j hj
      rw [hterm_sing j hj]
      have heq_s : (∏ k ∈ (Finset.univ.erase i).erase j, (1 - θ * W_j k)) *
          (θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a) -
          θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a =
          -(1 - ∏ k ∈ (Finset.univ.erase i).erase j, (1 - θ * W_j k)) *
            (θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a) := by ring
      have happr_j := prod_one_sub_approx ((Finset.univ.erase i).erase j)
        (fun k hk => hu0_er k (Finset.mem_erase.mp hk).2)
        (fun k hk => hu1_er k (Finset.mem_erase.mp hk).2)
      have hsum_sub : ∑ k ∈ (Finset.univ.erase i).erase j, θ * W_j k ≤ θ * W₀ := by
        rw [← hsum_θW]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
          fun k hk _ => hu0_er k hk
      have hsw_c_abs : |∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a| ≤
          M_t * W_j j := by
        dsimp only [W_j]
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        have hw_nn : 0 ≤ w_sw j c := by
          dsimp only [w_sw]; unfold swTestWeight
          split_ifs <;> [exact le_rfl; exact le_max_right _ _]
        rw [abs_mul, abs_of_nonneg hw_nn, mul_comm M_t]
        exact mul_le_mul_of_nonneg_left ((FinDist.productD _).abs_expect_le hf_z_le) hw_nn
      rw [heq_s, abs_mul, abs_neg, abs_of_nonneg happr_j.2.2.1, abs_mul, abs_of_nonneg hθ_nn]
      calc (1 - ∏ k ∈ (Finset.univ.erase i).erase j, (1 - θ * W_j k)) *
              (θ * |∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a|)
          ≤ (θ * W₀) * (θ * (M_t * W_j j)) :=
            mul_le_mul (happr_j.2.2.2.trans hsum_sub)
              (mul_le_mul_of_nonneg_left hsw_c_abs hθ_nn)
              (mul_nonneg hθ_nn (abs_nonneg _))
              (mul_nonneg hθ_nn (Finset.sum_nonneg fun k _ => hW_j_nn k))
        _ = M_t * θ ^ 2 * W₀ * W_j j := by ring
    calc ∑ j ∈ Finset.univ.erase i,
            |termT {j} - θ * ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a|
        ≤ ∑ j ∈ Finset.univ.erase i, M_t * θ ^ 2 * W₀ * W_j j := Finset.sum_le_sum hper
      _ = M_t * θ ^ 2 * W₀ * ∑ j ∈ Finset.univ.erase i, W_j j := (Finset.mul_sum _ _ _).symm
      _ = M_t * θ ^ 2 * W₀ ^ 2 := by dsimp only [W₀]; ring
  have herr_ge2 : |∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), termT T| ≤
      2 * M_t * θ ^ 2 * W₀ ^ 2 := by
    let wtT (T : Finset I) : ℝ :=
      (∏ j ∈ (Finset.univ.erase i) \ T, (1 - θ * W_j j)) *
        (∏ j ∈ T, (θ * W_j j))
    have htermT_le : ∀ T ∈ (Finset.univ.erase i).powerset, |termT T| ≤ M_t * wtT T := by
      intro T hT
      have hT_sub : T ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hT
      dsimp only [termT, wtT]
      have h1_nn : 0 ≤ ∏ j ∈ (Finset.univ.erase i) \ T, (1 - θ * W_j j) :=
        Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hu1_er j (Finset.mem_sdiff.mp hj).1)
      rw [abs_mul, abs_of_nonneg h1_nn]
      have hsum_b : ∑ b : JointAction A s₀,
          (soloRow y' i a i).pmf (b i) *
            (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
            (∏ j ∈ T, (θ * w_sw j (b j))) =
          ∏ j ∈ T, (θ * W_j j) := by
        have hpart_I : ({i} : Finset I) ∪ (((Finset.univ.erase i) \ T) ∪ T) = Finset.univ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hki : k = i
          · exact ⟨fun _ => trivial, fun _ => Or.inl hki⟩
          · by_cases hkT : k ∈ T
            · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr hkT)⟩
            · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ⟨hki, hkT⟩)⟩
        let g_coord : ∀ k : I, A s₀ k → ℝ := fun k b_k =>
          if hki : k = i then (soloRow y' i a k).pmf b_k
          else if k ∈ T then θ * w_sw k b_k
          else (y k).pmf b_k
        have hprod_g : ∀ b : JointAction A s₀,
            (∏ k : I, g_coord k (b k)) =
              (soloRow y' i a i).pmf (b i) *
                (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
                (∏ j ∈ T, (θ * w_sw j (b j))) := by
          intro b
          conv_lhs => rw [← hpart_I]
          rw [Finset.prod_union (by
            rw [Finset.disjoint_singleton_left]
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or]
            exact ⟨fun h => h.1.1 rfl, fun hiT => (Finset.mem_erase.mp (hT_sub hiT)).1 rfl⟩)]
          rw [Finset.prod_union Finset.sdiff_disjoint, Finset.prod_singleton]
          have hg_i : g_coord i (b i) = (soloRow y' i a i).pmf (b i) := by simp [g_coord]
          have hg_notT : ∏ j ∈ (Finset.univ.erase i) \ T, g_coord j (b j) =
              ∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j) :=
            Finset.prod_congr rfl fun j hj => by
              obtain ⟨hj_er, hj_notT⟩ := Finset.mem_sdiff.mp hj
              simp [g_coord, (Finset.mem_erase.mp hj_er).1, hj_notT]
          have hg_T : ∏ j ∈ T, g_coord j (b j) = ∏ j ∈ T, (θ * w_sw j (b j)) :=
            Finset.prod_congr rfl fun j hj => by
              have hji : j ≠ i := (Finset.mem_erase.mp (hT_sub hj)).1
              simp [g_coord, hji, hj]
          rw [hg_i, hg_notT, hg_T, mul_assoc]
        simp_rw [← hprod_g]
        rw [← Fintype.prod_sum]
        conv_lhs => rw [← hpart_I]
        rw [Finset.prod_union (by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or]
          exact ⟨fun h => h.1.1 rfl, fun hiT => (Finset.mem_erase.mp (hT_sub hiT)).1 rfl⟩)]
        rw [Finset.prod_union Finset.sdiff_disjoint, Finset.prod_singleton]
        have hsi : ∑ c : A s₀ i, g_coord i c = 1 := by
          have : (fun c => g_coord i c) = (soloRow y' i a i).pmf := funext fun c => by
            simp [g_coord]
          rw [this, (soloRow y' i a i).sum_one]
        have hs_notT : ∏ j ∈ (Finset.univ.erase i) \ T, (∑ c : A s₀ j, g_coord j c) = 1 :=
          Finset.prod_eq_one fun j hj => by
            obtain ⟨hj_er, hj_notT⟩ := Finset.mem_sdiff.mp hj
            have : (fun c => g_coord j c) = (y j).pmf := funext fun c => by
              simp [g_coord, (Finset.mem_erase.mp hj_er).1, hj_notT]
            rw [this, (y j).sum_one]
        have hs_T : ∏ j ∈ T, (∑ c : A s₀ j, g_coord j c) = ∏ j ∈ T, (θ * W_j j) :=
          Finset.prod_congr rfl fun j hj => by
            have hji : j ≠ i := (Finset.mem_erase.mp (hT_sub hj)).1
            have : (fun c => g_coord j c) = fun c => θ * w_sw j c := funext fun c => by
              simp [g_coord, hji, hj]
            rw [this, ← Finset.mul_sum]
        rw [hsi, hs_notT, hs_T, one_mul, one_mul]
      have habs_b : |∑ b : JointAction A s₀,
          (soloRow y' i a i).pmf (b i) *
            (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
            (∏ j ∈ T, (θ * w_sw j (b j))) * f_z b| ≤ M_t * ∏ j ∈ T, (θ * W_j j) := by
        rw [← hsum_b, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        have hwt_b_nn : 0 ≤ (soloRow y' i a i).pmf (b i) *
            (∏ j ∈ (Finset.univ.erase i) \ T, (y j).pmf (b j)) *
            (∏ j ∈ T, (θ * w_sw j (b j))) :=
          mul_nonneg (mul_nonneg ((soloRow y' i a i).nonneg _)
            (Finset.prod_nonneg fun j _ => (y j).nonneg _))
            (Finset.prod_nonneg fun j _ => mul_nonneg hθ_nn (by
              dsimp only [w_sw]; unfold swTestWeight
              split_ifs <;> [exact le_rfl; exact le_max_right _ _]))
        rw [abs_mul, abs_of_nonneg hwt_b_nn, mul_comm M_t]
        exact mul_le_mul_of_nonneg_left (hf_z_le b) hwt_b_nn
      calc (∏ j ∈ (Finset.univ.erase i) \ T, (1 - θ * W_j j)) * _
          ≤ (∏ j ∈ (Finset.univ.erase i) \ T, (1 - θ * W_j j)) *
              (M_t * ∏ j ∈ T, (θ * W_j j)) :=
            mul_le_mul_of_nonneg_left habs_b h1_nn
        _ = M_t * wtT T := by dsimp [wtT]; ring
    have hwt_sum1 : ∑ T ∈ (Finset.univ.erase i).powerset, wtT T = 1 := by
      have h1 := Finset.prod_add (fun j => θ * W_j j) (fun j => 1 - θ * W_j j)
        (Finset.univ.erase i)
      have h2 : ∏ j ∈ Finset.univ.erase i, (θ * W_j j + (1 - θ * W_j j)) = 1 :=
        Finset.prod_eq_one fun _ _ => by ring
      rw [← h2, h1]
      exact Finset.sum_congr rfl fun T _ => mul_comm _ _
    have hwt_split : ∑ T ∈ (Finset.univ.erase i).powerset, wtT T =
        wtT ∅ + (∑ j ∈ Finset.univ.erase i, wtT {j}) +
        ∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), wtT T := by
      have hp_eq : (Finset.univ.erase i).powerset =
          ({∅} : Finset (Finset I)) ∪
          (((Finset.univ.erase i).image fun j => ({j} : Finset I)) ∪
           ((Finset.univ.erase i).powerset.filter fun T => 2 ≤ T.card)) := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hsub
          rcases Nat.lt_trichotomy T.card 1 with h0 | h1 | h2
          · exact Or.inl (Finset.card_eq_zero.mp (by omega))
          · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr (Or.inl ⟨j, Finset.singleton_subset_iff.mp hsub, rfl⟩)
          · exact Or.inr (Or.inr ⟨hsub, h2⟩)
        · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨hsub, _⟩)
          · exact Finset.empty_subset _
          · exact Finset.singleton_subset_iff.mpr hj
          · exact hsub
      conv_lhs => rw [hp_eq]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, not_or]
        refine ⟨?_, by simp⟩
        rintro ⟨j, _, heq⟩; exact Finset.singleton_ne_empty j heq)]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; rintro _ h1 h2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp h2).2; simp at this)]
      rw [Finset.sum_singleton,
        Finset.sum_image fun _ _ _ _ h => Finset.singleton_injective h]
      ring
    have hwt_emp_ge : 1 - θ * W₀ ≤ wtT ∅ := by
      dsimp only [wtT]; rw [Finset.sdiff_empty, Finset.prod_empty, mul_one]
      linarith [happr_all.1]
    have hwt_sing_ge : (1 - θ * W₀) * (θ * W₀) ≤ ∑ j ∈ Finset.univ.erase i, wtT {j} := by
      have hP_ge : 1 - θ * W₀ ≤ ∏ k ∈ Finset.univ.erase i, (1 - θ * W_j k) := by
        linarith [happr_all.1]
      have hper_w : ∀ j ∈ Finset.univ.erase i,
          (1 - θ * W₀) * (θ * W_j j) ≤ wtT {j} := by
        intro j hj
        dsimp only [wtT]
        rw [Finset.sdiff_singleton_eq_erase, Finset.prod_singleton]
        refine mul_le_mul_of_nonneg_right (hP_ge.trans ?_) (hu0_er j hj)
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
        exact mul_le_of_le_one_left
          (Finset.prod_nonneg fun k hk => sub_nonneg.mpr (hu1_er k (Finset.mem_erase.mp hk).2))
          (by linarith [hu0_er j hj])
      calc (1 - θ * W₀) * (θ * W₀)
          = ∑ j ∈ Finset.univ.erase i, (1 - θ * W₀) * (θ * W_j j) := by
              dsimp only [W₀]; rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.univ.erase i, wtT {j} := Finset.sum_le_sum hper_w
    have hwt_ge2_le : ∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), wtT T ≤
        θ ^ 2 * W₀ ^ 2 := by
      linarith [hwt_sum1, hwt_split]
    calc |∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), termT T|
        ≤ ∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), M_t * wtT T :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT =>
            htermT_le T (Finset.mem_filter.mp hT).1)
      _ = M_t * ∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), wtT T :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M_t * (θ ^ 2 * W₀ ^ 2) := mul_le_mul_of_nonneg_left hwt_ge2_le hMt_pos.le
      _ ≤ 2 * M_t * θ ^ 2 * W₀ ^ 2 := by
          have hq_nn : 0 ≤ M_t * (θ ^ 2 * W₀ ^ 2) :=
            mul_nonneg hMt_pos.le (mul_nonneg (sq_nonneg θ) (sq_nonneg W₀))
          linarith only [hq_nn]
  have herr_live : |(θ * w_g) * (soloLiveMean G s₀ y' i a - z_i) -
      (θ * w_g) * liveTestVal G s₀ ℓ h y i a| ≤ 2 * M_t * θ ^ 2 * w_g * W₀ := by
    unfold liveTestVal
    have hθwg_nn : 0 ≤ θ * w_g := mul_nonneg hθ_nn (le_max_right _ _)
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hθwg_nn]
    have hdiff := abs_productD_expect_sub_le (soloRow y i a) (soloRow y' i a) hB_nn
      (fun b => G.abs_payoff_le_payoffBound i s₀ b)
    change |soloLiveMean G s₀ y' i a - soloLiveMean G s₀ y i a| ≤ _ at hdiff
    have hL1 : ∑ j : I, ∑ c : A s₀ j,
        |(soloRow y' i a j).pmf c - (soloRow y i a j).pmf c| ≤ 2 * θ * W₀ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hi0 : ∑ c : A s₀ i, |(soloRow y' i a i).pmf c - (soloRow y i a i).pmf c| = 0 := by
        simp [soloRow]
      rw [hi0, zero_add]
      have hper_j : ∀ j ∈ Finset.univ.erase i,
          ∑ c : A s₀ j, |(soloRow y' i a j).pmf c - (soloRow y i a j).pmf c| ≤
            2 * θ * W_j j := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        calc ∑ c : A s₀ j, |(soloRow y' i a j).pmf c - (soloRow y i a j).pmf c|
            = ∑ c : A s₀ j, |-(θ * W_j j) * (y j).pmf c + θ * w_sw j c| := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [soloRow, Function.update_of_ne hji, hy'_ne j hji c]
              congr 1; ring
          _ ≤ ∑ c : A s₀ j, ((θ * W_j j) * (y j).pmf c + θ * w_sw j c) :=
              Finset.sum_le_sum fun c _ => (abs_add_le _ _).trans (by
                have hsw_nn : 0 ≤ θ * w_sw j c := mul_nonneg hθ_nn (by
                  dsimp only [w_sw]; unfold swTestWeight
                  simp only [hji, ↓reduceIte]; exact le_max_right _ _)
                rw [abs_mul, abs_neg, abs_of_nonneg (hu0_er j hj),
                  abs_of_nonneg ((y j).nonneg c), abs_of_nonneg hsw_nn])
          _ = 2 * θ * W_j j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (y j).sum_one]
              dsimp only [W_j]; ring
      calc ∑ j ∈ Finset.univ.erase i, _ ≤ ∑ j ∈ Finset.univ.erase i, 2 * θ * W_j j :=
            Finset.sum_le_sum hper_j
        _ = 2 * θ * W₀ := by dsimp only [W₀]; rw [Finset.mul_sum]
    have hBM : G.payoffBound ≤ M_t := by dsimp only [M_t]; linarith only [hB_nn]
    calc (θ * w_g) * |soloLiveMean G s₀ y' i a - soloLiveMean G s₀ y i a|
        ≤ (θ * w_g) * (M_t * (2 * θ * W₀)) :=
          mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul hBM hL1
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hMt_pos.le))
            hθwg_nn
      _ = 2 * M_t * θ ^ 2 * w_g * W₀ := by ring
  have hcomb1 : -6 * M_t * θ ^ 2 * (w_g + W₀) ^ 2 ≤
      (1 - θ * W₀) * soloScore G s₀ y i a z_i + θ * testScore G s₀ ℓ h y i a := by
    have hexp_eq : soloScore G s₀ y' i a z_i =
        termT ∅ + (∑ j ∈ Finset.univ.erase i, termT {j}) +
        ∑ T ∈ (Finset.univ.erase i).powerset.filter (fun T => 2 ≤ T.card), termT T := by
      unfold soloScore
      dsimp only [f_z, termT] at hexp_y' hpow_split ⊢
      exact hexp_y'.trans hpow_split
    have htest_def : θ * testScore G s₀ ℓ h y i a =
        (θ * w_g) * liveTestVal G s₀ ℓ h y i a +
          θ * ∑ j : I, ∑ c : A s₀ j, w_sw j c * swTestVal G s₀ ℓ h y i j c a := by
      unfold testScore; ring
    have hwg_nn : 0 ≤ w_g := le_max_right _ _
    have hW₀_nn : 0 ≤ W₀ := Finset.sum_nonneg fun k _ => hW_j_nn k
    have hsq_le : 4 * M_t * θ ^ 2 * W₀ ^ 2 + 2 * M_t * θ ^ 2 * w_g * W₀ ≤
        6 * M_t * θ ^ 2 * (w_g + W₀) ^ 2 := by
      have hdiff_nn : 0 ≤ M_t * θ ^ 2 * (6 * w_g ^ 2 + 10 * w_g * W₀ + 2 * W₀ ^ 2) :=
        mul_nonneg (mul_nonneg hMt_pos.le (sq_nonneg θ))
          (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg w_g))
            (mul_nonneg (mul_nonneg (by norm_num) hwg_nn) hW₀_nn))
            (mul_nonneg (by norm_num) (sq_nonneg W₀)))
      have hring : 6 * M_t * θ ^ 2 * (w_g + W₀) ^ 2 -
          (4 * M_t * θ ^ 2 * W₀ ^ 2 + 2 * M_t * θ ^ 2 * w_g * W₀) =
          M_t * θ ^ 2 * (6 * w_g ^ 2 + 10 * w_g * W₀ + 2 * W₀ ^ 2) := by ring
      linarith only [hdiff_nn, hring]
    have he1 := (abs_le.mp herr_emp).2
    have he2 := (abs_le.mp herr_sing).2
    have he3 := (abs_le.mp herr_ge2).2
    have he4 := (abs_le.mp herr_live).2
    have ha_mm' : 0 ≤ soloScore G s₀ y' i a z_i + θ * w_g * (soloLiveMean G s₀ y' i a - z_i) :=
      ha_mm
    linarith only [he1, he2, he3, he4, hsq_le, ha_mm', hexp_eq, htest_def]
  have hscore_shift : (1 - θ * W₀) * soloScore G s₀ y i a z_i ≤
      soloScore G s₀ y i a (Dn i) := by
    have hid : soloScore G s₀ y i a (Dn i) - (1 - θ * W₀) * soloScore G s₀ y i a z_i =
        soloHazard G s₀ y i a * (z_i - Dn i) +
          (θ * W₀) * soloScore G s₀ y i a z_i := by
      rw [soloScore_eq_sub, soloScore_eq_sub]
      ring
    have hrew_abs : |soloScore G s₀ y i a z_i| ≤ soloHazard G s₀ y i a * M_t := by
      rw [soloScore_eq_sub]
      calc |soloExitReward G s₀ y i a - soloHazard G s₀ y i a * z_i|
          ≤ |soloExitReward G s₀ y i a| + |soloHazard G s₀ y i a * z_i| := abs_sub _ _
        _ ≤ soloHazard G s₀ y i a * G.payoffBound + soloHazard G s₀ y i a * |z_i| := by
            refine add_le_add
              (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow y i a) i) ?_
            rw [abs_mul, abs_of_nonneg (soloHazard_nonneg G s₀ y i a)]
        _ = soloHazard G s₀ y i a * (G.payoffBound + |z_i|) := by ring
        _ ≤ soloHazard G s₀ y i a * M_t :=
            mul_le_mul_of_nonneg_left hz_abs (soloHazard_nonneg G s₀ y i a)
    have hW₀_nn : 0 ≤ W₀ := Finset.sum_nonneg fun k _ => hW_j_nn k
    have hNM2_pos : 0 < N_t * M_t ^ 2 := mul_pos hNt_pos (sq_pos_of_pos hMt_pos)
    have hθW_Mt : (θ * W₀) * M_t ≤ h / 16 := by
      have h1 : δ < (h / 16) / (N_t * M_t ^ 2) :=
        hδn_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : δ * (N_t * M_t ^ 2) ≤ h / 16 := ((lt_div_iff₀ hNM2_pos).mp h1).le
      have hwg_nn : 0 ≤ w_g := le_max_right _ _
      have hW₀_le : W₀ ≤ N_t * M_t := by linarith only [hW₀_le_M, hwg_nn]
      calc (θ * W₀) * M_t ≤ δ * (N_t * M_t) * M_t :=
            mul_le_mul_of_nonneg_right (mul_le_mul hθ_le_δ hW₀_le hW₀_nn hδn_pos.le) hMt_pos.le
        _ = δ * (N_t * M_t ^ 2) := by ring
        _ ≤ h / 16 := h2
    have hzD_ge : h / 8 ≤ z_i - Dn i := by dsimp only [z_i]; linarith only [hDn_le]
    have hsh_nn := soloHazard_nonneg G s₀ y i a
    have hterm2_ge : -(soloHazard G s₀ y i a * (h / 16)) ≤
        (θ * W₀) * soloScore G s₀ y i a z_i := by
      have h1 : -((θ * W₀) * (soloHazard G s₀ y i a * M_t)) ≤
          (θ * W₀) * soloScore G s₀ y i a z_i := by
        have hm := mul_le_mul_of_nonneg_left (abs_le.mp hrew_abs).1 (mul_nonneg hθ_nn hW₀_nn)
        have hr : (θ * W₀) * -(soloHazard G s₀ y i a * M_t) =
            -((θ * W₀) * (soloHazard G s₀ y i a * M_t)) := by ring
        linarith only [hm, hr]
      have h2 : soloHazard G s₀ y i a * ((θ * W₀) * M_t) ≤
          soloHazard G s₀ y i a * (h / 16) :=
        mul_le_mul_of_nonneg_left hθW_Mt hsh_nn
      have hring : (θ * W₀) * (soloHazard G s₀ y i a * M_t) =
          soloHazard G s₀ y i a * ((θ * W₀) * M_t) := by ring
      linarith only [h1, h2, hring]
    have hhz_le : soloHazard G s₀ y i a * (h / 8) ≤ soloHazard G s₀ y i a * (z_i - Dn i) :=
      mul_le_mul_of_nonneg_left hzD_ge hsh_nn
    have hhz_nn : 0 ≤ soloHazard G s₀ y i a * (h / 16) :=
      mul_nonneg hsh_nn (by linarith only [hh])
    have hhz_id : soloHazard G s₀ y i a * (h / 8) - soloHazard G s₀ y i a * (h / 16) =
        soloHazard G s₀ y i a * (h / 16) := by ring
    linarith only [hid, hterm2_ge, hhz_le, hhz_nn, hhz_id]
  have herr_quad_le : 6 * M_t * θ ^ 2 * (w_g + W₀) ^ 2 ≤ (1 / 2) * θ * e_sq := by
    have hsq_le : (w_g + W₀) ^ 2 ≤ N_t ^ 2 * e_sq := by
      have h1' := pow_le_pow_left₀
        (add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun k _ => hW_j_nn k)) hW₀_le_tot 2
      rwa [mul_pow, Real.sq_sqrt he_nn] at h1'
    have h6MN_pos : 0 < 6 * M_t * N_t ^ 2 :=
      mul_pos (mul_pos (by norm_num) hMt_pos) (sq_pos_of_pos hNt_pos)
    have hθ_small : 6 * M_t * N_t ^ 2 * θ ≤ 1 / 2 := by
      have h1 : δ < (1 / 2) / (6 * M_t * N_t ^ 2) :=
        hδn_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : δ * (6 * M_t * N_t ^ 2) ≤ 1 / 2 := ((lt_div_iff₀ h6MN_pos).mp h1).le
      calc 6 * M_t * N_t ^ 2 * θ
          ≤ 6 * M_t * N_t ^ 2 * δ := mul_le_mul_of_nonneg_left hθ_le_δ h6MN_pos.le
        _ = δ * (6 * M_t * N_t ^ 2) := by ring
        _ ≤ 1 / 2 := h2
    calc 6 * M_t * θ ^ 2 * (w_g + W₀) ^ 2
        ≤ 6 * M_t * θ ^ 2 * (N_t ^ 2 * e_sq) :=
          mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (mul_nonneg (by norm_num) hMt_pos.le)
            (sq_nonneg θ))
      _ = (6 * M_t * N_t ^ 2 * θ) * (θ * e_sq) := by ring
      _ ≤ (1 / 2) * (θ * e_sq) :=
          mul_le_mul_of_nonneg_right hθ_small (mul_nonneg hθ_nn he_nn)
      _ = (1 / 2) * θ * e_sq := by ring
  have hprelim_ge : -(1 / 2) * θ * e_sq ≤ prelimScore G s₀ ℓ Dn h δ y i a := by
    have hprelim_eq : prelimScore G s₀ ℓ Dn h δ y i a =
        soloScore G s₀ y i a (Dn i) + θ * testScore G s₀ ℓ h y i a := rfl
    linarith only [hprelim_eq, hcomb1, hscore_shift, herr_quad_le]
  have hSa_eq : prelimScore G s₀ ℓ Dn h δ y i a = perturbedScore G s₀ ℓ Dn h δ y i a :=
    (hS_prelim a).symm
  have hle_sup : perturbedScore G s₀ ℓ Dn h δ y i a ≤
      Finset.univ.sup' Finset.univ_nonempty (perturbedScore G s₀ ℓ Dn h δ y i) :=
    Finset.le_sup' (perturbedScore G s₀ ℓ Dn h δ y i) (Finset.mem_univ a)
  have hmax_ge : -(1 / 2) * (δ * chiCutoff G s₀ ℓ y) * errSq G s₀ ℓ h y i ≤
      Finset.univ.sup' Finset.univ_nonempty (perturbedScore G s₀ ℓ Dn h δ y i) :=
    (hprelim_ge.trans_eq hSa_eq).trans hle_sup
  linarith only [hmax_ge, hmax_eq1, hmax_eq2]

/-- **Cardozo Section 7.1, Equation (8) (`binding_floor_score_ge`):**
Along a root sequence `(D_n, δ_n, y_n) → (D, 0⁺, x)` with `hazard G s₀ x = 0`, for every binding
floor player `i` (`D i = ℓ i - h / 2`), there exist `C_f > 0` and `N₀` such that for all `n ≥ N₀`:
`(1 / 2) * (δ_n * chiCutoff G s₀ ℓ (y_n)) * errSq G s₀ ℓ h (y_n) i - C_f * δ_n ^ 4 ≤
  expectedExitReward G s₀ (y_n) i - hazard G s₀ (y_n) * D_n i`. -/
theorem binding_floor_score_ge
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    {DSeq : ℕ → I → ℝ} {δSeq : ℕ → ℝ} {ySeq : ℕ → MixedRow A s₀} {x : MixedRow A s₀}
    (hseq : ∀ n, DSeq n ∈ priceBox G ℓ h ∧ 0 < δSeq n ∧ δSeq n < 1 / 2 ∧
      IsScoreRoot (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n)) (ySeq n))
    (hD_t : Tendsto DSeq atTop (nhds D))
    (hδ_t : Tendsto δSeq atTop (nhds 0))
    (hy_t : ∀ j a, Tendsto (fun n => (ySeq n j).pmf a) atTop (nhds ((x j).pmf a)))
    (hx_safe : IsSafeProduct G s₀ x)
    {i : I} (hDi_floor : D i = ℓ i - h / 2) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ᶠ n in atTop,
      (1 / 2) * (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i -
        C_f * δSeq n ^ 4 ≤
        expectedExitReward G s₀ (ySeq n) i - hazard G s₀ (ySeq n) * DSeq n i := by
  classical
  have hB_nn := G.payoffBound_nonneg
  have hxv := (safe_limit_soloScore_le_and_owner_tie hl hh hsmall hseq hD_t hδ_t hy_t hx_safe).1
  let z_i : ℝ := ℓ i - h / 4
  obtain ⟨u₀, hu₀_pos, hlow_mm⟩ := (hl i).2.2 z_i (by dsimp [z_i]; linarith)
  let M_t : ℝ := 2 * G.payoffBound + 2
  have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
  let N_t : ℝ := 1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)
  have hNt_pos : 0 < N_t := by dsimp [N_t]; positivity
  have hℓ_abs := (hl i).1
  have hz_abs : G.payoffBound + |z_i| ≤ M_t := by
    dsimp only [z_i, M_t]
    rw [abs_le] at hℓ_abs
    have : |ℓ i - h / 4| ≤ G.payoffBound + 1 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    linarith
  have hf_z_le : ∀ b, |exitReward G s₀ i b - exitProb G s₀ b * z_i| ≤ M_t := fun b => by
    calc |exitReward G s₀ i b - exitProb G s₀ b * z_i|
        ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * z_i| := abs_sub _ _
      _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * |z_i| := by
          refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
          rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
      _ ≤ 1 * (G.payoffBound + |z_i|) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) (by positivity)
      _ ≤ M_t := by linarith
  -- Choose `C_f > 0` large enough for the active-line `δ^4` bound:
  let C_act1 : ℝ := M_t + 2 * N_t ^ 2 * M_t ^ 2
  have hC_f_pos : 0 < C_act1 := by dsimp [C_act1]; positivity
  refine ⟨C_act1, hC_f_pos, ?_⟩
  -- Eventual conditions as `n → ∞`:
  -- 1. `DSeq n i ≤ ℓ i - 3 * h / 8` (so `z_i - DSeq n i ≥ h / 8` and `DSeq n i < ℓ i`)!
  have hev_Di : ∀ᶠ n in atTop, DSeq n i ≤ ℓ i - 3 * h / 8 := by
    have hlt : D i < ℓ i - 3 * h / 8 := by rw [hDi_floor]; linarith
    exact (((tendsto_pi_nhds.mp hD_t) i).eventually (ge_mem_nhds hlt))
  -- 2. Every line `bg ∈ validLines G s₀ ℓ i` with `0 < lineDepart G s₀ x i bg` becomes inactive.
  have hev_lines : ∀ᶠ n in atTop, ∀ bg ∈ validLines G s₀ ℓ i,
      lineDepart G s₀ (ySeq n) i bg < δSeq n ^ 2 → lineDepart G s₀ x i bg = 0 := by
    refine eventually_all_finset _ fun bg hbg => ?_
    rcases (lineDepart_nonneg G s₀ x i bg).eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun _ _ => h0.symm
    · have hdt : Tendsto (fun n => lineDepart G s₀ (ySeq n) i bg) atTop
          (nhds (lineDepart G s₀ x i bg)) := by
        unfold lineDepart menuMass
        exact (tendsto_const_nhds.sub (finset_tendsto_sum _ fun a _ => hy_t i a)).add
          (finset_tendsto_sum _ fun j _ => tendsto_const_nhds.sub (hy_t j (bg j)))
      have hδ2 : Tendsto (fun n => δSeq n ^ 2) atTop (nhds 0) := by simpa using hδ_t.pow 2
      filter_upwards [hdt.eventually (le_mem_nhds (half_lt_self hpos)),
        hδ2.eventually (ge_mem_nhds (half_pos hpos))] with n h1 h2 hlt
      linarith
  -- 3. `δSeq n` small enough for all Subcase A thresholds:
  --    - `δSeq n * (N_t * M_t) ≤ min (1 / 2) u₀`
  --    - `δSeq n * (N_t * M_t ^ 2) ≤ h / 16`
  --    - `δSeq n * (6 * M_t * N_t ^ 2) ≤ 1 / 2`
  let δ_cap : ℝ := min (min (1 / 2) u₀ / (N_t * M_t))
    (min ((h / 16) / (N_t * M_t ^ 2)) ((1 / 2) / (6 * M_t * N_t ^ 2)))
  have hδ_cap_pos : 0 < δ_cap :=
    lt_min (div_pos (lt_min (by norm_num) hu₀_pos) (by positivity))
      (lt_min (div_pos (by linarith) (by positivity)) (div_pos (by norm_num) (by positivity)))
  filter_upwards [hev_Di, hev_lines, hδ_t.eventually (gt_mem_nhds hδ_cap_pos)] with
    n hDn_le hline_zero hδn_lt
  obtain ⟨hDn_box, hδn_pos, hδn_half, hroot_n⟩ := hseq n
  let y := ySeq n
  let δ := δSeq n
  let θ := δ * chiCutoff G s₀ ℓ y
  have hθ_nn : 0 ≤ θ := mul_nonneg hδn_pos.le (chiCutoff_mem_Icc G s₀ ℓ y).1
  have hθ_le_δ : θ ≤ δ := by
    calc θ ≤ δ * 1 := mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ y).2 hδn_pos.le
      _ = δ := mul_one δ
  let e_sq := errSq G s₀ ℓ h y i
  have he_nn : 0 ≤ e_sq := errSq_nonneg G s₀ ℓ h y i
  have herr_bnd := (abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall y i).1
  have hsqrt_bnd : Real.sqrt e_sq ≤ Real.sqrt N_t * M_t := by
    have h1 : e_sq ≤ (Real.sqrt N_t * M_t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNt_pos.le]
      refine herr_bnd.trans (mul_le_mul_of_nonneg_left ?_ hNt_pos.le)
      dsimp only [M_t]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hw_tot_le : liveTestWeight G s₀ ℓ h y i +
      (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤ N_t * Real.sqrt e_sq :=
    sum_testWeights_le_mul_sqrt_errSq G s₀ ℓ h y i
  have hw_tot_M : liveTestWeight G s₀ ℓ h y i +
      (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤ N_t * M_t := by
    have hwl_le : liveTestWeight G s₀ ℓ h y i ≤ M_t := by
      unfold liveTestWeight liveTestMean
      have h1 := abs_liveMean_le_payoffBound G s₀ y i
      have : |liveMean G s₀ y i - z_i| ≤ M_t :=
        (abs_sub _ _).trans ((add_le_add h1 le_rfl).trans hz_abs)
      dsimp only [z_i] at this
      exact max_le (by linarith [(abs_le.mp this).1]) hMt_pos.le
    have hwsw_le : ∀ j c, swTestWeight G s₀ ℓ h y i j c ≤ M_t := fun j c => by
      unfold swTestWeight swTestMean
      split_ifs
      · exact hMt_pos.le
      · have h1 := (FinDist.productD (soloRow y j c)).abs_expect_le hf_z_le
        exact max_le (by linarith [(abs_le.mp h1).1]) hMt_pos.le
    dsimp only [N_t]
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add hwl_le (Finset.sum_le_sum fun j _ => ?_)
    calc ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c
        ≤ ∑ _c : A s₀ j, M_t := Finset.sum_le_sum fun c _ => hwsw_le j c
      _ = (Fintype.card (A s₀ j) : ℝ) * M_t := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨hmax_eq1, hmax_eq2⟩ := root_max_perturbedScore_eq hδn_pos hδn_half hroot_n i
  -- Split on whether player `i` has an active line `bg ∈ validLines G s₀ ℓ i` at step `n`:
  by_cases hex_act : ∃ bg ∈ validLines G s₀ ℓ i, lineDepart G s₀ y i bg < δ ^ 2
  · -- SUBCASE B: Active line `bg ∈ validLines G s₀ ℓ i` (`lineDepart G s₀ x i bg = 0`).
    obtain ⟨bg, hbg, hact_bg⟩ := hex_act
    have hdep_x0 : lineDepart G s₀ x i bg = 0 := hline_zero bg hbg hact_bg
    obtain ⟨_, hop_pure, _, _⟩ := isSafe_and_controller_of_lineDepart_eq_zero hbg hdep_x0
    let t_B := lineTarget G s₀ ℓ i bg
    let w_tar := Function.update (canonBg s₀ i bg) i t_B
    have hwtar_safe : IsSafeProduct G s₀ w_tar := (Finset.mem_filter.mp hbg).2.2.2
    -- Show `ProtectsPlayer G s₀ w_tar ℓ i` via `lineSplit_protects`!
    have hwtar_prot : ProtectsPlayer G s₀ w_tar ℓ i := by
      refine lineSplit_protects hl i (canonBg s₀ i bg) hwtar_safe fun a ha_pos => ?_
      have hsr : soloRow w_tar i a = soloRow x i a := by
        funext k; unfold soloRow w_tar canonBg
        by_cases hki : k = i
        · subst hki; simp
        · simp only [Function.update_of_ne hki]
          exact (hop_pure k hki).symm
      have hsh_x : 0 < soloHazard G s₀ x i a := by unfold soloHazard at ha_pos ⊢; rwa [← hsr]
      have hle_D := hxv i a hsh_x
      have hlt_ℓ : D i < ℓ i := by rw [hDi_floor]; linarith
      have hsc_eq : soloScore G s₀ w_tar i a (ℓ i) = soloScore G s₀ x i a (ℓ i) := by
        unfold soloScore; rw [hsr]
      change soloScore G s₀ w_tar i a (ℓ i) < 0
      rw [hsc_eq, soloScore_eq_sub]
      rw [soloScore_eq_sub] at hle_D
      nlinarith
    -- Bound `(lineTarget G s₀ ℓ i bg).expect (prelimScore (DSeq n) δ y i)` from below!
    -- 1. Base term `t_B.expect (soloScore y i · (DSeq n i)) ≥ -M_t * δ^4`:
    let y_tar := Function.update y i t_B
    have hbase_exp : t_B.expect (fun a => soloScore G s₀ y i a (DSeq n i)) =
        (FinDist.productD y_tar).expect
          (fun b => exitReward G s₀ i b - exitProb G s₀ b * DSeq n i) := by
      have h1 := FinDist.expect_productD_update y i t_B
        (fun b => exitReward G s₀ i b - exitProb G s₀ b * DSeq n i)
      rw [h1]
      exact FinDist.expect_congr _ fun a => rfl
    -- Expand `y_tar` over `T ⊆ Finset.univ.erase i` using `α j = (y j).pmf (bg j)` and
    -- `β j c = if c = bg j then 0 else (y j).pmf c`!
    -- Partition `b : JointAction A s₀` by `diffSet b := {j ≠ i | b j ≠ bg j}`:
    let f_Dn (b : JointAction A s₀) : ℝ := exitReward G s₀ i b - exitProb G s₀ b * DSeq n i
    let diffSet (b : JointAction A s₀) : Finset I :=
      (Finset.univ.erase i).filter fun j => b j ≠ bg j
    have hsplit_card :
        (FinDist.productD y_tar).expect f_Dn =
          (∑ b ∈ Finset.univ.filter (fun b => (diffSet b).card = 0),
            (FinDist.productD y_tar).pmf b * f_Dn b) +
          (∑ b ∈ Finset.univ.filter (fun b => (diffSet b).card = 1),
            (FinDist.productD y_tar).pmf b * f_Dn b) +
          (∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
            (FinDist.productD y_tar).pmf b * f_Dn b) := by
      unfold FinDist.expect
      have hu1 : (Finset.univ : Finset (JointAction A s₀)) =
          (Finset.univ.filter fun b => (diffSet b).card = 0) ∪
          ((Finset.univ.filter fun b => (diffSet b).card = 1) ∪
           (Finset.univ.filter fun b => 2 ≤ (diffSet b).card)) := by
        ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      conv_lhs => rw [hu1]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; intro b hb0 hb12
        simp only [Finset.mem_union, Finset.mem_filter] at hb0 hb12
        omega)]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; intro b hb1 hb2
        simp only [Finset.mem_filter] at hb1 hb2
        omega), add_assoc]
    -- `card = 0` term vanishes since `w_tar` is safe (`exitProb = 0`, `exitReward = 0`).
    have hcard0_zero : ∑ b ∈ Finset.univ.filter (fun b => (diffSet b).card = 0),
        (FinDist.productD y_tar).pmf b * f_Dn b = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have h0 : diffSet b = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hb).2
      have hbj : ∀ j ≠ i, b j = bg j := fun j hji => by
        by_contra hne
        have : j ∈ diffSet b := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hne⟩
        rw [h0] at this; exact Finset.notMem_empty j this
      rcases (t_B.nonneg (b i)).eq_or_lt with hbi0 | hbip
      · have hpmf0 : (FinDist.productD y_tar).pmf b = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [y_tar, ← hbi0])
        rw [hpmf0, zero_mul]
      · have hwt_pos : 0 < (FinDist.productD w_tar).pmf b := by
          refine Finset.prod_pos fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simpa [w_tar] using hbip
          · simp [w_tar, canonBg, Function.update_of_ne hki, FinDist.pure, hbj k hki]
        have hex0 : exitProb G s₀ b = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
            mul_nonneg ((FinDist.productD w_tar).nonneg b')
              (exitProb_nonneg G s₀ b')).mp hwtar_safe b (Finset.mem_univ b)
          exact (mul_eq_zero.mp hall).resolve_left hwt_pos.ne'
        have hrew0 := exitReward_eq_zero_of_exitProb_eq_zero hex0 i
        dsimp only [f_Dn]
        rw [hrew0, hex0, zero_mul, sub_self, mul_zero]
    -- `card = 1` term is `≥ 0` since `ProtectsPlayer G s₀ w_tar ℓ i` holds for each `j ≠ i`.
    have hcard1_nn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b => (diffSet b).card = 1),
        (FinDist.productD y_tar).pmf b * f_Dn b := by
      -- Group by `(j, c)` with `j ∈ univ.erase i` and `c ∈ univ.erase (bg j)`:
      have hpart : ∑ b ∈ Finset.univ.filter (fun b => (diffSet b).card = 1),
          (FinDist.productD y_tar).pmf b * f_Dn b =
          ∑ j ∈ Finset.univ.erase i, ∑ c ∈ Finset.univ.erase (bg j),
            ((∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (bg k)) * (y j).pmf c) *
              (FinDist.productD (soloRow w_tar j c)).expect f_Dn := by
        -- Expand RHS expectation and use `Finset.sum_biUnion`!
        let cell (p : Σ j : I, A s₀ j) : Finset (JointAction A s₀) :=
          Finset.univ.filter fun b => diffSet b = {p.1} ∧ b p.1 = p.2
        let idxSet : Finset (Σ j : I, A s₀ j) :=
          (Finset.univ.erase i).sigma fun j => Finset.univ.erase (bg j)
        have hdisj : (↑idxSet : Set (Σ j : I, A s₀ j)).PairwiseDisjoint cell := by
          intro p₁ _ p₂ _ hp_ne
          change Disjoint (cell p₁) (cell p₂)
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          obtain ⟨hd1, hc1⟩ := (Finset.mem_filter.mp hb1).2
          obtain ⟨hd2, hc2⟩ := (Finset.mem_filter.mp hb2).2
          have hj_eq : p₁.1 = p₂.1 := Finset.singleton_injective (hd1.symm.trans hd2)
          apply hp_ne
          cases p₁; cases p₂
          dsimp only at hj_eq hc1 hc2
          subst hj_eq
          congr 1
          exact hc1.symm.trans hc2
        have hunion : idxSet.biUnion cell =
            Finset.univ.filter (fun b => (diffSet b).card = 1) := by
          ext b
          simp only [Finset.mem_biUnion, idxSet, Finset.mem_sigma, Finset.mem_erase,
            Finset.mem_univ, and_true, cell, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨⟨j, c⟩, _, hd, _⟩
            rw [hd]; exact Finset.card_singleton j
          · intro hc1
            obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hc1
            have hj_mem : j ∈ diffSet b := by rw [hj_eq]; exact Finset.mem_singleton_self j
            obtain ⟨hj_er, hbj_ne⟩ := Finset.mem_filter.mp hj_mem
            exact ⟨⟨j, b j⟩, ⟨(Finset.mem_erase.mp hj_er).1, hbj_ne⟩, hj_eq, rfl⟩
        rw [← hunion, Finset.sum_biUnion hdisj, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hc_ne : c ≠ bg j := (Finset.mem_erase.mp hc).1
        unfold FinDist.expect
        rw [Finset.mul_sum]
        have hsub : ∑ b ∈ cell ⟨j, c⟩,
            ((∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (bg k)) * (y j).pmf c) *
              ((FinDist.productD (soloRow w_tar j c)).pmf b * f_Dn b) =
            ∑ b : JointAction A s₀,
              ((∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (bg k)) * (y j).pmf c) *
                ((FinDist.productD (soloRow w_tar j c)).pmf b * f_Dn b) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnot => ?_
          have h0 : (FinDist.productD (soloRow w_tar j c)).pmf b = 0 := by
            by_cases hbc : b j = c
            · have hnd : diffSet b ≠ {j} := fun hd =>
                hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hd, hbc⟩)
              have hj_in : j ∈ diffSet b := Finset.mem_filter.mpr
                ⟨hj, by rw [hbc]; exact hc_ne⟩
              obtain ⟨k, hk_in, hkj⟩ : ∃ k ∈ diffSet b, k ≠ j := by
                by_contra! hall
                exact hnd (Finset.Subset.antisymm
                  (fun k hk => Finset.mem_singleton.mpr (hall k hk))
                  (Finset.singleton_subset_iff.mpr hj_in))
              obtain ⟨hk_er, hbk_ne⟩ := Finset.mem_filter.mp hk_in
              have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by
                simp [soloRow, w_tar, canonBg, Function.update_of_ne hkj,
                  Function.update_of_ne hki, FinDist.pure, Ne.symm hbk_ne])
            · exact Finset.prod_eq_zero (Finset.mem_univ j)
                (by simp [soloRow, FinDist.pure, Ne.symm hbc])
          rw [h0, zero_mul, mul_zero]
        rw [← hsub]
        refine Finset.sum_congr rfl fun b hb => ?_
        obtain ⟨hd, hbc⟩ := (Finset.mem_filter.mp hb).2
        have hbk : ∀ k ∈ (Finset.univ.erase i).erase j, b k = bg k := fun k hk => by
          obtain ⟨hkj, hk_er⟩ := Finset.mem_erase.mp hk
          by_contra hne
          have : k ∈ diffSet b := Finset.mem_filter.mpr ⟨hk_er, hne⟩
          rw [hd] at this
          exact hkj (Finset.mem_singleton.mp this)
        have hp_ytar : (FinDist.productD y_tar).pmf b =
            t_B.pmf (b i) * (y j).pmf c *
              ∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (bg k) := by
          unfold FinDist.productD; dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
          have hi_eq : (y_tar i).pmf (b i) = t_B.pmf (b i) := by simp [y_tar]
          have hj_eq : (y_tar j).pmf (b j) = (y j).pmf c := by
            rw [hbc]; simp [y_tar, Function.update_of_ne hji]
          have hrest_eq : ∏ k ∈ (Finset.univ.erase i).erase j, (y_tar k).pmf (b k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, (y k).pmf (bg k) :=
            Finset.prod_congr rfl fun k hk => by
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [hbk k hk]; simp [y_tar, Function.update_of_ne hki]
          rw [hi_eq, hj_eq, hrest_eq]; ring
        have hp_wtar : (FinDist.productD (soloRow w_tar j c)).pmf b = t_B.pmf (b i) := by
          unfold FinDist.productD; dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
          have hi_eq : (soloRow w_tar j c i).pmf (b i) = t_B.pmf (b i) := by
            simp [soloRow, Function.update_of_ne hji.symm, w_tar]
          have hj_eq : (soloRow w_tar j c j).pmf (b j) = 1 := by
            rw [hbc]; simp [soloRow, FinDist.pure]
          have hrest_eq : ∏ k ∈ (Finset.univ.erase i).erase j,
              (soloRow w_tar j c k).pmf (b k) = 1 :=
            Finset.prod_eq_one fun k hk => by
              obtain ⟨hkj, hk_er⟩ := Finset.mem_erase.mp hk
              have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
              rw [hbk k hk]
              simp [soloRow, w_tar, canonBg, Function.update_of_ne hkj,
                Function.update_of_ne hki, FinDist.pure]
          rw [hi_eq, hj_eq, hrest_eq]; ring
        rw [hp_ytar, hp_wtar]; ring
      rw [hpart]
      refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun c _ => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (y k).nonneg _)
        ((y j).nonneg c)) ?_
      have hprot_jc := hwtar_prot.2 j hji c
      have hDn_lt_ℓ : DSeq n i ≤ ℓ i := by linarith
      exact hprot_jc.trans ((FinDist.productD (soloRow w_tar j c)).expect_mono fun b => by
        dsimp only [f_Dn]
        have := mul_le_mul_of_nonneg_left hDn_lt_ℓ (exitProb_nonneg G s₀ b)
        linarith)
    -- `card ≥ 2` probability under `y_tar` is at most `(∑_{j ≠ i} (1 - y_j(bg_j)))^2 < δ^4`!
    have hcard2_prob : ∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
        (FinDist.productD y_tar).pmf b ≤ δ ^ 4 := by
      -- For `2 ≤ (diffSet b).card`, bound indicator by ordered distinct pairs `(j₁, j₂)`:
      have hind_pair : ∀ b : JointAction A s₀, 2 ≤ (diffSet b).card →
          (FinDist.productD y_tar).pmf b ≤
            ∑ j₁ ∈ Finset.univ.erase i, ∑ j₂ ∈ (Finset.univ.erase i).erase j₁,
              (if b j₁ ≠ bg j₁ ∧ b j₂ ≠ bg j₂ then (FinDist.productD y_tar).pmf b else 0) := by
        intro b hb2
        obtain ⟨j₁, hj₁, j₂, hj₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (diffSet b).card)
        obtain ⟨hj₁_er, hbj₁⟩ := Finset.mem_filter.mp hj₁
        obtain ⟨hj₂_er, hbj₂⟩ := Finset.mem_filter.mp hj₂
        have hj₂_er1 : j₂ ∈ (Finset.univ.erase i).erase j₁ :=
          Finset.mem_erase.mpr ⟨hne12.symm, hj₂_er⟩
        have h1 : (FinDist.productD y_tar).pmf b ≤
            if b j₁ ≠ bg j₁ ∧ b j₂ ≠ bg j₂ then (FinDist.productD y_tar).pmf b else 0 := by
          simp [hbj₁, hbj₂]
        have hnn_term : ∀ (k₁ k₂ : I),
            0 ≤ if b k₁ ≠ bg k₁ ∧ b k₂ ≠ bg k₂ then (FinDist.productD y_tar).pmf b else 0 :=
          fun k₁ k₂ => by
            split_ifs
            · exact (FinDist.productD y_tar).nonneg b
            · exact le_rfl
        have h2 : (if b j₁ ≠ bg j₁ ∧ b j₂ ≠ bg j₂ then (FinDist.productD y_tar).pmf b else 0) ≤
            ∑ k₂ ∈ (Finset.univ.erase i).erase j₁,
              (if b j₁ ≠ bg j₁ ∧ b k₂ ≠ bg k₂ then (FinDist.productD y_tar).pmf b else 0) :=
          Finset.single_le_sum (fun k₂ _ => hnn_term j₁ k₂) hj₂_er1
        refine h1.trans (h2.trans ?_)
        exact Finset.single_le_sum
          (f := fun k₁ => ∑ k₂ ∈ (Finset.univ.erase i).erase k₁,
            (if b k₁ ≠ bg k₁ ∧ b k₂ ≠ bg k₂ then (FinDist.productD y_tar).pmf b else 0))
          (fun k₁ _ => Finset.sum_nonneg fun k₂ _ => hnn_term k₁ k₂) hj₁_er
      calc ∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
            (FinDist.productD y_tar).pmf b
          ≤ ∑ b : JointAction A s₀,
              ∑ j₁ ∈ Finset.univ.erase i, ∑ j₂ ∈ (Finset.univ.erase i).erase j₁,
                (if b j₁ ≠ bg j₁ ∧ b j₂ ≠ bg j₂ then (FinDist.productD y_tar).pmf b else 0) := by
            refine (Finset.sum_le_sum fun b hb => hind_pair b (Finset.mem_filter.mp hb).2).trans ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                split_ifs
                · exact (FinDist.productD y_tar).nonneg b
                · exact le_rfl
        _ = ∑ j₁ ∈ Finset.univ.erase i, ∑ j₂ ∈ (Finset.univ.erase i).erase j₁,
              (FinDist.productD y_tar).expect
                (fun b => (if b j₁ ≠ bg j₁ then (1 : ℝ) else 0) *
                  (if b j₂ ≠ bg j₂ then (1 : ℝ) else 0)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            unfold FinDist.expect
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h1 : b j₁ ≠ bg j₁ <;> by_cases h2 : b j₂ ≠ bg j₂ <;> simp [h1, h2]
        _ = ∑ j₁ ∈ Finset.univ.erase i, ∑ j₂ ∈ (Finset.univ.erase i).erase j₁,
              (1 - (y j₁).pmf (bg j₁)) * (1 - (y j₂).pmf (bg j₂)) := by
            refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
            obtain ⟨hne21, hj₂_er⟩ := Finset.mem_erase.mp hj₂
            have hj₁i : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
            have hj₂i : j₂ ≠ i := (Finset.mem_erase.mp hj₂_er).1
            rw [expect_productD_two_coords y_tar hne21.symm
              (fun a => if a ≠ bg j₁ then (1 : ℝ) else 0)
              (fun a => if a ≠ bg j₂ then (1 : ℝ) else 0)]
            have he1 : (y_tar j₁).expect (fun a => if a ≠ bg j₁ then (1 : ℝ) else 0) =
                1 - (y j₁).pmf (bg j₁) := by
              have hyj : y_tar j₁ = y j₁ := Function.update_of_ne hj₁i _ _
              rw [hyj]; unfold FinDist.expect
              have htot := (y j₁).sum_one
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j₁))] at htot
              have hsum_ne : ∑ a : A s₀ j₁, (y j₁).pmf a * (if a ≠ bg j₁ then 1 else 0) =
                  ∑ a ∈ Finset.univ.erase (bg j₁), (y j₁).pmf a := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j₁))]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
                refine Finset.sum_congr rfl fun a ha => ?_
                simp [(Finset.mem_erase.mp ha).1]
              linarith
            have he2 : (y_tar j₂).expect (fun a => if a ≠ bg j₂ then (1 : ℝ) else 0) =
                1 - (y j₂).pmf (bg j₂) := by
              have hyj : y_tar j₂ = y j₂ := Function.update_of_ne hj₂i _ _
              rw [hyj]; unfold FinDist.expect
              have htot := (y j₂).sum_one
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j₂))] at htot
              have hsum_ne : ∑ a : A s₀ j₂, (y j₂).pmf a * (if a ≠ bg j₂ then 1 else 0) =
                  ∑ a ∈ Finset.univ.erase (bg j₂), (y j₂).pmf a := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j₂))]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
                refine Finset.sum_congr rfl fun a ha => ?_
                simp [(Finset.mem_erase.mp ha).1]
              linarith
            rw [he1, he2]
        _ ≤ (∑ j ∈ Finset.univ.erase i, (1 - (y j).pmf (bg j))) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun j₁ hj₁ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₁ _)
              fun j₂ hj₂ _ => mul_nonneg ?_ ?_
            · exact sub_nonneg.mpr ((Finset.single_le_sum (fun b _ => (y j₁).nonneg b)
                (Finset.mem_univ _)).trans (y j₁).sum_one.le)
            · exact sub_nonneg.mpr ((Finset.single_le_sum (fun b _ => (y j₂).nonneg b)
                (Finset.mem_univ _)).trans (y j₂).sum_one.le)
        _ ≤ (lineDepart G s₀ y i bg) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sub_nonneg.mpr
              ((Finset.single_le_sum (fun b _ => (y j).nonneg b) (Finset.mem_univ _)).trans
                (y j).sum_one.le)) ?_ 2
            unfold lineDepart
            linarith [sub_nonneg.mpr (menuMass_le_one G s₀ y i bg)]
        _ ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ (lineDepart_nonneg G s₀ y i bg) hact_bg.le 2
        _ = δ ^ 4 := by ring
    have hfDn_le : ∀ b, |f_Dn b| ≤ M_t := fun b => by
      dsimp only [f_Dn, M_t]
      have hDn_abs : |DSeq n i| ≤ G.payoffBound + 1 := by
        rw [abs_le]
        have h1 := hDn_box.1 i; have h2 := hDn_box.2 i
        have h3 := (abs_le.mp (hl i).1).1
        exact ⟨by linarith, by linarith⟩
      calc |exitReward G s₀ i b - exitProb G s₀ b * DSeq n i|
          ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * DSeq n i| := abs_sub _ _
        _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * (G.payoffBound + 1) := by
            refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
            rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
            exact mul_le_mul_of_nonneg_left hDn_abs (exitProb_nonneg G s₀ b)
        _ ≤ 1 * G.payoffBound + 1 * (G.payoffBound + 1) := add_le_add
            (mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) hB_nn)
            (mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) (by positivity))
        _ ≤ 2 * G.payoffBound + 2 := by linarith
    have hcard2_ge : -M_t * δ ^ 4 ≤
        ∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
          (FinDist.productD y_tar).pmf b * f_Dn b := by
      have habs : |∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
          (FinDist.productD y_tar).pmf b * f_Dn b| ≤ M_t * δ ^ 4 := by
        calc |∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
                (FinDist.productD y_tar).pmf b * f_Dn b|
            ≤ ∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
                (FinDist.productD y_tar).pmf b * M_t := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [abs_mul, abs_of_nonneg ((FinDist.productD y_tar).nonneg b)]
              exact mul_le_mul_of_nonneg_left (hfDn_le b) ((FinDist.productD y_tar).nonneg b)
          _ = (∑ b ∈ Finset.univ.filter (fun b => 2 ≤ (diffSet b).card),
                (FinDist.productD y_tar).pmf b) * M_t := (Finset.sum_mul _ _ _).symm
          _ ≤ δ ^ 4 * M_t := mul_le_mul_of_nonneg_right hcard2_prob hMt_pos.le
          _ = M_t * δ ^ 4 := mul_comm _ _
      linarith [(abs_le.mp habs).1]
    have hbase_ge : -M_t * δ ^ 4 ≤ t_B.expect (fun a => soloScore G s₀ y i a (DSeq n i)) := by
      rw [hbase_exp, hsplit_card, hcard0_zero, zero_add]
      linarith
    -- 2. Test term `θ * t_B.expect (testScore y i) ≥ -(1/2) * θ * e_sq - 2 * N_t^2 * M_t^2 * δ^4`:
    have hL1_ytar_wtar :
        ∑ k : I, ∑ b : A s₀ k, |(y_tar k).pmf b - (w_tar k).pmf b| ≤ 2 * δ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hi0 : ∑ b : A s₀ i, |(y_tar i).pmf b - (w_tar i).pmf b| = 0 := by
        simp [y_tar, w_tar]
      rw [hi0, zero_add]
      have hper_j : ∀ j ∈ Finset.univ.erase i,
          ∑ b : A s₀ j, |(y_tar j).pmf b - (w_tar j).pmf b| = 2 * (1 - (y j).pmf (bg j)) := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j))]
        have hbg_term : |(y_tar j).pmf (bg j) - (w_tar j).pmf (bg j)| = 1 - (y j).pmf (bg j) := by
          simp only [y_tar, w_tar, canonBg, Function.update_of_ne hji, FinDist.pure, ↓reduceIte]
          rw [abs_sub_comm, abs_of_nonneg]
          exact sub_nonneg.mpr ((Finset.single_le_sum (fun b _ => (y j).nonneg b)
            (Finset.mem_univ _)).trans (y j).sum_one.le)
        have hrest_terms : ∑ b ∈ Finset.univ.erase (bg j), |(y_tar j).pmf b - (w_tar j).pmf b| =
            1 - (y j).pmf (bg j) := by
          have hrw : ∑ b ∈ Finset.univ.erase (bg j), |(y_tar j).pmf b - (w_tar j).pmf b| =
              ∑ b ∈ Finset.univ.erase (bg j), (y j).pmf b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hne : b ≠ bg j := (Finset.mem_erase.mp hb).1
            simp only [y_tar, w_tar, canonBg, Function.update_of_ne hji, FinDist.pure,
              Ne.symm hne, ↓reduceIte, sub_zero]
            exact abs_of_nonneg ((y j).nonneg b)
          rw [hrw]
          have htot := (y j).sum_one
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j))] at htot
          linarith
        rw [hbg_term, hrest_terms]; ring
      rw [Finset.sum_congr rfl hper_j, ← Finset.mul_sum]
      have : ∑ j ∈ Finset.univ.erase i, (1 - (y j).pmf (bg j)) ≤ lineDepart G s₀ y i bg := by
        unfold lineDepart; linarith [sub_nonneg.mpr (menuMass_le_one G s₀ y i bg)]
      linarith
    have htest_tB_ge : -2 * M_t * N_t * Real.sqrt e_sq * δ ^ 2 ≤
        t_B.expect (testScore G s₀ ℓ h y i) := by
      unfold testScore
      rw [FinDist.expect_add, FinDist.expect_mul_const, finDist_expect_sum]
      have hl_val : -2 * M_t * δ ^ 2 ≤ t_B.expect (liveTestVal G s₀ ℓ h y i) := by
        have hid1 : t_B.expect (liveTestVal G s₀ ℓ h y i) = liveMean G s₀ y_tar i - z_i := by
          unfold liveTestVal soloLiveMean liveMean
          rw [finDist_expect_sub, FinDist.expect_const]
          congr 1
          rw [FinDist.expect_productD_update y i t_B]
          exact FinDist.expect_congr _ fun a => rfl
        have hwt_ge : 0 ≤ liveMean G s₀ w_tar i - z_i := by
          have := hwtar_prot.1; dsimp [z_i]; linarith
        have hdiff := abs_productD_expect_sub_le w_tar y_tar hB_nn
          (fun b => G.abs_payoff_le_payoffBound i s₀ b)
        change |liveMean G s₀ y_tar i - liveMean G s₀ w_tar i| ≤ _ at hdiff
        have hdiff2 : |liveMean G s₀ y_tar i - liveMean G s₀ w_tar i| ≤ 2 * M_t * δ ^ 2 := by
          refine hdiff.trans ?_
          have hBM : G.payoffBound ≤ M_t := by dsimp [M_t]; linarith
          calc G.payoffBound * ∑ k : I, ∑ b : A s₀ k, |(y_tar k).pmf b - (w_tar k).pmf b|
              ≤ M_t * (2 * δ ^ 2) := mul_le_mul hBM hL1_ytar_wtar
                  (Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => abs_nonneg _) hMt_pos.le
            _ = 2 * M_t * δ ^ 2 := by ring
        rw [hid1]
        linarith [(abs_le.mp hdiff2).1]
      have hsw_val : ∀ j : I, ∀ c : A s₀ j, j ≠ i →
          -2 * M_t * δ ^ 2 ≤ t_B.expect (swTestVal G s₀ ℓ h y i j c) := by
        intro j c hji
        have hid1 : t_B.expect (swTestVal G s₀ ℓ h y i j c) =
            (FinDist.productD (soloRow y_tar j c)).expect
              (fun b => exitReward G s₀ i b - exitProb G s₀ b * z_i) := by
          have h1 := FinDist.expect_productD_update (soloRow y j c) i t_B
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * z_i)
          have hcomm : Function.update (soloRow y j c) i t_B = soloRow y_tar j c := by
            unfold soloRow y_tar
            exact Function.update_comm hji _ _ _
          rw [hcomm] at h1
          rw [h1]
          refine FinDist.expect_congr _ fun a => ?_
          unfold swTestVal soloRow
          rw [Function.update_comm hji.symm]
        have hwt_ge : 0 ≤ (FinDist.productD (soloRow w_tar j c)).expect
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * z_i) := by
          refine (hwtar_prot.2 j hji c).trans ((FinDist.productD _).expect_mono fun b => ?_)
          have : z_i ≤ ℓ i := by dsimp [z_i]; linarith
          linarith [mul_le_mul_of_nonneg_left this (exitProb_nonneg G s₀ b)]
        have hdiff := abs_productD_expect_sub_le (soloRow w_tar j c) (soloRow y_tar j c)
          hMt_pos.le hf_z_le
        have hL1_solo : ∑ k : I, ∑ b : A s₀ k,
            |(soloRow y_tar j c k).pmf b - (soloRow w_tar j c k).pmf b| ≤ 2 * δ ^ 2 := by
          refine (Finset.sum_le_sum fun k _ => ?_).trans hL1_ytar_wtar
          by_cases hkj : k = j
          · subst hkj
            simp only [soloRow, Function.update_self, sub_self, abs_zero, Finset.sum_const_zero]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          · simp [soloRow, Function.update_of_ne hkj]
        have hdiff2 : |(FinDist.productD (soloRow y_tar j c)).expect
              (fun b => exitReward G s₀ i b - exitProb G s₀ b * z_i) -
            (FinDist.productD (soloRow w_tar j c)).expect
              (fun b => exitReward G s₀ i b - exitProb G s₀ b * z_i)| ≤ 2 * M_t * δ ^ 2 := by
          calc _ ≤ M_t * (2 * δ ^ 2) :=
                hdiff.trans (mul_le_mul_of_nonneg_left hL1_solo hMt_pos.le)
            _ = 2 * M_t * δ ^ 2 := by ring
        rw [hid1]
        linarith [(abs_le.mp hdiff2).1]
      have h1 : liveTestWeight G s₀ ℓ h y i * (-2 * M_t * δ ^ 2) ≤
          liveTestWeight G s₀ ℓ h y i * t_B.expect (liveTestVal G s₀ ℓ h y i) :=
        mul_le_mul_of_nonneg_left hl_val (le_max_right _ _)
      have h2 : ∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c * (-2 * M_t * δ ^ 2) ≤
          ∑ j : I, t_B.expect (fun a => ∑ c : A s₀ j,
            swTestWeight G s₀ ℓ h y i j c * swTestVal G s₀ ℓ h y i j c a) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [finDist_expect_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hji : j = i
        · subst hji; simp [swTestWeight, FinDist.expect_const]
        · rw [FinDist.expect_mul_const]
          have hw_nn : 0 ≤ swTestWeight G s₀ ℓ h y i j c := by
            unfold swTestWeight; simp [hji]
          exact mul_le_mul_of_nonneg_left (hsw_val j c hji) hw_nn
      have hsum_w : liveTestWeight G s₀ ℓ h y i * (-2 * M_t * δ ^ 2) +
          (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c * (-2 * M_t * δ ^ 2)) =
          -(liveTestWeight G s₀ ℓ h y i +
            ∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) * (2 * M_t * δ ^ 2) := by
        simp_rw [← Finset.sum_mul]
        ring
      have hmul_le := mul_le_mul_of_nonneg_right hw_tot_le (show 0 ≤ 2 * M_t * δ ^ 2 by positivity)
      linarith
    -- Young: `2 * M_t * N_t * θ * √e_sq * δ^2 ≤ (1/2) * θ * e_sq + 2 * N_t^2 * M_t^2 * δ^4`:
    have hyoung : θ * (2 * M_t * N_t * Real.sqrt e_sq * δ ^ 2) ≤
        (1 / 2) * θ * e_sq + 2 * N_t ^ 2 * M_t ^ 2 * δ ^ 4 := by
      have hsq : 0 ≤ θ * (Real.sqrt e_sq - 2 * M_t * N_t * δ ^ 2) ^ 2 :=
        mul_nonneg hθ_nn (sq_nonneg _)
      have hexp_sq : (Real.sqrt e_sq - 2 * M_t * N_t * δ ^ 2) ^ 2 =
          e_sq - 4 * M_t * N_t * Real.sqrt e_sq * δ ^ 2 + 4 * N_t ^ 2 * M_t ^ 2 * δ ^ 4 := by
        have hre : Real.sqrt e_sq ^ 2 = e_sq := Real.sq_sqrt he_nn
        calc (Real.sqrt e_sq - 2 * M_t * N_t * δ ^ 2) ^ 2
            = Real.sqrt e_sq ^ 2 - 4 * M_t * N_t * Real.sqrt e_sq * δ ^ 2 +
                4 * N_t ^ 2 * M_t ^ 2 * δ ^ 4 := by ring
          _ = _ := by rw [hre]
      rw [hexp_sq] at hsq
      have hθ_d4 : θ * (N_t ^ 2 * M_t ^ 2 * δ ^ 4) ≤ 1 * (N_t ^ 2 * M_t ^ 2 * δ ^ 4) :=
        mul_le_mul_of_nonneg_right (hθ_le_δ.trans (by linarith)) (by positivity)
      linarith
    have hprelim_tB : -(1 / 2) * θ * e_sq - C_act1 * δ ^ 4 ≤
        t_B.expect (prelimScore G s₀ ℓ (DSeq n) h δ y i) := by
      unfold prelimScore
      rw [FinDist.expect_add, FinDist.expect_mul_const]
      have hm := mul_le_mul_of_nonneg_left htest_tB_ge hθ_nn
      dsimp only [C_act1, θ] at hyoung hm ⊢
      linarith
    -- Apply Eq. (7) + Eq. (6):
    have heq7 := (root_active_line_target_ineq hδn_pos hδn_half hroot_n hbg hact_bg).2
    have hlam_sq_nn : 0 ≤ lineLambda G s₀ δ y i bg *
        ∑ a ∈ lineMenu G s₀ i bg, (menuCond G s₀ y i bg a - t_B.pmf a) ^ 2 :=
      mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [θ, e_sq] at hprelim_tB
    linarith [hmax_eq1, hmax_eq2]
  · -- SUBCASE A: No active line for player `i` (`perturbedScore = prelimScore` for player `i`)!
    push Not at hex_act
    have hinact := binding_floor_inactive_step hh hlow_mm hz_abs hf_z_le hDn_le
      hδn_pos hδn_half hδn_lt hroot_n hex_act
    have hC4_nn : 0 ≤ C_act1 * δSeq n ^ 4 :=
      mul_nonneg hC_f_pos.le (pow_nonneg hδn_pos.le 4)
    linarith only [hinact, hC4_nn]

/-- **Cardozo Section 7.1, Equation (9) (`safe_limit_rates`):**
At a nonregular `D ∈ priceBox G ℓ h` (`¬ PriceDescentAt`), along any root sequence
`(D_n, δ_n, y_n) → (D, 0⁺, x)` with `hazard G s₀ x = 0`, there exists `C_r > 0` such that:
1. `∀ᶠ n in atTop, hazard G s₀ (ySeq n) ≤ C_r * δSeq n ^ 4`, and
2. For every binding-floor player `i` (`D i = ℓ i - h / 2`), if `IsInMany G s₀ x`, then
   `∀ᶠ n in atTop, errSq G s₀ ℓ h (ySeq n) i ≤ C_r * δSeq n ^ 3`. -/
theorem safe_limit_rates
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hD : D ∈ priceBox G ℓ h)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D)
    {DSeq : ℕ → I → ℝ} {δSeq : ℕ → ℝ} {ySeq : ℕ → MixedRow A s₀} {x : MixedRow A s₀}
    (hseq : ∀ n, DSeq n ∈ priceBox G ℓ h ∧ 0 < δSeq n ∧ δSeq n < 1 / 2 ∧
      IsScoreRoot (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n)) (ySeq n))
    (hD_t : Tendsto DSeq atTop (nhds D))
    (hδ_t : Tendsto δSeq atTop (nhds 0))
    (hy_t : ∀ j a, Tendsto (fun n => (ySeq n j).pmf a) atTop (nhds ((x j).pmf a)))
    (hx_safe : IsSafeProduct G s₀ x) :
    ∃ C_r : ℝ, 0 < C_r ∧
      (∀ᶠ n in atTop, hazard G s₀ (ySeq n) ≤ C_r * δSeq n ^ 4) ∧
      (IsInMany G s₀ x → ∀ i : I, D i = ℓ i - h / 2 →
        ∀ᶠ n in atTop, errSq G s₀ ℓ h (ySeq n) i ≤ C_r * δSeq n ^ 3) := by
  classical
  obtain ⟨hxv, howner_tie⟩ :=
    safe_limit_soloScore_le_and_owner_tie hl hh hsmall hseq hD_t hδ_t hy_t hx_safe
  -- Collect a uniform constant `C_fl > 0` for Eq. (8) across all binding-floor players `i`:
  let bindSet : Finset I := Finset.univ.filter fun i => D i = ℓ i - h / 2
  have hex_fl : ∀ i ∈ bindSet, ∃ C_f : ℝ, 0 < C_f ∧ ∀ᶠ n in atTop,
      (1 / 2) * (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i -
        C_f * δSeq n ^ 4 ≤
        expectedExitReward G s₀ (ySeq n) i - hazard G s₀ (ySeq n) * DSeq n i :=
    fun i hi => binding_floor_score_ge hl hh hsmall hseq hD_t hδ_t hy_t hx_safe
      (Finset.mem_filter.mp hi).2
  let C_of (i : I) : ℝ := if hi : i ∈ bindSet then (hex_fl i hi).choose else 1
  let C_fl : ℝ := 1 + ∑ i ∈ bindSet, C_of i
  have hCfl_pos : 0 < C_fl := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i hi => ?_)
    dsimp only [C_of]; simp only [hi, ↓reduceDIte]; exact (hex_fl i hi).choose_spec.1.le
  have hev_fl_all : ∀ᶠ n in atTop, ∀ i ∈ bindSet,
      (1 / 2) * (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i -
        C_fl * δSeq n ^ 4 ≤
        expectedExitReward G s₀ (ySeq n) i - hazard G s₀ (ySeq n) * DSeq n i := by
    have hev_C : ∀ᶠ n in atTop, ∀ i ∈ bindSet,
        (1 / 2) * (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i -
          C_of i * δSeq n ^ 4 ≤
          expectedExitReward G s₀ (ySeq n) i - hazard G s₀ (ySeq n) * DSeq n i :=
      eventually_all_finset bindSet fun i hi => by
        have hCi_eq : C_of i = (hex_fl i hi).choose := by dsimp [C_of]; simp [hi]
        rw [hCi_eq]
        exact (hex_fl i hi).choose_spec.2
    refine hev_C.mono fun n hn i hi => ?_
    have hCi_le : C_of i ≤ C_fl := by
      dsimp only [C_fl]
      have h1 : C_of i ≤ ∑ j ∈ bindSet, C_of j := Finset.single_le_sum (fun j hj => by
        dsimp only [C_of]; simp only [hj, ↓reduceDIte]; exact (hex_fl j hj).choose_spec.1.le) hi
      linarith
    have h1 := hn i hi
    have hd4_nn : 0 ≤ δSeq n ^ 4 := by positivity
    nlinarith
  -- Step 1: Prove `∃ C_q > 0, ∀ᶠ n in atTop, hazard G s₀ (ySeq n) ≤ C_q * δSeq n ^ 4`.
  have hq_O4 : ∃ C_q : ℝ, 0 < C_q ∧
      ∀ᶠ n in atTop, hazard G s₀ (ySeq n) ≤ C_q * δSeq n ^ 4 := by
    by_contra! hunb
    have hfreq_m : ∀ m : ℕ, ∃ᶠ n in atTop,
        ((m : ℝ) + 1) * δSeq n ^ 4 < hazard G s₀ (ySeq n) :=
      fun m => hunb ((m : ℝ) + 1) (by positivity)
    obtain ⟨N_fl, hN_fl⟩ := Filter.eventually_atTop.mp hev_fl_all
    -- Build strictly monotone `φ : ℕ → ℕ` with `N_fl ≤ φ m` and `(m + 1) * δ^4 < hazard`.
    let stepFn : ℕ → ℕ → ℕ := fun m prev =>
      ((Filter.frequently_atTop.mp (hfreq_m m)) (max N_fl (prev + 1))).choose
    let φ : ℕ → ℕ := fun m => Nat.rec ((Filter.frequently_atTop.mp (hfreq_m 0)) N_fl).choose
      (fun k prev => stepFn (k + 1) prev) m
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      change φ k < stepFn (k + 1) (φ k)
      dsimp only [stepFn]
      have hspec :=
        ((Filter.frequently_atTop.mp (hfreq_m (k + 1))) (max N_fl (φ k + 1))).choose_spec.1
      have hmax_r := le_max_right N_fl (φ k + 1)
      omega
    have hφ_ge_Nfl : ∀ m : ℕ, N_fl ≤ φ m := fun m => by
      cases m with
      | zero => exact ((Filter.frequently_atTop.mp (hfreq_m 0)) N_fl).choose_spec.1
      | succ k =>
        have hspec :=
          ((Filter.frequently_atTop.mp (hfreq_m (k + 1))) (max N_fl (φ k + 1))).choose_spec.1
        exact le_trans (le_max_left _ _) hspec
    have hφ_gt : ∀ m : ℕ, ((m : ℝ) + 1) * δSeq (φ m) ^ 4 < hazard G s₀ (ySeq (φ m)) := fun m => by
      cases m with
      | zero =>
        dsimp only [φ]
        simpa using ((Filter.frequently_atTop.mp (hfreq_m 0)) N_fl).choose_spec.2
      | succ k =>
        change (((k + 1 : ℕ) : ℝ) + 1) * δSeq (stepFn (k + 1) (φ k)) ^ 4 <
          hazard G s₀ (ySeq (stepFn (k + 1) (φ k)))
        exact ((Filter.frequently_atTop.mp (hfreq_m (k + 1))) (max N_fl (φ k + 1))).choose_spec.2
    -- Apply `lemma_limit_regular` to `xSeq m := ySeq (φ m)`!
    apply hnd
    refine lemma_limit_regular hl hh hsmall gap hW hw hD hx_safe hxv
      (fun m => ySeq (φ m))
      (fun j a => (hy_t j a).comp hφ_mono.tendsto_atTop)
      (fun m => lt_of_le_of_lt (by positivity) (hφ_gt m))
      (fun i hDi ε hε => ?_)
      (fun i a hsh ⟨c₀, hc₀_pos, hfreq_sub⟩ => ?_)
    · -- Binding floor `D i = ℓ i - h / 2`: show `(ℓ i - h / 2 - ε) * q ≤ expectedExitReward`.
      have hi_bind : i ∈ bindSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hDi⟩
      have hDi_tend : Tendsto (fun m => DSeq (φ m) i) atTop (nhds (ℓ i - h / 2)) := by
        rw [← hDi]
        exact ((tendsto_pi_nhds.mp hD_t) i).comp hφ_mono.tendsto_atTop
      have hinv_tend : Tendsto (fun m : ℕ => C_fl / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlt_eps : ℓ i - h / 2 - ε / 2 < ℓ i - h / 2 := by linarith
      filter_upwards [hDi_tend.eventually (le_mem_nhds hlt_eps),
        hinv_tend.eventually (gt_mem_nhds (half_pos hε))] with m hDm hCm
      have hfl_m := hN_fl (φ m) (hφ_ge_Nfl m) i hi_bind
      have hnn_err : 0 ≤ (1 / 2) * (δSeq (φ m) * chiCutoff G s₀ ℓ (ySeq (φ m))) *
          errSq G s₀ ℓ h (ySeq (φ m)) i :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hseq (φ m)).2.1.le
          (chiCutoff_mem_Icc G s₀ ℓ _).1)) (errSq_nonneg G s₀ ℓ h _ i)
      have hq_m := hφ_gt m
      have hq_pos : 0 < hazard G s₀ (ySeq (φ m)) := lt_of_le_of_lt (by positivity) hq_m
      have hd4_le : C_fl * δSeq (φ m) ^ 4 ≤
          (C_fl / ((m : ℝ) + 1)) * hazard G s₀ (ySeq (φ m)) := by
        have h1 : δSeq (φ m) ^ 4 ≤ hazard G s₀ (ySeq (φ m)) / ((m : ℝ) + 1) :=
          ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans le_rfl
        calc C_fl * δSeq (φ m) ^ 4
            ≤ C_fl * (hazard G s₀ (ySeq (φ m)) / ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 hCfl_pos.le
          _ = (C_fl / ((m : ℝ) + 1)) * hazard G s₀ (ySeq (φ m)) := by ring
      have hcm_q : (C_fl / ((m : ℝ) + 1)) * hazard G s₀ (ySeq (φ m)) ≤
          (ε / 2) * hazard G s₀ (ySeq (φ m)) :=
        mul_le_mul_of_nonneg_right hCm.le hq_pos.le
      have hdm_q : (ℓ i - h / 2 - ε / 2) * hazard G s₀ (ySeq (φ m)) ≤
          hazard G s₀ (ySeq (φ m)) * DSeq (φ m) i := by
        nlinarith
      linarith
    · refine howner_tie i a hsh ?_
      rw [Filter.frequently_atTop] at hfreq_sub ⊢
      intro N₀
      obtain ⟨m, hm_ge, hm_le⟩ := hfreq_sub N₀
      refine ⟨φ m, le_trans hm_ge (hφ_mono.id_le m), ?_⟩
      have hq_m : 0 < hazard G s₀ (ySeq (φ m)) := lt_of_le_of_lt (by positivity) (hφ_gt m)
      nlinarith
  obtain ⟨C_q, hCq_pos, hev_q⟩ := hq_O4
  let M_D : ℝ := 2 * G.payoffBound + 2
  let C_r : ℝ := max C_q (2 * (C_fl + M_D * C_q))
  have hCr_pos : 0 < C_r := lt_of_lt_of_le hCq_pos (le_max_left _ _)
  refine ⟨C_r, hCr_pos, hev_q.mono fun n hn =>
    hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  intro hmany i hDi
  have hi_bind : i ∈ bindSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hDi⟩
  -- Since `IsInMany G s₀ x`, `manyPenalty G s₀ x = 0 < chiScale`, so eventually `chiCutoff = 1`.
  have hmp_tend : Tendsto (fun n => manyPenalty G s₀ (ySeq n)) atTop (nhds 0) := by
    rw [← (manyPenalty_eq_zero_iff G s₀ x).mpr hmany]
    unfold manyPenalty
    split_ifs with hne
    · refine finset_tendsto_inf' hne fun t _ => ?_
      unfold tupleHazardSum
      have ht0 := tendsto_productD_expect_of_pmf hy_t (exitProb G s₀)
      have ht1 := tendsto_productD_expect_of_pmf
        (tendsto_soloRow_pmf_of_pmf hy_t t.1 t.2.2.1) (exitProb G s₀)
      have ht2 := tendsto_productD_expect_of_pmf
        (tendsto_soloRow_pmf_of_pmf hy_t t.1 t.2.2.2.1) (exitProb G s₀)
      have ht3 := tendsto_productD_expect_of_pmf
        (tendsto_soloRow_pmf_of_pmf hy_t t.2.1 t.2.2.2.2.1) (exitProb G s₀)
      have ht4 := tendsto_productD_expect_of_pmf
        (tendsto_soloRow_pmf_of_pmf hy_t t.2.1 t.2.2.2.2.2) (exitProb G s₀)
      exact (((ht0.add ht1).add ht2).add ht3).add ht4
    · exact tendsto_const_nhds
  filter_upwards [hev_fl_all, hev_q,
    hmp_tend.eventually (ge_mem_nhds (chiScale_pos G s₀ ℓ))] with n hfl hqn hmpn
  have hchi1 : chiCutoff G s₀ ℓ (ySeq n) = 1 := chiCutoff_eq_one_of_manyPenalty_le G s₀ ℓ hmpn
  have hfl_i := hfl i hi_bind
  rw [hchi1, mul_one] at hfl_i
  -- Bound `expectedExitReward (ySeq n) i - hazard (ySeq n) * DSeq n i ≤ M_D * hazard (ySeq n)`!
  have hrew_bnd : expectedExitReward G s₀ (ySeq n) i - hazard G s₀ (ySeq n) * DSeq n i ≤
      M_D * hazard G s₀ (ySeq n) := by
    have h1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (ySeq n) i)).2
    have h2 : -(G.payoffBound + 1) ≤ DSeq n i := by
      have := (hseq n).1.1 i; have := (abs_le.mp (hl i).1).1; linarith
    have hq_nn := hazard_nonneg G s₀ (ySeq n)
    dsimp only [M_D]
    nlinarith [G.payoffBound_nonneg]
  have hmul_d : (1 / 2) * δSeq n * errSq G s₀ ℓ h (ySeq n) i ≤
      (C_fl + M_D * C_q) * δSeq n ^ 4 := by
    have hMD_nn : 0 ≤ M_D := by dsimp [M_D]; have := G.payoffBound_nonneg; positivity
    have : M_D * hazard G s₀ (ySeq n) ≤ M_D * (C_q * δSeq n ^ 4) :=
      mul_le_mul_of_nonneg_left hqn hMD_nn
    linarith
  have hδ_pos := (hseq n).2.1
  have herr_le : errSq G s₀ ℓ h (ySeq n) i ≤ 2 * (C_fl + M_D * C_q) * δSeq n ^ 3 := by
    have h1 : δSeq n * errSq G s₀ ℓ h (ySeq n) i ≤
        δSeq n * (2 * (C_fl + M_D * C_q) * δSeq n ^ 3) := by linarith
    exact le_of_mul_le_mul_left h1 hδ_pos
  exact herr_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end LimitingGraph

end Uniform.Frontier.Cardozo
