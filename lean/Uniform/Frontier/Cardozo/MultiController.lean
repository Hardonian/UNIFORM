/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.BlockMotion

/-!
# Excluding protected products with multiple controllers (Cardozo, Section 4)

Formalizes Section 4 of Marcos Cardozo (Dec 2026, `arXiv:2612.27766v1`):
1. Coordinatewise `productD` telescoping Lipschitz bound (`abs_productD_expect_sub_le`) and
   classification of `IsInMany` (`≥ 2` controllers) into safe two-mixer approximations
   (`HasSafeTwoMixerApprox`) versus pure absorbing-pair vertices (`many_dichotomy`).
2. **Lemma 4 (`lemma_lottery_localMin`, §4.1)**: Fixed-depth jointly controlled lottery
   (`lotteryTree`) proving local convexity of `treePrice` near `D`, so nonregularity implies a
   relative local minimum on `priceBox G ℓ h`.
3. **Lemma 5 (`lemma_pair_localMin`, §4.2)**: Finite-tree excess-response zeroing
   (`exists_zero_penalty_near`), coordinate-slice convexity via `slice_price_le`, slice minimality
   via `slice_min_of_no_descent`, and first-floor descent via `first_floor_segment` +
   `lemma_motion_descent`.
4. **Regular-Point Incidence (`regular_incidence`) & Mountain-Pass Clopen Separation
   (`clopen_contradicts_sInf_connect`, §4.3)**: Reusable topological sublevel tools shared between
   Section 4.3 and Section 8.3, culminating in **Proposition 1 (`multiController_regular`)**.
-/

@[expose] public noncomputable section

open Finset Filter Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Product Expectation Telescoping & Multi-Controller Dichotomy -/

section Dichotomy

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Hybrid product row using `y` on `T` and `x` outside `T`. -/
def rowHybrid {s₀ : S} (x y : MixedRow A s₀) (T : Finset I) : MixedRow A s₀ :=
  fun i => if i ∈ T then y i else x i

/-- Coordinatewise `L^1` variation bound for
`(FinDist.productD y).expect f - (FinDist.productD x).expect f`. -/
theorem abs_productD_expect_sub_le {s₀ : S} (x y : MixedRow A s₀)
    {f : JointAction A s₀ → ℝ} {M : ℝ} (_hM_nn : 0 ≤ M) (hf : ∀ b, |f b| ≤ M) :
    |(FinDist.productD y).expect f - (FinDist.productD x).expect f| ≤
      M * ∑ i : I, ∑ a : A s₀ i, |(y i).pmf a - (x i).pmf a| := by
  classical
  suffices hT : ∀ T : Finset I,
      |(FinDist.productD (rowHybrid x y T)).expect f - (FinDist.productD x).expect f| ≤
        M * ∑ i ∈ T, ∑ a : A s₀ i, |(y i).pmf a - (x i).pmf a| by
    have huniv : rowHybrid x y Finset.univ = y := by funext i; simp [rowHybrid]
    simpa [huniv] using hT Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have hemp : rowHybrid x y ∅ = x := by funext i; simp [rowHybrid]
    simp [hemp]
  | insert j T₀ hj ih =>
    have hins : rowHybrid x y (insert j T₀) = Function.update (rowHybrid x y T₀) j (y j) := by
      funext i
      unfold rowHybrid
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hbase : rowHybrid x y T₀ = Function.update (rowHybrid x y T₀) j (x j) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [rowHybrid, hj]
      · simp [hij]
    let w := rowHybrid x y T₀
    let F : A s₀ j → ℝ := fun a => (FinDist.productD (soloRow w j a)).expect f
    have hF_le : ∀ a : A s₀ j, |F a| ≤ M := fun a => (FinDist.productD _).abs_expect_le hf
    have hstep : |(FinDist.productD (rowHybrid x y (insert j T₀))).expect f -
        (FinDist.productD w).expect f| ≤
        M * ∑ a : A s₀ j, |(y j).pmf a - (x j).pmf a| := by
      have h1 := FinDist.expect_productD_update w j (y j) f
      have h2 := FinDist.expect_productD_update w j (x j) f
      rw [← hins] at h1
      rw [← hbase] at h2
      have hsub_eq : (FinDist.productD (rowHybrid x y (insert j T₀))).expect f -
          (FinDist.productD w).expect f =
          ∑ a : A s₀ j, ((y j).pmf a - (x j).pmf a) * F a := by
        have hsolo : ∀ a : A s₀ j,
            (FinDist.productD (Function.update w j (FinDist.pure a))).expect f = F a := by
          intro a
          dsimp only [F]
          congr 2
        rw [h1, h2, FinDist.expect_congr _ hsolo, FinDist.expect_congr _ hsolo]
        unfold FinDist.expect
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsub_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hF_le a) (abs_nonneg _)
    rw [Finset.sum_insert hj, mul_add]
    calc |(FinDist.productD (rowHybrid x y (insert j T₀))).expect f -
            (FinDist.productD x).expect f|
        ≤ |(FinDist.productD (rowHybrid x y (insert j T₀))).expect f -
            (FinDist.productD w).expect f| +
          |(FinDist.productD w).expect f - (FinDist.productD x).expect f| :=
          abs_sub_le _ _ _
      _ ≤ M * ∑ a : A s₀ j, |(y j).pmf a - (x j).pmf a| +
          M * ∑ i ∈ T₀, ∑ a : A s₀ i, |(y i).pmf a - (x i).pmf a| :=
          add_le_add hstep ih

/-- Corollary for `soloScore` perturbation when `|(y j).pmf a - (x j).pmf a| ≤ δ`. -/
lemma abs_soloScore_sub_le_of_pmf_close (G : Game A) (s₀ : S)
    (x y : MixedRow A s₀) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hclose : ∀ j a, |(y j).pmf a - (x j).pmf a| ≤ δ)
    (i : I) (a : A s₀ i) (s : ℝ) :
    |soloScore G s₀ y i a s - soloScore G s₀ x i a s| ≤
      (G.payoffBound + |s|) * (∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * δ := by
  let f : JointAction A s₀ → ℝ := fun b => exitReward G s₀ i b - exitProb G s₀ b * s
  have hM_nn : 0 ≤ G.payoffBound + |s| := add_nonneg G.payoffBound_nonneg (abs_nonneg s)
  have hf : ∀ b, |f b| ≤ G.payoffBound + |s| := fun b => by
    calc |exitReward G s₀ i b - exitProb G s₀ b * s|
        ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * s| := abs_sub _ _
      _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * |s| := by
          refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
          rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
      _ = exitProb G s₀ b * (G.payoffBound + |s|) := by ring
      _ ≤ 1 * (G.payoffBound + |s|) := mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) hM_nn
      _ = G.payoffBound + |s| := one_mul _
  unfold soloScore
  have h1 := abs_productD_expect_sub_le (soloRow x i a) (soloRow y i a) hM_nn hf
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM_nn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ a' : A s₀ j, |(soloRow y i a j).pmf a' - (soloRow x i a j).pmf a'|
      ≤ ∑ _a' : A s₀ j, δ := by
        refine Finset.sum_le_sum fun a' _ => ?_
        unfold soloRow
        by_cases hji : j = i
        · subst hji; simp [hδ_nn]
        · simp [Function.update_of_ne hji, hclose j a']
    _ = (Fintype.card (A s₀ j) : ℝ) * δ := by simp

/-- Cardozo Section 4: `x ∈ many` means `x` is safe and at least two distinct players are
controllers at `x`. -/
def IsInMany (G : Game A) (s₀ : S) (x : MixedRow A s₀) : Prop :=
  IsSafeProduct G s₀ x ∧ ∃ i j : I, i ≠ j ∧ IsController G s₀ x i ∧ IsController G s₀ x j

/-- Safe two-mixer approximation property (satisfied by every `x ∈ S_□`, Cardozo §4.1). -/
def HasSafeTwoMixerApprox (G : Game A) (s₀ : S) (x : MixedRow A s₀) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂),
      i₁ ≠ i₂ ∧ IsSafeProduct G s₀ y ∧
      (∀ i a, |(y i).pmf a - (x i).pmf a| ≤ ε) ∧
      0 < (y i₁).pmf c₁ ∧ (y i₁).pmf c₁ ≤ 1 / 2 ∧
      0 < (y i₂).pmf c₂ ∧ (y i₂).pmf c₂ ≤ 1 / 2

/-- Every finite distribution is either a point mass (`pmf c = 1`) or assigns mass in `(0, 1/2]`
to some outcome. -/
lemma pure_or_exists_pos_le_half {B : Type*} [Fintype B] (d : FinDist B) :
    (∃ c : B, d.pmf c = 1) ∨ (∃ c : B, 0 < d.pmf c ∧ d.pmf c ≤ 1 / 2) := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : B, 0 < d.pmf c₀ := by
    by_contra! hall
    have h := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hall b)
    rw [d.sum_one] at h
    linarith
  rcases le_or_gt (d.pmf c₀) (1 / 2) with hle | hgt
  · exact Or.inr ⟨c₀, hc₀, hle⟩
  · have hle1 : d.pmf c₀ ≤ 1 :=
      (Finset.single_le_sum (fun b _ => d.nonneg b) (Finset.mem_univ c₀)).trans d.sum_one.le
    rcases hle1.eq_or_lt with heq1 | hlt1
    · exact Or.inl ⟨c₀, heq1⟩
    · right
      have hrest_pos : 0 < ∑ b ∈ Finset.univ.erase c₀, d.pmf b := by
        have := Finset.add_sum_erase Finset.univ d.pmf (Finset.mem_univ c₀)
        rw [d.sum_one] at this
        linarith
      obtain ⟨c₁, hc₁_er, hc₁_pos⟩ : ∃ c₁ ∈ Finset.univ.erase c₀, 0 < d.pmf c₁ := by
        by_contra! hall
        have h := Finset.sum_nonpos (fun b hb => hall b hb)
        linarith
      have hc₁_le : d.pmf c₁ ≤ 1 / 2 := by
        have hsum_er : d.pmf c₀ + ∑ b ∈ Finset.univ.erase c₀, d.pmf b = 1 := by
          rw [Finset.add_sum_erase Finset.univ d.pmf (Finset.mem_univ c₀), d.sum_one]
        have hsingle := Finset.single_le_sum (fun b _ => d.nonneg b) hc₁_er
        linarith
      exact ⟨c₁, hc₁_pos, hc₁_le⟩

lemma eq_pure_of_pmf_eq_one {B : Type*} [Fintype B] [DecidableEq B]
    (d : FinDist B) {c : B} (hc : d.pmf c = 1) :
    d = FinDist.pure c := by
  have hsum : d.pmf c + ∑ b ∈ Finset.univ.erase c, d.pmf b = 1 := by
    rw [Finset.add_sum_erase Finset.univ d.pmf (Finset.mem_univ c), d.sum_one]
  have her0 : ∑ b ∈ Finset.univ.erase c, d.pmf b = 0 := by linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => d.nonneg b).mp her0
  ext b
  by_cases hbc : b = c
  · subst hbc; simp [FinDist.pure, hc]
  · simp [FinDist.pure, Ne.symm hbc, hall0 b (Finset.mem_erase.mpr ⟨hbc, Finset.mem_univ b⟩)]

lemma abs_rareSwitch_pmf_sub_le {s₀ : S} (x : MixedRow A s₀) (i : I) (a₀ : A s₀ i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : I) (a : A s₀ j) :
    |(rareSwitch x i a₀ t ht j).pmf a - (x j).pmf a| ≤ t := by
  classical
  unfold rareSwitch
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    have h1 : (1 - t) * (x j).pmf a + t * (FinDist.pure a₀).pmf a - (x j).pmf a =
        t * ((FinDist.pure a₀).pmf a - (x j).pmf a) := by ring
    rw [h1, abs_mul, abs_of_nonneg ht.1]
    refine mul_le_of_le_one_right ht.1 ?_
    have hp0 := (FinDist.pure a₀).nonneg a
    have hp1 : (FinDist.pure a₀).pmf a ≤ 1 := by
      simp only [FinDist.pure]; split_ifs <;> norm_num
    have hx0 := (x j).nonneg a
    have hx1 : (x j).pmf a ≤ 1 :=
      (Finset.single_le_sum (fun b _ => (x j).nonneg b) (Finset.mem_univ a)).trans (x j).sum_one.le
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · simp [Function.update_of_ne hji, ht.1]

/-- **Cardozo Section 4 Dichotomy (`many_dichotomy`):**
Every `x` with `IsInMany G s₀ x` either admits arbitrarily close safe two-mixer approximations
(`HasSafeTwoMixerApprox G s₀ x`), OR is pure (`x = fun i => FinDist.pure (v₀ i)`) with two
distinct controllers whose safe alternative actions jointly absorb. -/
theorem many_dichotomy {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hmany : IsInMany G s₀ x) :
    HasSafeTwoMixerApprox G s₀ x ∨
    ∃ (v₀ : JointAction A s₀) (i₁ i₂ : I) (a₁ : A s₀ i₁) (a₂ : A s₀ i₂),
      (x = fun i => by classical exact FinDist.pure (v₀ i)) ∧
      i₁ ≠ i₂ ∧ a₁ ≠ v₀ i₁ ∧ a₂ ≠ v₀ i₂ ∧
      soloHazard G s₀ x i₁ a₁ = 0 ∧ soloHazard G s₀ x i₂ a₂ = 0 ∧
      0 < hazard G s₀ (soloRow (soloRow x i₁ a₁) i₂ a₂) := by
  classical
  obtain ⟨hx, j₁, j₂, hj_ne, hcj₁, hcj₂⟩ := hmany
  by_cases hpure_all : ∀ i : I, ∃ v_i : A s₀ i, (x i).pmf v_i = 1
  · choose v₀ hv₀ using hpure_all
    have hx_eq : x = fun i => FinDist.pure (v₀ i) :=
      funext fun i => eq_pure_of_pmf_eq_one (x i) (hv₀ i)
    obtain ⟨u₁, w₁, huw₁, hu₁, hw₁⟩ := hcj₁
    obtain ⟨a₁, ha₁_ne, ha₁_safe⟩ : ∃ a₁ : A s₀ j₁, a₁ ≠ v₀ j₁ ∧ soloHazard G s₀ x j₁ a₁ = 0 := by
      by_cases h1 : u₁ = v₀ j₁
      · exact ⟨w₁, fun h2 => huw₁ (h1.trans h2.symm), hw₁⟩
      · exact ⟨u₁, h1, hu₁⟩
    obtain ⟨u₂, w₂, huw₂, hu₂, hw₂⟩ := hcj₂
    obtain ⟨a₂, ha₂_ne, ha₂_safe⟩ : ∃ a₂ : A s₀ j₂, a₂ ≠ v₀ j₂ ∧ soloHazard G s₀ x j₂ a₂ = 0 := by
      by_cases h1 : u₂ = v₀ j₂
      · exact ⟨w₂, fun h2 => huw₂ (h1.trans h2.symm), hw₂⟩
      · exact ⟨u₂, h1, hu₂⟩
    rcases (hazard_nonneg G s₀ (soloRow (soloRow x j₁ a₁) j₂ a₂)).eq_or_lt with h0 | hpos
    · left
      intro ε hε
      let t := min (ε / 2) (1 / 2)
      have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, (min_le_right _ _).trans (by norm_num)⟩
      let y1 := rareSwitch x j₁ a₁ t ht_Icc
      let y := rareSwitch y1 j₂ a₂ t ht_Icc
      have hy_safe : IsSafeProduct G s₀ y := by
        unfold IsSafeProduct hazard
        dsimp only [y, y1]
        rw [expect_two_switches x hj_ne a₁ a₂ t ht_Icc]
        unfold switchPolynomial
        change (1 - t) * ((1 - t) * hazard G s₀ x + t * soloHazard G s₀ x j₁ a₁) +
          t * ((1 - t) * soloHazard G s₀ x j₂ a₂ +
            t * hazard G s₀ (soloRow (soloRow x j₁ a₁) j₂ a₂)) = 0
        rw [hx, ha₁_safe, ha₂_safe, ← h0]
        ring
      have hy_c1 : (y j₁).pmf a₁ = t := by
        have hx_a1 : (x j₁).pmf a₁ = 0 := by
          rw [hx_eq]; simp [FinDist.pure, Ne.symm ha₁_ne]
        dsimp only [y, y1]
        unfold rareSwitch
        simp [Function.update_of_ne hj_ne, Function.update_self, hx_a1, FinDist.pure]
      have hy_c2 : (y j₂).pmf a₂ = t := by
        have hx_a2 : (x j₂).pmf a₂ = 0 := by
          rw [hx_eq]; simp [FinDist.pure, Ne.symm ha₂_ne]
        dsimp only [y, y1]
        unfold rareSwitch
        simp [Function.update_self, Function.update_of_ne hj_ne.symm, hx_a2, FinDist.pure]
      refine ⟨y, j₁, j₂, a₁, a₂, hj_ne, hy_safe, fun i a => ?_,
        by rw [hy_c1]; exact ht0, by rw [hy_c1]; exact min_le_right _ _,
        by rw [hy_c2]; exact ht0, by rw [hy_c2]; exact min_le_right _ _⟩
      calc |(y i).pmf a - (x i).pmf a|
          ≤ |(y i).pmf a - (y1 i).pmf a| + |(y1 i).pmf a - (x i).pmf a| := abs_sub_le _ _ _
        _ ≤ t + t := add_le_add (abs_rareSwitch_pmf_sub_le y1 j₂ a₂ t ht_Icc i a)
            (abs_rareSwitch_pmf_sub_le x j₁ a₁ t ht_Icc i a)
        _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = ε := add_halves ε
    · right
      exact ⟨v₀, j₁, j₂, a₁, a₂, hx_eq, hj_ne, ha₁_ne, ha₂_ne, ha₁_safe, ha₂_safe, hpos⟩
  · left
    push Not at hpure_all
    obtain ⟨i₁, hi₁_np⟩ := hpure_all
    obtain ⟨c₁, hc₁_pos, hc₁_half⟩ := (pure_or_exists_pos_le_half (x i₁)).resolve_left
      fun ⟨c, hc⟩ => hi₁_np c hc
    obtain ⟨i₂, hi_ne, hci₂⟩ : ∃ i₂ : I, i₁ ≠ i₂ ∧ IsController G s₀ x i₂ := by
      by_cases h1 : i₁ = j₁
      · exact ⟨j₂, h1 ▸ hj_ne, hcj₂⟩
      · exact ⟨j₁, h1, hcj₁⟩
    rcases pure_or_exists_pos_le_half (x i₂) with ⟨v₂, hv₂⟩ | ⟨c₂, hc₂_pos, hc₂_half⟩
    · obtain ⟨u₂, w₂, huw₂, hu₂, hw₂⟩ := hci₂
      obtain ⟨c₂, hc₂_ne, hc₂_safe⟩ :
          ∃ c₂ : A s₀ i₂, c₂ ≠ v₂ ∧ soloHazard G s₀ x i₂ c₂ = 0 := by
        by_cases h1 : u₂ = v₂
        · exact ⟨w₂, fun h2 => huw₂ (h1.trans h2.symm), hw₂⟩
        · exact ⟨u₂, h1, hu₂⟩
      have hx_c2 : (x i₂).pmf c₂ = 0 := by
        have hp := eq_pure_of_pmf_eq_one (x i₂) hv₂
        rw [hp]; simp [FinDist.pure, Ne.symm hc₂_ne]
      intro ε hε
      let t := min ε (1 / 2)
      have ht0 : 0 < t := lt_min hε (by norm_num)
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, (min_le_right _ _).trans (by norm_num)⟩
      let y := rareSwitch x i₂ c₂ t ht_Icc
      have hy_safe : IsSafeProduct G s₀ y := by
        unfold IsSafeProduct hazard
        rw [expect_rareSwitch]
        change (1 - t) * hazard G s₀ x + t * soloHazard G s₀ x i₂ c₂ = 0
        rw [hx, hc₂_safe]; ring
      have hy_c1 : (y i₁).pmf c₁ = (x i₁).pmf c₁ := by
        dsimp only [y]; unfold rareSwitch; simp [Function.update_of_ne hi_ne]
      have hy_c2 : (y i₂).pmf c₂ = t := by
        dsimp only [y]; unfold rareSwitch; simp [Function.update_self, hx_c2, FinDist.pure]
      exact ⟨y, i₁, i₂, c₁, c₂, hi_ne, hy_safe,
        fun i a => (abs_rareSwitch_pmf_sub_le x i₂ c₂ t ht_Icc i a).trans (min_le_left _ _),
        by rw [hy_c1]; exact hc₁_pos, by rw [hy_c1]; exact hc₁_half,
        by rw [hy_c2]; exact ht0, by rw [hy_c2]; exact min_le_right _ _⟩
    · intro ε hε
      exact ⟨x, i₁, i₂, c₁, c₂, hi_ne, hx, fun _ _ => by simp [hε.le],
        hc₁_pos, hc₁_half, hc₂_pos, hc₂_half⟩

end Dichotomy

/-! ## 2. Jointly Controlled Biased-Coin Lottery & Cardozo Lemma 4 (`lottery`) -/

section Lottery

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Expectation of a product of two distinct player coordinates under `FinDist.productD`. -/
lemma expect_productD_two_coords {s₀ : S} (z : MixedRow A s₀)
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (f₁ : A s₀ i₁ → ℝ) (f₂ : A s₀ i₂ → ℝ) :
    (FinDist.productD z).expect (fun b => f₁ (b i₁) * f₂ (b i₂)) =
      (z i₁).expect f₁ * (z i₂).expect f₂ := by
  classical
  have h := FinDist.expect_productD_update z i₁ (z i₁) (fun b => f₁ (b i₁) * f₂ (b i₂))
  rw [Function.update_eq_self] at h
  rw [h]
  have hinner : ∀ a₁ : A s₀ i₁,
      (FinDist.productD (Function.update z i₁ (FinDist.pure a₁))).expect
        (fun b => f₁ (b i₁) * f₂ (b i₂)) =
      (z i₂).expect f₂ * f₁ a₁ := by
    intro a₁
    let w := Function.update z i₁ (FinDist.pure a₁)
    have hc : (FinDist.productD w).expect (fun b => f₁ (b i₁) * f₂ (b i₂)) =
        (FinDist.productD w).expect (fun b => f₁ a₁ * f₂ (b i₂)) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      by_cases hb : b i₁ = a₁
      · rw [hb]
      · have h0 : (FinDist.productD w).pmf b = 0 := by
          unfold FinDist.productD; dsimp only
          exact Finset.prod_eq_zero (Finset.mem_univ i₁)
            (by simp [w, Function.update_self, FinDist.pure, Ne.symm hb])
        rw [h0, zero_mul, zero_mul]
    rw [hc, FinDist.expect_mul_const, expect_productD_coord w i₂ f₂]
    have hw2 : w i₂ = z i₂ := Function.update_of_ne hne.symm _ _
    rw [hw2, mul_comm]
  rw [(z i₁).expect_congr hinner, FinDist.expect_mul_const, mul_comm]

/-- Centered `[-1, 1]` coin value for an event of probability `ρ ∈ (0, 1/2]`. -/
def coinVal {B : Type*} [Fintype B] (d : FinDist B) (c : B) (a : B) : ℝ := by
  classical
  exact if a = c then 1 else -(d.pmf c) / (1 - d.pmf c)

lemma coinVal_abs_le_one {B : Type*} [Fintype B] (d : FinDist B) (c : B)
    (h0 : 0 < d.pmf c) (hhalf : d.pmf c ≤ 1 / 2) (a : B) :
    |coinVal d c a| ≤ 1 := by
  classical
  unfold coinVal
  split_ifs
  · norm_num
  · rw [abs_div, abs_neg, abs_of_pos h0, abs_of_pos (by linarith), div_le_one (by linarith)]
    linarith

lemma coinVal_expect_zero {B : Type*} [Fintype B] (d : FinDist B) (c : B)
    (hhalf : d.pmf c ≤ 1 / 2) :
    d.expect (coinVal d c) = 0 := by
  classical
  unfold FinDist.expect coinVal
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [↓reduceIte, mul_one]
  have hne : ∀ b ∈ Finset.univ.erase c,
      d.pmf b * (if b = c then (1 : ℝ) else -(d.pmf c) / (1 - d.pmf c)) =
        d.pmf b * (-(d.pmf c) / (1 - d.pmf c)) := by
    intro b hb
    simp [(Finset.mem_erase.mp hb).1]
  rw [Finset.sum_congr rfl hne, ← Finset.sum_mul]
  have her : ∑ b ∈ Finset.univ.erase c, d.pmf b = 1 - d.pmf c := by
    have := Finset.add_sum_erase Finset.univ d.pmf (Finset.mem_univ c)
    rw [d.sum_one] at this
    linarith
  rw [her, mul_div_cancel₀ _ (by linarith)]
  ring

/-- Solan–Solan–Solan (2020) / Cardozo §4.1 state transition on `[0, 1]`, with `0` and `1`
as exact absorbing fixed points. -/
def lotNext {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (s : ℝ) (b : JointAction A s₀) : ℝ :=
  let uw := coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂)
  if s ≤ 1 / 2 then s - s * uw else s + (1 - s) * uw

lemma lotNext_zero {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (b : JointAction A s₀) :
    lotNext y i₁ i₂ c₁ c₂ 0 b = 0 := by
  unfold lotNext
  norm_num

lemma lotNext_one {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (b : JointAction A s₀) :
    lotNext y i₁ i₂ c₁ c₂ 1 b = 1 := by
  unfold lotNext
  norm_num

lemma lotNext_mem_Icc {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (h10 : 0 < (y i₁).pmf c₁) (h1h : (y i₁).pmf c₁ ≤ 1 / 2)
    (h20 : 0 < (y i₂).pmf c₂) (h2h : (y i₂).pmf c₂ ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : JointAction A s₀) :
    lotNext y i₁ i₂ c₁ c₂ s b ∈ Set.Icc (0 : ℝ) 1 := by
  have hu := coinVal_abs_le_one (y i₁) c₁ h10 h1h (b i₁)
  have hw := coinVal_abs_le_one (y i₂) c₂ h20 h2h (b i₂)
  have huw : |coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂)| ≤ 1 := by
    rw [abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul hu hw (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨huw_lo, huw_hi⟩ := abs_le.mp huw
  unfold lotNext
  dsimp only
  split_ifs with hle
  · exact ⟨by nlinarith [hs.1], by nlinarith [hs.1]⟩
  · push Not at hle
    exact ⟨by nlinarith [hs.2], by nlinarith [hs.2]⟩

lemma lotNext_hit_of_both {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I)
    (c₁ : A s₀ i₁) (c₂ : A s₀ i₂) (s : ℝ) {b : JointAction A s₀}
    (hb1 : b i₁ = c₁) (hb2 : b i₂ = c₂) :
    lotNext y i₁ i₂ c₁ c₂ s b = 0 ∨ lotNext y i₁ i₂ c₁ c₂ s b = 1 := by
  classical
  have huw : coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂) = 1 := by
    simp [coinVal, hb1, hb2]
  unfold lotNext
  dsimp only
  rw [huw]
  split_ifs <;> [left; right] <;> ring

lemma expect_lotNext_eq {s₀ : S} (z y : MixedRow A s₀) {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (h1h : (y i₁).pmf c₁ ≤ 1 / 2) (h2h : (y i₂).pmf c₂ ≤ 1 / 2)
    (hor : z i₁ = y i₁ ∨ z i₂ = y i₂) (s : ℝ) :
    (FinDist.productD z).expect (fun b => lotNext y i₁ i₂ c₁ c₂ s b) = s := by
  have huw0 : (FinDist.productD z).expect
      (fun b => coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂)) = 0 := by
    rw [expect_productD_two_coords z hne]
    rcases hor with h1 | h2
    · rw [h1, coinVal_expect_zero (y i₁) c₁ h1h, zero_mul]
    · rw [h2, coinVal_expect_zero (y i₂) c₂ h2h, mul_zero]
  unfold lotNext
  dsimp only
  split_ifs with hle
  · have hfn : (fun b : JointAction A s₀ =>
        s - s * (coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂))) =
        fun b => s + (-s) * (coinVal (y i₁) c₁ (b i₁) * coinVal (y i₂) c₂ (b i₂)) := by
      funext b; ring
    rw [FinDist.expect_congr _ (fun b => congrFun hfn b), FinDist.expect_add,
      FinDist.expect_const, FinDist.expect_mul_const, huw0, mul_zero, add_zero]
  · rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_mul_const,
      huw0, mul_zero, add_zero]

/-- Fixed-depth (`N + d`) lottery tree selecting between padded suffixes `r₀` (`s = 0`),
`r₁` (`s = 1`), and `safeLeaf x` (timeout or off-support draw). -/
def lotteryTree {s₀ : S} (x y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (r₀ r₁ : History A → MixedRow A s₀) : ℕ → ℝ → History A → MixedRow A s₀
  | 0, s => if s = 0 then r₀ else if s = 1 then r₁ else safeLeaf x
  | N + 1, s =>
    branchRow y fun b =>
      if ∃ j : I, (y j).pmf (b j) = 0 then safeLeaf x
      else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b)

def lotProb0 {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂) :
    ℕ → ℝ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | N + 1, s => (FinDist.productD y).expect fun b =>
      lotProb0 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b)

def lotProb1 {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂) :
    ℕ → ℝ → ℝ
  | 0, s => if s = 1 then 1 else 0
  | N + 1, s => (FinDist.productD y).expect fun b =>
      lotProb1 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b)

def lotProbInt {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂) :
    ℕ → ℝ → ℝ
  | 0, s => if s = 0 then 0 else if s = 1 then 0 else 1
  | N + 1, s => (FinDist.productD y).expect fun b =>
      lotProbInt y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b)

lemma lotProbInt_zero_of_endpoint {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I)
    (c₁ : A s₀ i₁) (c₂ : A s₀ i₂) :
    ∀ (N : ℕ) {s : ℝ}, (s = 0 ∨ s = 1) → lotProbInt y i₁ i₂ c₁ c₂ N s = 0
  | 0, _, hs => by rcases hs with rfl | rfl <;> simp [lotProbInt]
  | N + 1, _, hs => by
    unfold lotProbInt
    rcases hs with rfl | rfl
    · simp_rw [lotNext_zero, lotProbInt_zero_of_endpoint y i₁ i₂ c₁ c₂ N (Or.inl rfl),
        FinDist.expect_const]
    · simp_rw [lotNext_one, lotProbInt_zero_of_endpoint y i₁ i₂ c₁ c₂ N (Or.inr rfl),
        FinDist.expect_const]

lemma lotProb_moments {s₀ : S} (y : MixedRow A s₀) {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (h10 : 0 < (y i₁).pmf c₁) (h1h : (y i₁).pmf c₁ ≤ 1 / 2)
    (h20 : 0 < (y i₂).pmf c₂) (h2h : (y i₂).pmf c₂ ≤ 1 / 2) :
    ∀ (N : ℕ) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ lotProbInt y i₁ i₂ c₁ c₂ N s ∧
      lotProbInt y i₁ i₂ c₁ c₂ N s ≤ (1 - (y i₁).pmf c₁ * (y i₂).pmf c₂) ^ N ∧
      lotProb0 y i₁ i₂ c₁ c₂ N s + lotProb1 y i₁ i₂ c₁ c₂ N s +
        lotProbInt y i₁ i₂ c₁ c₂ N s = 1 ∧
      lotProb1 y i₁ i₂ c₁ c₂ N s ≤ s ∧
      s ≤ lotProb1 y i₁ i₂ c₁ c₂ N s + lotProbInt y i₁ i₂ c₁ c₂ N s
  | 0, s, hs => by
    simp only [lotProb0, lotProb1, lotProbInt, pow_zero]
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · by_cases hs1 : s = 1
      · subst hs1; norm_num
      · simp only [hs0, hs1, ↓reduceIte]
        exact ⟨zero_le_one, le_rfl, by ring, hs.1, by linarith [hs.2]⟩
  | N + 1, s, hs => by
    have ih (b : JointAction A s₀) :=
      lotProb_moments y hne c₁ c₂ h10 h1h h20 h2h N
        (lotNext_mem_Icc y i₁ i₂ c₁ c₂ h10 h1h h20 h2h hs b)
    have hexp_s := expect_lotNext_eq y y hne c₁ c₂ h1h h2h (Or.inl rfl) s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun b _ =>
        mul_nonneg ((FinDist.productD y).nonneg b) (ih b).1
    · -- On `{b i₁ = c₁ ∧ b i₂ = c₂}`, `lotNext ∈ {0, 1}`, so `lotProbInt = 0`!
      classical
      let hitInd : JointAction A s₀ → ℝ := fun b =>
        (if b i₁ = c₁ then (1 : ℝ) else 0) * (if b i₂ = c₂ then (1 : ℝ) else 0)
      have hhit_exp : (FinDist.productD y).expect hitInd =
          (y i₁).pmf c₁ * (y i₂).pmf c₂ := by
        dsimp only [hitInd]
        rw [expect_productD_two_coords y hne
          (fun a => if a = c₁ then (1 : ℝ) else 0) (fun a => if a = c₂ then (1 : ℝ) else 0)]
        have h1 : (y i₁).expect (fun a => if a = c₁ then (1 : ℝ) else 0) = (y i₁).pmf c₁ := by
          unfold FinDist.expect; simp
        have h2 : (y i₂).expect (fun a => if a = c₂ then (1 : ℝ) else 0) = (y i₂).pmf c₂ := by
          unfold FinDist.expect; simp
        rw [h1, h2]
      let remPow := (1 - (y i₁).pmf c₁ * (y i₂).pmf c₂) ^ N
      have hpt : ∀ b : JointAction A s₀,
          lotProbInt y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b) ≤
            (1 - hitInd b) * remPow := by
        intro b
        dsimp only [hitInd]
        by_cases hb1 : b i₁ = c₁
        · by_cases hb2 : b i₂ = c₂
          · simp only [hb1, hb2, ↓reduceIte, mul_one, sub_self, zero_mul]
            rw [lotProbInt_zero_of_endpoint y i₁ i₂ c₁ c₂ N
              (lotNext_hit_of_both y i₁ i₂ c₁ c₂ s hb1 hb2)]
          · simp only [hb1, hb2, ↓reduceIte, mul_zero, sub_zero, one_mul]
            exact (ih b).2.1
        · simp only [hb1, ↓reduceIte, zero_mul, sub_zero, one_mul]
          exact (ih b).2.1
      unfold lotProbInt
      refine ((FinDist.productD y).expect_mono hpt).trans ?_
      have hlin : (fun b => (1 - hitInd b) * remPow) =
          fun b => remPow + (-remPow) * hitInd b := by funext b; ring
      rw [FinDist.expect_congr _ (fun b => congrFun hlin b), FinDist.expect_add,
        FinDist.expect_const, FinDist.expect_mul_const, hhit_exp, pow_succ]
      dsimp only [remPow]
      linarith
    · unfold lotProb0 lotProb1 lotProbInt
      rw [← FinDist.expect_add, ← FinDist.expect_add]
      rw [FinDist.expect_congr _ fun b => (ih b).2.2.1, FinDist.expect_const]
    · conv_rhs => rw [← hexp_s]
      unfold lotProb1
      exact (FinDist.productD y).expect_mono fun b => (ih b).2.2.2.1
    · conv_lhs => rw [← hexp_s]
      unfold lotProb1 lotProbInt
      rw [← FinDist.expect_add]
      exact (FinDist.productD y).expect_mono fun b => (ih b).2.2.2.2

/-- Exact compliance values (`treeStayProb`, `treePayoff`) and adaptive best-response bound
(`treeBestResp`) for `lotteryTree`. -/
theorem lotteryTree_values_and_bestResp
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {x y : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) (hy : IsSafeProduct G s₀ y)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (h10 : 0 < (y i₁).pmf c₁) (h1h : (y i₁).pmf c₁ ≤ 1 / 2)
    (h20 : 0 < (y i₂).pmf c₂) (h2h : (y i₂).pmf c₂ ≤ 1 / 2)
    (d : ℕ) (r₀ r₁ : History A → MixedRow A s₀) (B₀ B₁ : I → ℝ)
    (hr₀ : ∀ i, treeBestResp G s₀ r₀ ℓ i d [] ≤ B₀ i)
    (hr₁ : ∀ i, treeBestResp G s₀ r₁ ℓ i d [] ≤ B₁ i)
    (hoff : ∀ (k : ℕ) (i : I) (a : A s₀ i),
      let L_k := treeBestResp G s₀ (safeLeaf x) ℓ i k []
      L_k ≤ min (B₀ i) (B₁ i) ∧ L_k + soloScore G s₀ y i a L_k ≤ min (B₀ i) (B₁ i)) :
    ∀ (N : ℕ) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      treeStayProb G s₀ (lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N s) (N + d) [] =
        lotProb0 y i₁ i₂ c₁ c₂ N s * treeStayProb G s₀ r₀ d [] +
          lotProb1 y i₁ i₂ c₁ c₂ N s * treeStayProb G s₀ r₁ d [] +
          lotProbInt y i₁ i₂ c₁ c₂ N s ∧
      (∀ i, treePayoff G s₀ (lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N s) ℓ i (N + d) [] =
        lotProb0 y i₁ i₂ c₁ c₂ N s * treePayoff G s₀ r₀ ℓ i d [] +
          lotProb1 y i₁ i₂ c₁ c₂ N s * treePayoff G s₀ r₁ ℓ i d [] +
          lotProbInt y i₁ i₂ c₁ c₂ N s * ℓ i) ∧
      (∀ i, treeBestResp G s₀ (lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N s) ℓ i (N + d) [] ≤
        (1 - s) * B₀ i + s * B₁ i)
  | 0, s, hs => by
    simp only [zero_add, lotteryTree, lotProb0, lotProb1, lotProbInt]
    have hleaf := safeLeaf_values hx ℓ d
    by_cases hs0 : s = 0
    · subst hs0
      simp only [↓reduceIte, zero_ne_one]
      exact ⟨by ring, fun _ => by ring, fun i => by linarith [hr₀ i]⟩
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [one_ne_zero, ↓reduceIte]
        exact ⟨by ring, fun _ => by ring, fun i => by linarith [hr₁ i]⟩
      · simp only [hs0, hs1, ↓reduceIte, zero_mul, zero_add, one_mul]
        refine ⟨hleaf.1, hleaf.2, fun i => ?_⟩
        have h1 := (hoff d i (defaultJointAction s₀ i)).1
        have hm0 : min (B₀ i) (B₁ i) ≤ B₀ i := min_le_left _ _
        have hm1 : min (B₀ i) (B₁ i) ≤ B₁ i := min_le_right _ _
        nlinarith [hs.1, hs.2]
  | N + 1, s, hs => by
    have hstep_len : N + 1 + d = (N + d) + 1 := by omega
    rw [hstep_len]
    dsimp only [lotteryTree]
    let lotNextTree : JointAction A s₀ → History A → MixedRow A s₀ := fun b =>
      if ∃ j : I, (y j).pmf (b j) = 0 then safeLeaf x
      else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b)
    have hbr := branchRow_values G s₀ ℓ y lotNextTree (N + d)
    have ih (b : JointAction A s₀) :=
      lotteryTree_values_and_bestResp hx hy hv hne c₁ c₂ h10 h1h h20 h2h
        d r₀ r₁ B₀ B₁ hr₀ hr₁ hoff N
        (lotNext_mem_Icc y i₁ i₂ c₁ c₂ h10 h1h h20 h2h hs b)
    have hpmf0_of_ex : ∀ b : JointAction A s₀, (∃ j, (y j).pmf (b j) = 0) →
        (FinDist.productD y).pmf b = 0 := by
      rintro b ⟨j, hj0⟩
      unfold FinDist.productD; dsimp only
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    -- Under compliance `b ~ FinDist.productD y`, `stayProb b = 1` and `exitReward i b = 0`
    -- wherever `(FinDist.productD y).pmf b > 0`!
    have hsafe_b : ∀ b : JointAction A s₀, 0 < (FinDist.productD y).pmf b →
        exitProb G s₀ b = 0 ∧ stayProb G s₀ b = 1 ∧ ∀ i, exitReward G s₀ i b = 0 := by
      intro b hb_pos
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
        mul_nonneg ((FinDist.productD y).nonneg b') (exitProb_nonneg G s₀ b')).mp hy b
        (Finset.mem_univ b)
      have hex0 : exitProb G s₀ b = 0 := (mul_eq_zero.mp hall0).resolve_left hb_pos.ne'
      exact ⟨hex0, by linarith [stayProb_add_exitProb G s₀ b],
        fun i => exitReward_eq_zero_of_exitProb_eq_zero hex0 i⟩
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [hbr.1]
      unfold lotProb0 lotProb1 lotProbInt
      have hcongr : (FinDist.productD y).expect (fun b =>
          stayProb G s₀ b * treeStayProb G s₀
            (if ∃ j, (y j).pmf (b j) = 0 then safeLeaf x
             else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b))
            (N + d) []) =
          (FinDist.productD y).expect (fun b =>
            treeStayProb G s₀ r₀ d [] *
              lotProb0 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b) +
            (treeStayProb G s₀ r₁ d [] *
              lotProb1 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b) +
            lotProbInt y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b))) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hex0 : ∃ j, (y j).pmf (b j) = 0
        · rw [hpmf0_of_ex b hex0, zero_mul, zero_mul]
        · have hb_pos : 0 < (FinDist.productD y).pmf b := by
            push Not at hex0
            unfold FinDist.productD; dsimp only
            exact Finset.prod_pos fun j _ =>
              lt_of_le_of_ne ((y j).nonneg (b j)) (Ne.symm (hex0 j))
          simp only [hex0, ↓reduceIte, (hsafe_b b hb_pos).2.1, one_mul, (ih b).1]
          ring
      rw [hcongr, FinDist.expect_add, FinDist.expect_add,
        FinDist.expect_mul_const, FinDist.expect_mul_const]
      ring
    · rw [hbr.2.1 i]
      unfold lotProb0 lotProb1 lotProbInt
      have hcongr : (FinDist.productD y).expect (fun b =>
          exitReward G s₀ i b + stayProb G s₀ b * treePayoff G s₀
            (if ∃ j, (y j).pmf (b j) = 0 then safeLeaf x
             else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b))
            ℓ i (N + d) []) =
          (FinDist.productD y).expect (fun b =>
            treePayoff G s₀ r₀ ℓ i d [] *
              lotProb0 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b) +
            (treePayoff G s₀ r₁ ℓ i d [] *
              lotProb1 y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b) +
            ℓ i * lotProbInt y i₁ i₂ c₁ c₂ N (lotNext y i₁ i₂ c₁ c₂ s b))) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hex0 : ∃ j, (y j).pmf (b j) = 0
        · rw [hpmf0_of_ex b hex0, zero_mul, zero_mul]
        · have hb_pos : 0 < (FinDist.productD y).pmf b := by
            push Not at hex0
            unfold FinDist.productD; dsimp only
            exact Finset.prod_pos fun j _ =>
              lt_of_le_of_ne ((y j).nonneg (b j)) (Ne.symm (hex0 j))
          simp only [hex0, ↓reduceIte, (hsafe_b b hb_pos).2.1, (hsafe_b b hb_pos).2.2 i,
            zero_add, one_mul, (ih b).2.1 i]
          ring
      rw [hcongr, FinDist.expect_add, FinDist.expect_add,
        FinDist.expect_mul_const, FinDist.expect_mul_const, FinDist.expect_mul_const]
      ring
    · rw [hbr.2.2 i]
      refine Finset.sup'_le _ _ fun a _ => ?_
      rcases ((y i).nonneg a).eq_or_lt with ha0 | ha_pos
      · -- Off-support action `(y i).pmf a = 0`: every `b` with `(soloRow y i a).pmf b > 0`
        -- triggers `∃ j, (y j).pmf (b j) = 0`, leading to `safeLeaf x`!
        let L_k := treeBestResp G s₀ (safeLeaf x) ℓ i (N + d) []
        have hleaf_eq : (FinDist.productD (soloRow y i a)).expect (fun b =>
            exitReward G s₀ i b + stayProb G s₀ b * treeBestResp G s₀
              (if ∃ j, (y j).pmf (b j) = 0 then safeLeaf x
               else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b))
              ℓ i (N + d) []) =
            (FinDist.productD (soloRow y i a)).expect (fun b =>
              exitReward G s₀ i b + stayProb G s₀ b * L_k) := by
          unfold FinDist.expect
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hba : b i = a
          · have htrig : ∃ j, (y j).pmf (b j) = 0 := ⟨i, by rw [hba, ← ha0]⟩
            simp [htrig, L_k]
          · have h0 : (FinDist.productD (soloRow y i a)).pmf b = 0 := by
              unfold FinDist.productD; dsimp only
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (by classical simp [soloRow, FinDist.pure, Ne.symm hba])
            rw [h0, zero_mul, zero_mul]
        rw [hleaf_eq, soloExpect_exit_add_stay_mul]
        have hle_min := (hoff (N + d) i a).2
        have hm0 : min (B₀ i) (B₁ i) ≤ B₀ i := min_le_left _ _
        have hm1 : min (B₀ i) (B₁ i) ≤ B₁ i := min_le_right _ _
        change L_k + soloScore G s₀ y i a L_k ≤ (1 - s) * B₀ i + s * B₁ i
        nlinarith [hs.1, hs.2]
      · -- Supported action `0 < (y i).pmf a`: `soloRow y i a` is SAFE (`hazard = 0`), and
        -- preserves `s` in expectation!
        have hsh0 : IsSafeProduct G s₀ (soloRow y i a) :=
          soloHazard_eq_zero_of_isSafeProduct_of_pos hy ha_pos
        have hle_aff : (FinDist.productD (soloRow y i a)).expect (fun b =>
            exitReward G s₀ i b + stayProb G s₀ b * treeBestResp G s₀
              (if ∃ j, (y j).pmf (b j) = 0 then safeLeaf x
               else lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N (lotNext y i₁ i₂ c₁ c₂ s b))
              ℓ i (N + d) []) ≤
            (FinDist.productD (soloRow y i a)).expect (fun b =>
              B₀ i + (B₁ i - B₀ i) * lotNext y i₁ i₂ c₁ c₂ s b) := by
          unfold FinDist.expect
          refine Finset.sum_le_sum fun b _ => ?_
          rcases ((FinDist.productD (soloRow y i a)).nonneg b).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
              mul_nonneg ((FinDist.productD (soloRow y i a)).nonneg b')
                (exitProb_nonneg G s₀ b')).mp hsh0 b (Finset.mem_univ b)
            have hex_b : exitProb G s₀ b = 0 := (mul_eq_zero.mp hall0).resolve_left hpos.ne'
            have hst_b : stayProb G s₀ b = 1 := by linarith [stayProb_add_exitProb G s₀ b]
            have hrew_b : exitReward G s₀ i b = 0 :=
              exitReward_eq_zero_of_exitProb_eq_zero hex_b i
            have hno_ex0 : ¬ ∃ j, (y j).pmf (b j) = 0 := by
              rintro ⟨j, hj0⟩
              have hp0 : (FinDist.productD (soloRow y i a)).pmf b = 0 := by
                unfold FinDist.productD; dsimp only
                refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                by_cases hji : j = i
                · subst hji
                  have hba : b j ≠ a := fun he => by rw [he] at hj0; linarith
                  classical simp [soloRow, FinDist.pure, Ne.symm hba]
                · simp [soloRow, Function.update_of_ne hji, hj0]
              linarith
            simp only [hno_ex0, ↓reduceIte, hrew_b, hst_b, zero_add, one_mul]
            have hih_b := (ih b).2.2 i
            linarith
        have hor : soloRow y i a i₁ = y i₁ ∨ soloRow y i a i₂ = y i₂ := by
          by_cases h1 : i₁ = i
          · right; unfold soloRow; exact Function.update_of_ne (h1 ▸ hne.symm) _ _
          · left; unfold soloRow; exact Function.update_of_ne h1 _ _
        have hrhs : (FinDist.productD (soloRow y i a)).expect
            (fun b => B₀ i + (B₁ i - B₀ i) * lotNext y i₁ i₂ c₁ c₂ s b) =
            (1 - s) * B₀ i + s * B₁ i := by
          rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_mul_const,
            expect_lotNext_eq (soloRow y i a) y hne c₁ c₂ h1h h2h hor s]
          ring
        linarith [hle_aff, hrhs]

/-- **Cardozo Section 4.1, Lemma 4 (`lemma_lottery_localMin`):**
If `x` is safe with `bestSoloReceiptLe G s₀ x i (D i)` and `HasSafeTwoMixerApprox G s₀ x`, then
`treePrice` is convex on `{z ∈ priceBox G ℓ h | ∀ i, |z i - D i| < h / 4}`; hence if `D` is
nonregular (`¬ PriceDescentAt`), `D` is a relative local minimum of `treePrice` on `priceBox`. -/
theorem lemma_lottery_localMin
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hW : 0 ≤ W)
    (hD : D ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    (happrox : HasSafeTwoMixerApprox G s₀ x)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D) :
    ∃ U : Set (I → ℝ), IsOpen U ∧ D ∈ U ∧
      ∀ z ∈ priceBox G ℓ h ∩ U, treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ z h W := by
  let U : Set (I → ℝ) := {z | ∀ i : I, |z i - D i| < h / 4}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : I, {z : I → ℝ | |z i - D i| < h / 4} := by ext z; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hDU : D ∈ U := fun i => by rw [sub_self, abs_zero]; linarith
  -- Step 1: Prove convexity of `treePrice` on `priceBox G ℓ h ∩ U`!
  have hL_conv : ∀ z₀ ∈ priceBox G ℓ h ∩ U, ∀ z₁ ∈ priceBox G ℓ h ∩ U,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        treePrice G s₀ ℓ ((1 - s) • z₀ + s • z₁) h W ≤
          (1 - s) * treePrice G s₀ ℓ z₀ h W + s * treePrice G s₀ ℓ z₁ h W := by
    rintro z₀ ⟨hz₀_box, hz₀_U⟩ z₁ ⟨hz₁_box, hz₁_U⟩ s hs
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨_, ⟨d₀, r₀_raw, rfl⟩, hc₀_lt⟩ :=
      Real.lt_sInf_add_pos (treeCosts_nonempty G s₀ ℓ z₀ h W) hε4
    obtain ⟨_, ⟨d₁, r₁_raw, rfl⟩, hc₁_lt⟩ :=
      Real.lt_sInf_add_pos (treeCosts_nonempty G s₀ ℓ z₁ h W) hε4
    change treeCost G s₀ ℓ z₀ h W d₀ r₀_raw < treePrice G s₀ ℓ z₀ h W + ε / 4 at hc₀_lt
    change treeCost G s₀ ℓ z₁ h W d₁ r₁_raw < treePrice G s₀ ℓ z₁ h W + ε / 4 at hc₁_lt
    -- Pad both suffixes to common depth `d := max d₀ d₁` using `padTree x`!
    let d := max d₀ d₁
    let r₀ := padTree x (d - d₀) r₀_raw
    let r₁ := padTree x (d - d₁) r₁_raw
    have hd₀_eq : (d - d₀) + d₀ = d := Nat.sub_add_cancel (le_max_left _ _)
    have hd₁_eq : (d - d₁) + d₁ = d := Nat.sub_add_cancel (le_max_right _ _)
    have hpad₀ := padTree_values hx ℓ D hv d₀ r₀_raw (d - d₀)
    have hpad₁ := padTree_values hx ℓ D hv d₁ r₁_raw (d - d₁)
    rw [hd₀_eq] at hpad₀
    rw [hd₁_eq] at hpad₁
    let B₀ : I → ℝ := fun i => max (treeBestResp G s₀ r₀_raw ℓ i d₀ []) (z₀ i + h)
    let B₁ : I → ℝ := fun i => max (treeBestResp G s₀ r₁_raw ℓ i d₁ []) (z₁ i + h)
    have hr₀_le : ∀ i, treeBestResp G s₀ r₀ ℓ i d [] ≤ B₀ i := fun i =>
      (hpad₀.2.2 i).trans (max_le_max le_rfl (by have := (abs_lt.mp (hz₀_U i)).1; linarith))
    have hr₁_le : ∀ i, treeBestResp G s₀ r₁ ℓ i d [] ≤ B₁ i := fun i =>
      (hpad₁.2.2 i).trans (max_le_max le_rfl (by have := (abs_lt.mp (hz₁_U i)).1; linarith))
    -- Pick a safe two-mixer approximation `y` close enough to `x` that off-support scores
    -- change by at most `h / 8`!
    let A_tot : ℝ := ∑ j : I, (Fintype.card (A s₀ j) : ℝ) + 1
    let M_sc : ℝ := 2 * G.payoffBound + 2
    have hB_nn := G.payoffBound_nonneg
    let δ_y : ℝ := (h / 8) / (M_sc * A_tot)
    have hδ_y_pos : 0 < δ_y := by
      dsimp only [δ_y, M_sc, A_tot]
      positivity
    obtain ⟨y, i₁, i₂, c₁, c₂, hne, hy, hy_close, h10, h1h, h20, h2h⟩ := happrox δ_y hδ_y_pos
    -- Verify `hoff` for every depth `k`, player `i`, and action `a`:
    have hoff : ∀ (k : ℕ) (i : I) (a : A s₀ i),
        let L_k := treeBestResp G s₀ (safeLeaf x) ℓ i k []
        L_k ≤ min (B₀ i) (B₁ i) ∧ L_k + soloScore G s₀ y i a L_k ≤ min (B₀ i) (B₁ i) := by
      intro k i a
      let L_k := treeBestResp G s₀ (safeLeaf x) ℓ i k []
      have hLk_ge : ℓ i ≤ L_k := safeLeaf_bestResp_ge x (hl i).2.2 k
      have hLk_le : L_k ≤ max (ℓ i) (D i) := safeLeaf_bestResp_le hx ℓ D (hv i) k
      have hMD_le : max (ℓ i) (D i) ≤ D i + h / 2 :=
        max_le (by have := hD.1 i; linarith) (by linarith)
      have hmin_ge : D i + 3 * h / 4 ≤ min (B₀ i) (B₁ i) := by
        refine le_min ?_ ?_
        · refine le_trans ?_ (le_max_right _ _)
          have := (abs_lt.mp (hz₀_U i)).1; linarith
        · refine le_trans ?_ (le_max_right _ _)
          have := (abs_lt.mp (hz₁_U i)).1; linarith
      refine ⟨by linarith, ?_⟩
      have hLk_abs : G.payoffBound + |L_k| ≤ M_sc := by
        have h1 := (abs_le.mp (hl i).1).1
        have h2 := (abs_le.mp (hl i).1).2
        have h3 : D i ≤ G.payoffBound + 1 := hD.2 i
        have hmax_le : max (ℓ i) (D i) ≤ G.payoffBound + 1 := max_le (by linarith) h3
        have habs1 : |L_k| ≤ G.payoffBound + 1 := by
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        dsimp [M_sc]; linarith
      have hx_sc : L_k + soloScore G s₀ x i a L_k ≤ max (ℓ i) (D i) :=
        (add_soloScore_mono G s₀ x i a hLk_le).trans
          (add_soloScore_le_of_safe_of_ge hx (hv i) (le_max_right _ _) a)
      have hdiff := abs_soloScore_sub_le_of_pmf_close G s₀ x y hδ_y_pos.le hy_close i a L_k
      have hdiff_h8 : |soloScore G s₀ y i a L_k - soloScore G s₀ x i a L_k| ≤ h / 8 := by
        refine hdiff.trans ?_
        have hA_le : (∑ j : I, (Fintype.card (A s₀ j) : ℝ)) ≤ A_tot := by
          dsimp [A_tot]; linarith
        have h1 : (G.payoffBound + |L_k|) * (∑ j : I, (Fintype.card (A s₀ j) : ℝ)) ≤
            M_sc * A_tot :=
          mul_le_mul hLk_abs hA_le
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by dsimp [M_sc]; positivity)
        calc _ ≤ (M_sc * A_tot) * δ_y := mul_le_mul_of_nonneg_right h1 hδ_y_pos.le
          _ = h / 8 := by
              dsimp only [δ_y]
              have hne_den : M_sc * A_tot ≠ 0 := by dsimp [M_sc, A_tot]; positivity
              exact mul_div_cancel₀ _ hne_den
      have hsc_up := (abs_le.mp hdiff_h8).2
      linarith
    -- Choose `N : ℕ` so `(1 - ρ₁ * ρ₂)^N * C_err < ε / 2`!
    let ρ := (y i₁).pmf c₁ * (y i₂).pmf c₂
    have hρ_pos : 0 < ρ := mul_pos h10 h20
    have hρ_le : ρ ≤ 1 / 4 := by nlinarith
    have h1mρ_lt1 : 1 - ρ < 1 := by linarith
    have h1mρ_nn : 0 ≤ 1 - ρ := by linarith
    let C_err : ℝ := 3 + (Fintype.card I : ℝ) * (3 * G.payoffBound + 3)
    have hC_pos : 0 < C_err := by dsimp [C_err]; positivity
    have hpow_tend : Tendsto (fun N : ℕ => (1 - ρ) ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1mρ_nn h1mρ_lt1
    obtain ⟨N, hN_small⟩ :=
      (hpow_tend.eventually (gt_mem_nhds (div_pos (half_pos hε) hC_pos))).exists
    have herr_lt : (1 - ρ) ^ N * C_err < ε / 2 := (lt_div_iff₀ hC_pos).mp hN_small
    -- Evaluate `treeCost` of `u := lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N s` at `z_s`:
    let z_s : I → ℝ := (1 - s) • z₀ + s • z₁
    let u := lotteryTree x y i₁ i₂ c₁ c₂ r₀ r₁ N s
    have hmom := lotProb_moments y hne c₁ c₂ h10 h1h h20 h2h N hs
    have hval := lotteryTree_values_and_bestResp hx hy hv hne c₁ c₂ h10 h1h h20 h2h
      d r₀ r₁ B₀ B₁ hr₀_le hr₁_le hoff N hs
    let p0 := lotProb0 y i₁ i₂ c₁ c₂ N s
    let p1 := lotProb1 y i₁ i₂ c₁ c₂ N s
    let pint := lotProbInt y i₁ i₂ c₁ c₂ N s
    have hpint_le : pint ≤ (1 - ρ) ^ N := hmom.2.1
    have hpint_nn : 0 ≤ pint := hmom.1
    have hp1_diff : |p1 - s| ≤ pint := by
      rw [abs_le]; exact ⟨by linarith [hmom.2.2.2.2], by linarith [hmom.2.2.2.1]⟩
    have hp0_diff : |p0 - (1 - s)| ≤ pint := by
      have hp0_eq : p0 - (1 - s) = (s - p1) - pint := by linarith [hmom.2.2.1]
      rw [hp0_eq, abs_le]
      exact ⟨by linarith [hmom.2.2.2.1], by linarith [hmom.2.2.2.2]⟩
    -- 1. Penalty: `treePenalty z_s (N + d) u ≤ (1 - s) * treePenalty z₀ + s * treePenalty z₁`.
    have hpen_le : treePenalty G s₀ ℓ z_s h (N + d) u ≤
        (1 - s) * treePenalty G s₀ ℓ z₀ h d₀ r₀_raw +
          s * treePenalty G s₀ ℓ z₁ h d₁ r₁_raw := by
      unfold treePenalty
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hresp_i := hval.2.2 i
      have hB0_eq : B₀ i - z₀ i - h = max (treeBestResp G s₀ r₀_raw ℓ i d₀ [] - z₀ i - h) 0 := by
        dsimp only [B₀]
        rcases le_total (treeBestResp G s₀ r₀_raw ℓ i d₀ []) (z₀ i + h) with hle | hge
        · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
        · rw [max_eq_left hge, max_eq_left (by linarith)]
      have hB1_eq : B₁ i - z₁ i - h = max (treeBestResp G s₀ r₁_raw ℓ i d₁ [] - z₁ i - h) 0 := by
        dsimp only [B₁]
        rcases le_total (treeBestResp G s₀ r₁_raw ℓ i d₁ []) (z₁ i + h) with hle | hge
        · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
        · rw [max_eq_left hge, max_eq_left (by linarith)]
      have hzs_i : z_s i = (1 - s) * z₀ i + s * z₁ i := rfl
      refine max_le ?_ (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _))
        (mul_nonneg hs.1 (le_max_right _ _)))
      rw [← hB0_eq, ← hB1_eq, hzs_i]
      linarith
    -- 2. Base bound: `treeBase z_s (N + d) u ≤ (1 - s) * treeBase z₀ + s * treeBase z₁ + pint * C`.
    have hbase_le : treeBase G s₀ ℓ z_s (N + d) u ≤
        (1 - s) * treeBase G s₀ ℓ z₀ d₀ r₀_raw +
          s * treeBase G s₀ ℓ z₁ d₁ r₁_raw + pint * C_err := by
      unfold treeBase
      have hstay_le : treeStayProb G s₀ u (N + d) [] ≤
          (1 - s) * treeStayProb G s₀ r₀_raw d₀ [] +
            s * treeStayProb G s₀ r₁_raw d₁ [] + 3 * pint := by
        have hv1 := hval.1
        change treeStayProb G s₀ u (N + d) [] =
          p0 * treeStayProb G s₀ r₀ d [] + p1 * treeStayProb G s₀ r₁ d [] + pint at hv1
        rw [hv1, hpad₀.1, hpad₁.1]
        have hst0 := treeStayProb_le_one G s₀ r₀_raw d₀ []
        have hst0_nn := treeStayProb_nonneg G s₀ r₀_raw d₀ []
        have hst1 := treeStayProb_le_one G s₀ r₁_raw d₁ []
        have hst1_nn := treeStayProb_nonneg G s₀ r₁_raw d₁ []
        have hd0 : (p0 - (1 - s)) * treeStayProb G s₀ r₀_raw d₀ [] ≤ pint * 1 :=
          mul_le_mul (abs_le.mp hp0_diff).2 hst0 hst0_nn hpint_nn
        have hd1 : (p1 - s) * treeStayProb G s₀ r₁_raw d₁ [] ≤ pint * 1 :=
          mul_le_mul (abs_le.mp hp1_diff).2 hst1 hst1_nn hpint_nn
        linarith
      have hpay_le : ∑ i : I, |treePayoff G s₀ u ℓ i (N + d) [] - z_s i| ≤
          (1 - s) * (∑ i : I, |treePayoff G s₀ r₀_raw ℓ i d₀ [] - z₀ i|) +
            s * (∑ i : I, |treePayoff G s₀ r₁_raw ℓ i d₁ [] - z₁ i|) +
            (Fintype.card I : ℝ) * (3 * G.payoffBound + 3) * pint := by
        have hconst : (Fintype.card I : ℝ) * (3 * G.payoffBound + 3) * pint =
            ∑ _i : I, (3 * G.payoffBound + 3) * pint := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hconst,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hv2 := hval.2.1 i
        change treePayoff G s₀ u ℓ i (N + d) [] =
          p0 * treePayoff G s₀ r₀ ℓ i d [] + p1 * treePayoff G s₀ r₁ ℓ i d [] + pint * ℓ i at hv2
        rw [hv2, hpad₀.2.1 i, hpad₁.2.1 i]
        let U₀ := treePayoff G s₀ r₀_raw ℓ i d₀ []
        let U₁ := treePayoff G s₀ r₁_raw ℓ i d₁ []
        have hU₀_abs : |U₀| ≤ G.payoffBound := abs_treePayoff_le G s₀ r₀_raw (hl i).1 d₀ []
        have hU₁_abs : |U₁| ≤ G.payoffBound := abs_treePayoff_le G s₀ r₁_raw (hl i).1 d₁ []
        have hℓ_abs : |ℓ i| ≤ G.payoffBound := (hl i).1
        have hzs_i : z_s i = (1 - s) * z₀ i + s * z₁ i := rfl
        have hsplit : p0 * U₀ + p1 * U₁ + pint * ℓ i - z_s i =
            ((1 - s) * (U₀ - z₀ i) + s * (U₁ - z₁ i)) +
              ((p0 - (1 - s)) * U₀ + (p1 - s) * U₁ + pint * ℓ i) := by
          rw [hzs_i]; ring
        rw [hsplit]
        have herr_i : |(p0 - (1 - s)) * U₀ + (p1 - s) * U₁ + pint * ℓ i| ≤
            (3 * G.payoffBound + 3) * pint := by
          calc _ ≤ |(p0 - (1 - s)) * U₀ + (p1 - s) * U₁| + |pint * ℓ i| := abs_add_le _ _
            _ ≤ |(p0 - (1 - s)) * U₀| + |(p1 - s) * U₁| + |pint * ℓ i| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ = |p0 - (1 - s)| * |U₀| + |p1 - s| * |U₁| + pint * |ℓ i| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpint_nn]
            _ ≤ pint * G.payoffBound + pint * G.payoffBound + pint * G.payoffBound :=
                add_le_add (add_le_add
                  (mul_le_mul hp0_diff hU₀_abs (abs_nonneg _) hpint_nn)
                  (mul_le_mul hp1_diff hU₁_abs (abs_nonneg _) hpint_nn))
                  (mul_le_mul_of_nonneg_left hℓ_abs hpint_nn)
            _ ≤ (3 * G.payoffBound + 3) * pint := by nlinarith
        calc |((1 - s) * (U₀ - z₀ i) + s * (U₁ - z₁ i)) +
                ((p0 - (1 - s)) * U₀ + (p1 - s) * U₁ + pint * ℓ i)|
            ≤ |(1 - s) * (U₀ - z₀ i) + s * (U₁ - z₁ i)| +
                |(p0 - (1 - s)) * U₀ + (p1 - s) * U₁ + pint * ℓ i| := abs_add_le _ _
          _ ≤ ((1 - s) * |U₀ - z₀ i| + s * |U₁ - z₁ i|) +
                (3 * G.payoffBound + 3) * pint := by
              refine add_le_add ?_ herr_i
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      dsimp only [C_err]
      linarith
    have hprice := treePrice_le_cost G s₀ ℓ z_s h hW (N + d) u
    unfold treeCost at hprice hc₀_lt hc₁_lt
    have hpint_err : pint * C_err ≤ (1 - ρ) ^ N * C_err :=
      mul_le_mul_of_nonneg_right hpint_le hC_pos.le
    have hw_pen := mul_le_mul_of_nonneg_left hpen_le hW
    have hc0_mul := mul_le_mul_of_nonneg_left hc₀_lt.le (sub_nonneg.mpr hs.2)
    have hc1_mul := mul_le_mul_of_nonneg_left hc₁_lt.le hs.1
    linarith
  -- Step 2: Deduce `D` is a local minimum on `priceBox G ℓ h ∩ U` from `¬ PriceDescentAt`!
  refine ⟨U, hU_open, hDU, fun w hw => ?_⟩
  by_contra! hlt
  have hL_cont := continuous_treePrice G s₀ ℓ h hW
  let U' : Set (I → ℝ) := U ∩ {z | treePrice G s₀ ℓ w h W < treePrice G s₀ ℓ z h W}
  have hU'_open : IsOpen U' := hU_open.inter (isOpen_lt continuous_const hL_cont)
  have hDU' : D ∈ U' := ⟨hDU, hlt⟩
  let Y : (I → ℝ) × ℝ → I → ℝ := fun p => (1 - p.2) • p.1 + p.2 • w
  have hY_cont : Continuous Y :=
    ((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const)
  apply hnd
  refine ⟨U', hU'_open, hDU', 1, zero_lt_one, Y, hY_cont, ?_⟩
  rintro z ⟨hz_box, hz_U, hz_gt⟩
  refine ⟨by simp [Y], fun t ⟨ht0, ht1⟩ => ?_⟩
  have hbox_conv : Convex ℝ (priceBox G ℓ h) := convex_Icc _ _
  refine ⟨hbox_conv hz_box hw.1 (sub_nonneg.mpr ht1) ht0.le (by ring), ?_⟩
  have hconv_step := hL_conv z ⟨hz_box, hz_U⟩ w hw t ⟨ht0.le, ht1⟩
  change treePrice G s₀ ℓ w h W < treePrice G s₀ ℓ z h W at hz_gt
  have hmul_lt : t * treePrice G s₀ ℓ w h W < t * treePrice G s₀ ℓ z h W :=
    mul_lt_mul_of_pos_left hz_gt ht0
  dsimp only [Y]
  linarith

end Lottery

/-! ## 3. Pure Absorbing Pair & Cardozo Lemma 5 (`pair`) -/

section AbsorbingPair

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

lemma productD_pure_expect {s₀ : S} (w : JointAction A s₀) (F : JointAction A s₀ → ℝ) :
    (FinDist.productD (fun k => by classical exact FinDist.pure (w k))).expect F = F w := by
  classical
  unfold FinDist.expect
  rw [Finset.sum_eq_single w]
  · have h1 : (FinDist.productD (fun k => FinDist.pure (w k))).pmf w = 1 := by
      unfold FinDist.productD; dsimp only
      exact Finset.prod_eq_one fun k _ => by simp [FinDist.pure]
    rw [h1, one_mul]
  · intro b _ hbw
    have hex : ∃ k : I, b k ≠ w k := by
      by_contra! hall; exact hbw (funext hall)
    obtain ⟨k, hk⟩ := hex
    have h0 : (FinDist.productD (fun k' => FinDist.pure (w k'))).pmf b = 0 := by
      unfold FinDist.productD; dsimp only
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [FinDist.pure, Ne.symm hk])
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Expectation and support properties of a one-controller signal `rareSwitch x j a_j λ`
from a pure baseline `x = fun k => FinDist.pure (v₀ k)`. -/
lemma pure_signal_branch_values
    {G : Game A} {s₀ : S} (ℓ : I → ℝ) {v₀ : JointAction A s₀} {x : MixedRow A s₀}
    (hx_pure : x = fun k => by classical exact FinDist.pure (v₀ k))
    (hx : IsSafeProduct G s₀ x)
    {j : I} {a_j : A s₀ j} (ha_ne : a_j ≠ v₀ j) (ha_safe : soloHazard G s₀ x j a_j = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (r₀ r₁ : History A → MixedRow A s₀) :
    let v₁ : JointAction A s₀ := Function.update v₀ j a_j
    let y : MixedRow A s₀ := rareSwitch x j a_j t ht
    let u : History A → MixedRow A s₀ :=
      branchRow y fun b => by
        classical exact if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x
    treeStayProb G s₀ u (d + 1) [] =
      (1 - t) * treeStayProb G s₀ r₀ d [] + t * treeStayProb G s₀ r₁ d [] ∧
    (∀ i, treePayoff G s₀ u ℓ i (d + 1) [] =
      (1 - t) * treePayoff G s₀ r₀ ℓ i d [] + t * treePayoff G s₀ r₁ ℓ i d []) ∧
    (treeBestResp G s₀ u ℓ j (d + 1) [] ≤
      max (max (treeBestResp G s₀ r₀ ℓ j d []) (treeBestResp G s₀ r₁ ℓ j d []))
        (Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ j =>
          treeBestResp G s₀ (safeLeaf x) ℓ j d [] +
            soloScore G s₀ y j a (treeBestResp G s₀ (safeLeaf x) ℓ j d []))) ∧
    (∀ i, i ≠ j → treeBestResp G s₀ u ℓ i (d + 1) [] ≤
      max ((1 - t) * treeBestResp G s₀ r₀ ℓ i d [] + t * treeBestResp G s₀ r₁ ℓ i d [])
        (Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i =>
          treeBestResp G s₀ (safeLeaf x) ℓ i d [] +
            soloScore G s₀ y i a (treeBestResp G s₀ (safeLeaf x) ℓ i d []))) := by
  classical
  intro v₁ y u
  have hv₁_ne : v₁ ≠ v₀ := fun h => ha_ne (by simpa [v₁] using congrFun h j)
  have hbr := branchRow_values G s₀ ℓ y
    (fun b => by classical exact if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x) d
  have hsolo_pure : soloRow x j a_j = fun k => FinDist.pure (v₁ k) := by
    funext k
    unfold soloRow
    by_cases hkj : k = j
    · subst hkj; simp [v₁]
    · rw [hx_pure]; simp [v₁, Function.update_of_ne hkj]
  -- `exitProb G s₀ v₀ = 0` and `exitProb G s₀ v₁ = 0`!
  have hex_v₀ : exitProb G s₀ v₀ = 0 := by
    have h := hx; unfold IsSafeProduct hazard at h
    rw [hx_pure, productD_pure_expect] at h; exact h
  have hex_v₁ : exitProb G s₀ v₁ = 0 := by
    have h := ha_safe; unfold soloHazard hazard at h
    rw [hsolo_pure, productD_pure_expect] at h; exact h
  have hst_v₀ : stayProb G s₀ v₀ = 1 := by linarith [stayProb_add_exitProb G s₀ v₀]
  have hst_v₁ : stayProb G s₀ v₁ = 1 := by linarith [stayProb_add_exitProb G s₀ v₁]
  have hrew_v₀ (i : I) : exitReward G s₀ i v₀ = 0 :=
    exitReward_eq_zero_of_exitProb_eq_zero hex_v₀ i
  have hrew_v₁ (i : I) : exitReward G s₀ i v₁ = 0 :=
    exitReward_eq_zero_of_exitProb_eq_zero hex_v₁ i
  refine ⟨?_, fun i => ?_, ?_, fun i hij => ?_⟩
  · rw [hbr.1]
    dsimp only [y]
    rw [expect_rareSwitch, hx_pure, productD_pure_expect]
    rw [← hx_pure, hsolo_pure, productD_pure_expect]
    simp [hv₁_ne, hst_v₀, hst_v₁]
  · rw [hbr.2.1 i]
    dsimp only [y]
    rw [expect_rareSwitch, hx_pure, productD_pure_expect]
    rw [← hx_pure, hsolo_pure, productD_pure_expect]
    simp [hv₁_ne, hst_v₀, hst_v₁, hrew_v₀ i, hrew_v₁ i]
  · rw [hbr.2.2 j]
    refine Finset.sup'_le _ _ fun a _ => ?_
    by_cases ha0 : a = v₀ j
    · subst a
      have hsr : soloRow y j (v₀ j) = fun k => FinDist.pure (v₀ k) := by
        funext k; unfold soloRow y rareSwitch
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [hx_pure]; simp [Function.update_of_ne hkj]
      rw [hsr, productD_pure_expect]
      simp only [↓reduceIte, hrew_v₀ j, hst_v₀, zero_add, one_mul]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · by_cases ha1 : a = a_j
      · subst a
        have hsr : soloRow y j a_j = fun k => FinDist.pure (v₁ k) := by
          funext k; unfold soloRow y rareSwitch
          by_cases hkj : k = j
          · subst hkj; simp [v₁]
          · rw [hx_pure]; simp [v₁, Function.update_of_ne hkj]
        rw [hsr, productD_pure_expect]
        simp only [hv₁_ne, ↓reduceIte, hrew_v₁ j, hst_v₁, zero_add, one_mul]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · -- Off-support `a ∉ {v₀ j, a_j}`:
        let L_d := treeBestResp G s₀ (safeLeaf x) ℓ j d []
        have hleaf_eq : (FinDist.productD (soloRow y j a)).expect (fun b =>
            exitReward G s₀ j b + stayProb G s₀ b * treeBestResp G s₀
              (if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x) ℓ j d []) =
            (FinDist.productD (soloRow y j a)).expect (fun b =>
              exitReward G s₀ j b + stayProb G s₀ b * L_d) := by
          unfold FinDist.expect
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hba : b j = a
          · have hb0 : b ≠ v₀ := fun h => ha0 (hba.symm.trans (congrFun h j))
            have hb1 : b ≠ v₁ := fun h => ha1 (hba.symm.trans (by simpa [v₁] using congrFun h j))
            simp [hb0, hb1, L_d]
          · have h0 : (FinDist.productD (soloRow y j a)).pmf b = 0 := by
              unfold FinDist.productD; dsimp only
              exact Finset.prod_eq_zero (Finset.mem_univ j)
                (by simp [soloRow, FinDist.pure, Ne.symm hba])
            rw [h0, zero_mul, zero_mul]
        rw [hleaf_eq, soloExpect_exit_add_stay_mul]
        exact (Finset.le_sup'
          (f := fun a' : A s₀ j => L_d + soloScore G s₀ y j a' L_d)
          (Finset.mem_univ a)).trans (le_max_right _ _)
  · rw [hbr.2.2 i]
    refine Finset.sup'_le _ _ fun a _ => ?_
    by_cases ha0 : a = v₀ i
    · subst a
      have hsr : soloRow y i (v₀ i) = y := by
        funext k; unfold soloRow
        by_cases hki : k = i
        · subst hki
          simp only [Function.update_self]
          dsimp only [y]; unfold rareSwitch
          rw [Function.update_of_ne hij, hx_pure]
        · simp [Function.update_of_ne hki]
      rw [hsr]
      dsimp only [y]
      rw [expect_rareSwitch, hx_pure, productD_pure_expect]
      rw [← hx_pure, hsolo_pure, productD_pure_expect]
      simp only [↓reduceIte, hv₁_ne, hrew_v₀ i, hrew_v₁ i, hst_v₀, hst_v₁, zero_add, one_mul]
      exact le_max_left _ _
    · let L_d := treeBestResp G s₀ (safeLeaf x) ℓ i d []
      have hleaf_eq : (FinDist.productD (soloRow y i a)).expect (fun b =>
          exitReward G s₀ i b + stayProb G s₀ b * treeBestResp G s₀
            (if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x) ℓ i d []) =
          (FinDist.productD (soloRow y i a)).expect (fun b =>
            exitReward G s₀ i b + stayProb G s₀ b * L_d) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hba : b i = a
        · have hb0 : b ≠ v₀ := fun h => ha0 (hba.symm.trans (congrFun h i))
          have hb1 : b ≠ v₁ := fun h =>
            ha0 (hba.symm.trans (by simpa [v₁, Function.update_of_ne hij] using congrFun h i))
          simp [hb0, hb1, L_d]
        · have h0 : (FinDist.productD (soloRow y i a)).pmf b = 0 := by
            unfold FinDist.productD; dsimp only
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (by simp [soloRow, FinDist.pure, Ne.symm hba])
          rw [h0, zero_mul, zero_mul]
      rw [hleaf_eq, soloExpect_exit_add_stay_mul]
      exact (Finset.le_sup'
        (f := fun a' : A s₀ i => L_d + soloScore G s₀ y i a' L_d)
        (Finset.mem_univ a)).trans (le_max_right _ _)

/-- Off-support score estimate under `y = rareSwitch x j a_j t` for `t ≤ motionStepScale G h`
and `z` within `h / 16` of `D`. -/
lemma offSupport_signal_score_le
    {G : Game A} {s₀ : S} {ℓ D z : I → ℝ} {h : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    (hD : D ∈ priceBox G ℓ h) (hzD : ∀ i, |z i - D i| < h / 16)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    (j : I) (a_j : A s₀ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_ms : t ≤ motionStepScale G h)
    (d : ℕ) (i : I) (a : A s₀ i) :
    let L_d := treeBestResp G s₀ (safeLeaf x) ℓ i d []
    L_d ≤ z i + 9 * h / 16 ∧
    L_d + soloScore G s₀ (rareSwitch x j a_j t ht) i a L_d ≤ z i + 21 * h / 32 := by
  intro L_d
  have hLk_ge : ℓ i ≤ L_d := safeLeaf_bestResp_ge x (hl i).2.2 d
  have hLk_le : L_d ≤ max (ℓ i) (D i) := safeLeaf_bestResp_le hx ℓ D (hv i) d
  have hMD_le : max (ℓ i) (D i) ≤ D i + h / 2 :=
    max_le (by have := hD.1 i; linarith) (by linarith)
  have hz_lo : D i - h / 16 < z i := by linarith [(abs_lt.mp (hzD i)).1]
  refine ⟨by linarith, ?_⟩
  have hx_sc : L_d + soloScore G s₀ x i a L_d ≤ D i + h / 2 :=
    ((add_soloScore_mono G s₀ x i a hLk_le).trans
      (add_soloScore_le_of_safe_of_ge hx (hv i) (le_max_right _ _) a)).trans hMD_le
  have hsc_diff : |soloScore G s₀ (rareSwitch x j a_j t ht) i a L_d -
      soloScore G s₀ x i a L_d| ≤ h / 16 := by
    by_cases hji : j = i
    · subst hji
      have hsr : soloRow (rareSwitch x j a_j t ht) j a = soloRow x j a := by
        funext k; unfold soloRow rareSwitch
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj]
      unfold soloScore
      rw [hsr, sub_self, abs_zero]
      linarith
    · have hsr : soloRow (rareSwitch x j a_j t ht) i a =
          rareSwitch (soloRow x i a) j a_j t ht := soloRow_rareSwitch x hji a_j a t ht
      unfold soloScore
      rw [hsr, expect_rareSwitch]
      let f : JointAction A s₀ → ℝ := fun b => exitReward G s₀ i b - exitProb G s₀ b * L_d
      have h1 : (1 - t) * (FinDist.productD (soloRow x i a)).expect f +
          t * (FinDist.productD (soloRow (soloRow x i a) j a_j)).expect f -
          (FinDist.productD (soloRow x i a)).expect f =
          t * ((FinDist.productD (soloRow (soloRow x i a) j a_j)).expect f -
            (FinDist.productD (soloRow x i a)).expect f) := by ring
      change |((1 - t) * (FinDist.productD (soloRow x i a)).expect f +
          t * (FinDist.productD (soloRow (soloRow x i a) j a_j)).expect f) -
          (FinDist.productD (soloRow x i a)).expect f| ≤ h / 16
      rw [h1, abs_mul, abs_of_nonneg ht.1]
      have hLd_abs : |L_d| ≤ G.payoffBound + 1 := by
        have h1' := (abs_le.mp (hl i).1).1; have h2' := (abs_le.mp (hl i).1).2
        have h3' : D i ≤ G.payoffBound + 1 := hD.2 i
        have hmax_le : max (ℓ i) (D i) ≤ G.payoffBound + 1 := max_le (by linarith) h3'
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hf_le : ∀ b, |f b| ≤ 2 * G.payoffBound + 1 := fun b => by
        calc |exitReward G s₀ i b - exitProb G s₀ b * L_d|
            ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * L_d| := abs_sub _ _
          _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * |L_d| := by
              refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
              rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
          _ ≤ 1 * G.payoffBound + 1 * (G.payoffBound + 1) := add_le_add
              (mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b) G.payoffBound_nonneg)
              (mul_le_mul (exitProb_le_one G s₀ b) hLd_abs (abs_nonneg _) zero_le_one)
          _ = 2 * G.payoffBound + 1 := by ring
      have hdiff2 : |(FinDist.productD (soloRow (soloRow x i a) j a_j)).expect f -
          (FinDist.productD (soloRow x i a)).expect f| ≤ 2 * (2 * G.payoffBound + 2) := by
        have ha1 := (FinDist.productD (soloRow (soloRow x i a) j a_j)).abs_expect_le hf_le
        have ha2 := (FinDist.productD (soloRow x i a)).abs_expect_le hf_le
        have := abs_sub ((FinDist.productD (soloRow (soloRow x i a) j a_j)).expect f)
          ((FinDist.productD (soloRow x i a)).expect f)
        linarith
      have hMB_pos : (0 : ℝ) < 2 * G.payoffBound + 2 := by
        have := G.payoffBound_nonneg; positivity
      have ht_prod : t * (2 * (2 * G.payoffBound + 2)) ≤ h / 16 := by
        have hm := mul_le_mul_of_nonneg_right ht_ms
          (by positivity : (0 : ℝ) ≤ 2 * (2 * G.payoffBound + 2))
        unfold motionStepScale at hm
        have hrw : h / (32 * (2 * G.payoffBound + 2)) * (2 * (2 * G.payoffBound + 2)) = h / 16 := by
          have h2 : h / (32 * (2 * G.payoffBound + 2)) * (2 * (2 * G.payoffBound + 2)) =
              ((2 * h) * (2 * G.payoffBound + 2)) / (32 * (2 * G.payoffBound + 2)) := by ring
          rw [h2, mul_div_mul_right _ _ hMB_pos.ne']
          ring
        linarith
      exact (mul_le_mul_of_nonneg_left hdiff2 ht.1).trans ht_prod
  have hup := (abs_le.mp hsc_diff).2
  linarith

/-- Finite-tree excess-response elimination near `D` (Cardozo §4.2, paragraph 2):
using `hw4 : 4 * (1 + |I| * (2 * B + 1 + h) + 2 * h) ≤ W * h`, any finite tree `(d, r)` at `z`
within `h / 16` of `D` can be converted into a finite tree `(d', r')` with **exact zero penalty**
(`treePenalty = 0`) and `treeCost d' r' ≤ treeCost d r`! -/
theorem exists_zero_penalty_tree_near
    {G : Game A} {s₀ : S} {ℓ D z : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (hW : 0 ≤ W)
    (hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h)
    (hD : D ∈ priceBox G ℓ h) (hz : z ∈ priceBox G ℓ h) (hzD : ∀ i, |z i - D i| < h / 16)
    {v₀ : JointAction A s₀} {x : MixedRow A s₀}
    (hx_pure : x = fun k => by classical exact FinDist.pure (v₀ k))
    (hx : IsSafeProduct G s₀ x) (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    {i₁ i₂ : I} (hi_ne : i₁ ≠ i₂) {a₁ : A s₀ i₁} {a₂ : A s₀ i₂}
    (ha₁_ne : a₁ ≠ v₀ i₁) (ha₂_ne : a₂ ≠ v₀ i₂)
    (ha₁_safe : soloHazard G s₀ x i₁ a₁ = 0) (ha₂_safe : soloHazard G s₀ x i₂ a₂ = 0)
    (d₀ : ℕ) (r₀ : History A → MixedRow A s₀) :
    ∃ (d' : ℕ) (r' : History A → MixedRow A s₀),
      treePenalty G s₀ ℓ z h d' r' = 0 ∧
      treeCost G s₀ ℓ z h W d' r' ≤ treeCost G s₀ ℓ z h W d₀ r₀ := by
  classical
  let τ₁ := motionStepScale G h
  have hτ₁_pos : 0 < τ₁ := motionStepScale_pos G hh
  have hτ₁_lt1 : τ₁ < 1 := (motionStepScale_lt_half G hh hsmall).trans (by norm_num)
  let violSet (d : ℕ) (r : History A → MixedRow A s₀) : Finset I :=
    Finset.univ.filter fun i : I => z i + h < treeBestResp G s₀ r ℓ i d []
  -- Single reduction step when some player `i ∈ violSet d r`:
  have hstep : ∀ (d : ℕ) (r : History A → MixedRow A s₀),
      (violSet d r).Nonempty →
      ∃ r₁ : History A → MixedRow A s₀,
        (violSet (d + 1) r₁ ⊂ violSet d r ∧
          treeCost G s₀ ℓ z h W (d + 1) r₁ ≤ treeCost G s₀ ℓ z h W d r) ∨
        treeCost G s₀ ℓ z h W (d + 1) r₁ ≤ treeCost G s₀ ℓ z h W d r - h * τ₁ := by
    intro d r ⟨i, hi_viol⟩
    have hi_gt : z i + h < treeBestResp G s₀ r ℓ i d [] := (Finset.mem_filter.mp hi_viol).2
    let Z_i := treeBestResp G s₀ r ℓ i d []
    let e_i := Z_i - (z i + h)
    have hei_pos : 0 < e_i := by dsimp [e_i, Z_i]; linarith
    -- Pick a controller `j ∈ {i₁, i₂}` with `j ≠ i`.
    obtain ⟨j, hji, a_j, ha_ne, ha_safe⟩ :
        ∃ (j : I), j ≠ i ∧ ∃ a_j : A s₀ j, a_j ≠ v₀ j ∧ soloHazard G s₀ x j a_j = 0 := by
      by_cases h1 : i = i₁
      · exact ⟨i₂, fun h2 => hi_ne (h1.symm.trans h2.symm), a₂, ha₂_ne, ha₂_safe⟩
      · exact ⟨i₁, Ne.symm h1, a₁, ha₁_ne, ha₁_safe⟩
    let lam := min τ₁ (16 * e_i / (7 * h))
    have hlam_pos : 0 < lam := lt_min hτ₁_pos (div_pos (by linarith) (by linarith))
    have hlam_ms : lam ≤ τ₁ := min_le_left _ _
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam_pos.le, hlam_ms.trans hτ₁_lt1.le⟩
    let v₁ : JointAction A s₀ := Function.update v₀ j a_j
    let y : MixedRow A s₀ := rareSwitch x j a_j lam hlam_Icc
    let r₁ : History A → MixedRow A s₀ :=
      branchRow y fun b => by
        classical exact if b = v₀ then r else if b = v₁ then safeLeaf x else safeLeaf x
    have hsig := pure_signal_branch_values ℓ hx_pure hx ha_ne ha_safe hlam_Icc d r (safeLeaf x)
    have hleaf_val := safeLeaf_values hx ℓ d
    have hoff (k : I) (a : A s₀ k) :=
      offSupport_signal_score_le hl hh hD hzD hx hv j a_j hlam_Icc hlam_ms d k a
    -- Base cost increase is at most `lam * (1 + |I| * (2 * B + 1 + h))`!
    have hbase_inc : treeBase G s₀ ℓ z (d + 1) r₁ ≤
        treeBase G s₀ ℓ z d r +
          lam * (1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h)) := by
      unfold treeBase
      have hst : treeStayProb G s₀ r₁ (d + 1) [] ≤ treeStayProb G s₀ r d [] + lam := by
        have h1 := hsig.1
        change treeStayProb G s₀ r₁ (d + 1) [] = _ at h1
        rw [h1, hleaf_val.1]
        have := treeStayProb_nonneg G s₀ r d []
        nlinarith [hlam_pos]
      have hpay : ∑ k : I, |treePayoff G s₀ r₁ ℓ k (d + 1) [] - z k| ≤
          (∑ k : I, |treePayoff G s₀ r ℓ k d [] - z k|) +
            lam * ((Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h)) := by
        have hconst : lam * ((Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h)) =
            ∑ _k : I, lam * (2 * G.payoffBound + 1 + h) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        rw [hconst, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have h2 := hsig.2.1 k
        change treePayoff G s₀ r₁ ℓ k (d + 1) [] = _ at h2
        rw [h2, hleaf_val.2 k]
        have hsplit : (1 - lam) * treePayoff G s₀ r ℓ k d [] + lam * ℓ k - z k =
            (1 - lam) * (treePayoff G s₀ r ℓ k d [] - z k) + lam * (ℓ k - z k) := by ring
        rw [hsplit]
        have hℓz : |ℓ k - z k| ≤ 2 * G.payoffBound + 1 + h := by
          have ha1 := (abs_le.mp (hl k).1).1; have ha2 := (abs_le.mp (hl k).1).2
          have hz1 := hz.1 k; have hz2 := hz.2 k
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        calc |(1 - lam) * (treePayoff G s₀ r ℓ k d [] - z k) + lam * (ℓ k - z k)|
            ≤ |(1 - lam) * (treePayoff G s₀ r ℓ k d [] - z k)| + |lam * (ℓ k - z k)| :=
              abs_add_le _ _
          _ = (1 - lam) * |treePayoff G s₀ r ℓ k d [] - z k| + lam * |ℓ k - z k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam_Icc.2),
                abs_of_nonneg hlam_pos.le]
          _ ≤ |treePayoff G s₀ r ℓ k d [] - z k| + lam * (2 * G.payoffBound + 1 + h) := by
              have := abs_nonneg (treePayoff G s₀ r ℓ k d [] - z k)
              have := mul_le_mul_of_nonneg_left hℓz hlam_pos.le
              nlinarith
      linarith
    -- Best-response bounds for every `k ≠ i` and for `i`:
    have hresp_other : ∀ k : I, k ≠ i →
        treeBestResp G s₀ r₁ ℓ k (d + 1) [] ≤
          max (treeBestResp G s₀ r ℓ k d []) (z k + h) := by
      intro k hki
      have hsup_off : (Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ k =>
          treeBestResp G s₀ (safeLeaf x) ℓ k d [] +
            soloScore G s₀ y k a (treeBestResp G s₀ (safeLeaf x) ℓ k d [])) ≤ z k + h :=
        Finset.sup'_le _ _ fun a _ => by linarith [(hoff k a).2]
      have hleaf_le : treeBestResp G s₀ (safeLeaf x) ℓ k d [] ≤ z k + h := by
        linarith [(hoff k (v₀ k)).1]
      by_cases hkj : k = j
      · subst hkj
        have h3 := hsig.2.2.1
        change treeBestResp G s₀ r₁ ℓ k (d + 1) [] ≤ _ at h3
        exact h3.trans (max_le (max_le (le_max_left _ _) (hleaf_le.trans (le_max_right _ _)))
          (hsup_off.trans (le_max_right _ _)))
      · have h4 := hsig.2.2.2 k hkj
        change treeBestResp G s₀ r₁ ℓ k (d + 1) [] ≤ _ at h4
        refine h4.trans (max_le ?_ (hsup_off.trans (le_max_right _ _)))
        have hA : treeBestResp G s₀ r ℓ k d [] ≤ max (treeBestResp G s₀ r ℓ k d []) (z k + h) :=
          le_max_left _ _
        have hB : treeBestResp G s₀ (safeLeaf x) ℓ k d [] ≤
            max (treeBestResp G s₀ r ℓ k d []) (z k + h) := hleaf_le.trans (le_max_right _ _)
        nlinarith [hlam_Icc.1, hlam_Icc.2]
    have hpen_other : ∀ k : I, k ≠ i →
        max (treeBestResp G s₀ r₁ ℓ k (d + 1) [] - z k - h) 0 ≤
          max (treeBestResp G s₀ r ℓ k d [] - z k - h) 0 := by
      intro k hki
      refine max_le ?_ (le_max_right _ _)
      have h1 := hresp_other k hki
      rcases le_total (treeBestResp G s₀ r ℓ k d []) (z k + h) with hle | hge
      · rw [max_eq_right hle] at h1
        exact (by linarith : treeBestResp G s₀ r₁ ℓ k (d + 1) [] - z k - h ≤ 0).trans
          (le_max_right _ _)
      · rw [max_eq_left hge] at h1
        exact (by linarith : treeBestResp G s₀ r₁ ℓ k (d + 1) [] - z k - h ≤
          treeBestResp G s₀ r ℓ k d [] - z k - h).trans (le_max_left _ _)
    have hviol_sub : violSet (d + 1) r₁ ⊆ violSet d r := by
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ hi_viol
      · have hgt := (Finset.mem_filter.mp hk).2
        have h1 := hresp_other k hki
        have hgt_r : z k + h < treeBestResp G s₀ r ℓ k d [] := by
          by_contra! hle
          rw [max_eq_right hle] at h1
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt_r⟩
    -- Player `i`'s new best response (`i ≠ j`):
    have hresp_i : treeBestResp G s₀ r₁ ℓ i (d + 1) [] ≤
        max ((1 - lam) * Z_i + lam * (z i + 9 * h / 16)) (z i + 21 * h / 32) := by
      have h4 := hsig.2.2.2 i hji.symm
      change treeBestResp G s₀ r₁ ℓ i (d + 1) [] ≤ _ at h4
      refine h4.trans (max_le_max ?_ ?_)
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hoff i (v₀ i)).1 hlam_pos.le)
      · exact Finset.sup'_le _ _ fun a _ => (hoff i a).2
    have h716 : (7 / 16) * h * lam ≤ e_i := by
      have hle : lam ≤ 16 * e_i / (7 * h) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : 0 < 7 * h)).mp hle
      linarith
    have hresp_i_drop : treeBestResp G s₀ r₁ ℓ i (d + 1) [] ≤ Z_i - (7 / 16) * h * lam := by
      refine hresp_i.trans (max_le ?_ ?_)
      · dsimp only [e_i] at hei_pos ⊢
        -- `(1 - lam)*Z_i + lam*(z i + 9*h/16) = Z_i - lam*(e_i + 7*h/16) ≤ Z_i - (7/16)*h*lam`.
        have hid : (1 - lam) * Z_i + lam * (z i + 9 * h / 16) =
            Z_i - lam * (e_i + 7 * h / 16) := by dsimp [e_i]; ring
        rw [hid]
        nlinarith
      · dsimp only [e_i] at h716
        linarith
    have hpen_i_drop : max (treeBestResp G s₀ r₁ ℓ i (d + 1) [] - z i - h) 0 ≤
        max (Z_i - z i - h) 0 - (7 / 16) * h * lam := by
      have hmax_Zi : max (Z_i - z i - h) 0 = e_i := by
        rw [show Z_i - z i - h = e_i by dsimp only [e_i]; ring]
        exact max_eq_left hei_pos.le
      rw [hmax_Zi]
      refine max_le ?_ (by linarith)
      dsimp only [e_i]
      linarith
    -- Total penalty drops by at least `(7 / 16) * h * lam`!
    have hpen_tot : treePenalty G s₀ ℓ z h (d + 1) r₁ ≤
        treePenalty G s₀ ℓ z h d r - (7 / 16) * h * lam := by
      unfold treePenalty
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have her_le : ∑ k ∈ Finset.univ.erase i,
          max (treeBestResp G s₀ r₁ ℓ k (d + 1) [] - z k - h) 0 ≤
          ∑ k ∈ Finset.univ.erase i, max (treeBestResp G s₀ r ℓ k d [] - z k - h) 0 :=
        Finset.sum_le_sum fun k hk => hpen_other k (Finset.mem_erase.mp hk).1
      linarith
    -- Combine base increase and `W * penalty` decrease using `hw4`!
    have hcost_drop : treeCost G s₀ ℓ z h W (d + 1) r₁ ≤
        treeCost G s₀ ℓ z h W d r - h * lam := by
      unfold treeCost
      have hW_pen : W * treePenalty G s₀ ℓ z h (d + 1) r₁ ≤
          W * treePenalty G s₀ ℓ z h d r - (7 / 16) * (W * h) * lam := by
        have hm := mul_le_mul_of_nonneg_left hpen_tot hW
        linarith
      have hWh_ge : (7 / 16) * (4 * (1 + (Fintype.card I : ℝ) *
          (2 * G.payoffBound + 1 + h) + 2 * h)) * lam ≤
          (7 / 16) * (W * h) * lam :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw4 (by norm_num)) hlam_pos.le
      have hB_nn := G.payoffBound_nonneg
      have hterm_nn : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) := by positivity
      nlinarith
    refine ⟨r₁, ?_⟩
    rcases le_or_gt (16 * e_i / (7 * h)) τ₁ with hle_τ | hgt_τ
    · left
      have hlam_eq : lam = 16 * e_i / (7 * h) := min_eq_right hle_τ
      have h716_eq : (7 / 16) * h * lam = e_i := by
        rw [hlam_eq]
        have h7h : 7 * h ≠ 0 := by positivity
        field_simp [h7h]
      have hi_not_viol : i ∉ violSet (d + 1) r₁ := by
        intro hmem
        have hgt := (Finset.mem_filter.mp hmem).2
        rw [h716_eq] at hresp_i_drop
        dsimp only [e_i] at hresp_i_drop
        linarith
      refine ⟨Finset.ssubset_iff_subset_ne.mpr
        ⟨hviol_sub, fun heq => hi_not_viol (heq ▸ hi_viol)⟩, ?_⟩
      have : 0 < h * lam := mul_pos hh hlam_pos
      linarith
    · right
      have hlam_eq : lam = τ₁ := min_eq_left hgt_τ.le
      rw [hlam_eq] at hcost_drop
      exact hcost_drop
  -- Nested induction on `(n : ℕ)` (`treeCost < n * (h * τ₁)`) and `(vc : ℕ)` (`(violSet).card`).
  have hcost_nn : ∀ d r, 0 ≤ treeCost G s₀ ℓ z h W d r := fun d r =>
    add_nonneg (add_nonneg (treeStayProb_nonneg G s₀ r d [])
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg hW (Finset.sum_nonneg fun _ _ => le_max_right _ _))
  have hind : ∀ (n : ℕ) (vc : ℕ) (d : ℕ) (r : History A → MixedRow A s₀),
      treeCost G s₀ ℓ z h W d r < (n : ℝ) * (h * τ₁) →
      (violSet d r).card ≤ vc →
      ∃ (d' : ℕ) (r' : History A → MixedRow A s₀),
        treePenalty G s₀ ℓ z h d' r' = 0 ∧
        treeCost G s₀ ℓ z h W d' r' ≤ treeCost G s₀ ℓ z h W d r := by
    intro n
    induction n with
    | zero =>
      intro _ d r hlt _
      rw [Nat.cast_zero, zero_mul] at hlt
      exact absurd hlt (not_lt.mpr (hcost_nn d r))
    | succ n ihn =>
      intro vc
      induction vc with
      | zero =>
        intro d r _ hvc0
        have hemp : violSet d r = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hvc0)
        refine ⟨d, r, ?_, le_rfl⟩
        refine Finset.sum_eq_zero fun i _ => max_eq_right ?_
        have hnot : i ∉ violSet d r := by rw [hemp]; exact Finset.notMem_empty i
        have hle : treeBestResp G s₀ r ℓ i d [] ≤ z i + h := by
          by_contra! hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
        linarith
      | succ vc ihvc =>
        intro d r hlt hvc
        by_cases hne : (violSet d r).Nonempty
        · obtain ⟨r₁, ⟨hssub, hle_c⟩ | hdrop_c⟩ := hstep d r hne
          · have hcard_lt := Finset.card_lt_card hssub
            obtain ⟨d', r', hp0, hc'⟩ := ihvc (d + 1) r₁ (hle_c.trans_lt hlt) (by omega)
            exact ⟨d', r', hp0, hc'.trans hle_c⟩
          · have hlt_n : treeCost G s₀ ℓ z h W (d + 1) r₁ < (n : ℝ) * (h * τ₁) := by
              push_cast at hlt
              linarith
            obtain ⟨d', r', hp0, hc'⟩ := ihn ((violSet (d + 1) r₁).card) (d + 1) r₁ hlt_n le_rfl
            have : 0 < h * τ₁ := mul_pos hh hτ₁_pos
            exact ⟨d', r', hp0, hc'.trans (by linarith)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨d, r, Finset.sum_eq_zero fun i _ => max_eq_right ?_, le_rfl⟩
          have hnot : i ∉ violSet d r := by rw [hne]; exact Finset.notMem_empty i
          have hle : treeBestResp G s₀ r ℓ i d [] ≤ z i + h := by
            by_contra! hgt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
          linarith
  have hδ_pos : 0 < h * τ₁ := mul_pos hh hτ₁_pos
  let n₀ : ℕ := Nat.floor (treeCost G s₀ ℓ z h W d₀ r₀ / (h * τ₁)) + 1
  have hn₀_lt : treeCost G s₀ ℓ z h W d₀ r₀ < (n₀ : ℝ) * (h * τ₁) := by
    rw [ ← div_lt_iff₀ hδ_pos]
    dsimp only [n₀]
    push_cast
    exact Nat.lt_floor_add_one _
  exact hind n₀ (violSet d₀ r₀).card d₀ r₀ hn₀_lt le_rfl

/-- **Cardozo Section 4.2, Equation (4) (`slice_convex_near`):**
On `N = {z ∈ priceBox G ℓ h | ∀ i, |z i - D i| < h / 16}`, `treePrice` is convex along every
segment `(1 - t) • z₀ + t • z₁` (`0 < t ≤ motionStepScale G h`) sharing ANY controller coordinate
`z₀ k = z₁ k`. -/
lemma slice_convex_near
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (hW : 0 ≤ W)
    (hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h)
    (hD : D ∈ priceBox G ℓ h)
    {v₀ : JointAction A s₀} {x : MixedRow A s₀}
    (hx_pure : x = fun k => by classical exact FinDist.pure (v₀ k))
    (hx : IsSafeProduct G s₀ x) (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    {i₁ i₂ : I} (hi_ne : i₁ ≠ i₂) {a₁ : A s₀ i₁} {a₂ : A s₀ i₂}
    (ha₁_ne : a₁ ≠ v₀ i₁) (ha₂_ne : a₂ ≠ v₀ i₂)
    (ha₁_safe : soloHazard G s₀ x i₁ a₁ = 0) (ha₂_safe : soloHazard G s₀ x i₂ a₂ = 0)
    {k : I} (hck : IsController G s₀ x k)
    {z₀ z₁ : I → ℝ} (hz₀ : z₀ ∈ priceBox G ℓ h) (hz₀D : ∀ i, |z₀ i - D i| < h / 16)
    (hz₁ : z₁ ∈ priceBox G ℓ h) (hz₁D : ∀ i, |z₁ i - D i| < h / 16)
    (hk_eq : z₀ k = z₁ k)
    {t : ℝ} (ht0 : 0 < t) (ht_ms : t ≤ motionStepScale G h) :
    treePrice G s₀ ℓ ((1 - t) • z₀ + t • z₁) h W ≤
      (1 - t) * treePrice G s₀ ℓ z₀ h W + t * treePrice G s₀ ℓ z₁ h W := by
  classical
  have ht1 : t ≤ 1 := (ht_ms.trans_lt (motionStepScale_lt_half G hh hsmall)).le.trans (by norm_num)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  -- Extract a safe alternative `a_k ≠ v₀ k` for controller `k`.
  obtain ⟨u_k, w_k, huw_k, hu_k, hw_k⟩ := hck
  obtain ⟨a_k, hak_ne, hak_safe⟩ : ∃ a_k : A s₀ k, a_k ≠ v₀ k ∧ soloHazard G s₀ x k a_k = 0 := by
    by_cases h1 : u_k = v₀ k
    · exact ⟨w_k, fun h2 => huw_k (h1.trans h2.symm), hw_k⟩
    · exact ⟨u_k, h1, hu_k⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨d₀_raw, r₀_raw, rfl⟩, hc₀_lt⟩ :=
    Real.lt_sInf_add_pos (treeCosts_nonempty G s₀ ℓ z₀ h W) hε2
  obtain ⟨_, ⟨d₁_raw, r₁_raw, rfl⟩, hc₁_lt⟩ :=
    Real.lt_sInf_add_pos (treeCosts_nonempty G s₀ ℓ z₁ h W) hε2
  change treeCost G s₀ ℓ z₀ h W d₀_raw r₀_raw < treePrice G s₀ ℓ z₀ h W + ε / 2 at hc₀_lt
  change treeCost G s₀ ℓ z₁ h W d₁_raw r₁_raw < treePrice G s₀ ℓ z₁ h W + ε / 2 at hc₁_lt
  -- Zero out excess penalties at `z₀` and `z₁`!
  obtain ⟨d₀, r₀_z, hp₀, hc₀_le⟩ := exists_zero_penalty_tree_near hl hh hsmall hW hw4
    hD hz₀ hz₀D hx_pure hx hv hi_ne ha₁_ne ha₂_ne ha₁_safe ha₂_safe d₀_raw r₀_raw
  obtain ⟨d₁, r₁_z, hp₁, hc₁_le⟩ := exists_zero_penalty_tree_near hl hh hsmall hW hw4
    hD hz₁ hz₁D hx_pure hx hv hi_ne ha₁_ne ha₂_ne ha₁_safe ha₂_safe d₁_raw r₁_raw
  have hbase₀_lt : treeBase G s₀ ℓ z₀ d₀ r₀_z < treePrice G s₀ ℓ z₀ h W + ε / 2 := by
    have : treeCost G s₀ ℓ z₀ h W d₀ r₀_z = treeBase G s₀ ℓ z₀ d₀ r₀_z := by
      unfold treeCost; rw [hp₀, mul_zero, add_zero]
    linarith
  have hbase₁_lt : treeBase G s₀ ℓ z₁ d₁ r₁_z < treePrice G s₀ ℓ z₁ h W + ε / 2 := by
    have : treeCost G s₀ ℓ z₁ h W d₁ r₁_z = treeBase G s₀ ℓ z₁ d₁ r₁_z := by
      unfold treeCost; rw [hp₁, mul_zero, add_zero]
    linarith
  have hresp₀_z : ∀ i, treeBestResp G s₀ r₀_z ℓ i d₀ [] ≤ z₀ i + h := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      le_max_right (treeBestResp G s₀ r₀_z ℓ j d₀ [] - z₀ j - h) 0).mp hp₀ i (Finset.mem_univ i)
    linarith [le_max_left (treeBestResp G s₀ r₀_z ℓ i d₀ [] - z₀ i - h) 0]
  have hresp₁_z : ∀ i, treeBestResp G s₀ r₁_z ℓ i d₁ [] ≤ z₁ i + h := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      le_max_right (treeBestResp G s₀ r₁_z ℓ j d₁ [] - z₁ j - h) 0).mp hp₁ i (Finset.mem_univ i)
    linarith [le_max_left (treeBestResp G s₀ r₁_z ℓ i d₁ [] - z₁ i - h) 0]
  -- Pad both trees to common depth `d := max d₀ d₁`, then branch on controller `k`'s signal!
  let d := max d₀ d₁
  let r₀ := padTree x (d - d₀) r₀_z
  let r₁ := padTree x (d - d₁) r₁_z
  have hd₀_eq : (d - d₀) + d₀ = d := Nat.sub_add_cancel (le_max_left _ _)
  have hd₁_eq : (d - d₁) + d₁ = d := Nat.sub_add_cancel (le_max_right _ _)
  have hpad₀ := padTree_values hx ℓ D hv d₀ r₀_z (d - d₀)
  have hpad₁ := padTree_values hx ℓ D hv d₁ r₁_z (d - d₁)
  rw [hd₀_eq] at hpad₀
  rw [hd₁_eq] at hpad₁
  have hbase_pad₀ : treeBase G s₀ ℓ z₀ d r₀ = treeBase G s₀ ℓ z₀ d₀ r₀_z := by
    dsimp only [r₀]; unfold treeBase; simp_rw [hpad₀.1, hpad₀.2.1]
  have hbase_pad₁ : treeBase G s₀ ℓ z₁ d r₁ = treeBase G s₀ ℓ z₁ d₁ r₁_z := by
    dsimp only [r₁]; unfold treeBase; simp_rw [hpad₁.1, hpad₁.2.1]
  -- Wait: to apply `slice_price_le` cleanly even when `treeBestResp r₀ ℓ i d [] < z₀ i + h`,
  -- simply bound `treeBestResp u ℓ i (d + 1) [] ≤ ((1 - t) * z₀ i + t * z₁ i) + h` directly!
  let v₁ : JointAction A s₀ := Function.update v₀ k a_k
  let y : MixedRow A s₀ := rareSwitch x k a_k t ht_Icc
  let u : History A → MixedRow A s₀ :=
    branchRow y fun b => by
      classical exact if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x
  have hsig := pure_signal_branch_values ℓ hx_pure hx hak_ne hak_safe ht_Icc d r₀ r₁
  have hz_conv : ∀ i, |((1 - t) * z₀ i + t * z₁ i) - D i| < h / 16 := fun i => by
    have hid : ((1 - t) * z₀ i + t * z₁ i) - D i =
        (1 - t) * (z₀ i - D i) + t * (z₁ i - D i) := by ring
    rw [hid]
    calc |(1 - t) * (z₀ i - D i) + t * (z₁ i - D i)|
        ≤ (1 - t) * |z₀ i - D i| + t * |z₁ i - D i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0.le]
      _ < (1 - t) * (h / 16) + t * (h / 16) := by
          have h1 : (1 - t) * |z₀ i - D i| ≤ (1 - t) * (h / 16) :=
            mul_le_mul_of_nonneg_left (hz₀D i).le (sub_nonneg.mpr ht1)
          have h2 : t * |z₁ i - D i| < t * (h / 16) :=
            mul_lt_mul_of_pos_left (hz₁D i) ht0
          linarith
      _ = h / 16 := by ring
  let z_t : I → ℝ := (1 - t) • z₀ + t • z₁
  have hr₀_bnd : ∀ i, treeBestResp G s₀ r₀ ℓ i d [] ≤ z₀ i + h := fun i =>
    (hpad₀.2.2 i).trans (max_le (hresp₀_z i) (by linarith [(abs_lt.mp (hz₀D i)).1]))
  have hr₁_bnd : ∀ i, treeBestResp G s₀ r₁ ℓ i d [] ≤ z₁ i + h := fun i =>
    (hpad₁.2.2 i).trans (max_le (hresp₁_z i) (by linarith [(abs_lt.mp (hz₁D i)).1]))
  have hoff (i : I) (a : A s₀ i) :=
    offSupport_signal_score_le hl hh hD hz_conv hx hv k a_k ht_Icc ht_ms d i a
  have hu_resp : ∀ i : I, treeBestResp G s₀ u ℓ i (d + 1) [] ≤ z_t i + h := by
    intro i
    have hsup_off : (Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i =>
        treeBestResp G s₀ (safeLeaf x) ℓ i d [] +
          soloScore G s₀ y i a (treeBestResp G s₀ (safeLeaf x) ℓ i d [])) ≤ z_t i + h :=
      Finset.sup'_le _ _ fun a _ => by
        have h1 := (hoff i a).2
        have hzt_i : z_t i = (1 - t) * z₀ i + t * z₁ i := rfl
        rw [← hzt_i] at h1
        linarith
    by_cases hik : i = k
    · subst hik
      have h3 := hsig.2.2.1
      change treeBestResp G s₀ u ℓ i (d + 1) [] ≤ _ at h3
      have hzt_k : z_t i = z₁ i := by
        change (1 - t) * z₀ i + t * z₁ i = z₁ i
        rw [hk_eq]; ring
      refine h3.trans (max_le (max_le ?_ ?_) hsup_off)
      · rw [hzt_k, ← hk_eq]; exact hr₀_bnd i
      · rw [hzt_k]; exact hr₁_bnd i
    · have h4 := hsig.2.2.2 i hik
      change treeBestResp G s₀ u ℓ i (d + 1) [] ≤ _ at h4
      refine h4.trans (max_le ?_ hsup_off)
      have hzt_i : z_t i = (1 - t) * z₀ i + t * z₁ i := rfl
      rw [hzt_i]
      have hm0 := mul_le_mul_of_nonneg_left (hr₀_bnd i) (sub_nonneg.mpr ht1)
      have hm1 := mul_le_mul_of_nonneg_left (hr₁_bnd i) ht0.le
      linarith
  have hu_pen0 : treePenalty G s₀ ℓ z_t h (d + 1) u = 0 :=
    Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hu_resp i])
  have hu_base : treeBase G s₀ ℓ z_t (d + 1) u ≤
      (1 - t) * treeBase G s₀ ℓ z₀ d₀ r₀_z + t * treeBase G s₀ ℓ z₁ d₁ r₁_z := by
    rw [← hbase_pad₀, ← hbase_pad₁]
    unfold treeBase
    have hs1 := hsig.1
    change treeStayProb G s₀ u (d + 1) [] = _ at hs1
    rw [hs1, mul_add, mul_add t, add_add_add_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have hs2 := hsig.2.1 i
    change treePayoff G s₀ u ℓ i (d + 1) [] = _ at hs2
    have hzt_i : z_t i = (1 - t) * z₀ i + t * z₁ i := rfl
    rw [hs2, hzt_i, show (1 - t) * treePayoff G s₀ r₀ ℓ i d [] +
        t * treePayoff G s₀ r₁ ℓ i d [] - ((1 - t) * z₀ i + t * z₁ i) =
      (1 - t) * (treePayoff G s₀ r₀ ℓ i d [] - z₀ i) +
        t * (treePayoff G s₀ r₁ ℓ i d [] - z₁ i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0.le]
  have hprice := treePrice_le_cost G s₀ ℓ z_t h hW (d + 1) u
  unfold treeCost at hprice
  rw [hu_pen0, mul_zero, add_zero] at hprice
  have hm0 := mul_le_mul_of_nonneg_left hbase₀_lt.le (sub_nonneg.mpr ht1)
  have hm1 := mul_le_mul_of_nonneg_left hbase₁_lt.le ht0.le
  linarith

/-- **Cardozo Section 4.2, Lemma 5 (`lemma_pair_localMin`):**
If `x` is a pure safe vertex with two controllers whose safe alternatives jointly absorb,
`bestSoloReceiptLe G s₀ x i (D i)`, and `D` is nonregular (`¬ PriceDescentAt`), then `D` is a
relative local minimum of `treePrice` on `priceBox G ℓ h`. -/
theorem lemma_pair_localMin
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h)
    (hD : D ∈ priceBox G ℓ h)
    {v₀ : JointAction A s₀} {x : MixedRow A s₀}
    (hx_pure : x = fun k => by classical exact FinDist.pure (v₀ k))
    (hx : IsSafeProduct G s₀ x) (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    {i₁ i₂ : I} (hi_ne : i₁ ≠ i₂) {a₁ : A s₀ i₁} {a₂ : A s₀ i₂}
    (ha₁_ne : a₁ ≠ v₀ i₁) (ha₂_ne : a₂ ≠ v₀ i₂)
    (ha₁_safe : soloHazard G s₀ x i₁ a₁ = 0) (ha₂_safe : soloHazard G s₀ x i₂ a₂ = 0)
    (hpair_pos : 0 < hazard G s₀ (soloRow (soloRow x i₁ a₁) i₂ a₂))
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D) :
    ∃ U : Set (I → ℝ), IsOpen U ∧ D ∈ U ∧
      ∀ z ∈ priceBox G ℓ h ∩ U, treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ z h W := by
  classical
  have hB_nn := G.payoffBound_nonneg
  have hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by positivity
    linarith
  let N_ball : Set (I → ℝ) := {z | ∀ i : I, |z i - D i| < h / 16}
  have hN_open : IsOpen N_ball := by
    have heq : N_ball = ⋂ i : I, {z : I → ℝ | |z i - D i| < h / 16} := by ext z; simp [N_ball]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hDN : D ∈ N_ball := fun i => by rw [sub_self, abs_zero]; linarith
  let τ₁ := motionStepScale G h
  have hτ₁_pos : 0 < τ₁ := motionStepScale_pos G hh
  have hτ₁_le1 : τ₁ ≤ 1 := (motionStepScale_lt_half G hh hsmall).le.trans (by norm_num)
  -- Step 1: By `slice_convex_near` + `slice_min_of_no_descent`, `treePrice D ≤ treePrice w`
  -- whenever `w ∈ priceBox G ℓ h ∩ N_ball` shares ANY controller coordinate `w k = D k`!
  have hslice_min : ∀ {k : I}, IsController G s₀ x k →
      ∀ w ∈ priceBox G ℓ h ∩ N_ball, D k = w k →
        treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ w h W := by
    intro k hck w hw hDk
    exact slice_min_of_no_descent (continuous_treePrice G s₀ ℓ h hW) hnd
      hN_open hDN hτ₁_pos hτ₁_le1
      (fun z₀ hz₀ z₁ hz₁ hzk t ht =>
        slice_convex_near hl hh hsmall hW hw4 hD hx_pure hx hv hi_ne
          ha₁_ne ha₂_ne ha₁_safe ha₂_safe hck hz₀.1 hz₀.2 hz₁.1 hz₁.2 hzk ht.1 ht.2)
      hw hDk
  -- Step 2: Build the pair minimal neighbor `J = {i₁, i₂}`, `c = update (update v₀ i₁ a₁) i₂ a₂`.
  let c_pair : JointAction A s₀ := Function.update (Function.update v₀ i₁ a₁) i₂ a₂
  have hrep_pair : replaceSub x {i₁, i₂} c_pair = soloRow (soloRow x i₁ a₁) i₂ a₂ := by
    funext k
    unfold replaceSub soloRow
    by_cases hk2 : k = i₂
    · subst hk2; simp [c_pair]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [c_pair, hk2]
      · rw [hx_pure]; simp [hk1, hk2]
  have hmin_pair : IsMinimalNeighbor G s₀ x {i₁, i₂} c_pair := by
    refine ⟨⟨i₁, by simp⟩, by rw [hrep_pair]; exact hpair_pos, fun T hT => ?_⟩
    -- Every proper subset `T ⊂ {i₁, i₂}` is `∅`, `{i₁}`, or `{i₂}`!
    have hT_sub : T ⊆ {i₁, i₂} := hT.subset
    by_cases h1 : i₁ ∈ T
    · have h2 : i₂ ∉ T := fun h2 =>
        hT.ne (Finset.Subset.antisymm hT_sub (by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption))
      have hTeq : T = {i₁} := Finset.Subset.antisymm
        (fun k hk => by
          have := hT_sub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right fun he => h2 (he ▸ hk))
        (Finset.singleton_subset_iff.mpr h1)
      rw [hTeq, replaceSub_singleton]
      have hc1 : c_pair i₁ = a₁ := by simp [c_pair, Function.update_of_ne hi_ne]
      rw [hc1]; exact ha₁_safe
    · by_cases h2 : i₂ ∈ T
      · have hTeq : T = {i₂} := Finset.Subset.antisymm
          (fun k hk => by
            have := hT_sub hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left fun he => h1 (he ▸ hk))
          (Finset.singleton_subset_iff.mpr h2)
        rw [hTeq, replaceSub_singleton]
        have hc2 : c_pair i₂ = a₂ := by simp [c_pair]
        rw [hc2]; exact ha₂_safe
      · have hTeq : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
          have := hT_sub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> [exact h1 hk; exact h2 hk]
        rw [hTeq, replaceSub_empty]; exact hx
  let R : I → ℝ := neighborReceipt G s₀ x {i₁, i₂} c_pair
  have hR_rew : ∀ k, expectedExitReward G s₀ (soloRow (soloRow x i₁ a₁) i₂ a₂) k =
      hazard G s₀ (soloRow (soloRow x i₁ a₁) i₂ a₂) * R k := fun k => by
    dsimp only [R]
    unfold neighborReceipt
    rw [hrep_pair, mul_div_cancel₀ _ hpair_pos.ne']
  -- Controllers `i₁` and `i₂`:
  have hci₁ : IsController G s₀ x i₁ :=
    ⟨v₀ i₁, a₁, ha₁_ne.symm, by
      have hsr : soloRow x i₁ (v₀ i₁) = x := by
        funext k; unfold soloRow; by_cases hk : k = i₁
        · subst hk; rw [hx_pure]; simp
        · simp [Function.update_of_ne hk]
      unfold soloHazard; rw [hsr]; exact hx, ha₁_safe⟩
  have hci₂ : IsController G s₀ x i₂ :=
    ⟨v₀ i₂, a₂, ha₂_ne.symm, by
      have hsr : soloRow x i₂ (v₀ i₂) = x := by
        funext k; unfold soloRow; by_cases hk : k = i₂
        · subst hk; rw [hx_pure]; simp
        · simp [Function.update_of_ne hk]
      unfold soloHazard; rw [hsr]; exact hx, ha₂_safe⟩
  -- Step 3: If no binding floor is harmed (`∀ l, D l = ℓ l - h/2 → D l ≤ R l`), motion is regular.
  -- contradicts `hnd`!
  let J_fn : Fin 1 → Finset I := fun _ => {i₁, i₂}
  let c_fn : Fin 1 → JointAction A s₀ := fun _ => c_pair
  let π_fn : Fin 1 → ℝ := fun _ => 1
  have hno_single : ∀ (m : Fin 1) (i : I), J_fn m ≠ {i} := fun _ i heq => by
    have h1 : i₁ ∈ ({i} : Finset I) := heq ▸ by simp [J_fn]
    have h2 : i₂ ∈ ({i} : Finset I) := heq ▸ by simp [J_fn]
    simp only [Finset.mem_singleton] at h1 h2
    exact hi_ne (h1.trans h2.symm)
  have hne_harm : ∃ k, D k = ℓ k - h / 2 ∧ R k < D k := by
    by_contra! hall_ok
    apply hnd
    refine lemma_motion_regular hl hh hsmall gap hW hw1 hD hx hv le_rfl
      J_fn c_fn π_fn (fun _ => hmin_pair) (fun _ => zero_lt_one) (by simp [π_fn])
      (fun m i hJ => absurd hJ (hno_single m i)) (fun i hDi => ?_)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, π_fn,
      one_mul, J_fn, c_fn]
    rw [← hDi]
    exact hall_ok i hDi
  -- Step 4: Choose a small open neighborhood `U ⊆ N_ball` of `D` on which the first-floor step
  -- `t = ratio(z)` from `first_floor_segment` has `t ≤ τ₁`, `(1-t)•z + t•R ∈ priceBox ∩ N_ball`.
  let F : I → ℝ := fun i => ℓ i - h / 2
  let T_harm : Finset I := Finset.univ.filter fun k => D k = F k ∧ R k < D k
  obtain ⟨k₀, hk₀_D, hk₀_R⟩ := hne_harm
  have hk₀_T : k₀ ∈ T_harm := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_D, hk₀_R⟩
  let gap₀ : ℝ := D k₀ - R k₀
  have hgap₀_pos : 0 < gap₀ := by dsimp [gap₀]; linarith
  let nonBind : Finset I := Finset.univ.filter fun i => F i < D i
  let slack : ℝ := if hne : nonBind.Nonempty then
      nonBind.inf' hne (fun i => (D i - F i) / 2)
    else h
  have hslack_pos : 0 < slack := by
    dsimp only [slack]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff _).mpr fun i hi => ?_
      have := (Finset.mem_filter.mp hi).2; linarith
    · exact hh
  let M_B : ℝ := 2 * G.payoffBound + 2
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  let τ_rad : ℝ := min τ₁ (min ((h / 32) / M_B) (slack / M_B))
  have hτ_rad_pos : 0 < τ_rad :=
    lt_min hτ₁_pos (lt_min (div_pos (by linarith) hMB_pos) (div_pos hslack_pos hMB_pos))
  let rad : ℝ := min (h / 32) (min slack (τ_rad * gap₀))
  have hrad_pos : 0 < rad :=
    lt_min (by linarith) (lt_min hslack_pos (mul_pos hτ_rad_pos hgap₀_pos))
  let U : Set (I → ℝ) := {z | ∀ i : I, |z i - D i| < rad}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : I, {z : I → ℝ | |z i - D i| < rad} := by ext z; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hDU : D ∈ U := fun i => by simp [hrad_pos]
  refine ⟨U, hU_open, hDU, ?_⟩
  rintro z ⟨hz, hzU⟩
  have hz_N : z ∈ N_ball := fun i => (hzU i).trans_le ((min_le_left _ _).trans (by linarith))
  obtain ⟨t, ⟨ht0_ge, ht1_lt⟩, hbind_ok, k, hck, hDk_eq, hYk_eq⟩ :=
    first_floor_segment (firstFloor_of_minmax hl hh) hD hx hv hi_ne hci₁ hci₂
      a₁ a₂ ha₁_safe ha₂_safe hpair_pos hR_rew hz ⟨k₀, hk₀_D, hk₀_R⟩
  -- Bound `t ≤ (z k₀ - D k₀) / (z k₀ - R k₀) ≤ τ_rad`!
  have ht_le_τrad : t ≤ τ_rad := by
    have h1 := hbind_ok k₀ hk₀_D
    -- `(1 - t) * z k₀ + t * R k₀ = z k₀ - t * (z k₀ - R k₀) ≥ D k₀`!
    have hzk0_ge : D k₀ ≤ z k₀ := by rw [hk₀_D]; exact hz.1 k₀
    have hden_ge : gap₀ ≤ z k₀ - R k₀ := by dsimp [gap₀]; linarith
    have hmul : t * gap₀ ≤ z k₀ - D k₀ := by
      have : t * (z k₀ - R k₀) ≤ z k₀ - D k₀ := by linarith
      nlinarith
    have hdiff_lt : z k₀ - D k₀ < τ_rad * gap₀ :=
      (le_abs_self _).trans_lt ((hzU k₀).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact le_of_mul_le_mul_right (hmul.trans hdiff_lt.le) hgap₀_pos
  let Y : I → ℝ := (1 - t) • z + t • R
  have hY_eq_motion : Y = motionMap G s₀ x J_fn c_fn π_fn t z := by
    funext i
    simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, motionMap,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, π_fn, one_mul,
      hno_single 0 i, ↓reduceIte, J_fn, c_fn]
    dsimp only [R]
    ring
  have hRz_abs : ∀ i, |R i - z i| ≤ M_B := fun i => by
    have h1 := abs_neighborReceipt_le hmin_pair i
    have h2 := hz.1 i; have h3 := hz.2 i
    have h4 := (abs_le.mp (hl i).1).1
    dsimp only [R, M_B]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hY_in_box : Y ∈ priceBox G ℓ h := by
    constructor
    · intro i
      change F i ≤ (1 - t) * z i + t * R i
      rcases eq_or_lt_of_le (hD.1 i) with hbind | hnbind
      · change ℓ i - h / 2 ≤ _
        dsimp only at hbind
        rw [hbind]
        exact hbind_ok i hbind.symm
      · have hi_nb : i ∈ nonBind := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnbind⟩
        have hne_nb : nonBind.Nonempty := ⟨i, hi_nb⟩
        have hsl_le : slack ≤ (D i - F i) / 2 := by
          dsimp only [slack]; simp only [hne_nb, ↓reduceDIte]; exact Finset.inf'_le _ hi_nb
        have hz_low : F i + slack ≤ z i := by
          have := (abs_lt.mp ((hzU i).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
          linarith
        have hstep_le : |t * (R i - z i)| ≤ slack := by
          rw [abs_mul, abs_of_nonneg ht0_ge]
          calc t * |R i - z i| ≤ (slack / M_B) * M_B :=
                mul_le_mul (ht_le_τrad.trans ((min_le_right _ _).trans (min_le_right _ _)))
                  (hRz_abs i) (abs_nonneg _) (div_pos hslack_pos hMB_pos).le
            _ = slack := div_mul_cancel₀ _ hMB_pos.ne'
        have := (abs_le.mp hstep_le).1
        linarith [show (1 - t) * z i + t * R i = z i + t * (R i - z i) by ring]
    · intro i
      change (1 - t) * z i + t * R i ≤ G.payoffBound + 1
      have hRi : R i ≤ G.payoffBound + 1 := by
        have := (abs_le.mp (abs_neighborReceipt_le hmin_pair i)).2
        dsimp only [R]; linarith
      have hzi : z i ≤ G.payoffBound + 1 := hz.2 i
      nlinarith [sub_nonneg.mpr ht1_lt.le]
  have hY_in_N : Y ∈ N_ball := fun i => by
    have hid : Y i - D i = (z i - D i) + t * (R i - z i) := by
      change (1 - t) * z i + t * R i - D i = _; ring
    rw [hid]
    have h1 : |z i - D i| < h / 32 := (hzU i).trans_le (min_le_left _ _)
    have h2 : |t * (R i - z i)| ≤ h / 32 := by
      rw [abs_mul, abs_of_nonneg ht0_ge]
      calc t * |R i - z i| ≤ ((h / 32) / M_B) * M_B :=
            mul_le_mul (ht_le_τrad.trans ((min_le_right _ _).trans (min_le_left _ _)))
              (hRz_abs i) (abs_nonneg _) (div_pos (by linarith) hMB_pos).le
        _ = h / 32 := div_mul_cancel₀ _ hMB_pos.ne'
    calc |(z i - D i) + t * (R i - z i)|
        ≤ |z i - D i| + |t * (R i - z i)| := abs_add_le _ _
      _ < h / 32 + h / 32 := add_lt_add_of_lt_of_le h1 h2
      _ = h / 16 := by ring
  have hDY_slice : treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ Y h W :=
    hslice_min hck Y ⟨hY_in_box, hY_in_N⟩ hYk_eq.symm
  rcases ht0_ge.eq_or_lt with rfl | ht_pos
  · have hYz : Y = z := by funext i; simp [Y]
    rwa [hYz] at hDY_slice
  · have hdesc := lemma_motion_descent hl hh hsmall gap hW hw1 hD hx hv le_rfl
      J_fn c_fn π_fn (fun _ => hmin_pair) (fun _ => zero_lt_one) (by simp [π_fn])
      (fun m i hJ => absurd hJ (hno_single m i)) hz hz_N ht_pos
      (ht_le_τrad.trans (min_le_left _ _)) (hY_eq_motion ▸ hY_in_box)
    rw [← hY_eq_motion] at hdesc
    have : 0 < h * t := mul_pos hh ht_pos
    linarith

end AbsorbingPair

/-! ## 4. Regular-Point Incidence, Mountain-Pass Clopen Separation, & Proposition 1 -/

section SublevelElimination

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every sublevel set `{z ∈ P | L z < b}` of a continuous function `L` on a convex set `P`
is locally path-connected by convex balls: every `q ∈ {z ∈ P | L z < b}` has `r > 0` such that
`P ∩ Metric.ball q r ⊆ connectedComponentIn {z ∈ P | L z < b} q`. -/
lemma sublevel_ball_subset_component {P : Set (I → ℝ)} (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {b : ℝ} {q : I → ℝ}
    (hq : q ∈ {z ∈ P | L z < b}) :
    ∃ r : ℝ, 0 < r ∧
      P ∩ Metric.ball q r ⊆ connectedComponentIn {z ∈ P | L z < b} q := by
  have hopen : IsOpen {z : I → ℝ | L z < b} := isOpen_lt hL_cont continuous_const
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen q hq.2
  have hsub : P ∩ Metric.ball q r ⊆ {z ∈ P | L z < b} :=
    fun z hz => ⟨hz.1, hball hz.2⟩
  exact ⟨r, hr_pos, (hP_conv.inter (convex_ball q r)).isPreconnected.subset_connectedComponentIn
    ⟨hq.1, Metric.mem_ball_self hr_pos⟩ hsub⟩

/-- **Regular-Point Incidence (`regular_incidence`, Cardozo §4.3 paragraph 1):**
If `y ∈ P` satisfies either `L y < b` or `(L y = b ∧ PriceDescentAt P L y)`, then there is a
connected component `C = connectedComponentIn {z ∈ P | L z < b} w₀` (`w₀ ∈ {z ∈ P | L z < b}`)
and an open neighborhood `W_y` of `y` such that:
1. `y ∈ closure C`,
2. `W_y ∩ {z ∈ P | L z < b} ⊆ C`,
3. `W_y ∩ {z ∈ P | L z ≤ b} ⊆ closure C`,
4. Any continuous curve `γ : ℝ → I → ℝ` with `γ 0 = y` and `γ '' Ioc 0 τ_γ ⊆ {z ∈ P | L z < b}`
   (`0 < τ_γ`) satisfies `γ t ∈ C` for all `t ∈ Set.Ioc 0 τ_γ`. -/
theorem regular_incidence {P : Set (I → ℝ)} (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {b : ℝ} {y : I → ℝ} (hyP : y ∈ P)
    (hreg : L y < b ∨ (L y = b ∧ PriceDescentAt P L y)) :
    let Ω := {z ∈ P | L z < b}
    ∃ (w₀ : I → ℝ) (W_y : Set (I → ℝ)),
      w₀ ∈ Ω ∧ IsOpen W_y ∧ y ∈ W_y ∧
      let C := connectedComponentIn Ω w₀
      y ∈ closure C ∧
      (∀ z ∈ W_y ∩ Ω, z ∈ C) ∧
      (∀ z ∈ W_y ∩ {z ∈ P | L z ≤ b}, z ∈ closure C) ∧
      (∀ (γ : ℝ → I → ℝ) (τ_γ : ℝ), Continuous γ → 0 < τ_γ → γ 0 = y →
        (∀ t ∈ Set.Ioc 0 τ_γ, γ t ∈ Ω) →
        ∀ t ∈ Set.Ioc 0 τ_γ, γ t ∈ C) := by
  intro Ω
  rcases hreg with hlt | ⟨heq_b, U, hUo, hyU, τ, hτ_pos, Y, hY_cont, hY_spec⟩
  · -- Case 1: `L y < b` (`y ∈ Ω` directly).
    have hyΩ : y ∈ Ω := ⟨hyP, hlt⟩
    obtain ⟨r, hr_pos, hball_C⟩ := sublevel_ball_subset_component hP_conv hL_cont hyΩ
    let W_y := Metric.ball y r ∩ {z : I → ℝ | L z < b}
    have hWy_open : IsOpen W_y := Metric.isOpen_ball.inter (isOpen_lt hL_cont continuous_const)
    have hyWy : y ∈ W_y := ⟨Metric.mem_ball_self hr_pos, hlt⟩
    have hyC : y ∈ connectedComponentIn Ω y := mem_connectedComponentIn hyΩ
    have hWy_sub : ∀ z ∈ W_y ∩ {z ∈ P | L z ≤ b}, z ∈ connectedComponentIn Ω y :=
      fun z ⟨⟨hz_ball, _⟩, hzP, _⟩ => hball_C ⟨hzP, hz_ball⟩
    refine ⟨y, W_y, hyΩ, hWy_open, hyWy, subset_closure hyC,
      fun z ⟨hzW, hzΩ⟩ => hWy_sub z ⟨hzW, hzΩ.1, hzΩ.2.le⟩,
      fun z hz => subset_closure (hWy_sub z hz), ?_⟩
    intro γ τ_γ hγ hτγ hγ0 hγΩ t ht
    have hpre_arc : IsPreconnected (γ '' Set.Icc 0 t) :=
      isPreconnected_Icc.image γ hγ.continuousOn
    have harc_sub : γ '' Set.Icc 0 t ⊆ Ω := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [hγ0]; exact hyΩ
      · exact hγΩ s ⟨hs_pos, hs.2.trans ht.2⟩
    exact hpre_arc.subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ht.1.le⟩, hγ0⟩ harc_sub ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
  · -- Case 2: `L y = b` and `PriceDescentAt P L y`.
    let t₀ : ℝ := τ / 2
    have ht₀_Ioc : t₀ ∈ Set.Ioc 0 τ := ⟨half_pos hτ_pos, (half_lt_self hτ_pos).le⟩
    let w₀ : I → ℝ := Y (y, t₀)
    have hy_sp := hY_spec y ⟨hyP, hyU⟩
    have hw₀_Ω : w₀ ∈ Ω := by
      obtain ⟨hP_w, hL_w⟩ := hy_sp.2 t₀ ht₀_Ioc
      exact ⟨hP_w, by rw [← heq_b]; exact hL_w⟩
    let C := connectedComponentIn Ω w₀
    obtain ⟨r_w, hrw_pos, hball_C⟩ := sublevel_ball_subset_component hP_conv hL_cont hw₀_Ω
    have hrw_eq : connectedComponentIn Ω w₀ = C := rfl
    let f_t₀ : (I → ℝ) → (I → ℝ) := fun z => Y (z, t₀)
    have hf_cont : Continuous f_t₀ := hY_cont.comp (continuous_id.prodMk continuous_const)
    let W_y : Set (I → ℝ) := U ∩ f_t₀ ⁻¹' Metric.ball w₀ r_w
    have hWy_open : IsOpen W_y := hUo.inter (Metric.isOpen_ball.preimage hf_cont)
    have hyWy : y ∈ W_y := ⟨hyU, Metric.mem_ball_self hrw_pos⟩
    -- Key arc lemma: for `z ∈ W_y ∩ P` with `L z ≤ b`, `(fun t => Y (z, t)) '' Ioc 0 t₀ ⊆ C`.
    have harc_in_C : ∀ z ∈ W_y, z ∈ P → L z ≤ b →
        (∀ t ∈ Set.Ioc 0 t₀, Y (z, t) ∈ C) ∧ z ∈ closure C := by
      intro z ⟨hzU, hzf⟩ hzP hLz
      have hz_sp := hY_spec z ⟨hzP, hzU⟩
      have hYw_C : Y (z, t₀) ∈ C :=
        hball_C ⟨(hz_sp.2 t₀ ht₀_Ioc).1, hzf⟩
      have harc_Ω : (fun t => Y (z, t)) '' Set.Ioc 0 t₀ ⊆ Ω := by
        rintro _ ⟨t, ht, rfl⟩
        have hstep := hz_sp.2 t ⟨ht.1, ht.2.trans ht₀_Ioc.2⟩
        exact ⟨hstep.1, hstep.2.trans_le hLz⟩
      have hpre : IsPreconnected ((fun t => Y (z, t)) '' Set.Ioc 0 t₀) :=
        isPreconnected_Ioc.image (fun t => Y (z, t))
          (hY_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hsub_comp := hpre.subset_connectedComponentIn
        ⟨t₀, ⟨ht₀_Ioc.1, le_rfl⟩, rfl⟩ harc_Ω
      dsimp only at hsub_comp
      rw [(connectedComponentIn_eq
        (show Y (z, t₀) ∈ connectedComponentIn Ω w₀ from hYw_C)).symm] at hsub_comp
      have hall_C : ∀ t ∈ Set.Ioc 0 t₀, Y (z, t) ∈ C :=
        fun t ht => hsub_comp ⟨t, ht, rfl⟩
      -- Show `z = Y (z, 0) ∈ closure C` by `Metric.mem_closure_iff`!
      have hz_cl : z ∈ closure C := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hc_path : Continuous (fun t : ℝ => Y (z, t)) :=
          hY_cont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc_path.continuousAt ε hε
        let t₁ := min (δ / 2) t₀
        have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ_pos) ht₀_Ioc.1
        refine ⟨Y (z, t₁), hall_C t₁ ⟨ht₁_pos, min_le_right _ _⟩, ?_⟩
        have hdeq : dist z (Y (z, t₁)) = dist (Y (z, t₁)) (Y (z, 0)) := by
          rw [dist_comm]; congr 1; exact hz_sp.1.symm
        rw [hdeq]
        exact hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      exact ⟨hall_C, hz_cl⟩
    -- If `z ∈ W_y ∩ Ω`, then `[0, t₀]` (closed at `0`!) maps into `Ω`, so `z ∈ C`!
    have hWy_in_C : ∀ z ∈ W_y ∩ Ω, z ∈ C := by
      rintro z ⟨⟨hzU, hzf⟩, hzP, hLz⟩
      have hz_sp := hY_spec z ⟨hzP, hzU⟩
      have hYw_C : Y (z, t₀) ∈ C := hball_C ⟨(hz_sp.2 t₀ ht₀_Ioc).1, hzf⟩
      have harc_Ω : (fun t => Y (z, t)) '' Set.Icc 0 t₀ ⊆ Ω := by
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · dsimp only; rw [hz_sp.1]; exact ⟨hzP, hLz⟩
        · have hstep := hz_sp.2 t ⟨ht_pos, ht.2.trans ht₀_Ioc.2⟩
          exact ⟨hstep.1, hstep.2.trans hLz⟩
      have hpre : IsPreconnected ((fun t => Y (z, t)) '' Set.Icc 0 t₀) :=
        isPreconnected_Icc.image (fun t => Y (z, t))
          (hY_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hsub_comp := hpre.subset_connectedComponentIn
        ⟨t₀, ⟨ht₀_Ioc.1.le, le_rfl⟩, rfl⟩ harc_Ω
      dsimp only at hsub_comp
      rw [(connectedComponentIn_eq
        (show Y (z, t₀) ∈ connectedComponentIn Ω w₀ from hYw_C)).symm] at hsub_comp
      have h0_mem := hsub_comp ⟨0, ⟨le_rfl, ht₀_Ioc.1.le⟩, rfl⟩
      dsimp only at h0_mem
      rwa [hz_sp.1] at h0_mem
    refine ⟨w₀, W_y, hw₀_Ω, hWy_open, hyWy, (harc_in_C y hyWy hyP heq_b.le).2,
      hWy_in_C, fun z ⟨hzW, hzP, hLz⟩ => (harc_in_C z hzW hzP hLz).2, ?_⟩
    intro γ τ_γ hγ hτγ hγ0 hγΩ t ht
    -- For small positive `s`, `γ s ∈ W_y` (since `γ 0 = y ∈ W_y` and `W_y` is open)!
    obtain ⟨δ_γ, hδγ_pos, hδγ⟩ :=
      Metric.isOpen_iff.mp (hWy_open.preimage hγ) 0 (by simpa [hγ0] using hyWy)
    let s₀ := min (δ_γ / 2) t
    have hs₀_pos : 0 < s₀ := lt_min (half_pos hδγ_pos) ht.1
    have hs₀_le_t : s₀ ≤ t := min_le_right _ _
    have hγs₀_Wy : γ s₀ ∈ W_y := hδγ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδγ_pos))
    have hγs₀_C : γ s₀ ∈ C := hWy_in_C (γ s₀) ⟨hγs₀_Wy, hγΩ s₀ ⟨hs₀_pos, hs₀_le_t.trans ht.2⟩⟩
    have hpre_arc : IsPreconnected (γ '' Set.Icc s₀ t) :=
      isPreconnected_Icc.image γ hγ.continuousOn
    have harc_sub : γ '' Set.Icc s₀ t ⊆ Ω := by
      rintro _ ⟨s, hs, rfl⟩
      exact hγΩ s ⟨hs₀_pos.trans_le hs.1, hs.2.trans ht.2⟩
    have hsub_comp := hpre_arc.subset_connectedComponentIn
      ⟨s₀, ⟨le_rfl, hs₀_le_t⟩, rfl⟩ harc_sub
    rw [(connectedComponentIn_eq
      (show γ s₀ ∈ connectedComponentIn Ω w₀ from hγs₀_C)).symm] at hsub_comp
    exact hsub_comp ⟨t, ⟨hs₀_le_t, le_rfl⟩, rfl⟩

/-- Every connected component `V = connectedComponentIn {z ∈ P | L z < a} v` (`P` convex, `L`
continuous) is path-connected by continuous curves `γ : ℝ → I → ℝ` mapping `[0, 1]` into `V`. -/
lemma sublevelComponent_pathConnected {P : Set (I → ℝ)} (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {a : ℝ} {v : I → ℝ}
    (hv : v ∈ {z ∈ P | L z < a}) :
    ∀ w ∈ connectedComponentIn {z ∈ P | L z < a} v,
      ∃ γ : ℝ → I → ℝ, Continuous γ ∧ γ 0 = v ∧ γ 1 = w ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ connectedComponentIn {z ∈ P | L z < a} v := by
  classical
  let V := connectedComponentIn {z ∈ P | L z < a} v
  let Reach : Set (I → ℝ) := {w ∈ V |
    ∃ γ : ℝ → I → ℝ, Continuous γ ∧ γ 0 = v ∧ γ 1 = w ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V}
  have hv_R : v ∈ Reach := ⟨mem_connectedComponentIn hv, fun _ => v, continuous_const,
    rfl, rfl, fun _ _ => mem_connectedComponentIn hv⟩
  -- Helper: extend a path `γ` (`v → q`) by a straight segment `q → z` when `[q, z] ⊆ V`!
  have hextend : ∀ {q z : I → ℝ}, q ∈ Reach →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • q + s • z ∈ V) → z ∈ Reach := by
    intro q z ⟨hqV, γ, hγ_cont, hγ0, hγ1, hγV⟩ hseg
    refine ⟨by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    let γ' : ℝ → I → ℝ := fun t =>
      if t ≤ 1 / 2 then γ (2 * t)
      else (1 - (2 * t - 1)) • q + (2 * t - 1) • z
    have hγ'_cont : Continuous γ' := by
      refine Continuous.if_le
        (hγ_cont.comp (continuous_const.mul continuous_id))
        (((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul
          continuous_const).add
          (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const))
        continuous_id continuous_const fun t ht => ?_
      rw [ht]
      norm_num [hγ1]
    refine ⟨γ', hγ'_cont, ?_, ?_, fun t ht => ?_⟩
    · dsimp only [γ']
      norm_num [hγ0]
    · dsimp only [γ']
      norm_num
    · dsimp only [γ']
      split_ifs with hle
      · exact hγV (2 * t) ⟨by linarith [ht.1], by linarith⟩
      · exact hseg (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  -- For every `q ∈ V`, pick `r_q > 0` with `P ∩ Metric.ball q r_q ⊆ V`!
  have hball_V : ∀ q ∈ V, ∃ r : ℝ, 0 < r ∧ P ∩ Metric.ball q r ⊆ V := by
    intro q hq
    have hqΩ : q ∈ {z ∈ P | L z < a} := connectedComponentIn_subset _ _ hq
    obtain ⟨r, hr, hsub⟩ := sublevel_ball_subset_component hP_conv hL_cont hqΩ
    have hcv : connectedComponentIn {z ∈ P | L z < a} q = V :=
      (connectedComponentIn_eq
        (show q ∈ connectedComponentIn {z ∈ P | L z < a} v from hq)).symm
    rw [hcv] at hsub
    exact ⟨r, hr, hsub⟩
  let r_of (q : I → ℝ) : ℝ :=
    if hq : q ∈ V then (hball_V q hq).choose else 1
  have hr_pos : ∀ q ∈ V, 0 < r_of q := fun q hq => by
    dsimp only [r_of]; simp only [hq, ↓reduceDIte]; exact (hball_V q hq).choose_spec.1
  have hr_sub : ∀ q ∈ V, P ∩ Metric.ball q (r_of q) ⊆ V := fun q hq => by
    dsimp only [r_of]; simp only [hq, ↓reduceDIte]; exact (hball_V q hq).choose_spec.2
  let W_R : Set (I → ℝ) := ⋃ q ∈ Reach, Metric.ball q (r_of q)
  let W_N : Set (I → ℝ) := ⋃ q ∈ V \ Reach, Metric.ball q (r_of q)
  have hWR_open : IsOpen W_R := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hWN_open : IsOpen W_N := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hWR_sub_R : V ∩ W_R ⊆ Reach := by
    rintro z ⟨hzV, hzW⟩
    obtain ⟨q, hqR, hzq⟩ := Set.mem_iUnion₂.mp hzW
    have hqV : q ∈ V := hqR.1
    have hconv_bq : Convex ℝ (P ∩ Metric.ball q (r_of q)) :=
      hP_conv.inter (convex_ball q (r_of q))
    have hq_in : q ∈ P ∩ Metric.ball q (r_of q) :=
      ⟨(connectedComponentIn_subset _ _ hqV).1, Metric.mem_ball_self (hr_pos q hqV)⟩
    have hz_in : z ∈ P ∩ Metric.ball q (r_of q) :=
      ⟨(connectedComponentIn_subset _ _ hzV).1, hzq⟩
    exact hextend hqR fun s hs =>
      hr_sub q hqV (hconv_bq hq_in hz_in (sub_nonneg.mpr hs.2) hs.1 (by ring))
  have hWN_disj_R : Disjoint (V ∩ W_N) Reach := by
    rw [Set.disjoint_left]
    rintro z ⟨hzV, hzW⟩ hzR
    obtain ⟨q, ⟨hqV, hqnotR⟩, hzq⟩ := Set.mem_iUnion₂.mp hzW
    have hconv_bq : Convex ℝ (P ∩ Metric.ball q (r_of q)) :=
      hP_conv.inter (convex_ball q (r_of q))
    have hq_in : q ∈ P ∩ Metric.ball q (r_of q) :=
      ⟨(connectedComponentIn_subset _ _ hqV).1, Metric.mem_ball_self (hr_pos q hqV)⟩
    have hz_in : z ∈ P ∩ Metric.ball q (r_of q) :=
      ⟨(connectedComponentIn_subset _ _ hzV).1, hzq⟩
    exact hqnotR (hextend hzR fun s hs =>
      hr_sub q hqV (hconv_bq hz_in hq_in (sub_nonneg.mpr hs.2) hs.1 (by ring)))
  intro w hw
  by_contra hw_not
  have hw_notR : w ∉ Reach := fun h => hw_not h.2
  have hcover : V ⊆ W_R ∪ W_N := fun z hz => by
    by_cases hzR : z ∈ Reach
    · exact Or.inl (Set.mem_biUnion hzR (Metric.mem_ball_self (hr_pos z hz)))
    · exact Or.inr (Set.mem_biUnion ⟨hz, hzR⟩ (Metric.mem_ball_self (hr_pos z hz)))
  have hne1 : (V ∩ W_R).Nonempty :=
    ⟨v, hv_R.1, Set.mem_biUnion hv_R (Metric.mem_ball_self (hr_pos v hv_R.1))⟩
  have hne2 : (V ∩ W_N).Nonempty :=
    ⟨w, hw, Set.mem_biUnion ⟨hw, hw_notR⟩ (Metric.mem_ball_self (hr_pos w hw))⟩
  obtain ⟨z, hzV, hzWR, hzWN⟩ :=
    isPreconnected_connectedComponentIn W_R W_N hWR_open hWN_open hcover hne1 hne2
  exact Set.disjoint_left.mp hWN_disj_R ⟨hzV, hzWN⟩ (hWR_sub_R ⟨hzV, hzWR⟩)

/-- Mountain-pass levels connecting `v ∈ V` to `E_loss` inside `V`. -/
def connectLevels (L : (I → ℝ) → ℝ) (V E_loss : Set (I → ℝ)) (v : I → ℝ) : Set ℝ :=
  {c : ℝ | L v ≤ c ∧
    ∃ C : Set (I → ℝ), IsCompact C ∧ IsPreconnected C ∧
      C ⊆ {z ∈ V | L z ≤ c} ∧ v ∈ C ∧ (C ∩ E_loss).Nonempty}

/-- Basic properties of `b := sInf (connectLevels L V E_loss v)` and compactness of
`K := {z ∈ V | L z ≤ b}`. -/
theorem connectLevels_sInf_props {P : Set (I → ℝ)} (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {a : ℝ} {v : I → ℝ}
    (hv : v ∈ {z ∈ P | L z < a})
    {E_loss : Set (I → ℝ)} (hVE_ne : (connectedComponentIn {z ∈ P | L z < a} v ∩ E_loss).Nonempty) :
    let V := connectedComponentIn {z ∈ P | L z < a} v
    let b := sInf (connectLevels L V E_loss v)
    (connectLevels L V E_loss v).Nonempty ∧
    BddBelow (connectLevels L V E_loss v) ∧
    L v ≤ b ∧ b < a ∧
    IsCompact {z ∈ V | L z ≤ b} := by
  intro V b
  obtain ⟨w, hwV, hwE⟩ := hVE_ne
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγV⟩ := sublevelComponent_pathConnected hP_conv hL_cont hv w hwV
  let C₀ : Set (I → ℝ) := γ '' Set.Icc (0 : ℝ) 1
  have hC₀_comp : IsCompact C₀ := isCompact_Icc.image hγ_cont
  have hC₀_pre : IsPreconnected C₀ := isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hvC₀ : v ∈ C₀ := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  have hwC₀ : w ∈ C₀ := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
  obtain ⟨z_max, hz_max_in, hz_max_le⟩ := hC₀_comp.exists_isMaxOn ⟨v, hvC₀⟩ hL_cont.continuousOn
  let c₀ : ℝ := L z_max
  have hc₀_ge : L v ≤ c₀ := hz_max_le hvC₀
  have hc₀_lt : c₀ < a := by
    obtain ⟨t_m, htm, rfl⟩ := hz_max_in
    exact (connectedComponentIn_subset _ _ (hγV t_m htm)).2
  have hc₀_mem : c₀ ∈ connectLevels L V E_loss v :=
    ⟨hc₀_ge, C₀, hC₀_comp, hC₀_pre,
      fun z hz => ⟨by obtain ⟨t, ht, rfl⟩ := hz; exact hγV t ht, hz_max_le hz⟩,
      hvC₀, ⟨w, hwC₀, hwE⟩⟩
  have hne : (connectLevels L V E_loss v).Nonempty := ⟨c₀, hc₀_mem⟩
  have hbdd : BddBelow (connectLevels L V E_loss v) := ⟨L v, fun _ hc => hc.1⟩
  have hb_ge : L v ≤ b := le_csInf hne fun _ hc => hc.1
  have hb_lt : b < a := (csInf_le hbdd hc₀_mem).trans_lt hc₀_lt
  -- Show `{z ∈ V | L z ≤ b} = closure V ∩ {z | L z ≤ b}`, which is compact!
  have hK_eq : {z ∈ V | L z ≤ b} = closure V ∩ {z : I → ℝ | L z ≤ b} := by
    refine Set.Subset.antisymm (fun z hz => ⟨subset_closure hz.1, hz.2⟩) ?_
    rintro z ⟨hz_cl, hLz⟩
    have hzP : z ∈ P :=
      hP_comp.isClosed.closure_subset_iff.mpr
        (fun q (hq : q ∈ V) => (connectedComponentIn_subset _ _ hq).1) hz_cl
    have hzΩ : z ∈ {q ∈ P | L q < a} := ⟨hzP, hLz.trans_lt hb_lt⟩
    obtain ⟨r, hr_pos, hball⟩ := sublevel_ball_subset_component hP_conv hL_cont hzΩ
    obtain ⟨q, hqV, hqz⟩ := Metric.mem_closure_iff.mp hz_cl r hr_pos
    have hq_ball : q ∈ P ∩ Metric.ball z r :=
      ⟨(connectedComponentIn_subset _ _ hqV).1, by rwa [dist_comm] at hqz⟩
    have hcomp_eq : connectedComponentIn {q ∈ P | L q < a} z = V := by
      have hq_in_z := hball hq_ball
      exact (connectedComponentIn_eq hq_in_z).trans
        (connectedComponentIn_eq
          (show q ∈ connectedComponentIn {q ∈ P | L q < a} v from hqV)).symm
    rw [hcomp_eq] at hball
    exact ⟨hball ⟨hzP, Metric.mem_ball_self hr_pos⟩, hLz⟩
  have hK_comp : IsCompact {z ∈ V | L z ≤ b} := by
    rw [hK_eq]
    have hcl_sub : closure V ⊆ P :=
      hP_comp.isClosed.closure_subset_iff.mpr
        fun q (hq : q ∈ V) => (connectedComponentIn_subset _ _ hq).1
    exact (hP_comp.of_isClosed_subset isClosed_closure hcl_sub).inter_right
      (isClosed_le hL_cont continuous_const)
  exact ⟨hne, hbdd, hb_ge, hb_lt, hK_comp⟩

/-- **Mountain-Pass Clopen Separation Contradiction (`clopen_contradicts_sInf_connect`):**
Reusable topological engine for BOTH Cardozo §4.3 (Proposition 1) and §8.3 (`FirstLossComparison`):
if `K = {z ∈ V | L z ≤ b}` (at `b = sInf (connectLevels L V E_loss v)`) admits a relatively clopen
subset `S ⊆ K` containing `v` and disjoint from closed `E_loss ⊆ P`, we reach a contradiction! -/
theorem clopen_contradicts_sInf_connect
    {P : Set (I → ℝ)} (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    {L : (I → ℝ) → ℝ} (hL_cont : Continuous L) {a : ℝ} {v : I → ℝ}
    (hv : v ∈ {z ∈ P | L z < a})
    {E_loss : Set (I → ℝ)} (hE_closed : IsClosed E_loss) (hE_sub : E_loss ⊆ P)
    (hVE_ne : (connectedComponentIn {z ∈ P | L z < a} v ∩ E_loss).Nonempty)
    {S : Set (I → ℝ)}
    (hS_sub : S ⊆ {z ∈ connectedComponentIn {z ∈ P | L z < a} v |
      L z ≤ sInf (connectLevels L (connectedComponentIn {z ∈ P | L z < a} v) E_loss v)})
    (hvS : v ∈ S) (hSE_disj : Disjoint S E_loss)
    (hS_cl : ∃ F_cl : Set (I → ℝ), IsClosed F_cl ∧
      {z ∈ connectedComponentIn {z ∈ P | L z < a} v |
        L z ≤ sInf (connectLevels L (connectedComponentIn {z ∈ P | L z < a} v) E_loss v)} ∩
          F_cl = S)
    (hS_op : ∃ U_op : Set (I → ℝ), IsOpen U_op ∧
      {z ∈ connectedComponentIn {z ∈ P | L z < a} v |
        L z ≤ sInf (connectLevels L (connectedComponentIn {z ∈ P | L z < a} v) E_loss v)} ∩
          U_op = S) :
    False := by
  classical
  let V := connectedComponentIn {z ∈ P | L z < a} v
  let b := sInf (connectLevels L V E_loss v)
  let K := {z ∈ V | L z ≤ b}
  obtain ⟨hne_lvl, hbdd_lvl, _, _, hK_comp⟩ :=
    connectLevels_sInf_props hP_comp hP_conv hL_cont hv hVE_ne
  obtain ⟨F_cl, hF_cl, hKF_eq⟩ := hS_cl
  obtain ⟨U_op, hU_op, hKU_eq⟩ := hS_op
  change K ∩ F_cl = S at hKF_eq
  change K ∩ U_op = S at hKU_eq
  change S ⊆ K at hS_sub
  -- 1. `S` and `K \ S` and `P \ V` and `E_loss` are all compact!
  have hS_comp : IsCompact S := by rw [← hKF_eq]; exact hK_comp.inter_right hF_cl
  have hKS_eq : K \ S = K ∩ U_opᶜ := by
    ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨fun ⟨hzK, hzS⟩ => ⟨hzK, fun hzU => hzS (hKU_eq ▸ ⟨hzK, hzU⟩)⟩,
           fun ⟨hzK, hzU⟩ => ⟨hzK, fun hzS => hzU ((hKU_eq ▸ hzS).2)⟩⟩
  have hKS_comp : IsCompact (K \ S) := by
    rw [hKS_eq]; exact hK_comp.inter_right hU_op.isClosed_compl
  -- Show `V` is relatively open in `P`, so `P \ V` is compact:
  have hPV_comp : IsCompact (P \ V) := by
    have hball_V : ∀ q ∈ V, ∃ r : ℝ, 0 < r ∧ P ∩ Metric.ball q r ⊆ V := by
      intro q hq
      obtain ⟨r, hr, hsub⟩ := sublevel_ball_subset_component hP_conv hL_cont
        (connectedComponentIn_subset _ _ hq)
      have hcv : connectedComponentIn {z ∈ P | L z < a} q = V :=
        (connectedComponentIn_eq
          (show q ∈ connectedComponentIn {z ∈ P | L z < a} v from hq)).symm
      rw [hcv] at hsub
      exact ⟨r, hr, hsub⟩
    let W_V : Set (I → ℝ) := ⋃ (q : I → ℝ) (hq : q ∈ V), Metric.ball q (hball_V q hq).choose
    have hWV_open : IsOpen W_V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hPV_eq : P \ V = P ∩ W_Vᶜ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨hzP, hzV⟩ => ⟨hzP, fun hzW => ?_⟩,
              fun ⟨hzP, hzW⟩ => ⟨hzP, fun hzV => hzW ?_⟩⟩
      · obtain ⟨q, hqV, hzq⟩ := Set.mem_iUnion₂.mp hzW
        exact hzV ((hball_V q hqV).choose_spec.2 ⟨hzP, hzq⟩)
      · exact Set.mem_iUnion₂.mpr ⟨z, hzV, Metric.mem_ball_self (hball_V z hzV).choose_spec.1⟩
    rw [hPV_eq]
    exact hP_comp.inter_right hWV_open.isClosed_compl
  have hE_comp : IsCompact E_loss := hP_comp.of_isClosed_subset hE_closed hE_sub
  let B_bad : Set (I → ℝ) := (P \ V) ∪ E_loss ∪ (K \ S)
  have hB_comp : IsCompact B_bad := (hPV_comp.union hE_comp).union hKS_comp
  have hB_ne : B_bad.Nonempty := by
    obtain ⟨w, _, hwE⟩ := hVE_ne
    exact ⟨w, Or.inl (Or.inr hwE)⟩
  have hSB_disj : Disjoint S B_bad := by
    rw [Set.disjoint_left]
    intro s hs hb
    rcases hb with (⟨_, hs_notV⟩ | hsE) | ⟨_, hs_notS⟩
    · exact hs_notV (hS_sub hs).1
    · exact Set.disjoint_left.mp hSE_disj hs hsE
    · exact hs_notS hs
  -- 2. Positive minimum distance `d₀ > 0` between compact `S` and compact `B_bad`!
  obtain ⟨⟨s₀, q₀⟩, hsq_mem, hsq_min⟩ :=
    (hS_comp.prod hB_comp).exists_isMinOn (Set.Nonempty.prod ⟨v, hvS⟩ hB_ne)
      (continuous_fst.dist continuous_snd).continuousOn
  let d₀ : ℝ := dist s₀ q₀
  have hd₀_pos : 0 < d₀ := dist_pos.mpr fun heq =>
    Set.disjoint_left.mp hSB_disj hsq_mem.1 (heq ▸ hsq_mem.2)
  have hdist_ge : ∀ s ∈ S, ∀ q ∈ B_bad, d₀ ≤ dist s q :=
    fun s hs q hq => isMinOn_iff.mp hsq_min (s, q) ⟨hs, hq⟩
  -- 3. Open `(d₀ / 2)`-neighborhood `W_open` of `S` whose closure misses `B_bad`!
  let W_open : Set (I → ℝ) := ⋃ s ∈ S, Metric.ball s (d₀ / 2)
  have hW_open : IsOpen W_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hS_sub_W : S ⊆ W_open :=
    fun s hs => Set.mem_biUnion hs (Metric.mem_ball_self (half_pos hd₀_pos))
  have hclW_far : ∀ z ∈ closure W_open, ∀ q ∈ B_bad, d₀ / 2 ≤ dist z q := by
    intro z hz q hq
    have hcl_sub : closure W_open ⊆ {w : I → ℝ | d₀ / 2 ≤ dist w q} := by
      refine (isClosed_le continuous_const
        (continuous_id.dist continuous_const)).closure_subset_iff.mpr ?_
      intro w hw
      obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.mp hw
      have h1 := hdist_ge s hs q hq
      have h2 := dist_triangle s w q
      have hws' : dist s w < d₀ / 2 := by
        rw [Metric.mem_ball, dist_comm] at hws; exact hws
      change d₀ / 2 ≤ dist w q
      linarith
    exact hcl_sub hz
  have hclW_disj : Disjoint (closure W_open) B_bad := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have := hclW_far q hq1 q hq2
    rw [dist_self] at this
    linarith
  -- 4. Compact boundary `F_bdry := P ∩ (closure W_open \ W_open)` satisfies `b < L z` everywhere!
  let F_bdry : Set (I → ℝ) := P ∩ (closure W_open \ W_open)
  have hF_bdry_comp : IsCompact F_bdry :=
    hP_comp.inter_right (isClosed_closure.sdiff hW_open)
  have hF_gt_b : ∀ z ∈ F_bdry, b < L z := by
    rintro z ⟨hzP, hz_clW, hz_notW⟩
    by_contra! hLz
    have hz_notB : z ∉ B_bad := Set.disjoint_left.mp hclW_disj hz_clW
    have hzV : z ∈ V := by
      by_contra hz_notV
      exact hz_notB (Or.inl (Or.inl ⟨hzP, hz_notV⟩))
    have hzK : z ∈ K := ⟨hzV, hLz⟩
    have hzS : z ∈ S := by
      by_contra hz_notS
      exact hz_notB (Or.inr ⟨hzK, hz_notS⟩)
    exact hz_notW (hS_sub_W hzS)
  -- Every preconnected `C ⊆ V` containing `v` and meeting `E_loss` must intersect `F_bdry`!
  have hcross : ∀ (C : Set (I → ℝ)), IsPreconnected C → C ⊆ V →
      v ∈ C → (C ∩ E_loss).Nonempty → (C ∩ F_bdry).Nonempty := by
    intro C hC_pre hCV hvC ⟨w, hwC, hwE⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hC_cov : C ⊆ W_open ∪ (closure W_open)ᶜ := by
      intro z hzC
      by_cases hzW : z ∈ W_open
      · exact Or.inl hzW
      · right
        intro hz_cl
        have hzP : z ∈ P := (connectedComponentIn_subset _ _ (hCV hzC)).1
        exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hzC, hzP, hz_cl, hzW⟩
    have hne1 : (C ∩ W_open).Nonempty := ⟨v, hvC, hS_sub_W hvS⟩
    have hne2 : (C ∩ (closure W_open)ᶜ).Nonempty :=
      ⟨w, hwC, fun hw_cl => Set.disjoint_left.mp hclW_disj hw_cl (Or.inl (Or.inr hwE))⟩
    obtain ⟨z, _, hzW, hz_ncl⟩ :=
      hC_pre W_open (closure W_open)ᶜ hW_open isClosed_closure.isOpen_compl hC_cov hne1 hne2
    exact hz_ncl (subset_closure hzW)
  have hne_lvl_copy := hne_lvl
  obtain ⟨c₁, _, C₁, _, hC₁_pre, hC₁_sub, hvC₁, hC₁E⟩ := hne_lvl_copy
  have hF_ne : F_bdry.Nonempty := by
    obtain ⟨z, _, hzF⟩ := hcross C₁ hC₁_pre (fun q hq => (hC₁_sub hq).1) hvC₁ hC₁E
    exact ⟨z, hzF⟩
  obtain ⟨z_min, hz_min_in, hz_min_le⟩ :=
    hF_bdry_comp.exists_isMinOn hF_ne hL_cont.continuousOn
  have hgt : b < L z_min := hF_gt_b z_min hz_min_in
  have hle_b : L z_min ≤ b := by
    refine le_csInf hne_lvl ?_
    rintro c ⟨_, C, _, hC_pre, hC_sub, hvC, hCE⟩
    obtain ⟨z, hzC, hzF⟩ := hcross C hC_pre (fun q hq => (hC_sub hq).1) hvC hCE
    exact (hz_min_le hzF).trans (hC_sub hzC).2
  linarith

end SublevelElimination

/-! ## 5. Cardozo Proposition 1 (`multiController_regular`) -/

section PropositionBox

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- `PriceDescentAt` is an open condition on its ambient space. -/
lemma isOpen_priceDescentAt (P : Set (I → ℝ)) (L : (I → ℝ) → ℝ) :
    IsOpen {y : I → ℝ | PriceDescentAt P L y} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨U, hUo, hyU, τ, hτ, Y, hYc, hY_sp⟩
  exact ⟨U, fun z hzU => ⟨U, hUo, hzU, τ, hτ, Y, hYc, hY_sp⟩, hUo, hyU⟩

/-- Strict region `strictRegion G s₀ ℓ h x` is relatively open in `priceBox G ℓ h`. -/
lemma exists_isOpen_inter_strictRegion (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (x : MixedRow A s₀) :
    ∃ O_amb : Set (I → ℝ), IsOpen O_amb ∧
      priceBox G ℓ h ∩ O_amb = strictRegion G s₀ ℓ h x := by
  classical
  let O_amb : Set (I → ℝ) :=
    ⋂ (i : I) (a : A s₀ i) (_ : 0 < soloHazard G s₀ x i a),
      {z : I → ℝ | soloScore G s₀ x i a (z i) < 0}
  have hopen : IsOpen O_amb := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun a => ?_
    by_cases hpos : 0 < soloHazard G s₀ x i a
    · simp only [hpos, Set.iInter_true]
      have hcont : Continuous (fun z : I → ℝ => soloScore G s₀ x i a (z i)) := by
        have hfn : (fun z : I → ℝ => soloScore G s₀ x i a (z i)) =
            fun z => soloExitReward G s₀ x i a - soloHazard G s₀ x i a * z i :=
          funext fun z => soloScore_eq_sub G s₀ x i a (z i)
        rw [hfn]
        exact continuous_const.sub (continuous_const.mul (continuous_apply i))
      exact isOpen_lt hcont continuous_const
    · simp [hpos, isOpen_univ]
  refine ⟨O_amb, hopen, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, O_amb, Set.mem_iInter,
    strictRegion, bestSoloReceiptLt]
  rfl

/-- Closure of `strictRegion G s₀ ℓ h x` satisfies `∀ i, bestSoloReceiptLe G s₀ x i (z i)` and
lies in `priceBox G ℓ h`. -/
lemma mem_closure_strictRegion_le {G : Game A} {s₀ : S} {ℓ : I → ℝ} {h : ℝ}
    {x : MixedRow A s₀} {z : I → ℝ} (hz : z ∈ closure (strictRegion G s₀ ℓ h x)) :
    z ∈ priceBox G ℓ h ∧ ∀ i, bestSoloReceiptLe G s₀ x i (z i) := by
  have hP_cl : IsClosed (priceBox G ℓ h) := isCompact_Icc.isClosed
  have hzP : z ∈ priceBox G ℓ h :=
    hP_cl.closure_subset_iff.mpr (fun q (hq : q ∈ strictRegion G s₀ ℓ h x) => hq.1) hz
  refine ⟨hzP, fun i a ha_pos => ?_⟩
  have hcl : IsClosed {q : I → ℝ | soloScore G s₀ x i a (q i) ≤ 0} := by
    have hfn : (fun q : I → ℝ => soloScore G s₀ x i a (q i)) =
        fun q => soloExitReward G s₀ x i a - soloHazard G s₀ x i a * q i :=
      funext fun q => soloScore_eq_sub G s₀ x i a (q i)
    rw [show {q : I → ℝ | soloScore G s₀ x i a (q i) ≤ 0} =
      {q : I → ℝ | soloExitReward G s₀ x i a - soloHazard G s₀ x i a * q i ≤ 0} by
        ext q
        change soloScore G s₀ x i a (q i) ≤ 0 ↔
          soloExitReward G s₀ x i a - soloHazard G s₀ x i a * q i ≤ 0
        rw [congrFun hfn q]]
    exact isClosed_le (continuous_const.sub (continuous_const.mul (continuous_apply i)))
      continuous_const
  exact hcl.closure_subset_iff.mpr
    (fun q (hq : q ∈ strictRegion G s₀ ℓ h x) => (hq.2 i a ha_pos).le) hz

/-- **Cardozo Section 4, Proposition 1 (`multiController_regular`):**
Under the standing supposition `hsingle` (that no protected product with `≥ 2` controllers is
strict at `F = fun i => ℓ i - h / 2`), for every protected `x` with `IsInMany G s₀ x` and every
`D ∈ priceBox G ℓ h` with `∀ i, bestSoloReceiptLe G s₀ x i (D i)`, `D` is regular. -/
theorem multiController_regular
    {G : Game A} {s₀ : S} {ℓ : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j)
    {x : MixedRow A s₀} (hprot : IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4))
    (hmany : IsInMany G s₀ x)
    {D : I → ℝ} (hD : D ∈ priceBox G ℓ h)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i)) :
    PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D := by
  classical
  have hB_nn := G.payoffBound_nonneg
  have hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by positivity
    linarith
  let P := priceBox G ℓ h
  let L : (I → ℝ) → ℝ := fun z => treePrice G s₀ ℓ z h W
  have hP_comp : IsCompact P := isCompact_Icc
  have hP_conv : Convex ℝ P := convex_Icc _ _
  have hL_cont : Continuous L := continuous_treePrice G s₀ ℓ h hW
  -- If `D` is on the wall (`¬ ∀ i, bestSoloReceiptLt G s₀ x i (D i)`), wall regularity gives
  -- `PriceDescentAt` directly!
  by_cases hstrict_D : ∀ i, bestSoloReceiptLt G s₀ x i (D i)
  · -- `D ∈ strictRegion G s₀ ℓ h x`. Suppose for contradiction `¬ PriceDescentAt P L D`!
    by_contra hnd_D
    -- Unified local-minimum lemma on `strictRegion`: every nonregular `z ∈ strictRegion` is a
    -- local minimum of `L` on `P`!
    have hlocal_min : ∀ z ∈ strictRegion G s₀ ℓ h x, ¬ PriceDescentAt P L z →
        ∃ U : Set (I → ℝ), IsOpen U ∧ z ∈ U ∧ ∀ w ∈ P ∩ U, L z ≤ L w := by
      intro z ⟨hzP, hz_st⟩ hnd_z
      have hzv : ∀ i, bestSoloReceiptLe G s₀ x i (z i) :=
        fun i a ha => (hz_st i a ha).le
      rcases many_dichotomy hmany with happrox |
        ⟨v₀, i₁, i₂, a₁, a₂, hx_pure, hi_ne, ha₁_ne, ha₂_ne, ha₁_s, ha₂_s, hpair_pos⟩
      · exact lemma_lottery_localMin hl hh hW hzP hprot.1 hzv happrox hnd_z
      · exact lemma_pair_localMin hl hh hsmall gap hW hw4 hzP hx_pure hprot.1 hzv
          hi_ne ha₁_ne ha₂_ne ha₁_s ha₂_s hpair_pos hnd_z
    -- Choose open `O_amb` in `I → ℝ` with `P ∩ O_amb = strictRegion`, and `E_loss := P \ O_amb`.
    obtain ⟨O_amb, hO_open, hPO_eq⟩ := exists_isOpen_inter_strictRegion G s₀ ℓ h x
    let E_loss : Set (I → ℝ) := P ∩ O_ambᶜ
    have hE_closed : IsClosed E_loss := hP_comp.isClosed.inter hO_open.isClosed_compl
    have hE_sub : E_loss ⊆ P := Set.inter_subset_left
    -- By `hsingle`, the lower corner `F = fun i => ℓ i - h / 2 ∈ P` cannot lie in `strictRegion`,
    -- so `F ∈ E_loss`!
    let F_corner : I → ℝ := fun i => ℓ i - h / 2
    have hF_in_P : F_corner ∈ P := ⟨fun _ => le_rfl, fun i => (hD.1 i).trans (hD.2 i)⟩
    have hF_not_O : F_corner ∉ O_amb := by
      intro hFO
      have hF_st : F_corner ∈ strictRegion G s₀ ℓ h x := hPO_eq ▸ ⟨hF_in_P, hFO⟩
      obtain ⟨_, i₁, i₂, hi_ne, hc1, hc2⟩ := hmany
      exact hi_ne (hsingle x hprot hF_st.2 i₁ i₂ hc1 hc2)
    have hF_in_E : F_corner ∈ E_loss := ⟨hF_in_P, hF_not_O⟩
    -- Represent `P` itself as `connectedComponentIn {z ∈ P | L z < a_top} D`!
    obtain ⟨z_top, _, hz_top⟩ := hP_comp.exists_isMaxOn ⟨D, hD⟩ hL_cont.continuousOn
    let a_top : ℝ := L z_top + 1
    have hΩ_top_eq : {z ∈ P | L z < a_top} = P :=
      Set.Subset.antisymm (fun _ hz => hz.1)
        (fun z hz => ⟨hz, (hz_top hz).trans_lt (lt_add_one _)⟩)
    have hV_eq_P : connectedComponentIn {z ∈ P | L z < a_top} D = P := by
      rw [hΩ_top_eq]
      exact Set.Subset.antisymm (connectedComponentIn_subset P D)
        (hP_conv.isPreconnected.subset_connectedComponentIn hD Set.Subset.rfl)
    have hD_top : D ∈ {z ∈ P | L z < a_top} := by rw [hΩ_top_eq]; exact hD
    have hVE_ne : (connectedComponentIn {z ∈ P | L z < a_top} D ∩ E_loss).Nonempty := by
      rw [hV_eq_P]; exact ⟨F_corner, hF_in_P, hF_in_E⟩
    let V := connectedComponentIn {z ∈ P | L z < a_top} D
    let b := sInf (connectLevels L V E_loss D)
    let K := {z ∈ V | L z ≤ b}
    obtain ⟨_, _, hLD_le_b, _, hK_comp⟩ :=
      connectLevels_sInf_props hP_comp hP_conv hL_cont hD_top hVE_ne
    have hV_is_P : V = P := hV_eq_P
    -- Split into `b = L D` vs `L D < b` (Cardozo §4.3)!
    rcases hLD_le_b.eq_or_lt with hb_eq | hb_gt
    · -- Case 1: `b = L D` (`L D = b`).
      -- Let `S := {z ∈ K | z ∈ O_amb ∧ ¬ PriceDescentAt P L z}`!
      let S : Set (I → ℝ) := {z ∈ K | z ∈ O_amb ∧ ¬ PriceDescentAt P L z}
      have hS_sub : S ⊆ K := fun _ hz => hz.1
      have hDO : D ∈ O_amb := by
        have h1 : D ∈ priceBox G ℓ h ∩ O_amb := by rw [hPO_eq]; exact ⟨hD, hstrict_D⟩
        exact h1.2
      have hDS : D ∈ S := ⟨⟨hV_is_P.symm ▸ hD, hb_eq.le⟩, hDO, hnd_D⟩
      have hSE_disj : Disjoint S E_loss := by
        rw [Set.disjoint_left]
        exact fun z hzS hzE => hzE.2 hzS.2.1
      -- Show `S` is relatively open in `K`:
      -- Around every `z ∈ S`, `z ∈ strictRegion` and `¬ PriceDescentAt P L z`, so `hlocal_min`
      -- gives an open `U_z` (`U_z ⊆ O_amb`) on which `L z ≤ L w` (`w ∈ P ∩ U_z`). Since `L z ≤ b`
      -- and wait: what if `L z < b` for some `z ∈ S`?
      -- Refine `S` to `S := {z ∈ K | L z = b ∧ z ∈ O_amb ∧ ¬ PriceDescentAt P L z}`!!
      let S' : Set (I → ℝ) := {z ∈ K | b ≤ L z ∧ z ∈ O_amb ∧ ¬ PriceDescentAt P L z}
      have hDS' : D ∈ S' := ⟨⟨hV_is_P.symm ▸ hD, hb_eq.le⟩, hb_eq.symm.le, hDO, hnd_D⟩
      have hS'_sub : S' ⊆ K := fun _ hz => hz.1
      have hS'E_disj : Disjoint S' E_loss := by
        rw [Set.disjoint_left]; exact fun z hzS hzE => hzE.2 hzS.2.2.1
      -- Every `z ∈ S'` has `L z = b` (`L z ≤ b` from `K` and `b ≤ L z`) and `z ∈ strictRegion`,
      -- so `hlocal_min` gives open `U_z` (`z ∈ U_z ∩ O_amb`) and every `w ∈ K ∩ (U_z ∩ O_amb)`
      -- has `b = L z ≤ L w ≤ b`, so `L w = b`, hence `w` is ALSO a local minimum of `L` on `P`
      -- (so `¬ PriceDescentAt P L w`!!), hence `w ∈ S'`!
      have huz : ∀ z ∈ S', ∃ W_z : Set (I → ℝ), IsOpen W_z ∧ z ∈ W_z ∧ K ∩ W_z ⊆ S' := by
        rintro z ⟨⟨hzV, hLz_le⟩, hLz_ge, hzO, hnd_z⟩
        have hzP : z ∈ P := hV_is_P ▸ hzV
        have hLz_eq : L z = b := le_antisymm hLz_le hLz_ge
        have hz_st : z ∈ strictRegion G s₀ ℓ h x := hPO_eq ▸ ⟨hzP, hzO⟩
        obtain ⟨U_z, hUz_open, hz_Uz, hmin_z⟩ := hlocal_min z hz_st hnd_z
        refine ⟨U_z ∩ O_amb, hUz_open.inter hO_open, ⟨hz_Uz, hzO⟩, ?_⟩
        rintro w ⟨⟨hwV, hLw_le⟩, hwUz, hwO⟩
        have hwP : w ∈ P := hV_is_P ▸ hwV
        have hLw_ge : b ≤ L w := by rw [← hLz_eq]; exact hmin_z w ⟨hwP, hwUz⟩
        have hLw_eq : L w = b := le_antisymm hLw_le hLw_ge
        -- Since `L` achieves its min `b` on `P ∩ U_z` at `w ∈ U_z`, `¬ PriceDescentAt P L w`.
        have hnd_w : ¬ PriceDescentAt P L w := by
          rintro ⟨Uw, hUw_o, hw_Uw, τw, hτw, Yw, hYw_c, hYw_sp⟩
          -- For small `t > 0`, `Yw (w, t) ∈ P ∩ U_z` and `L (Yw (w, t)) < L w = b`, contradiction.
          have hpath_c : Continuous (fun t : ℝ => Yw (w, t)) :=
            hYw_c.comp (continuous_const.prodMk continuous_id)
          have h0_in : (0 : ℝ) ∈ (fun t : ℝ => Yw (w, t)) ⁻¹' U_z := by
            simpa [(hYw_sp w ⟨hwP, hw_Uw⟩).1] using hwUz
          obtain ⟨δw, hδw_pos, hδw⟩ :=
            Metric.isOpen_iff.mp (hUz_open.preimage hpath_c) 0 h0_in
          let tw := min (δw / 2) τw
          have htw_pos : 0 < tw := lt_min (half_pos hδw_pos) hτw
          have hY_Uz : Yw (w, tw) ∈ U_z := hδw (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htw_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hδw_pos))
          obtain ⟨hYP, hYL⟩ := (hYw_sp w ⟨hwP, hw_Uw⟩).2 tw ⟨htw_pos, min_le_right _ _⟩
          have hge := hmin_z (Yw (w, tw)) ⟨hYP, hY_Uz⟩
          linarith
        exact ⟨⟨hwV, hLw_le⟩, hLw_ge, hwO, hnd_w⟩
      let U_op : Set (I → ℝ) := ⋃ (z : I → ℝ) (hz : z ∈ S'), (huz z hz).choose
      have hU_op : IsOpen U_op :=
        isOpen_iUnion fun z => isOpen_iUnion fun hz => (huz z hz).choose_spec.1
      have hKU_eq : K ∩ U_op = S' := by
        refine Set.Subset.antisymm ?_ (fun z hz => ⟨hz.1, Set.mem_iUnion₂.mpr
          ⟨z, hz, (huz z hz).choose_spec.2.1⟩⟩)
        rintro w ⟨hwK, hwU⟩
        obtain ⟨z, hzS', hwWz⟩ := Set.mem_iUnion₂.mp hwU
        exact (huz z hzS').choose_spec.2.2 ⟨hwK, hwWz⟩
      -- Show `S'` is ALSO relatively closed in `K`!
      -- Wait: if `z ∈ closure S' ∩ K`:
      -- (1) `b ≤ L z` (since `b ≤ L` on `S'`, closed condition!),
      -- (2) `¬ PriceDescentAt P L z` (since `{y | PriceDescentAt P L y}` is open & misses `S'`),
      -- (3) `z ∈ O_amb`! Why cannot `z ∈ E_loss = P \ O_amb`?!
      -- Because `S' ⊆ strictRegion`, so `z ∈ closure S' ⊆ closure strictRegion` implies
      -- `∀ i, bestSoloReceiptLe G s₀ x i (z i)` (`mem_closure_strictRegion_le`)!
      -- If `z ∉ O_amb`, then `z` is on the WALL of `x` (`¬ ∀ i, bestSoloReceiptLt G s₀ x i (z i)`),
      -- so `wall_descent_and_uniform_decrease` makes `z` REGULAR (`PriceDescentAt P L z`),
      -- contradicting `(2)`!!
      have hS'_closed : IsClosed S' := by
        rw [← closure_subset_iff_isClosed]
        intro z hz_cl
        have hK_cl : IsClosed K := hK_comp.isClosed
        have hzK : z ∈ K := hK_cl.closure_subset_iff.mpr hS'_sub hz_cl
        have hLz_ge : b ≤ L z :=
          (isClosed_le continuous_const hL_cont).closure_subset_iff.mpr
            (fun q (hq : q ∈ S') => hq.2.1) hz_cl
        have hnd_z : ¬ PriceDescentAt P L z := by
          intro hreg_z
          obtain ⟨q, hqS', hqz⟩ :=
            Metric.mem_closure_iff.mp hz_cl _
              ( (Metric.isOpen_iff.mp (isOpen_priceDescentAt P L) z hreg_z).choose_spec.1 )
          have hq_reg : PriceDescentAt P L q :=
            (Metric.isOpen_iff.mp (isOpen_priceDescentAt P L) z hreg_z).choose_spec.2
              (by rw [Metric.mem_ball, dist_comm]; exact hqz)
          exact hqS'.2.2.2 hq_reg
        have hz_cl_st : z ∈ closure (strictRegion G s₀ ℓ h x) :=
          closure_mono (fun q (hq : q ∈ S') => by
            rw [← hPO_eq]
            have hqP : q ∈ P := hV_is_P ▸ hq.1.1
            exact ⟨hqP, hq.2.2.1⟩) hz_cl
        obtain ⟨hzP, hzv⟩ := mem_closure_strictRegion_le hz_cl_st
        have hzO : z ∈ O_amb := by
          by_contra hz_notO
          have hnot_st : ¬ ∀ i, bestSoloReceiptLt G s₀ x i (z i) := fun hst => by
            have h1 : z ∈ priceBox G ℓ h ∩ O_amb := by rw [hPO_eq]; exact ⟨hzP, hst⟩
            exact hz_notO h1.2
          exact hnd_z
            (wall_descent_and_uniform_decrease hl hh hsmall gap hW hw1 hzP hprot hzv hnot_st).1
        exact ⟨hzK, hLz_ge, hzO, hnd_z⟩
      exact clopen_contradicts_sInf_connect hP_comp hP_conv hL_cont hD_top
        hE_closed hE_sub hVE_ne hS'_sub hDS' hS'E_disj
        ⟨S', hS'_closed, Set.inter_eq_right.mpr hS'_sub⟩ ⟨U_op, hU_op, hKU_eq⟩
    · -- Case 2: `L D < b`!
      -- Let `H := connectedComponentIn {z ∈ P | L z < b} D`, and `S := closure H`!
      let Ω_b := {z ∈ P | L z < b}
      have hD_Ωb : D ∈ Ω_b := ⟨hD, hb_gt⟩
      let H := connectedComponentIn Ω_b D
      -- `H` is disjoint from `E_loss` (otherwise a path in `H` from `D` to `E_loss` has compact
      -- image in `Ω_b`, giving a level `< b` in `connectLevels`, contradicting `b = sInf`!).
      have hHE_disj : Disjoint H E_loss := by
        rw [Set.disjoint_left]
        intro w hwH hwE
        obtain ⟨γ, hγ_c, hγ0, hγ1, hγH⟩ :=
          sublevelComponent_pathConnected hP_conv hL_cont hD_Ωb w hwH
        let Cw := γ '' Set.Icc (0 : ℝ) 1
        have hCw_comp : IsCompact Cw := isCompact_Icc.image hγ_c
        obtain ⟨zm, hzm_in, hzm_max⟩ :=
          hCw_comp.exists_isMaxOn ⟨D, 0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ hL_cont.continuousOn
        have hLzm_lt : L zm < b := by
          obtain ⟨tm, htm, rfl⟩ := hzm_in
          exact (connectedComponentIn_subset _ _ (hγH tm htm)).2
        have hmem_lvl : L zm ∈ connectLevels L V E_loss D :=
          ⟨hzm_max ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩, Cw, hCw_comp,
            isPreconnected_Icc.image γ hγ_c.continuousOn,
            fun q hq => ⟨by
              obtain ⟨t, ht, rfl⟩ := hq
              rw [hV_is_P]; exact (connectedComponentIn_subset _ _ (hγH t ht)).1,
              hzm_max hq⟩,
            ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩,
            ⟨w, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, hwE⟩⟩
        have hbdd : BddBelow (connectLevels L V E_loss D) := ⟨L D, fun _ hc => hc.1⟩
        exact not_lt_of_ge (csInf_le hbdd hmem_lvl) hLzm_lt
      have hH_sub_st : H ⊆ strictRegion G s₀ ℓ h x := by
        intro z hzH
        have hzP : z ∈ P := (connectedComponentIn_subset _ _ hzH).1
        have hzO : z ∈ O_amb := by
          by_contra hz_notO
          exact Set.disjoint_left.mp hHE_disj hzH ⟨hzP, hz_notO⟩
        exact hPO_eq ▸ ⟨hzP, hzO⟩
      let S : Set (I → ℝ) := closure H
      have hS_sub : S ⊆ K := by
        have hK_cl : IsClosed K := hK_comp.isClosed
        exact hK_cl.closure_subset_iff.mpr fun z hzH => by
          have hzΩ := connectedComponentIn_subset _ _ hzH
          exact ⟨hV_is_P.symm ▸ hzΩ.1, hzΩ.2.le⟩
      have hDS : D ∈ S := subset_closure (mem_connectedComponentIn hD_Ωb)
      -- Every `y ∈ S` lies in `strictRegion` (hence `Disjoint S E_loss`) AND satisfies
      -- `L y < b ∨ (L y = b ∧ PriceDescentAt P L y)`!
      have hS_props : ∀ y ∈ S,
          y ∈ strictRegion G s₀ ℓ h x ∧ (L y < b ∨ (L y = b ∧ PriceDescentAt P L y)) := by
        intro y hyS
        obtain ⟨hyP, hyv⟩ := mem_closure_strictRegion_le (closure_mono hH_sub_st hyS)
        have hLy_le : L y ≤ b := (hS_sub hyS).2
        -- First check if `y ∉ strictRegion` (so `y` is on the wall of `x`!):
        by_cases hy_st : ∀ i, bestSoloReceiptLt G s₀ x i (y i)
        · refine ⟨⟨hyP, hy_st⟩, ?_⟩
          rcases hLy_le.eq_or_lt with hLy_eq | hLy_lt
          · right
            refine ⟨hLy_eq, ?_⟩
            by_contra hnd_y
            obtain ⟨U_y, hUy_o, hy_Uy, hmin_y⟩ := hlocal_min y ⟨hyP, hy_st⟩ hnd_y
            obtain ⟨r_y, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hUy_o y hy_Uy
            obtain ⟨q, hqH, hqy⟩ := Metric.mem_closure_iff.mp hyS r_y hry_pos
            rw [dist_comm] at hqy
            have hqΩ := connectedComponentIn_subset _ _ hqH
            have hge := hmin_y q ⟨hqΩ.1, hry_sub hqy⟩
            linarith [hqΩ.2]
          · exact Or.inl hLy_lt
        · -- `y` is on the wall of `x`! By `wall_descent_and_uniform_decrease`, `y` is regular
          -- with a continuous path `Y_path` outside `strictRegion` and strictly below `L y ≤ b`.
          exfalso
          obtain ⟨hreg_y, Y_path, hYp_c, hYp_0, hYp_out, hYp_dec, _⟩ :=
            wall_descent_and_uniform_decrease hl hh hsmall gap hW hw1 hyP hprot hyv hy_st
          have hcase : L y < b ∨ (L y = b ∧ PriceDescentAt P L y) :=
            hLy_le.lt_or_eq.imp_right fun heq => ⟨heq, hreg_y⟩
          obtain ⟨w₀, W_y, hw₀_Ω, hWy_o, hy_Wy, _, hWy_Ω_C, _, hpath_C⟩ :=
            regular_incidence hP_conv hL_cont hyP hcase
          -- Since `y ∈ closure H` and `W_y` is an open neighborhood of `y`, pick `q ∈ W_y ∩ H`!
          obtain ⟨r_y, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hWy_o y hy_Wy
          obtain ⟨q, hqH, hqy⟩ := Metric.mem_closure_iff.mp hyS r_y hry_pos
          rw [dist_comm] at hqy
          have hqΩ : q ∈ Ω_b := connectedComponentIn_subset _ _ hqH
          have hq_C : q ∈ connectedComponentIn Ω_b w₀ := hWy_Ω_C q ⟨hry_sub hqy, hqΩ⟩
          have hC_eq_H : connectedComponentIn Ω_b w₀ = H :=
            (connectedComponentIn_eq hq_C).trans
              (connectedComponentIn_eq (show q ∈ connectedComponentIn Ω_b D from hqH)).symm
          -- Now `Y_path (motionStepScale G h)` lies in `connectedComponentIn Ω_b w₀ = H`.
          -- contradicting `Y_path t ∉ strictRegion`!
          let τ₀ := motionStepScale G h
          have hτ₀_pos : 0 < τ₀ := motionStepScale_pos G hh
          have hpath_Ω : ∀ t ∈ Set.Ioc 0 τ₀, Y_path t ∈ Ω_b := fun t ht =>
            ⟨(hYp_out t ⟨ht.1.le, ht.2⟩).1,
             by linarith [hYp_dec t ht, mul_pos hh ht.1]⟩
          have hin_C := hpath_C Y_path τ₀ hYp_c hτ₀_pos hYp_0 hpath_Ω τ₀ ⟨hτ₀_pos, le_rfl⟩
          rw [hC_eq_H] at hin_C
          exact (hYp_out τ₀ ⟨hτ₀_pos.le, le_rfl⟩).2 (hH_sub_st hin_C)
      have hSE_disj : Disjoint S E_loss := by
        rw [Set.disjoint_left]
        intro y hyS hyE
        have hy_st : y ∈ priceBox G ℓ h ∩ O_amb := by
          rw [hPO_eq]; exact (hS_props y hyS).1
        exact hyE.2 hy_st.2
      -- By `regular_incidence`, every `y ∈ S` has an open neighborhood `W_y` such that
      -- `W_y ∩ K ⊆ closure C = closure H = S`, proving `S` is relatively open in `K`!
      have huy : ∀ y ∈ S, ∃ W_y : Set (I → ℝ), IsOpen W_y ∧ y ∈ W_y ∧ K ∩ W_y ⊆ S := by
        intro y hyS
        have hyP : y ∈ P := (hS_props y hyS).1.1
        obtain ⟨w₀, W_y, _, hWy_o, hy_Wy, _, hWy_Ω_C, hWy_le_clC, _⟩ :=
          regular_incidence hP_conv hL_cont hyP (hS_props y hyS).2
        -- Identify `connectedComponentIn Ω_b w₀ = H` via `y ∈ closure H ∩ W_y`!
        obtain ⟨r_y, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hWy_o y hy_Wy
        obtain ⟨q, hqH, hqy⟩ := Metric.mem_closure_iff.mp hyS r_y hry_pos
        rw [dist_comm] at hqy
        have hqΩ : q ∈ Ω_b := connectedComponentIn_subset _ _ hqH
        have hq_C : q ∈ connectedComponentIn Ω_b w₀ := hWy_Ω_C q ⟨hry_sub hqy, hqΩ⟩
        have hC_eq_H : connectedComponentIn Ω_b w₀ = H :=
          (connectedComponentIn_eq hq_C).trans
            (connectedComponentIn_eq (show q ∈ connectedComponentIn Ω_b D from hqH)).symm
        refine ⟨W_y, hWy_o, hy_Wy, ?_⟩
        rintro z ⟨⟨hzV, hLz⟩, hzWy⟩
        have hz_cl := hWy_le_clC z ⟨hzWy, hV_is_P ▸ hzV, hLz⟩
        rwa [hC_eq_H] at hz_cl
      let U_op : Set (I → ℝ) := ⋃ (y : I → ℝ) (hy : y ∈ S), (huy y hy).choose
      have hU_op : IsOpen U_op :=
        isOpen_iUnion fun y => isOpen_iUnion fun hy => (huy y hy).choose_spec.1
      have hKU_eq : K ∩ U_op = S := by
        refine Set.Subset.antisymm ?_ (fun y hy => ⟨hS_sub hy, Set.mem_iUnion₂.mpr
          ⟨y, hy, (huy y hy).choose_spec.2.1⟩⟩)
        rintro z ⟨hzK, hzU⟩
        obtain ⟨y, hyS, hzWy⟩ := Set.mem_iUnion₂.mp hzU
        exact (huy y hyS).choose_spec.2.2 ⟨hzK, hzWy⟩
      exact clopen_contradicts_sInf_connect hP_comp hP_conv hL_cont hD_top
        hE_closed hE_sub hVE_ne hS_sub hDS hSE_disj
        ⟨S, isClosed_closure, Set.inter_eq_right.mpr hS_sub⟩ ⟨U_op, hU_op, hKU_eq⟩
  · exact (wall_descent_and_uniform_decrease hl hh hsmall gap hW hw1 hD hprot hv hstrict_D).1

end PropositionBox

end Uniform.Frontier.Cardozo

