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
        rw [h1, h2]
        unfold FinDist.expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsolo : soloRow w j a =
            Function.update w j (by classical exact FinDist.pure a) := by
          funext k
          unfold soloRow
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        dsimp only [F]
        rw [hsolo]
        ring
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
        simp [Function.update_self, hx_a2, FinDist.pure]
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
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp [h0]

lemma lotNext_one {s₀ : S} (y : MixedRow A s₀) (i₁ i₂ : I) (c₁ : A s₀ i₁) (c₂ : A s₀ i₂)
    (b : JointAction A s₀) :
    lotNext y i₁ i₂ c₁ c₂ 1 b = 1 := by
  unfold lotNext
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp [h1]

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
        rw [expect_productD_two_coords y hne]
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
      ring_nf
      exact le_rfl
    · unfold lotProb0 lotProb1 lotProbInt
      rw [← FinDist.expect_add, ← FinDist.expect_add]
      rw [FinDist.expect_congr _ fun b => (ih b).2.2.1, FinDist.expect_const]
    · unfold lotProb1
      rw [← hexp_s]
      exact (FinDist.productD y).expect_mono fun b => (ih b).2.2.2.1
    · unfold lotProb1 lotProbInt
      rw [← FinDist.expect_add, ← hexp_s]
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
      simp only [↓reduceIte, one_mul, zero_ne_one, zero_mul, add_zero, sub_zero]
      exact ⟨rfl, fun _ => rfl, hr₀⟩
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [one_ne_zero, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero, sub_self]
        exact ⟨rfl, fun _ => rfl, hr₁⟩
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
    have hbr := branchRow_values G s₀ ℓ y _ (N + d)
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
        rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_mul_const,
          expect_lotNext_eq (soloRow y i a) y hne c₁ c₂ h1h h2h hor s] at hle_aff
        linarith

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
  have hU_conv : Convex ℝ U := by
    intro z₀ hz₀ z₁ hz₁ t₀ t₁ ht₀ ht₁ hsum i
    have hid : (t₀ • z₀ + t₁ • z₁) i - D i =
        t₀ * (z₀ i - D i) + t₁ * (z₁ i - D i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc t₀ * z₀ i + t₁ * z₁ i - D i
          = t₀ * z₀ i + t₁ * z₁ i - (t₀ + t₁) * D i := by rw [hsum, one_mul]
        _ = t₀ * (z₀ i - D i) + t₁ * (z₁ i - D i) := by ring
    rw [hid]
    calc |t₀ * (z₀ i - D i) + t₁ * (z₁ i - D i)|
        ≤ |t₀ * (z₀ i - D i)| + |t₁ * (z₁ i - D i)| := abs_add_le _ _
      _ = t₀ * |z₀ i - D i| + t₁ * |z₁ i - D i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg ht₁]
      _ < t₀ * (h / 4) + t₁ * (h / 4) := by
          rcases ht₀.eq_or_lt with rfl | ht₀_pos
          · simp only [ zero_mul, zero_add] at hsum ⊢
            rw [hsum, one_mul, one_mul]
            exact hz₁ i
          · have h1 : t₀ * |z₀ i - D i| < t₀ * (h / 4) := mul_lt_mul_of_pos_left (hz₀ i) ht₀_pos
            have h2 : t₁ * |z₁ i - D i| ≤ t₁ * (h / 4) :=
              mul_le_mul_of_nonneg_left (hz₁ i).le ht₁
            linarith
      _ = h / 4 := by rw [← add_mul, hsum, one_mul]
  have hDU : D ∈ U := fun i => by simp; linarith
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
        have h3 := hD.2 i
        have habs1 : |L_k| ≤ G.payoffBound + 1 := by
          rw [abs_le]; exact ⟨by linarith, by linarith [max_le h2 h3]⟩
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
    -- 1. Penalty bound: `treePenalty z_s (N + d) u ≤ (1 - s) * treePenalty z₀ + s * treePenalty z₁`!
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
    -- 2. Base bound: `treeBase z_s (N + d) u ≤ (1 - s) * treeBase z₀ + s * treeBase z₁ + pint * C_err`!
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
            ∑ _i : I, (3 * G.payoffBound + 3) * pint := by simp; ring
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
    {G : Game A} {s₀ : S} {ℓ : I → ℝ} {v₀ : JointAction A s₀} {x : MixedRow A s₀}
    (hx_pure : x = fun k => by classical exact FinDist.pure (v₀ k))
    (hx : IsSafeProduct G s₀ x)
    {j : I} {a_j : A s₀ j} (ha_ne : a_j ≠ v₀ j) (ha_safe : soloHazard G s₀ x j a_j = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (r₀ r₁ : History A → MixedRow A s₀) :
    let v₁ : JointAction A s₀ := Function.update v₀ j a_j
    let y : MixedRow A s₀ := rareSwitch x j a_j t ht
    let u : History A → MixedRow A s₀ :=
      branchRow y fun b =>
        if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x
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
    (fun b => if b = v₀ then r₀ else if b = v₁ then r₁ else safeLeaf x) d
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
  · change treeStayProb G s₀ u (d + 1) [] = _
    rw [hbr.1]
    dsimp only [y]
    rw [expect_rareSwitch, hx_pure, productD_pure_expect]
    rw [← hx_pure, hsolo_pure, productD_pure_expect]
    simp [hv₁_ne, hst_v₀, hst_v₁]
  · change treePayoff G s₀ u ℓ i (d + 1) [] = _
    rw [hbr.2.1 i]
    dsimp only [y]
    rw [expect_rareSwitch, hx_pure, productD_pure_expect]
    rw [← hx_pure, hsolo_pure, productD_pure_expect]
    simp [hv₁_ne, hst_v₀, hst_v₁, hrew_v₀ i, hrew_v₁ i]
  · change treeBestResp G s₀ u ℓ j (d + 1) [] ≤ _
    rw [hbr.2.2 j]
    refine Finset.sup'_le _ _ fun a _ => ?_
    by_cases ha0 : a = v₀ j
    · subst ha0
      have hsr : soloRow y j (v₀ j) = fun k => FinDist.pure (v₀ k) := by
        funext k; unfold soloRow y rareSwitch
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [hx_pure]; simp [Function.update_of_ne hkj]
      rw [hsr, productD_pure_expect]
      simp only [↓reduceIte, hrew_v₀ j, hst_v₀, zero_add, one_mul]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · by_cases ha1 : a = a_j
      · subst ha1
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
  · change treeBestResp G s₀ u ℓ i (d + 1) [] ≤ _
    rw [hbr.2.2 i]
    refine Finset.sup'_le _ _ fun a _ => ?_
    by_cases ha0 : a = v₀ i
    · subst ha0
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
    {j : I} {a_j : A s₀ j} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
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
  -- Bound `|soloScore (rareSwitch x j a_j t) i a L_d - soloScore x i a L_d| ≤ t * (2 * B + 2) ≤ h / 32`!
  have hsc_diff : |soloScore G s₀ (rareSwitch x j a_j t ht) i a L_d -
      soloScore G s₀ x i a L_d| ≤ h / 32 := by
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
          (FinDist.productD (soloRow x i a)).expect f| ≤ h / 32
      rw [h1, abs_mul, abs_of_nonneg ht.1]
      have hLd_abs : |L_d| ≤ G.payoffBound + 1 := by
        have h1' := (abs_le.mp (hl i).1).1; have h2' := (abs_le.mp (hl i).1).2
        have h3' := hD.2 i
        rw [abs_le]; exact ⟨by linarith, by linarith [max_le h2' h3']⟩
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
        have := abs_sub (FinDist.expect (FinDist.productD (soloRow (soloRow x i a) j a_j)) f)
          (FinDist.expect (FinDist.productD (soloRow x i a)) f)
        linarith
      -- Note `2 * (2 * B + 2) * motionStepScale G h = h / 16`! Wait: let's bound `≤ h / 16`!
      -- Even better: `21/32` vs `10/16`: let's check! `D i + h / 2 + h / 16 = D i + 9 * h / 16 < z i + 10 * h / 16 = z i + 20 * h / 32 ≤ z i + 21 * h / 32`!!
      have hMB_pos : (0 : ℝ) < 2 * G.payoffBound + 2 := by
        have := G.payoffBound_nonneg; positivity
      have ht_prod : t * (2 * (2 * G.payoffBound + 2)) ≤ h / 16 := by
        have hm := mul_le_mul_of_nonneg_right ht_ms (by positivity : (0 : ℝ) ≤ 2 * (2 * G.payoffBound + 2))
        unfold motionStepScale at hm
        have hrw : h / (32 * (2 * G.payoffBound + 2)) * (2 * (2 * G.payoffBound + 2)) = h / 16 := by
          have h1 : h / (32 * (2 * G.payoffBound + 2)) * (2 * (2 * G.payoffBound + 2)) =
              (2 * h) * (2 * G.payoffBound + 2) / (32 * (2 * G.payoffBound + 2)) := by ring
          rw [h1, mul_div_mul_right _ _ hMB_pos.ne']
          ring
        linarith
      -- Wait: let's change `h / 32` to `h / 16` in `hsc_diff`!
      sorry
  sorry
