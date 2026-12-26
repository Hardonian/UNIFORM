/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.LimitingGraph
public import Uniform.Frontier.Cardozo.LabelTransport

/-!
# Safe Limit Identification & Local Degree One (Cardozo, §§7.2–7.3)

Formalizes Sections 7.2 and 7.3 (Proposition 2 `count`) of Marcos Cardozo
(Dec 2026, `arXiv:2612.27766v1`):
1. **Section 7.2 (`safe_inLimitingGraph_mem_strictLabels`)**: At any nonregular continuation
   `D ∈ priceBox G ℓ h`, every safe `x` in the limiting graph `Γ_D` belongs to
   `strictLabels G s₀ (safeLabels G s₀ ℓ) D`.
2. **Section 7.3 (`strictLabel_isolator_degree_one`)**: Around every strict representative
   `x* ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D`, there is a pairwise-disjoint open `L^∞`
   isolator ball `ambBall x* r_* ⊆ finiteBigOpenBox (AmbIdx A s₀)` on which
   `finiteOpenDeg (ambBall x* r_*) _ (perturbedMap G s₀ ℓ D' h δ) = 1` for all nearby `D'` and
   small `δ > 0`.
-/

@[expose] public noncomputable section

open Finset Filter Topology Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Safe Representatives & Canonical Lines -/

section SafeRepCharacterization

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

private lemma finset_tendsto_sum' {α β : Type*} {l : Filter α}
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

private lemma eventually_all_finset' {α β : Type*} {l : Filter α}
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

/-- Structural characterization of `x ∈ safeLabels G s₀ ℓ`: either `x` is a pure safe vertex with
no controllers (and `0 < lineDepart` on every canonical line), or `x` has a unique controller `i₀`
witnessed by a unique canonical line `bg ∈ validLines G s₀ ℓ i₀` with `lineDepart x i₀ bg = 0`
and `x i₀ = lineTarget G s₀ ℓ i₀ bg`. -/
lemma mem_safeLabels_cases {G : Game A} {s₀ : S} {ℓ : I → ℝ} {x : MixedRow A s₀}
    (hx : x ∈ safeLabels G s₀ ℓ) :
    IsSafeProduct G s₀ x ∧
    ((∀ i, ¬ IsController G s₀ x i) ∧
      (∀ i, ∀ bg ∈ validLines G s₀ ℓ i, 0 < lineDepart G s₀ x i bg) ∨
     ∃ (i₀ : I) (bg : JointAction A s₀),
       IsController G s₀ x i₀ ∧
       (∀ j ≠ i₀, ¬ IsController G s₀ x j) ∧
       bg ∈ validLines G s₀ ℓ i₀ ∧
       (∀ j ≠ i₀, x j = by classical exact FinDist.pure (bg j)) ∧
       x i₀ = lineTarget G s₀ ℓ i₀ bg ∧
       lineDepart G s₀ x i₀ bg = 0 ∧
       (∀ i, ∀ bg' ∈ validLines G s₀ ℓ i,
         (i ≠ i₀ ∨ bg' ≠ bg) → 0 < lineDepart G s₀ x i bg')) := by
  classical
  unfold safeLabels at hx
  obtain ⟨⟨b, o⟩, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hsafe, hctrl⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨hsafe, ?_⟩
  cases o with
  | none =>
    left
    have hno : ∀ i, ¬ IsController G s₀ (representative G s₀ ℓ b none) i :=
      fun i hi => nomatch (hctrl i).mp hi
    refine ⟨hno, fun i bg hbg => ?_⟩
    refine lt_of_le_of_ne (lineDepart_nonneg G s₀ _ i bg) fun h0 => ?_
    exact hno i (isSafe_and_controller_of_lineDepart_eq_zero hbg h0.symm).2.2.2
  | some i₀ =>
    right
    let x₀ := representative G s₀ ℓ b (some i₀)
    have hci₀ : IsController G s₀ x₀ i₀ := (hctrl i₀).mpr rfl
    have hnot_c : ∀ j ≠ i₀, ¬ IsController G s₀ x₀ j :=
      fun j hji hcj => hji (Option.some.inj ((hctrl j).mp hcj)).symm
    let bg : JointAction A s₀ := Function.update b i₀ (Classical.arbitrary (A s₀ i₀))
    have hcanon_eq : canonBg s₀ i₀ bg =
        Function.update (fun k => FinDist.pure (b k)) i₀
          (FinDist.pure (Classical.arbitrary (A s₀ i₀))) := by
      funext k; unfold canonBg
      by_cases hki : k = i₀
      · subst hki; simp
      · simp [bg, Function.update_of_ne hki]
    have hx₀_eq : x₀ = Function.update (canonBg s₀ i₀ bg) i₀ (lineTarget G s₀ ℓ i₀ bg) := by
      unfold x₀ representative lineTarget
      dsimp only
      rw [hcanon_eq]
    have hop_pure : ∀ j ≠ i₀, x₀ j = FinDist.pure (bg j) := fun j hji => by
      rw [hx₀_eq]; simp [canonBg, Function.update_of_ne hji]
    have hxi₀_eq : x₀ i₀ = lineTarget G s₀ ℓ i₀ bg := by
      rw [hx₀_eq]; simp
    have hsolo_eq : ∀ a : A s₀ i₀,
        soloHazard G s₀ (canonBg s₀ i₀ bg) i₀ a = soloHazard G s₀ x₀ i₀ a := fun a => by
      have hsr : soloRow (canonBg s₀ i₀ bg) i₀ a = soloRow x₀ i₀ a := by
        funext k; unfold soloRow
        by_cases hki : k = i₀
        · subst hki; simp
        · simp only [Function.update_of_ne hki, hx₀_eq]
      unfold soloHazard; rw [hsr]
    have hcard2 : 2 ≤ (lineMenu G s₀ i₀ bg).card := by
      obtain ⟨a₁, a₂, hne12, hs1, hs2⟩ := hci₀
      have hm1 : a₁ ∈ lineMenu G s₀ i₀ bg :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, (hsolo_eq a₁).trans hs1⟩
      have hm2 : a₂ ∈ lineMenu G s₀ i₀ bg :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, (hsolo_eq a₂).trans hs2⟩
      have hsub : ({a₁, a₂} : Finset (A s₀ i₀)) ⊆ lineMenu G s₀ i₀ bg := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | h2
        · exact hm1
        · exact Finset.mem_singleton.mp h2 ▸ hm2
      calc 2 = ({a₁, a₂} : Finset (A s₀ i₀)).card := (Finset.card_pair hne12).symm
        _ ≤ (lineMenu G s₀ i₀ bg).card := Finset.card_le_card hsub
    have hbg_valid : bg ∈ validLines G s₀ ℓ i₀ := by
      unfold validLines
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ bg, Function.update_self _ _ _, hcard2, ?_⟩
      rwa [← hx₀_eq]
    have hdep0 : lineDepart G s₀ x₀ i₀ bg = 0 := by
      unfold lineDepart menuMass
      have hm1 : ∑ a ∈ lineMenu G s₀ i₀ bg, (x₀ i₀).pmf a = 1 := by
        rw [hxi₀_eq]; exact lineTarget_sum_menu hbg_valid
      have hop0 : ∑ j ∈ Finset.univ.erase i₀, (1 - (x₀ j).pmf (bg j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hop_pure j (Finset.mem_erase.mp hj).1]; simp [FinDist.pure]
      linarith
    refine ⟨i₀, bg, hci₀, hnot_c, hbg_valid, hop_pure, hxi₀_eq, hdep0,
      fun i bg' hbg' hne_or => ?_⟩
    refine lt_of_le_of_ne (lineDepart_nonneg G s₀ x₀ i bg') fun h0 => ?_
    by_cases hi_ne : i = i₀
    · subst hi_ne
      rcases hne_or with hfalse | hbg_ne
      · exact hfalse rfl
      · have h1 := one_le_add_lineDepart_of_ne x₀ hbg_valid hbg' hbg_ne.symm
        linarith
    · exact hnot_c i hi_ne (isSafe_and_controller_of_lineDepart_eq_zero hbg' h0.symm).2.2.2

/-! ## 2. Cardozo Section 7.2: Safe Limit Identification -/

/-- When `¬ IsInMany G s₀ x`, any safe limit `x ∈ Γ_D` at nonregular `D` belongs to
`safeLabels G s₀ ℓ`. -/
private lemma safe_inLimitingGraph_mem_safeLabels_of_not_many
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hD : D ∈ priceBox G ℓ h)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D)
    {x : MixedRow A s₀} (hlim : InLimitingGraph G s₀ ℓ h D x)
    (hx_safe : IsSafeProduct G s₀ x) (hnot_many : ¬ IsInMany G s₀ x) :
    x ∈ safeLabels G s₀ ℓ := by
  classical
  obtain ⟨_, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ := hlim
  obtain ⟨C_r, hCr_pos, hev_q, _⟩ :=
    safe_limit_rates hl hh hsmall gap hW hw hD hnd hseq hD_t hδ_t hy_t hx_safe
  by_cases hex_c : ∃ i₀ : I, IsController G s₀ x i₀
  · -- Single-controller case: unique controller `i₀`.
    obtain ⟨i₀, hci₀⟩ := hex_c
    have hnot_c : ∀ j ≠ i₀, ¬ IsController G s₀ x j :=
      fun j hji hcj => hnot_many ⟨hx_safe, i₀, j, hji.symm, hci₀, hcj⟩
    let bg : JointAction A s₀ := fun k =>
      if hki : k = i₀ then Classical.arbitrary (A s₀ k)
      else (unique_safe_reply hx_safe (hnot_c k hki)).choose
    have hop_pure : ∀ j ≠ i₀, x j = FinDist.pure (bg j) := fun j hji => by
      have hspec := (unique_safe_reply hx_safe (hnot_c j hji)).choose_spec.1
      have hi := congrFun hspec j
      simp only [soloRow, Function.update_self] at hi
      have hbg_j : bg j = (unique_safe_reply hx_safe (hnot_c j hji)).choose := by
        simp [bg, hji]
      rw [hbg_j]
      exact hi.symm
    have hop_haz_pos : ∀ j ≠ i₀, ∀ c ≠ bg j, 0 < soloHazard G s₀ x j c := fun j hji c hc => by
      have hbg_j : bg j = (unique_safe_reply hx_safe (hnot_c j hji)).choose := by
        simp [bg, hji]
      rw [hbg_j] at hc
      exact (unique_safe_reply hx_safe (hnot_c j hji)).choose_spec.2 c hc
    have hcanon_upd : ∀ t : FinDist (A s₀ i₀),
        Function.update (canonBg s₀ i₀ bg) i₀ t = Function.update x i₀ t := fun t => by
      funext k
      by_cases hki : k = i₀
      · subst hki; simp
      · simp only [Function.update_of_ne hki, canonBg, hop_pure k hki]
    have hsolo_eq : ∀ a : A s₀ i₀,
        soloHazard G s₀ (canonBg s₀ i₀ bg) i₀ a = soloHazard G s₀ x i₀ a := fun a => by
      unfold soloHazard soloRow
      rw [hcanon_upd (FinDist.pure a)]
    -- Show `lineTarget G s₀ ℓ i₀ bg` makes `Function.update (canonBg s₀ i₀ bg) i₀ ...` safe.
    have hwtar_safe :
        IsSafeProduct G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ (lineTarget G s₀ ℓ i₀ bg)) := by
      let P := fun t : FinDist (A s₀ i₀) =>
        IsSafeProduct G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ t) ∧
        (bestSoloReceiptLt G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ t) i₀ (ℓ i₀) →
          ProtectsPlayer G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ t) ℓ i₀)
      have he : ∃ t, P t := by
        obtain ⟨t, ht1, ht2⟩ := exists_line_target hx_safe hl i₀
        refine ⟨t, ?_, ?_⟩
        · rwa [hcanon_upd t]
        · simpa only [hcanon_upd t] using ht2
      unfold lineTarget lineSplit
      dsimp only
      rw [dite_eq_left he]
      exact he.choose_spec.1
    have hcard2 : 2 ≤ (lineMenu G s₀ i₀ bg).card := by
      obtain ⟨a₁, a₂, hne12, hs1, hs2⟩ := hci₀
      have hm1 : a₁ ∈ lineMenu G s₀ i₀ bg :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, (hsolo_eq a₁).trans hs1⟩
      have hm2 : a₂ ∈ lineMenu G s₀ i₀ bg :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, (hsolo_eq a₂).trans hs2⟩
      have hsub : ({a₁, a₂} : Finset (A s₀ i₀)) ⊆ lineMenu G s₀ i₀ bg := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | h2
        · exact hm1
        · exact Finset.mem_singleton.mp h2 ▸ hm2
      calc 2 = ({a₁, a₂} : Finset (A s₀ i₀)).card := (Finset.card_pair hne12).symm
        _ ≤ (lineMenu G s₀ i₀ bg).card := Finset.card_le_card hsub
    have hbg_valid : bg ∈ validLines G s₀ ℓ i₀ := by
      unfold validLines
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ bg, by simp [bg], hcard2, hwtar_safe⟩
    -- Collect all off-line pairs `⟨k, d⟩` whose masses sum to `lineDepart (ySeq n) i₀ bg`.
    let badPairs : Finset (AmbIdx A s₀) :=
      Finset.univ.filter fun p =>
        (if hpi : p.1 = i₀ then (hpi ▸ p.2) ∉ lineMenu G s₀ i₀ bg else p.2 ≠ bg p.1)
    have hbad_haz_pos : ∀ p ∈ badPairs, 0 < soloHazard G s₀ x p.1 p.2 := by
      rintro ⟨k, d⟩ hp
      have hcond := (Finset.mem_filter.mp hp).2
      dsimp only at hcond
      by_cases hki : k = i₀
      · subst hki
        simp only [↓reduceDIte] at hcond
        refine lt_of_le_of_ne (soloHazard_nonneg G s₀ x k d) fun h0 => hcond ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, (hsolo_eq d).trans h0.symm⟩
      · simp only [hki, ↓reduceDIte] at hcond
        exact hop_haz_pos k hki d hcond
    have hdep_eq_sum : ∀ y : MixedRow A s₀,
        lineDepart G s₀ y i₀ bg = ∑ p ∈ badPairs, (y p.1).pmf p.2 := fun y => by
      unfold lineDepart menuMass
      have hi_part : 1 - ∑ a ∈ lineMenu G s₀ i₀ bg, (y i₀).pmf a =
          ∑ a ∈ Finset.univ \ lineMenu G s₀ i₀ bg, (y i₀).pmf a := by
        rw [← (y i₀).sum_one]
        have hs := Finset.sum_sdiff (Finset.subset_univ (lineMenu G s₀ i₀ bg))
          (f := (y i₀).pmf)
        linarith
      have hj_part : ∀ j : I, 1 - (y j).pmf (bg j) =
          ∑ c ∈ Finset.univ.erase (bg j), (y j).pmf c := fun j => by
        rw [← (y j).sum_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (bg j))]
        ring
      rw [hi_part]
      simp_rw [hj_part]
      -- Compare with sigma decomposition of `badPairs`:
      have hbad_eq : badPairs =
          (({i₀} : Finset I).sigma fun k =>
            if hki : k = i₀ then hki ▸ (Finset.univ \ lineMenu G s₀ i₀ bg) else ∅) ∪
          ((Finset.univ.erase i₀).sigma fun j => Finset.univ.erase (bg j)) := by
        ext ⟨k, d⟩
        simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sigma, Finset.mem_singleton, Finset.mem_erase, and_true]
        by_cases hki : k = i₀
        · subst hki
          simp [Finset.mem_sdiff]
        · simp [hki]
      rw [hbad_eq, Finset.sum_union (by
        rw [Finset.disjoint_left]
        rintro ⟨k, d⟩ h1 h2
        have hk1 : k = i₀ := Finset.mem_singleton.mp (Finset.mem_sigma.mp h1).1
        have hk2 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_sigma.mp h2).1).1
        exact hk2 hk1)]
      congr 1
      · rw [Finset.sum_sigma, Finset.sum_singleton]; simp
      · rw [Finset.sum_sigma]
    -- Show `∃ C_dep > 0, ∀ᶠ n, lineDepart G s₀ (ySeq n) i₀ bg ≤ C_dep * δSeq n ^ 4`:
    have hdep_O4 : ∃ C_dep : ℝ, 0 < C_dep ∧
        ∀ᶠ n in atTop, lineDepart G s₀ (ySeq n) i₀ bg ≤ C_dep * δSeq n ^ 4 := by
      by_cases hne_bad : badPairs.Nonempty
      · let η_h : ℝ := (badPairs.inf' hne_bad fun p => soloHazard G s₀ x p.1 p.2) / 2
        have hη_pos : 0 < η_h := div_pos
          ((Finset.lt_inf'_iff _).mpr fun p hp => hbad_haz_pos p hp) (by norm_num)
        have hev_haz : ∀ᶠ n in atTop, ∀ p ∈ badPairs,
            η_h ≤ soloHazard G s₀ (ySeq n) p.1 p.2 :=
          eventually_all_finset' badPairs fun p hp => by
            have ht := tendsto_productD_expect_of_pmf
              (tendsto_soloRow_pmf_of_pmf hy_t p.1 p.2) (exitProb G s₀)
            have hlt : η_h < soloHazard G s₀ x p.1 p.2 := by
              have h1 := Finset.inf'_le (fun q : AmbIdx A s₀ => soloHazard G s₀ x q.1 q.2) hp
              have h2 := hbad_haz_pos p hp
              dsimp only [η_h]; linarith
            exact ht.eventually (le_mem_nhds hlt)
        let C_dep : ℝ := ((Fintype.card I : ℝ) + 1) * C_r / η_h
        refine ⟨C_dep, div_pos (mul_pos (by positivity) hCr_pos) hη_pos, ?_⟩
        filter_upwards [hev_q, hev_haz] with n hqn hhn
        have hmul_sum : η_h * lineDepart G s₀ (ySeq n) i₀ bg ≤
            (Fintype.card I : ℝ) * hazard G s₀ (ySeq n) := by
          rw [hdep_eq_sum (ySeq n), Finset.mul_sum]
          calc ∑ p ∈ badPairs, η_h * (ySeq n p.1).pmf p.2
              ≤ ∑ p ∈ badPairs, (ySeq n p.1).pmf p.2 * soloHazard G s₀ (ySeq n) p.1 p.2 :=
                Finset.sum_le_sum fun p hp => by
                  rw [mul_comm η_h]
                  exact mul_le_mul_of_nonneg_left (hhn p hp) ((ySeq n p.1).nonneg p.2)
            _ ≤ ∑ p : AmbIdx A s₀, (ySeq n p.1).pmf p.2 * soloHazard G s₀ (ySeq n) p.1 p.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
                  mul_nonneg ((ySeq n p.1).nonneg p.2) (soloHazard_nonneg G s₀ (ySeq n) p.1 p.2)
            _ = ∑ k : I, (ySeq n k).expect (soloHazard G s₀ (ySeq n) k) := by
                rw [← Finset.univ_sigma_univ, Finset.sum_sigma]; rfl
            _ = (Fintype.card I : ℝ) * hazard G s₀ (ySeq n) := by
                simp_rw [expect_soloHazard_eq_hazard]
                simp [Finset.sum_const, nsmul_eq_mul]
        have hle1 : η_h * lineDepart G s₀ (ySeq n) i₀ bg ≤
            (((Fintype.card I : ℝ) + 1) * C_r) * δSeq n ^ 4 := by
          calc η_h * lineDepart G s₀ (ySeq n) i₀ bg
              ≤ (Fintype.card I : ℝ) * (C_r * δSeq n ^ 4) :=
                hmul_sum.trans (mul_le_mul_of_nonneg_left hqn (by positivity))
            _ ≤ (((Fintype.card I : ℝ) + 1) * C_r) * δSeq n ^ 4 := by
                have hd4 : 0 ≤ C_r * δSeq n ^ 4 := mul_nonneg hCr_pos.le (by positivity)
                nlinarith
        dsimp only [C_dep]
        rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos, mul_comm]
        exact hle1
      · refine ⟨1, zero_lt_one, Eventually.of_forall fun n => ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hne_bad] at hdep_eq_sum
        rw [hdep_eq_sum (ySeq n), Finset.sum_empty]
        positivity
    obtain ⟨C_dep, hCdep_pos, hev_dep⟩ := hdep_O4
    -- Hence eventually `lineDepart (ySeq n) i₀ bg ≤ (1 / 2) * δSeq n ^ 2`, giving `1 / 2 ≤ λ_B`.
    have hδ2_small : ∀ᶠ n in atTop, C_dep * δSeq n ^ 2 < 1 / 2 := by
      have ht : Tendsto (fun n => C_dep * δSeq n ^ 2) atTop (nhds 0) := by
        simpa using (hδ_t.pow 2).const_mul C_dep
      exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    -- Apply Eq. (7) and pass to `n → ∞` to identify `x i₀ = lineTarget G s₀ ℓ i₀ bg`!
    let t_B := lineTarget G s₀ ℓ i₀ bg
    let C_err := (1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * (2 * G.payoffBound + 1) ^ 2
    have hMmax_t : Tendsto
        (fun n => Finset.univ.sup' Finset.univ_nonempty
          (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀))
        atTop (nhds 0) := by
      have hrew : Tendsto (fun n => expectedExitReward G s₀ (ySeq n) i₀) atTop
          (nhds (expectedExitReward G s₀ x i₀)) :=
        tendsto_productD_expect_of_pmf hy_t (exitReward G s₀ i₀)
      have hhaz : Tendsto (fun n => hazard G s₀ (ySeq n)) atTop
          (nhds (hazard G s₀ x)) :=
        tendsto_productD_expect_of_pmf hy_t (exitProb G s₀)
      have herr0 : Tendsto
          (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * errSq G s₀ ℓ h (ySeq n) i₀)
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_
          (by simpa using hδ_t.mul_const C_err)
        filter_upwards with n
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg (hseq n).2.1.le (chiCutoff_mem_Icc G s₀ ℓ _).1)
          (errSq_nonneg G s₀ ℓ h _ i₀))]
        calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * errSq G s₀ ℓ h (ySeq n) i₀
            ≤ δSeq n * 1 * C_err := mul_le_mul
                (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ _).2 (hseq n).2.1.le)
                (abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i₀).1
                (errSq_nonneg G s₀ ℓ h _ i₀) (mul_nonneg (hseq n).2.1.le zero_le_one)
          _ = δSeq n * C_err := by ring
      have hlim0 : expectedExitReward G s₀ x i₀ - hazard G s₀ x * D i₀ - 0 = 0 := by
        rw [expectedExitReward_eq_zero_of_isSafeProduct hx_safe i₀, hx_safe]; ring
      have hd := ((hrew.sub (hhaz.mul ((tendsto_pi_nhds.mp hD_t) i₀))).sub herr0)
      rw [hlim0] at hd
      refine hd.congr' ?_
      filter_upwards with n
      obtain ⟨h1, h2⟩ := root_max_perturbedScore_eq (hseq n).2.1 (hseq n).2.2.1 (hseq n).2.2.2 i₀
      exact (h1.trans h2).symm
    have htB_prelim_t : Tendsto
        (fun n => t_B.expect (prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀))
        atTop (nhds 0) := by
      have hper_a : ∀ a ∈ lineMenu G s₀ i₀ bg,
          Tendsto (fun n => prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀ a)
            atTop (nhds 0) := fun a ha => by
        have hsh0 : soloHazard G s₀ x i₀ a = 0 :=
          (hsolo_eq a).symm.trans (Finset.mem_filter.mp ha).2
        have hrew0 : soloExitReward G s₀ x i₀ a = 0 :=
          expectedExitReward_eq_zero_of_isSafeProduct hsh0 i₀
        have hsc0 : soloScore G s₀ x i₀ a (D i₀) = 0 := by
          rw [soloScore_eq_sub, hrew0, hsh0]; ring
        have hsc_t : Tendsto (fun n => soloScore G s₀ (ySeq n) i₀ a (DSeq n i₀))
            atTop (nhds 0) := by
          rw [← hsc0]
          simp_rw [soloScore_eq_sub]
          exact (tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i₀ a)
            (exitReward G s₀ i₀)).sub
            ((tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t i₀ a)
              (exitProb G s₀)).mul ((tendsto_pi_nhds.mp hD_t) i₀))
        have htest0 : Tendsto
            (fun n => (δSeq n * chiCutoff G s₀ ℓ (ySeq n)) * testScore G s₀ ℓ h (ySeq n) i₀ a)
            atTop (nhds 0) := by
          refine squeeze_zero_norm' (a := fun n => δSeq n * C_err) ?_
            (by simpa using hδ_t.mul_const C_err)
          filter_upwards with n
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hseq n).2.1,
            abs_of_nonneg (chiCutoff_mem_Icc G s₀ ℓ _).1]
          calc δSeq n * chiCutoff G s₀ ℓ (ySeq n) * |testScore G s₀ ℓ h (ySeq n) i₀ a|
              ≤ δSeq n * 1 * C_err := mul_le_mul
                  (mul_le_mul_of_nonneg_left (chiCutoff_mem_Icc G s₀ ℓ _).2 (hseq n).2.1.le)
                  ((abs_testScore_and_errSq_le G s₀ ℓ h hl hh hsmall (ySeq n) i₀).2 a)
                  (abs_nonneg _) (mul_nonneg (hseq n).2.1.le zero_le_one)
            _ = δSeq n * C_err := by ring
        simpa [prelimScore] using hsc_t.add htest0
      have hsum_eq : ∀ n, t_B.expect (prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀) =
          ∑ a ∈ lineMenu G s₀ i₀ bg,
            t_B.pmf a * prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀ a := fun n => by
        unfold FinDist.expect
        refine (Finset.sum_subset (Finset.subset_univ _) fun a _ hanot => ?_).symm
        have h0 : t_B.pmf a = 0 :=
          le_antisymm (not_lt.mp fun hp => hanot (lineTarget_supp_in_menu hbg_valid hp))
            (t_B.nonneg a)
        rw [h0, zero_mul]
      simp_rw [hsum_eq]
      have h0_sum : (0 : ℝ) = ∑ _a ∈ lineMenu G s₀ i₀ bg, (0 : ℝ) := by simp
      rw [h0_sum]
      exact finset_tendsto_sum' _ fun a ha => by
        simpa using tendsto_const_nhds.mul (hper_a a ha)
    -- `menuMass (ySeq n) i₀ bg → 1` and `menuCond (ySeq n) i₀ bg a → (x i₀).pmf a`:
    have hmenu_x1 : menuMass G s₀ x i₀ bg = 1 := by
      have hdep_x0 : lineDepart G s₀ x i₀ bg = 0 := by
        rw [hdep_eq_sum x]
        refine Finset.sum_eq_zero fun ⟨k, d⟩ hp => ?_
        have hpos := hbad_haz_pos ⟨k, d⟩ hp
        by_contra! hne0
        have hp_pos : 0 < (x k).pmf d := lt_of_le_of_ne ((x k).nonneg d) hne0.symm
        exact hpos.ne' (soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe hp_pos)
      unfold lineDepart at hdep_x0
      have hop0 : ∑ j ∈ Finset.univ.erase i₀, (1 - (x j).pmf (bg j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hop_pure j (Finset.mem_erase.mp hj).1]; simp [FinDist.pure]
      linarith
    have hcond_t : ∀ a ∈ lineMenu G s₀ i₀ bg,
        Tendsto (fun n => menuCond G s₀ (ySeq n) i₀ bg a) atTop (nhds ((x i₀).pmf a)) := by
      intro a ha
      have hm_t : Tendsto (fun n => max (menuMass G s₀ (ySeq n) i₀ bg) (1 / 2))
          atTop (nhds 1) := by
        have h1 : Tendsto (fun n => menuMass G s₀ (ySeq n) i₀ bg) atTop (nhds 1) := by
          rw [← hmenu_x1]; unfold menuMass
          exact finset_tendsto_sum' _ fun b _ => hy_t i₀ b
        have h2 := h1.max (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        rwa [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)] at h2
      unfold menuCond
      simp only [ha, ↓reduceIte]
      simpa [Pi.div_def, div_one] using (hy_t i₀ a).div hm_t one_ne_zero
    have hsq_t : Tendsto
        (fun n => (1 / 2 : ℝ) * ∑ a ∈ lineMenu G s₀ i₀ bg,
          (menuCond G s₀ (ySeq n) i₀ bg a - t_B.pmf a) ^ 2)
        atTop (nhds ((1 / 2 : ℝ) * ∑ a ∈ lineMenu G s₀ i₀ bg,
          ((x i₀).pmf a - t_B.pmf a) ^ 2)) :=
      tendsto_const_nhds.mul (finset_tendsto_sum' _ fun a ha =>
        ((hcond_t a ha).sub tendsto_const_nhds).pow 2)
    have hsq_le0 : (1 / 2 : ℝ) * ∑ a ∈ lineMenu G s₀ i₀ bg,
        ((x i₀).pmf a - t_B.pmf a) ^ 2 ≤ 0 := by
      refine le_of_tendsto_of_tendsto hsq_t (by simpa using hMmax_t.sub htB_prelim_t) ?_
      filter_upwards [hev_dep, hδ2_small] with n hdep_n hδ2_n
      have hδ_sq_pos : 0 < δSeq n ^ 2 := sq_pos_of_pos (hseq n).2.1
      have hdep_half : lineDepart G s₀ (ySeq n) i₀ bg ≤ (1 / 2) * δSeq n ^ 2 := by
        calc lineDepart G s₀ (ySeq n) i₀ bg
            ≤ C_dep * δSeq n ^ 4 := hdep_n
          _ = (C_dep * δSeq n ^ 2) * δSeq n ^ 2 := by ring
          _ ≤ (1 / 2) * δSeq n ^ 2 := mul_le_mul_of_nonneg_right hδ2_n.le hδ_sq_pos.le
      have hact_n : lineDepart G s₀ (ySeq n) i₀ bg < δSeq n ^ 2 := by linarith
      have hlam_ge : 1 / 2 ≤ lineLambda G s₀ (δSeq n) (ySeq n) i₀ bg := by
        unfold lineLambda
        have hdiv : lineDepart G s₀ (ySeq n) i₀ bg / δSeq n ^ 2 ≤ 1 / 2 :=
          (div_le_iff₀ hδ_sq_pos).mpr hdep_half
        exact le_trans (by linarith) (le_max_left _ 0)
      have heq7 := (root_active_line_target_ineq (hseq n).2.1 (hseq n).2.2.1
        (hseq n).2.2.2 hbg_valid hact_n).2
      have hnn_s : 0 ≤ ∑ a ∈ lineMenu G s₀ i₀ bg,
          (menuCond G s₀ (ySeq n) i₀ bg a - t_B.pmf a) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hlam_ge hnn_s
      dsimp only [t_B] at heq7 hmul ⊢
      linarith
    have hxi₀_eq : x i₀ = t_B := by
      have hsum0 : ∑ a ∈ lineMenu G s₀ i₀ bg, ((x i₀).pmf a - t_B.pmf a) ^ 2 = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ext a
      by_cases ha : a ∈ lineMenu G s₀ i₀ bg
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          sq_nonneg ((x i₀).pmf b - t_B.pmf b)).mp hsum0 a ha
        linarith [sq_eq_zero_iff.mp h0]
      · have hx0 : (x i₀).pmf a = 0 := by
          by_contra! hne0
          have hp_pos : 0 < (x i₀).pmf a := lt_of_le_of_ne ((x i₀).nonneg a) hne0.symm
          have hsh0 := soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe hp_pos
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hsolo_eq a).trans hsh0⟩)
        have ht0 : t_B.pmf a = 0 :=
          le_antisymm (not_lt.mp fun hp => ha (lineTarget_supp_in_menu hbg_valid hp))
            (t_B.nonneg a)
        rw [hx0, ht0]
    have hx_rep : representative G s₀ ℓ bg (some i₀) = x := by
      unfold representative
      dsimp only
      have hw_eq : Function.update (fun i => FinDist.pure (bg i)) i₀
          (FinDist.pure (Classical.arbitrary (A s₀ i₀))) = canonBg s₀ i₀ bg := rfl
      rw [hw_eq]
      change Function.update (canonBg s₀ i₀ bg) i₀ t_B = x
      rw [hcanon_upd t_B, ← hxi₀_eq, Function.update_eq_self]
    unfold safeLabels
    refine Finset.mem_image.mpr ⟨⟨bg, some i₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      hx_rep⟩
    dsimp only
    rw [hx_rep]
    refine ⟨hx_safe, fun k => ⟨fun hck => ?_, fun hsome => ?_⟩⟩
    · by_contra hne
      exact hnot_c k (fun h => hne (congrArg some h.symm)) hck
    · exact Option.some.inj hsome ▸ hci₀
  · -- Zero-controller case: pure safe vertex.
    push Not at hex_c
    let b : JointAction A s₀ := fun i => (unique_safe_reply hx_safe (hex_c i)).choose
    have hx_pure : representative G s₀ ℓ b none = x := by
      funext i
      unfold representative
      dsimp only [b]
      have hspec := (unique_safe_reply hx_safe (hex_c i)).choose_spec.1
      have hi := congrFun hspec i
      simpa [soloRow] using hi
    unfold safeLabels
    refine Finset.mem_image.mpr ⟨⟨b, none⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      hx_pure⟩
    dsimp only
    rw [hx_pure]
    exact ⟨hx_safe, fun i => ⟨fun hci => absurd hci (hex_c i), fun h => nomatch h⟩⟩

/-- When `IsInMany G s₀ x`, any safe limit `x ∈ Γ_D` at nonregular `D` must be protected at
`ℓ - h / 4` (otherwise Cardozo §7.2 constructs a shifted sequence violating
`lemma_limit_regular`). -/
private lemma safe_inLimitingGraph_protected_of_many
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hD : D ∈ priceBox G ℓ h)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D)
    {x : MixedRow A s₀} (hlim : InLimitingGraph G s₀ ℓ h D x)
    (hx_safe : IsSafeProduct G s₀ x) (hmany : IsInMany G s₀ x) :
    IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) := by
  classical
  have hB_nn := G.payoffBound_nonneg
  by_contra hnot_prot
  have hex_bad : ∃ i₀ : I, bestSoloReceiptLt G s₀ x i₀ (ℓ i₀ - h / 4) ∧
      ¬ ProtectsPlayer G s₀ x (fun k => ℓ k - h / 4) i₀ := by
    by_contra! hall
    exact hnot_prot ⟨hx_safe, hall⟩
  obtain ⟨i₀, hrec_lt, hnot_pi₀⟩ := hex_bad
  have herr_pos : 0 < errSq G s₀ ℓ h x i₀ :=
    lt_of_le_of_ne (errSq_nonneg G s₀ ℓ h x i₀) fun h0 =>
      hnot_pi₀ ((errSq_eq_zero_iff_protectsPlayer G s₀ ℓ h x i₀).mp h0.symm)
  obtain ⟨_, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ := hlim
  obtain ⟨hxv, howner_tie⟩ :=
    safe_limit_soloScore_le_and_owner_tie hl hh hsmall hseq hD_t hδ_t hy_t hx_safe
  obtain ⟨C_r, hCr_pos, hev_q, hev_fl_err⟩ :=
    safe_limit_rates hl hh hsmall gap hW hw hD hnd hseq hD_t hδ_t hy_t hx_safe
  -- Continuity of `errSq G s₀ ℓ h (ySeq n) i₀ → errSq G s₀ ℓ h x i₀ > 0`:
  have herr_t : Tendsto (fun n => errSq G s₀ ℓ h (ySeq n) i₀)
      atTop (nhds (errSq G s₀ ℓ h x i₀)) := by
    unfold errSq liveTestWeight liveTestMean swTestWeight swTestMean
    have hlive_t : Tendsto (fun n => (-(liveMean G s₀ (ySeq n) i₀ - (ℓ i₀ - h / 4))))
        atTop (nhds (-(liveMean G s₀ x i₀ - (ℓ i₀ - h / 4)))) :=
      ((tendsto_productD_expect_of_pmf hy_t _).sub tendsto_const_nhds).neg
    refine ((hlive_t.max tendsto_const_nhds).pow 2).add
      (finset_tendsto_sum' _ fun j _ => finset_tendsto_sum' _ fun c _ => ?_)
    by_cases hji : j = i₀
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      exact (((tendsto_productD_expect_of_pmf (tendsto_soloRow_pmf_of_pmf hy_t j c) _).neg.max
        tendsto_const_nhds).pow 2)
  -- `D i₀ ≠ ℓ i₀ - h / 2` (since binding floors have `errSq ≤ C_r * δ^3 → 0`):
  have hDi₀_ne : D i₀ ≠ ℓ i₀ - h / 2 := by
    intro hfl
    have hev1 := hev_fl_err hmany i₀ hfl
    have h0_t : Tendsto (fun n => C_r * δSeq n ^ 3) atTop (nhds 0) := by
      simpa using (hδ_t.pow 3).const_mul C_r
    have hle0 : errSq G s₀ ℓ h x i₀ ≤ 0 :=
      le_of_tendsto_of_tendsto herr_t h0_t hev1
    linarith
  -- Eventually `chiCutoff (ySeq n) = 1` and `max_a perturbedScore n i₀ a ≤ -2 * c_e * δSeq n`:
  let c_e : ℝ := errSq G s₀ ℓ h x i₀ / 4
  have hce_pos : 0 < c_e := by dsimp [c_e]; linarith
  have hev_chi1 : ∀ᶠ n in atTop, chiCutoff G s₀ ℓ (ySeq n) = 1 := by
    have hmp_t : Tendsto (fun n => manyPenalty G s₀ (ySeq n)) atTop (nhds 0) := by
      rw [← (manyPenalty_eq_zero_iff G s₀ x).mpr hmany]
      unfold manyPenalty
      split_ifs with hne
      · obtain ⟨t₀, ht₀⟩ := hne
        -- Continuous multilinear `inf'` converges to `0`:
        have hcont : Continuous fun u : AmbVec A s₀ =>
            (validManyTuples (A := A) s₀).inf' ⟨t₀, ht₀⟩ fun t =>
              tupleHazardSum G s₀ (rowProj u) t := by
          refine Continuous.finset_inf'_apply _ fun t _ => ?_
          unfold tupleHazardSum
          have hQ (k : I) (d : A s₀ k) : Continuous fun u : AmbVec A s₀ => (rowProj u k).pmf d :=
            continuous_rowProj_pmf k d
          have hhaz := continuous_productD_expect s₀ rowProj hQ
            (fun _ => exitProb G s₀) (fun _ => continuous_const)
          have hsh (k : I) (d : A s₀ k) := continuous_productD_expect s₀ _
            (continuous_soloRow_pmf s₀ rowProj hQ k d)
            (fun _ => exitProb G s₀) (fun _ => continuous_const)
          exact (((hhaz.add (hsh _ _)).add (hsh _ _)).add (hsh _ _)).add (hsh _ _)
        have hu_t : Tendsto (fun n => rowToAmb (ySeq n)) atTop (nhds (rowToAmb x)) :=
          tendsto_pi_nhds.mpr fun p => hy_t p.1 p.2
        have hc_t := (hcont.tendsto (rowToAmb x)).comp hu_t
        simpa only [Function.comp_def, rowProj_rowToAmb] using hc_t
      · exact tendsto_const_nhds
    exact (hmp_t.eventually (ge_mem_nhds (chiScale_pos G s₀ ℓ))).mono fun n hn =>
      chiCutoff_eq_one_of_manyPenalty_le G s₀ ℓ hn
  let M_D : ℝ := 2 * G.payoffBound + 2
  have hMD_pos : 0 < M_D := by dsimp [M_D]; positivity
  have hev_Mmax : ∀ᶠ n in atTop,
      Finset.univ.sup' Finset.univ_nonempty
        (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀) ≤ -2 * c_e * δSeq n := by
    have hlt_err : 3 * c_e < errSq G s₀ ℓ h x i₀ := by dsimp [c_e]; linarith
    have hd3_t : Tendsto (fun n => M_D * C_r * δSeq n ^ 3) atTop (nhds 0) := by
      simpa using (hδ_t.pow 3).const_mul (M_D * C_r)
    filter_upwards [hev_chi1, hev_q, herr_t.eventually (le_mem_nhds hlt_err),
      hd3_t.eventually (ge_mem_nhds hce_pos)] with n hchi1 hqn herr_n hd3_n
    obtain ⟨h1, h2⟩ := root_max_perturbedScore_eq (hseq n).2.1 (hseq n).2.2.1 (hseq n).2.2.2 i₀
    rw [h1, h2, hchi1, mul_one]
    have hrew_bnd : expectedExitReward G s₀ (ySeq n) i₀ - hazard G s₀ (ySeq n) * DSeq n i₀ ≤
        M_D * hazard G s₀ (ySeq n) := by
      have ha1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (ySeq n) i₀)).2
      have ha2 : -(G.payoffBound + 1) ≤ DSeq n i₀ := by
        have := (hseq n).1.1 i₀; have := (abs_le.mp (hl i₀).1).1; linarith
      have hq_nn := hazard_nonneg G s₀ (ySeq n)
      dsimp only [M_D]
      nlinarith
    have hrew_d4 : expectedExitReward G s₀ (ySeq n) i₀ - hazard G s₀ (ySeq n) * DSeq n i₀ ≤
        c_e * δSeq n := by
      calc expectedExitReward G s₀ (ySeq n) i₀ - hazard G s₀ (ySeq n) * DSeq n i₀
          ≤ M_D * (C_r * δSeq n ^ 4) :=
            hrew_bnd.trans (mul_le_mul_of_nonneg_left hqn hMD_pos.le)
        _ = (M_D * C_r * δSeq n ^ 3) * δSeq n := by ring
        _ ≤ c_e * δSeq n := mul_le_mul_of_nonneg_right hd3_n (hseq n).2.1.le
    have herr_d : 3 * c_e * δSeq n ≤ δSeq n * errSq G s₀ ℓ h (ySeq n) i₀ := by
      have hm := mul_le_mul_of_nonneg_left herr_n (hseq n).2.1.le
      linarith
    linarith
  -- Extract a strictly monotone subsequence `φ : ℕ → ℕ` and safe `ℓ`-protecting `t_i`:
  have hex_sub : ∃ (φ : ℕ → ℕ) (t_i : FinDist (A s₀ i₀)),
      StrictMono φ ∧
      IsSafeProduct G s₀ (Function.update x i₀ t_i) ∧
      ProtectsPlayer G s₀ (Function.update x i₀ t_i) ℓ i₀ ∧
      ∀ᶠ m in atTop,
        t_i.expect (prelimScore G s₀ ℓ (DSeq (φ m)) h (δSeq (φ m)) (ySeq (φ m)) i₀) ≤
          -2 * c_e * δSeq (φ m) := by
    by_cases hfreq_act : ∃ bg ∈ validLines G s₀ ℓ i₀,
        ∃ᶠ n in atTop, lineDepart G s₀ (ySeq n) i₀ bg < δSeq n ^ 2
    · obtain ⟨bg, hbg, hfreq_bg⟩ := hfreq_act
      -- Extract `StrictMono φ` along which `lineDepart (ySeq (φ m)) i₀ bg < δSeq (φ m) ^ 2`:
      let stepBg : ℕ → ℕ := fun prev =>
        ((Filter.frequently_atTop.mp hfreq_bg) (prev + 1)).choose
      let φ : ℕ → ℕ := fun m => Nat.rec
        (((Filter.frequently_atTop.mp hfreq_bg) 0).choose)
        (fun _ prev => stepBg prev) m
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
        change φ k < stepBg (φ k)
        exact ((Filter.frequently_atTop.mp hfreq_bg) (φ k + 1)).choose_spec.1
      have hφ_act : ∀ m, lineDepart G s₀ (ySeq (φ m)) i₀ bg < δSeq (φ m) ^ 2 := fun m => by
        cases m with
        | zero => exact ((Filter.frequently_atTop.mp hfreq_bg) 0).choose_spec.2
        | succ k => exact ((Filter.frequently_atTop.mp hfreq_bg) (φ k + 1)).choose_spec.2
      -- Hence `lineDepart G s₀ x i₀ bg = 0`, so `x j = FinDist.pure (bg j)` for `j ≠ i₀`!
      have hdep_x0 : lineDepart G s₀ x i₀ bg = 0 := by
        have hdt : Tendsto (fun m => lineDepart G s₀ (ySeq (φ m)) i₀ bg) atTop
            (nhds (lineDepart G s₀ x i₀ bg)) := by
          unfold lineDepart menuMass
          exact (tendsto_const_nhds.sub (finset_tendsto_sum' _ fun a _ =>
            (hy_t i₀ a).comp hφ_mono.tendsto_atTop)).add
            (finset_tendsto_sum' _ fun j _ => tendsto_const_nhds.sub
              ((hy_t j (bg j)).comp hφ_mono.tendsto_atTop))
        have hd2 : Tendsto (fun m => δSeq (φ m) ^ 2) atTop (nhds 0) := by
          simpa using (hδ_t.comp hφ_mono.tendsto_atTop).pow 2
        exact le_antisymm
          (le_of_tendsto_of_tendsto hdt hd2 (Eventually.of_forall fun m => (hφ_act m).le))
          (lineDepart_nonneg G s₀ x i₀ bg)
      obtain ⟨_, hop_pure, _, _⟩ := isSafe_and_controller_of_lineDepart_eq_zero hbg hdep_x0
      let t_i := lineTarget G s₀ ℓ i₀ bg
      have hupd_eq : Function.update x i₀ t_i = Function.update (canonBg s₀ i₀ bg) i₀ t_i := by
        funext k
        by_cases hki : k = i₀
        · subst hki; simp
        · simp only [Function.update_of_ne hki, canonBg, hop_pure k hki]
      have hti_safe : IsSafeProduct G s₀ (Function.update x i₀ t_i) := by
        rw [hupd_eq]; exact (Finset.mem_filter.mp hbg).2.2.2
      have hti_prot : ProtectsPlayer G s₀ (Function.update x i₀ t_i) ℓ i₀ := by
        rw [hupd_eq]
        refine lineSplit_protects hl i₀ (canonBg s₀ i₀ bg)
          ((Finset.mem_filter.mp hbg).2.2.2) fun a ha_pos => ?_
        have hsr : soloRow (Function.update (canonBg s₀ i₀ bg) i₀ t_i) i₀ a =
            soloRow x i₀ a := by
          rw [← hupd_eq]; funext k; unfold soloRow
          by_cases hki : k = i₀
          · subst hki; simp
          · simp [Function.update_of_ne hki]
        have hsh_x : 0 < soloHazard G s₀ x i₀ a := by unfold soloHazard at ha_pos ⊢; rwa [← hsr]
        have h1 := hrec_lt a hsh_x
        have h2 : soloScore G s₀ x i₀ a (ℓ i₀) ≤ soloScore G s₀ x i₀ a (ℓ i₀ - h / 4) :=
          soloScore_anti_z G s₀ x i₀ a (by linarith)
        have hsc_eq : soloScore G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ t_i) i₀ a (ℓ i₀) =
            soloScore G s₀ x i₀ a (ℓ i₀) := by unfold soloScore; rw [hsr]
        change soloScore G s₀ (Function.update (canonBg s₀ i₀ bg) i₀ t_i) i₀ a (ℓ i₀) < 0
        linarith
      refine ⟨φ, t_i, hφ_mono, hti_safe, hti_prot, ?_⟩
      refine (hφ_mono.tendsto_atTop.eventually hev_Mmax).mono fun m hm => ?_
      have heq7 := (root_active_line_target_ineq (hseq (φ m)).2.1 (hseq (φ m)).2.2.1
        (hseq (φ m)).2.2.2 hbg (hφ_act m)).2
      have hnn : 0 ≤ lineLambda G s₀ (δSeq (φ m)) (ySeq (φ m)) i₀ bg *
          ∑ a ∈ lineMenu G s₀ i₀ bg,
            (menuCond G s₀ (ySeq (φ m)) i₀ bg a - t_i.pmf a) ^ 2 :=
        mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [t_i] at heq7 hnn ⊢
      linarith
    · -- Eventually NO active line for player `i₀`:
      push Not at hfreq_act
      have hev_inact : ∀ᶠ n in atTop, ∀ bg ∈ validLines G s₀ ℓ i₀,
          δSeq n ^ 2 ≤ lineDepart G s₀ (ySeq n) i₀ bg :=
        eventually_all_finset' _ hfreq_act
      obtain ⟨t_i, hti_safe, hti_pcond⟩ := exists_line_target hx_safe hl i₀
      have hti_prot : ProtectsPlayer G s₀ (Function.update x i₀ t_i) ℓ i₀ := by
        refine hti_pcond fun a ha_pos => ?_
        have hsr : soloRow (Function.update x i₀ t_i) i₀ a = soloRow x i₀ a := by
          funext k; unfold soloRow
          by_cases hki : k = i₀
          · subst hki; simp
          · simp [Function.update_of_ne hki]
        have hsh_x : 0 < soloHazard G s₀ x i₀ a := by unfold soloHazard at ha_pos ⊢; rwa [← hsr]
        have h1 := hrec_lt a hsh_x
        have h2 := soloScore_anti_z G s₀ x i₀ a (show ℓ i₀ - h / 4 ≤ ℓ i₀ by linarith)
        have hsc_eq : soloScore G s₀ (Function.update x i₀ t_i) i₀ a (ℓ i₀) =
            soloScore G s₀ x i₀ a (ℓ i₀) := by unfold soloScore; rw [hsr]
        linarith
      refine ⟨id, t_i, strictMono_id, hti_safe, hti_prot, ?_⟩
      filter_upwards [hev_inact, hev_Mmax] with n hinact hMm
      have hS_eq : ∀ a, perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀ a =
          prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀ a := fun a => by
        unfold perturbedScore
        have h0 : ∑ bg ∈ validLines G s₀ ℓ i₀,
            singleLineCorr G s₀ ℓ (δSeq n) (ySeq n) i₀ bg a = 0 :=
          Finset.sum_eq_zero fun bg hbg => by
            have hlam0 : lineLambda G s₀ (δSeq n) (ySeq n) i₀ bg = 0 := by
              unfold lineLambda
              have hdiv : 1 ≤ lineDepart G s₀ (ySeq n) i₀ bg / δSeq n ^ 2 :=
                (one_le_div (sq_pos_of_pos (hseq n).2.1)).mpr (hinact bg hbg)
              exact max_eq_right (by linarith)
            unfold singleLineCorr
            by_cases ha_m : a ∈ lineMenu G s₀ i₀ bg <;> simp [ha_m, hlam0]
        rw [h0, add_zero]
      calc t_i.expect (prelimScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀)
          = t_i.expect (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀) :=
            FinDist.expect_congr _ fun a => (hS_eq a).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (perturbedScore G s₀ ℓ (DSeq n) h (δSeq n) (ySeq n) i₀) :=
            t_i.expect_le_const fun a => Finset.le_sup' _ (Finset.mem_univ a)
        _ ≤ -2 * c_e * δSeq n := hMm
  obtain ⟨φ, t_i, hφ_mono, hti_safe, hti_prot, hev_prelim⟩ := hex_sub
  -- `t_i.expect (testScore G s₀ ℓ h x i₀) ≥ 0` because `Function.update x i₀ t_i` protects `i₀`!
  have htest_lim_nn : 0 ≤ t_i.expect (testScore G s₀ ℓ h x i₀) := by
    unfold testScore
    rw [FinDist.expect_add, FinDist.expect_mul_const, finDist_expect_sum]
    refine add_nonneg (mul_nonneg (le_max_right _ _) ?_) (Finset.sum_nonneg fun j _ => ?_)
    · unfold liveTestVal
      rw [finDist_expect_sub, FinDist.expect_const]
      have hl1 := FinDist.expect_productD_update x i₀ t_i ((G.stageGame s₀).payoff i₀)
      change liveMean G s₀ (Function.update x i₀ t_i) i₀ =
        t_i.expect (soloLiveMean G s₀ x i₀) at hl1
      linarith [hti_prot.1]
    · rw [finDist_expect_sum]
      refine Finset.sum_nonneg fun c _ => ?_
      by_cases hji : j = i₀
      · subst hji; simp [swTestWeight, FinDist.expect_const]
      · rw [FinDist.expect_mul_const]
        have hw_nn : 0 ≤ swTestWeight G s₀ ℓ h x i₀ j c := by
          unfold swTestWeight; simp [hji]
        refine mul_nonneg hw_nn ?_
        have hid : t_i.expect (swTestVal G s₀ ℓ h x i₀ j c) =
            (FinDist.productD (soloRow (Function.update x i₀ t_i) j c)).expect
              (fun b => exitReward G s₀ i₀ b - exitProb G s₀ b * (ℓ i₀ - h / 4)) := by
          have h1 := FinDist.expect_productD_update (soloRow x j c) i₀ t_i
            (fun b => exitReward G s₀ i₀ b - exitProb G s₀ b * (ℓ i₀ - h / 4))
          have hcomm : Function.update (soloRow x j c) i₀ t_i =
              soloRow (Function.update x i₀ t_i) j c := by
            unfold soloRow; exact Function.update_comm hji _ _ _
          rw [hcomm] at h1; rw [h1]
          refine FinDist.expect_congr _ fun a => ?_
          unfold swTestVal soloRow; rw [Function.update_comm (Ne.symm hji)]
        rw [hid]
        refine (hti_prot.2 j hji c).trans ((FinDist.productD _).expect_mono fun b => ?_)
        have hz : ℓ i₀ - h / 4 ≤ ℓ i₀ := by linarith
        linarith [mul_le_mul_of_nonneg_left hz (exitProb_nonneg G s₀ b)]
  have htest_tend : Tendsto
      (fun m => t_i.expect (testScore G s₀ ℓ h (ySeq (φ m)) i₀))
      atTop (nhds (t_i.expect (testScore G s₀ ℓ h x i₀))) := by
    have hcont : Continuous fun u : AmbVec A s₀ =>
        t_i.expect (testScore G s₀ ℓ h (rowProj u) i₀) := by
      unfold FinDist.expect
      refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
      have hQ (k : I) (d : A s₀ k) : Continuous fun u : AmbVec A s₀ => (rowProj u k).pmf d :=
        continuous_rowProj_pmf k d
      unfold testScore liveTestWeight liveTestMean liveTestVal swTestWeight swTestMean swTestVal
      have hlw := ((continuous_productD_expect s₀ rowProj hQ
        (fun _ b => (G.stageGame s₀).payoff i₀ b) (fun _ => continuous_const)).sub
        (continuous_const (y := ℓ i₀ - h / 4))).neg.max (continuous_const (y := (0 : ℝ)))
      have hlv := (continuous_productD_expect s₀ _ (continuous_soloRow_pmf s₀ rowProj hQ i₀ a)
        (fun _ b => (G.stageGame s₀).payoff i₀ b) (fun _ => continuous_const)).sub
        (continuous_const (y := ℓ i₀ - h / 4))
      refine (hlw.mul hlv).add (continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun c _ => ?_)
      by_cases hji : j = i₀
      · simp only [hji, ↓reduceIte, zero_mul]; exact continuous_const
      · simp only [hji, ↓reduceIte]
        have hsw_w := (continuous_productD_expect s₀ _ (continuous_soloRow_pmf s₀ rowProj hQ j c)
          (fun _ b => exitReward G s₀ i₀ b - exitProb G s₀ b * (ℓ i₀ - h / 4))
          (fun _ => continuous_const)).neg.max (continuous_const (y := (0 : ℝ)))
        have hsw_v := continuous_productD_expect s₀ _
          (continuous_soloRow_pmf s₀ _ (continuous_soloRow_pmf s₀ rowProj hQ i₀ a) j c)
          (fun _ b => exitReward G s₀ i₀ b - exitProb G s₀ b * (ℓ i₀ - h / 4))
          (fun _ => continuous_const)
        exact hsw_w.mul hsw_v
    have hu_t : Tendsto (fun m => rowToAmb (ySeq (φ m))) atTop (nhds (rowToAmb x)) :=
      tendsto_pi_nhds.mpr fun p => (hy_t p.1 p.2).comp hφ_mono.tendsto_atTop
    simpa only [Function.comp_def, rowProj_rowToAmb] using (hcont.tendsto (rowToAmb x)).comp hu_t
  -- Lower bound on `hazard G s₀ (Function.update (ySeq (φ m)) i₀ t_i) ≥ c_p * δSeq (φ m)`:
  let c_p : ℝ := c_e / M_D
  have hcp_pos : 0 < c_p := div_pos hce_pos hMD_pos
  have hev_haz_ti : ∀ᶠ m in atTop,
      c_p * δSeq (φ m) ≤ hazard G s₀ (Function.update (ySeq (φ m)) i₀ t_i) := by
    have hlt_ce : -c_e < t_i.expect (testScore G s₀ ℓ h x i₀) := by linarith
    filter_upwards [hev_prelim, hφ_mono.tendsto_atTop.eventually hev_chi1,
      htest_tend.eventually (le_mem_nhds hlt_ce)] with m hpre hchi1 htst
    have hpre_split : t_i.expect (prelimScore G s₀ ℓ (DSeq (φ m)) h (δSeq (φ m))
          (ySeq (φ m)) i₀) =
        t_i.expect (fun a => soloScore G s₀ (ySeq (φ m)) i₀ a (DSeq (φ m) i₀)) +
          δSeq (φ m) * t_i.expect (testScore G s₀ ℓ h (ySeq (φ m)) i₀) := by
      unfold prelimScore
      rw [FinDist.expect_add, hchi1, mul_one, FinDist.expect_mul_const]
    have hsc_le : t_i.expect (fun a => soloScore G s₀ (ySeq (φ m)) i₀ a (DSeq (φ m) i₀)) ≤
        -c_e * δSeq (φ m) := by
      have hm1 : -c_e * δSeq (φ m) ≤
          δSeq (φ m) * t_i.expect (testScore G s₀ ℓ h (ySeq (φ m)) i₀) := by
        have := mul_le_mul_of_nonneg_left htst (hseq (φ m)).2.1.le
        linarith
      linarith
    let y'_m := Function.update (ySeq (φ m)) i₀ t_i
    have hsc_exp : t_i.expect (fun a => soloScore G s₀ (ySeq (φ m)) i₀ a (DSeq (φ m) i₀)) =
        expectedExitReward G s₀ y'_m i₀ - hazard G s₀ y'_m * DSeq (φ m) i₀ := by
      have h1 := FinDist.expect_productD_update (ySeq (φ m)) i₀ t_i
        (fun b => exitReward G s₀ i₀ b - exitProb G s₀ b * DSeq (φ m) i₀)
      have hlin : (FinDist.productD y'_m).expect
          (fun b => exitReward G s₀ i₀ b - exitProb G s₀ b * DSeq (φ m) i₀) =
          expectedExitReward G s₀ y'_m i₀ - hazard G s₀ y'_m * DSeq (φ m) i₀ := by
        rw [FinDist.expect_congr _ (fun b =>
          show exitReward G s₀ i₀ b - exitProb G s₀ b * DSeq (φ m) i₀ =
            exitReward G s₀ i₀ b + (-DSeq (φ m) i₀) * exitProb G s₀ b by ring),
          FinDist.expect_add, FinDist.expect_mul_const]
        unfold expectedExitReward hazard; ring
      rw [← hlin, h1]; rfl
    have hge_neg : -(M_D * hazard G s₀ y'_m) ≤
        expectedExitReward G s₀ y'_m i₀ - hazard G s₀ y'_m * DSeq (φ m) i₀ := by
      have ha1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ y'_m i₀)).1
      have ha2 : DSeq (φ m) i₀ ≤ G.payoffBound + 1 := (hseq (φ m)).1.2 i₀
      have hq_nn := hazard_nonneg G s₀ y'_m
      dsimp only [M_D]
      nlinarith
    have hmul_le : c_e * δSeq (φ m) ≤ M_D * hazard G s₀ y'_m := by linarith
    dsimp only [c_p]
    rw [div_mul_eq_mul_div, div_le_iff₀ hMD_pos, mul_comm _ M_D]
    exact hmul_le
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_haz_ti
  -- Build the convexly shifted row `zSeq k` at `m = k + M₀`:
  let mixRow (m : ℕ) : FinDist (A s₀ i₀) :=
    { pmf := fun a => (1 - δSeq (φ m)) * (ySeq (φ m) i₀).pmf a + δSeq (φ m) * t_i.pmf a
      nonneg := fun a => add_nonneg
        (mul_nonneg (by linarith [(hseq (φ m)).2.2.1]) ((ySeq (φ m) i₀).nonneg a))
        (mul_nonneg (hseq (φ m)).2.1.le (t_i.nonneg a))
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (ySeq (φ m) i₀).sum_one, t_i.sum_one]
        ring }
  let zSeq (k : ℕ) : MixedRow A s₀ :=
    Function.update (ySeq (φ (k + M₀))) i₀ (mixRow (k + M₀))
  have hz_tend : ∀ j a, Tendsto (fun k => (zSeq k j).pmf a) atTop (nhds ((x j).pmf a)) := by
    intro j a
    have hy_sh : ∀ k' b, Tendsto (fun k => (ySeq (φ (k + M₀)) k').pmf b)
        atTop (nhds ((x k').pmf b)) :=
      fun k' b => ((hy_t k' b).comp hφ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat M₀)
    have hδ_sh : Tendsto (fun k => δSeq (φ (k + M₀))) atTop (nhds 0) :=
      (hδ_t.comp hφ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat M₀)
    by_cases hji : j = i₀
    · subst hji
      simp only [zSeq, Function.update_self, mixRow]
      have hlim_a : (1 - (0 : ℝ)) * (x j).pmf a + 0 * t_i.pmf a = (x j).pmf a := by ring
      rw [← hlim_a]
      exact ((tendsto_const_nhds.sub hδ_sh).mul (hy_sh j a)).add
        (hδ_sh.mul tendsto_const_nhds)
    · simp only [zSeq, Function.update_of_ne hji]
      exact hy_sh j a
  -- Decomposition of any multilinear expectation under `zSeq k`:
  have hz_expect : ∀ (k : ℕ) (f : JointAction A s₀ → ℝ),
      (FinDist.productD (zSeq k)).expect f =
        (1 - δSeq (φ (k + M₀))) * (FinDist.productD (ySeq (φ (k + M₀)))).expect f +
          δSeq (φ (k + M₀)) *
            (FinDist.productD (Function.update (ySeq (φ (k + M₀))) i₀ t_i)).expect f := by
    intro k f
    let m := k + M₀
    have h1 := FinDist.expect_productD_update (ySeq (φ m)) i₀ (mixRow m) f
    have h2 := FinDist.expect_productD_update (ySeq (φ m)) i₀ (ySeq (φ m) i₀) f
    rw [Function.update_eq_self] at h2
    have h3 := FinDist.expect_productD_update (ySeq (φ m)) i₀ t_i f
    change (FinDist.productD (Function.update (ySeq (φ m)) i₀ (mixRow m))).expect f = _
    rw [h1, h2, h3]
    unfold FinDist.expect
    dsimp only [mixRow]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have hz_haz_ge : ∀ k : ℕ, c_p * δSeq (φ (k + M₀)) ^ 2 ≤ hazard G s₀ (zSeq k) := fun k => by
    unfold hazard
    rw [hz_expect k (exitProb G s₀)]
    have h1_nn : 0 ≤ (1 - δSeq (φ (k + M₀))) * hazard G s₀ (ySeq (φ (k + M₀))) :=
      mul_nonneg (by linarith [(hseq (φ (k + M₀))).2.2.1]) (hazard_nonneg G s₀ _)
    have h2_ge := mul_le_mul_of_nonneg_left (hM₀ (k + M₀) (Nat.le_add_left M₀ k))
      (hseq (φ (k + M₀))).2.1.le
    unfold hazard at h1_nn h2_ge
    nlinarith
  have hz_haz_pos : ∀ k : ℕ, 0 < hazard G s₀ (zSeq k) := fun k =>
    lt_of_lt_of_le (mul_pos hcp_pos (sq_pos_of_pos (hseq (φ (k + M₀))).2.1)) (hz_haz_ge k)
  -- Apply `lemma_limit_regular` to `zSeq` to contradict `hnd`!
  apply hnd
  refine lemma_limit_regular hl hh hsmall gap hW hw hD hx_safe hxv zSeq hz_tend hz_haz_pos
    (fun j hDj ε hε => ?_)
    (fun k a hsh_pos ⟨c₀, hc₀_pos, hfreq_z⟩ => ?_)
  · -- Binding floor `D j = ℓ j - h / 2` (note `j ≠ i₀` by `hDi₀_ne`!):
    have hji₀ : j ≠ i₀ := fun heq => hDi₀_ne (heq ▸ hDj)
    have hsh_tend : Tendsto (fun k : ℕ => φ (k + M₀)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat M₀)
    have hev_err_j := hsh_tend.eventually (hev_fl_err hmany j hDj)
    have hev_q_sh := hsh_tend.eventually hev_q
    have hδ_sh : Tendsto (fun k => δSeq (φ (k + M₀))) atTop (nhds 0) :=
      hδ_t.comp hsh_tend
    have ho1_t : Tendsto
        (fun k => M_D * C_r * δSeq (φ (k + M₀)) ^ 2 +
          Real.sqrt C_r * Real.sqrt (δSeq (φ (k + M₀))))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun k => M_D * C_r * δSeq (φ (k + M₀)) ^ 2) atTop (nhds 0) := by
        simpa using (hδ_sh.pow 2).const_mul (M_D * C_r)
      have h2 : Tendsto (fun k => Real.sqrt C_r * Real.sqrt (δSeq (φ (k + M₀))))
          atTop (nhds 0) := by
        have hs : Tendsto (fun k => Real.sqrt (δSeq (φ (k + M₀)))) atTop (nhds 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hδ_sh
        simpa using hs.const_mul (Real.sqrt C_r)
      simpa using h1.add h2
    filter_upwards [hev_err_j, hev_q_sh,
      ho1_t.eventually (ge_mem_nhds (mul_pos hε hcp_pos))] with k herr_k hq_k ho_k
    let m := φ (k + M₀)
    let f_fl (b : JointAction A s₀) : ℝ :=
      exitReward G s₀ j b - exitProb G s₀ b * (ℓ j - h / 2)
    have hlin_fl : ∀ w : MixedRow A s₀,
        (FinDist.productD w).expect f_fl =
          expectedExitReward G s₀ w j - (ℓ j - h / 2) * hazard G s₀ w := fun w => by
      dsimp only [f_fl]
      rw [FinDist.expect_congr _ (fun b =>
        show exitReward G s₀ j b - exitProb G s₀ b * (ℓ j - h / 2) =
          exitReward G s₀ j b + (-(ℓ j - h / 2)) * exitProb G s₀ b by ring),
        FinDist.expect_add, FinDist.expect_mul_const]
      unfold expectedExitReward hazard; ring
    have hexp_z := hz_expect k f_fl
    rw [hlin_fl, hlin_fl, hlin_fl] at hexp_z
    -- Piece 1: `|(1 - δ_m) * (expectedExitReward (ySeq m) j - (ℓ j - h / 2) * hazard (ySeq m))|`
    -- `≤ M_D * C_r * δ_m ^ 4`:
    have hp1_ge : -(M_D * C_r * δSeq m ^ 4) ≤
        (1 - δSeq m) * (expectedExitReward G s₀ (ySeq m) j -
          (ℓ j - h / 2) * hazard G s₀ (ySeq m)) := by
      have ha1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (ySeq m) j)).1
      have ha2 : |ℓ j - h / 2| ≤ G.payoffBound + 1 := by
        have hℓj := (hl j).1; rw [abs_le] at hℓj ⊢; exact ⟨by linarith, by linarith⟩
      have hfl_le : ℓ j - h / 2 ≤ G.payoffBound + 1 := (abs_le.mp ha2).2
      have hq_nn := hazard_nonneg G s₀ (ySeq m)
      have hdiff_ge : -(M_D * hazard G s₀ (ySeq m)) ≤
          expectedExitReward G s₀ (ySeq m) j - (ℓ j - h / 2) * hazard G s₀ (ySeq m) := by
        dsimp only [M_D]; nlinarith
      have h1_sub_nn : 0 ≤ 1 - δSeq m := by linarith [(hseq m).2.2.1]
      have h1_sub_le1 : 1 - δSeq m ≤ 1 := by linarith [(hseq m).2.1]
      calc -(M_D * C_r * δSeq m ^ 4)
          ≤ -(1 * (M_D * hazard G s₀ (ySeq m))) := by
            have := mul_le_mul_of_nonneg_left hq_k hMD_pos.le
            linarith
        _ ≤ -((1 - δSeq m) * (M_D * hazard G s₀ (ySeq m))) := by
            have := mul_le_mul_of_nonneg_right h1_sub_le1 (mul_nonneg hMD_pos.le hq_nn)
            linarith
        _ ≤ (1 - δSeq m) * (expectedExitReward G s₀ (ySeq m) j -
              (ℓ j - h / 2) * hazard G s₀ (ySeq m)) := by
            have := mul_le_mul_of_nonneg_left hdiff_ge h1_sub_nn
            linarith
    -- Piece 2: `expectedExitReward y'_m j - (ℓ j - h / 2) * hazard y'_m ≥ -√(C_r * δ_m ^ 3)`:
    let y'_m := Function.update (ySeq m) i₀ t_i
    have hp2_ge : -(Real.sqrt C_r * δSeq m ^ 2 * Real.sqrt (δSeq m)) ≤
        δSeq m * (expectedExitReward G s₀ y'_m j - (ℓ j - h / 2) * hazard G s₀ y'_m) := by
      have hshift_z : (FinDist.productD y'_m).expect
          (fun b => exitReward G s₀ j b - exitProb G s₀ b * (ℓ j - h / 4)) ≤
          expectedExitReward G s₀ y'_m j - (ℓ j - h / 2) * hazard G s₀ y'_m := by
        rw [← hlin_fl y'_m]
        refine (FinDist.productD y'_m).expect_mono fun b => ?_
        dsimp only [f_fl]
        have hz_le : ℓ j - h / 2 ≤ ℓ j - h / 4 := by linarith
        linarith [mul_le_mul_of_nonneg_left hz_le (exitProb_nonneg G s₀ b)]
      have hsw_exp : (FinDist.productD y'_m).expect
          (fun b => exitReward G s₀ j b - exitProb G s₀ b * (ℓ j - h / 4)) =
          t_i.expect (fun a => swTestMean G s₀ ℓ h (ySeq m) j i₀ a) := by
        dsimp only [y'_m]
        rw [FinDist.expect_productD_update]
        rfl
      have hper_a : ∀ a : A s₀ i₀,
          -Real.sqrt (errSq G s₀ ℓ h (ySeq m) j) ≤ swTestMean G s₀ ℓ h (ySeq m) j i₀ a := by
        intro a
        have hw_le : swTestWeight G s₀ ℓ h (ySeq m) j i₀ a ≤
            Real.sqrt (errSq G s₀ ℓ h (ySeq m) j) := by
          have hw_nn : 0 ≤ swTestWeight G s₀ ℓ h (ySeq m) j i₀ a := by
            unfold swTestWeight; simp [hji₀.symm]
          rw [← Real.sqrt_sq hw_nn]
          refine Real.sqrt_le_sqrt ?_
          unfold errSq
          have h1 : swTestWeight G s₀ ℓ h (ySeq m) j i₀ a ^ 2 ≤
              ∑ b : A s₀ i₀, swTestWeight G s₀ ℓ h (ySeq m) j i₀ b ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          have h2 : (∑ b : A s₀ i₀, swTestWeight G s₀ ℓ h (ySeq m) j i₀ b ^ 2) ≤
              ∑ k' : I, ∑ b : A s₀ k', swTestWeight G s₀ ℓ h (ySeq m) j k' b ^ 2 :=
            Finset.single_le_sum
              (f := fun k' => ∑ b : A s₀ k', swTestWeight G s₀ ℓ h (ySeq m) j k' b ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
          linarith [sq_nonneg (liveTestWeight G s₀ ℓ h (ySeq m) j)]
        unfold swTestWeight at hw_le
        simp only [hji₀.symm, ↓reduceIte] at hw_le
        have := (le_max_left _ 0).trans hw_le
        linarith
      have hsqrt_le : Real.sqrt (errSq G s₀ ℓ h (ySeq m) j) ≤
          Real.sqrt C_r * δSeq m * Real.sqrt (δSeq m) := by
        have h1 : Real.sqrt (errSq G s₀ ℓ h (ySeq m) j) ≤ Real.sqrt (C_r * δSeq m ^ 3) :=
          Real.sqrt_le_sqrt herr_k
        have hrw : C_r * δSeq m ^ 3 = C_r * (δSeq m ^ 2 * δSeq m) := by ring
        rw [hrw, Real.sqrt_mul hCr_pos.le, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (hseq m).2.1.le] at h1
        linarith
      have hexp_ge : -(Real.sqrt C_r * δSeq m * Real.sqrt (δSeq m)) ≤
          t_i.expect (fun a => swTestMean G s₀ ℓ h (ySeq m) j i₀ a) := by
        rw [← t_i.expect_const (-(Real.sqrt C_r * δSeq m * Real.sqrt (δSeq m)))]
        exact t_i.expect_mono fun a => (neg_le_neg hsqrt_le).trans (hper_a a)
      have htot_ge : -(Real.sqrt C_r * δSeq m * Real.sqrt (δSeq m)) ≤
          expectedExitReward G s₀ y'_m j - (ℓ j - h / 2) * hazard G s₀ y'_m := by
        linarith [hshift_z, hsw_exp, hexp_ge]
      have hm := mul_le_mul_of_nonneg_left htot_ge (hseq m).2.1.le
      linarith
    -- Combine Pieces 1 & 2 against `ε * hazard G s₀ (zSeq k) ≥ ε * c_p * δSeq m ^ 2`:
    have herr_sum_le : M_D * C_r * δSeq m ^ 4 + Real.sqrt C_r * δSeq m ^ 2 * Real.sqrt (δSeq m) ≤
        ε * hazard G s₀ (zSeq k) := by
      calc M_D * C_r * δSeq m ^ 4 + Real.sqrt C_r * δSeq m ^ 2 * Real.sqrt (δSeq m)
          = (M_D * C_r * δSeq m ^ 2 + Real.sqrt C_r * Real.sqrt (δSeq m)) * δSeq m ^ 2 := by ring
        _ ≤ (ε * c_p) * δSeq m ^ 2 := mul_le_mul_of_nonneg_right ho_k (sq_nonneg _)
        _ = ε * (c_p * δSeq m ^ 2) := by ring
        _ ≤ ε * hazard G s₀ (zSeq k) := mul_le_mul_of_nonneg_left (hz_haz_ge k) hε.le
    dsimp only [m, y'_m] at hexp_z hp1_ge hp2_ge herr_sum_le
    linarith
  · -- Owner tie on `zSeq`: `0 < (zSeq k' k).pmf a` implies `0 < (ySeq (φ (k' + M₀)) k).pmf a`!
    refine howner_tie k a hsh_pos ?_
    rw [Filter.frequently_atTop] at hfreq_z ⊢
    intro N₀
    obtain ⟨k', hk'_ge, hk'_le⟩ := hfreq_z N₀
    have hz_pos : 0 < (zSeq k' k).pmf a := by
      by_contra! hnp
      have h0 : (zSeq k' k).pmf a = 0 := le_antisymm hnp ((zSeq k' k).nonneg a)
      rw [h0] at hk'_le
      exact not_lt_of_ge hk'_le (mul_pos hc₀_pos (hz_haz_pos k'))
    have hy_pos : 0 < (ySeq (φ (k' + M₀)) k).pmf a := by
      by_cases hki : k = i₀
      · subst hki
        simp only [zSeq, Function.update_self, mixRow] at hz_pos
        -- Since `0 < soloHazard G s₀ x k a` and `Function.update x k t_i` is safe, `t_i.pmf a = 0`!
        have hti0 : t_i.pmf a = 0 := by
          by_contra! hne0
          have hp : 0 < (Function.update x k t_i k).pmf a := by
            simpa using lt_of_le_of_ne (t_i.nonneg a) hne0.symm
          have hsh0 := soloHazard_eq_zero_of_isSafeProduct_of_pos hti_safe hp
          have hsr : soloRow (Function.update x k t_i) k a = soloRow x k a := by
            funext k''; unfold soloRow
            by_cases hk'' : k'' = k
            · subst hk''; simp
            · simp [Function.update_of_ne hk'']
          unfold soloHazard at hsh0 hsh_pos
          rw [hsr] at hsh0
          exact hsh_pos.ne' hsh0
        rw [hti0, mul_zero, add_zero] at hz_pos
        have h1_pos : 0 < 1 - δSeq (φ (k' + M₀)) := by
          linarith [(hseq (φ (k' + M₀))).2.2.1]
        exact pos_of_mul_pos_right hz_pos h1_pos.le
      · simpa only [zSeq, Function.update_of_ne hki] using hz_pos
    exact ⟨φ (k' + M₀),
      le_trans hk'_ge (le_trans (Nat.le_add_right k' M₀) (hφ_mono.id_le (k' + M₀))), hy_pos⟩

/-- **Cardozo Section 7.2 (`safe_inLimitingGraph_mem_strictLabels`):**
At any nonregular `D ∈ priceBox G ℓ h` (`¬ PriceDescentAt`), under the standing hypothesis
`hsingle`, every safe `x` in the limiting graph `Γ_D` belongs to
`strictLabels G s₀ (safeLabels G s₀ ℓ) D`. -/
theorem safe_inLimitingGraph_mem_strictLabels
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h)
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j)
    (hD : D ∈ priceBox G ℓ h)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) D)
    {x : MixedRow A s₀} (hlim : InLimitingGraph G s₀ ℓ h D x)
    (hx_safe : IsSafeProduct G s₀ x) :
    x ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D := by
  classical
  have hw1 : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by
      have := G.payoffBound_nonneg; positivity
    linarith
  obtain ⟨_, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ := hlim
  have hxv := (safe_limit_soloScore_le_and_owner_tie hl hh hsmall hseq hD_t hδ_t hy_t hx_safe).1
  have hnot_many : ¬ IsInMany G s₀ x := fun hmany => by
    have hprot := safe_inLimitingGraph_protected_of_many hl hh hsmall gap hW hw1 hD hnd
      ⟨hD, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ hx_safe hmany
    exact hnd (multiController_regular hl hh hsmall gap hW hw4 hsingle hprot hmany hD hxv)
  have hx_mem : x ∈ safeLabels G s₀ ℓ :=
    safe_inLimitingGraph_mem_safeLabels_of_not_many hl hh hsmall gap hW hw1 hD hnd
      ⟨hD, DSeq, δSeq, ySeq, hseq, hD_t, hδ_t, hy_t⟩ hx_safe hnot_many
  have hprot := safeLabels_protected hl hx_mem hh
  have hstrict : ∀ i, bestSoloReceiptLt G s₀ x i (D i) := by
    by_contra hnot_st
    exact hnd (wall_descent_and_uniform_decrease hl hh hsmall gap hW hw1 hD hprot hxv hnot_st).1
  unfold strictLabels
  exact Finset.mem_filter.mpr ⟨hx_mem, hstrict⟩

end SafeRepCharacterization

/-! ## 3. Cardozo Section 7.3: Isolator Balls & Local Degree One (Proposition 2) -/

section LocalDegreeOne

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Open `L^∞` isolator ball `(rowToAmb x - r, rowToAmb x + r)^J` in `AmbVec A s₀`. -/
def ambBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) : Set (AmbVec A s₀) :=
  Set.univ.pi fun p => Set.Ioo (rowToAmb x p - r) (rowToAmb x p + r)

/-- Closed `L^∞` isolator ball `[rowToAmb x - r, rowToAmb x + r]^J` in `AmbVec A s₀`. -/
def ambClosedBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) : Set (AmbVec A s₀) :=
  Set.univ.pi fun p => Set.Icc (rowToAmb x p - r) (rowToAmb x p + r)

lemma isOpen_ambBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) :
    IsOpen (ambBall x r) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma isClosed_ambClosedBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) :
    IsClosed (ambClosedBall x r) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

lemma isBounded_ambBall {s₀ : S} (x : MixedRow A s₀) (r : ℝ) :
    Bornology.IsBounded (ambBall x r) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : AmbVec A s₀) |>.mpr
    ⟨2 + |r|, fun u hu => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  obtain ⟨h1, h2⟩ := hu p trivial
  have hx := rowToAmb_mem_Icc x p
  have hr_abs := le_abs_self r
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma mem_ambBall_self {s₀ : S} (x : MixedRow A s₀) {r : ℝ} (hr : 0 < r) :
    rowToAmb x ∈ ambBall x r :=
  fun p _ => ⟨by linarith, by linarith⟩

lemma ambClosedBall_subset_bigBox {s₀ : S} (x : MixedRow A s₀) {r : ℝ} (hr : r ≤ 1 / 4) :
    ambClosedBall x r ⊆ finiteBigOpenBox (AmbIdx A s₀) := by
  intro u hu p _
  obtain ⟨h1, h2⟩ := hu p trivial
  have hx := rowToAmb_mem_Icc x p
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma frontier_ambBall_subset {s₀ : S} (x : MixedRow A s₀) (r : ℝ) :
    frontier (ambBall x r) ⊆ ambClosedBall x r \ ambBall x r := by
  have hsub : ambBall x r ⊆ ambClosedBall x r :=
    fun u hu p _ => ⟨(hu p trivial).1.le, (hu p trivial).2.le⟩
  have hcl : closure (ambBall x r) ⊆ ambClosedBall x r :=
    (isClosed_ambClosedBall x r).closure_subset_iff.mpr hsub
  rw [frontier_eq_closure_inter_closure,
    (isOpen_ambBall x r).isClosed_compl.closure_eq]
  exact fun u ⟨hu1, hu2⟩ => ⟨hcl hu1, hu2⟩

/-- Uniform `L^∞` separation radius `≤ 1 / 4` making `ambClosedBall x r` pairwise disjoint
across distinct `x ∈ safeLabels G s₀ ℓ`. -/
def safeSepRadius (G : Game A) (s₀ : S) (ℓ : I → ℝ) : ℝ := by
  classical
  let pairs := ((safeLabels G s₀ ℓ) ×ˢ (safeLabels G s₀ ℓ)).filter fun q => q.1 ≠ q.2
  let N_amb : ℝ := (Fintype.card (AmbIdx A s₀) : ℝ) + 1
  exact if hne : pairs.Nonempty then
    min (1 / 4)
      ((pairs.inf' hne fun q =>
        ∑ p : AmbIdx A s₀, |rowToAmb q.1 p - rowToAmb q.2 p|) / (3 * N_amb))
  else 1 / 4

lemma safeSepRadius_pos_and_le (G : Game A) (s₀ : S) (ℓ : I → ℝ) :
    0 < safeSepRadius G s₀ ℓ ∧ safeSepRadius G s₀ ℓ ≤ 1 / 4 := by
  classical
  unfold safeSepRadius
  dsimp only
  split_ifs with hne
  · refine ⟨lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff _).mpr fun q hq => ?_)
      (by positivity)), min_le_left _ _⟩
    have hne_q : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    have hne_amb : rowToAmb q.1 ≠ rowToAmb q.2 := fun h => hne_q (rowToAmb_injective h)
    obtain ⟨p, hp⟩ : ∃ p : AmbIdx A s₀, rowToAmb q.1 p ≠ rowToAmb q.2 p := by
      by_contra! hall
      exact hne_amb (funext hall)
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hp))
      (Finset.single_le_sum (fun p' _ => abs_nonneg (rowToAmb q.1 p' - rowToAmb q.2 p'))
        (Finset.mem_univ p))
  · exact ⟨by norm_num, le_rfl⟩

lemma disjoint_ambClosedBall_of_ne {G : Game A} {s₀ : S} {ℓ : I → ℝ}
    {x₁ x₂ : MixedRow A s₀} (hx₁ : x₁ ∈ safeLabels G s₀ ℓ) (hx₂ : x₂ ∈ safeLabels G s₀ ℓ)
    (hne : x₁ ≠ x₂) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ safeSepRadius G s₀ ℓ)
    (hr₂ : r₂ ≤ safeSepRadius G s₀ ℓ) :
    Disjoint (ambClosedBall x₁ r₁) (ambClosedBall x₂ r₂) := by
  classical
  rw [Set.disjoint_left]
  intro u hu1 hu2
  let pairs := ((safeLabels G s₀ ℓ) ×ˢ (safeLabels G s₀ ℓ)).filter fun q => q.1 ≠ q.2
  let N_amb : ℝ := (Fintype.card (AmbIdx A s₀) : ℝ) + 1
  have hN_pos : 0 < N_amb := by dsimp [N_amb]; positivity
  have hmem : (x₁, x₂) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, hne⟩
  have hne_p : pairs.Nonempty := ⟨(x₁, x₂), hmem⟩
  have hsep_le : 3 * N_amb * safeSepRadius G s₀ ℓ ≤
      ∑ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p| := by
    have h1 : safeSepRadius G s₀ ℓ ≤
        (∑ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p|) / (3 * N_amb) := by
      unfold safeSepRadius
      dsimp only
      split_ifs with hne'
      · refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact Finset.inf'_le
          (fun q : MixedRow A s₀ × MixedRow A s₀ =>
            ∑ p : AmbIdx A s₀, |rowToAmb q.1 p - rowToAmb q.2 p|) hmem
      · exact absurd hne_p hne'
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hsum_pos : 0 < ∑ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p| :=
    lt_of_lt_of_le (mul_pos (by positivity) (safeSepRadius_pos_and_le G s₀ ℓ).1) hsep_le
  have hper_p : ∀ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p| ≤
      2 * safeSepRadius G s₀ ℓ := fun p => by
    have hu_p1 := hu1 p trivial
    have hu_p2 := hu2 p trivial
    have habs1 : |u p - rowToAmb x₁ p| ≤ r₁ :=
      abs_le.mpr ⟨by linarith [hu_p1.1], by linarith [hu_p1.2]⟩
    have habs2 : |u p - rowToAmb x₂ p| ≤ r₂ :=
      abs_le.mpr ⟨by linarith [hu_p2.1], by linarith [hu_p2.2]⟩
    have htri : |rowToAmb x₁ p - rowToAmb x₂ p| ≤
        |u p - rowToAmb x₁ p| + |u p - rowToAmb x₂ p| := by
      have hid : rowToAmb x₁ p - rowToAmb x₂ p =
          -(u p - rowToAmb x₁ p) + (u p - rowToAmb x₂ p) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have hsum_ub : ∑ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p| ≤
      2 * N_amb * safeSepRadius G s₀ ℓ := by
    calc ∑ p : AmbIdx A s₀, |rowToAmb x₁ p - rowToAmb x₂ p|
        ≤ ∑ _p : AmbIdx A s₀, (2 * safeSepRadius G s₀ ℓ) :=
          Finset.sum_le_sum fun p _ => hper_p p
      _ = (Fintype.card (AmbIdx A s₀) : ℝ) * (2 * safeSepRadius G s₀ ℓ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N_amb * (2 * safeSepRadius G s₀ ℓ) :=
          mul_le_mul_of_nonneg_right (by dsimp [N_amb]; linarith)
            (by linarith [(safeSepRadius_pos_and_le G s₀ ℓ).1])
      _ = 2 * N_amb * safeSepRadius G s₀ ℓ := by ring
  nlinarith [(safeSepRadius_pos_and_le G s₀ ℓ).1]

/-- Target linear score at `s = 1` in Cardozo §7.3 homotopy:
`(x* i).pmf a - (y i).pmf a - (if 0 < soloHazard G s₀ x* i a then 2 else 0)`. -/
def isolatorTargetScore (G : Game A) (s₀ : S) (xStar y : MixedRow A s₀)
    (i : I) (a : A s₀ i) : ℝ :=
  (xStar i).pmf a - (y i).pmf a - (if 0 < soloHazard G s₀ xStar i a then 2 else 0)

/-- Score homotopy `H_sc s` interpolating `perturbedScore` (`s = 0`) and `isolatorTargetScore`
(`s = 1`). -/
def isolatorHomotopyScore (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ s : ℝ)
    (xStar y : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  (1 - s) * perturbedScore G s₀ ℓ D' h δ y i a +
    s * isolatorTargetScore G s₀ xStar y i a

/-- Ambient homotopy map `u - Q(Q u + H_sc s (Q u))` on `[0, 1] × AmbVec A s₀`. -/
def isolatorHomotopyMap (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (xStar : MixedRow A s₀) (su : ℝ × AmbVec A s₀) : AmbVec A s₀ :=
  su.2 - rowToAmb (fun i =>
    simplexProj (fun a => (rowProj su.2 i).pmf a +
      isolatorHomotopyScore G s₀ ℓ D' h δ su.1 xStar (rowProj su.2) i a))

lemma isolatorHomotopyMap_zero (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (xStar : MixedRow A s₀) (u : AmbVec A s₀) :
    isolatorHomotopyMap G s₀ ℓ D' h δ xStar (0, u) = perturbedMap G s₀ ℓ D' h δ u := by
  unfold isolatorHomotopyMap perturbedMap isolatorHomotopyScore
  simp

lemma isolatorHomotopyMap_one {G : Game A} {s₀ : S} (ℓ D' : I → ℝ) (h δ : ℝ)
    {xStar : MixedRow A s₀} (hx_safe : IsSafeProduct G s₀ xStar) (u : AmbVec A s₀) :
    isolatorHomotopyMap G s₀ ℓ D' h δ xStar (1, u) = u - rowToAmb xStar := by
  unfold isolatorHomotopyMap isolatorHomotopyScore isolatorTargetScore
  congr 1
  congr 1
  funext i
  have hfn : (fun a : A s₀ i => (rowProj u i).pmf a +
      ((1 - 1) * perturbedScore G s₀ ℓ D' h δ (rowProj u) i a +
        1 * ((xStar i).pmf a - (rowProj u i).pmf a -
          if 0 < soloHazard G s₀ xStar i a then 2 else 0))) =
      fun a => (xStar i).pmf a - (if 0 < soloHazard G s₀ xStar i a then 2 else 0) := by
    funext a; ring
  rw [hfn]
  refine simplexProj_sub_exterior (xStar i) _
    (fun a => by split_ifs <;> norm_num) (fun a ha_pos => ?_)
  have hsh0 := soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe ha_pos
  simp [hsh0]

/-- **Cardozo Section 7.3, Proposition 2 (`strictLabel_isolator_degree_one`):**
For any `x* ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D` (at any `D : I → ℝ`), and any prescribed
radius cap `r_cap ∈ (0, safeSepRadius G s₀ ℓ]`, there exist an isolator radius
`r_* ∈ (0, r_cap]`, an open neighborhood `U_D` of `D`, and `δ_* ∈ (0, 1 / 2)` such that for all
`D' ∈ U_D` and `0 < δ < δ_*`:
1. `x* ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D'`,
2. The unique zero of `perturbedMap G s₀ ℓ D' h δ` in `ambClosedBall x* r_*` is `rowToAmb x*`
   (in particular `perturbedMap G s₀ ℓ D' h δ u ≠ 0` for all `u ∈ frontier (ambBall x* r_*)`),
3. `finiteOpenDeg (ambBall x* r_*) _ (perturbedMap G s₀ ℓ D' h δ) = 1`. -/
theorem strictLabel_isolator_degree_one
    {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h r_cap : ℝ} {xStar : MixedRow A s₀}
    (hxStar : xStar ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D)
    (hrcap_pos : 0 < r_cap) (hrcap_le : r_cap ≤ safeSepRadius G s₀ ℓ) :
    ∃ (rStar : ℝ) (U_D : Set (I → ℝ)) (δStar : ℝ),
      0 < rStar ∧ rStar ≤ r_cap ∧
      IsOpen U_D ∧ D ∈ U_D ∧
      0 < δStar ∧ δStar < 1 / 2 ∧
      ∀ D' ∈ U_D,
        xStar ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D' ∧
        ∀ δ : ℝ, 0 < δ → δ < δStar →
          (∀ u ∈ ambClosedBall xStar rStar,
            perturbedMap G s₀ ℓ D' h δ u = 0 ↔ u = rowToAmb xStar) ∧
          (∀ u ∈ frontier (ambBall xStar rStar), perturbedMap G s₀ ℓ D' h δ u ≠ 0) ∧
          finiteOpenDeg (ambBall xStar rStar) (isBounded_ambBall xStar rStar)
            (perturbedMap G s₀ ℓ D' h δ) = 1 := by
  classical
  unfold strictLabels at hxStar
  obtain ⟨hx_safe_lbl, hx_strict⟩ := Finset.mem_filter.mp hxStar
  obtain ⟨hx_safe, hx_cases⟩ := mem_safeLabels_cases hx_safe_lbl
  let uStar : AmbVec A s₀ := rowToAmb xStar
  -- Set of exterior action pairs `⟨i, a⟩` with `0 < soloHazard G s₀ xStar i a`:
  let extPairs : Finset (AmbIdx A s₀) :=
    Finset.univ.filter fun p => 0 < soloHazard G s₀ xStar p.1 p.2
  -- Minimum strict exterior margin `c_ext > 0` at `D`:
  let c_ext : ℝ :=
    if hne : extPairs.Nonempty then
      min 1 ((extPairs.inf' hne fun p => -soloScore G s₀ xStar p.1 p.2 (D p.1)) / 2)
    else 1
  have hcext_pos : 0 < c_ext := by
    dsimp only [c_ext]
    split_ifs with hne
    · refine lt_min zero_lt_one (div_pos ((Finset.lt_inf'_iff _).mpr fun p hp => ?_) (by norm_num))
      have hsh := (Finset.mem_filter.mp hp).2
      have hlt := hx_strict p.1 p.2 hsh
      linarith
    · exact zero_lt_one
  have hcext_le1 : c_ext ≤ 1 := by
    dsimp only [c_ext]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  -- Choose a supported reference action `refAct i` for each player `i` (`0 < (xStar i).pmf`):
  have hex_ref : ∀ i : I, ∃ a₀ : A s₀ i, 0 < (xStar i).pmf a₀ := fun i => by
    by_contra! hall
    have h0 := Finset.sum_nonpos (s := Finset.univ) fun a _ => hall a
    rw [(xStar i).sum_one] at h0
    linarith
  let refAct (i : I) : A s₀ i := (hex_ref i).choose
  have href_pos : ∀ i : I, 0 < (xStar i).pmf (refAct i) := fun i => (hex_ref i).choose_spec
  have href_sh0 : ∀ i : I, soloHazard G s₀ xStar i (refAct i) = 0 :=
    fun i => soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe (href_pos i)
  have href_sc0 : ∀ i : I, soloScore G s₀ xStar i (refAct i) (D i) = 0 := fun i => by
    have hrew0 : soloExitReward G s₀ xStar i (refAct i) = 0 :=
      expectedExitReward_eq_zero_of_isSafeProduct (href_sh0 i) i
    rw [soloScore_eq_sub, hrew0, href_sh0 i]
    ring
  -- Build open neighborhoods in `AmbVec A s₀` around `uStar` and in `I → ℝ` around `D`!
  have hQ_cont : ∀ i a, Continuous fun u : AmbVec A s₀ => (rowProj u i).pmf a :=
    fun i a => continuous_rowProj_pmf i a
  -- 1. Cutoff `2 * chiScale ≤ manyPenalty (rowProj u)`:
  have hmp_open : ∃ U₁ : Set (AmbVec A s₀), IsOpen U₁ ∧ uStar ∈ U₁ ∧
      ∀ u ∈ U₁, 2 * chiScale G s₀ ℓ ≤ manyPenalty G s₀ (rowProj u) := by
    have hcont : Continuous fun u : AmbVec A s₀ => manyPenalty G s₀ (rowProj u) := by
      unfold manyPenalty
      split_ifs with hne
      · refine Continuous.finset_inf'_apply _ fun t _ => ?_
        unfold tupleHazardSum
        have hhaz := continuous_productD_expect s₀ rowProj hQ_cont
          (fun _ => exitProb G s₀) (fun _ => continuous_const)
        have hsh (k : I) (d : A s₀ k) := continuous_productD_expect s₀ _
          (continuous_soloRow_pmf s₀ rowProj hQ_cont k d)
          (fun _ => exitProb G s₀) (fun _ => continuous_const)
        exact (((hhaz.add (hsh _ _)).add (hsh _ _)).add (hsh _ _)).add (hsh _ _)
      · exact continuous_const
    let V := {u : AmbVec A s₀ | 5 / 2 * chiScale G s₀ ℓ < manyPenalty G s₀ (rowProj u)}
    have hVo : IsOpen V := isOpen_lt continuous_const hcont
    have huV : uStar ∈ V := by
      change 5 / 2 * chiScale G s₀ ℓ < manyPenalty G s₀ (rowProj (rowToAmb xStar))
      rw [rowProj_rowToAmb]
      have hge3 := manyPenalty_ge_three_chiScale_of_mem_safeLabels G s₀ ℓ hx_safe_lbl
      have hcs := chiScale_pos G s₀ ℓ
      linarith
    exact ⟨V, hVo, huV, fun u hu => by
      have hcs := chiScale_pos G s₀ ℓ
      change 5 / 2 * chiScale G s₀ ℓ < manyPenalty G s₀ (rowProj u) at hu
      linarith⟩
  -- 2. Inactive lines: all `(i, bg')` with `0 < lineDepart G s₀ xStar i bg'` stay `≥ δ_*^2`:
  let posLines : Finset (Σ i : I, JointAction A s₀) :=
    (Finset.univ.sigma fun i => validLines G s₀ ℓ i).filter
      fun p => 0 < lineDepart G s₀ xStar p.1 p.2
  let depMin : ℝ :=
    if hne : posLines.Nonempty then
      (posLines.inf' hne fun p => lineDepart G s₀ xStar p.1 p.2) / 2
    else 1 / 8
  have hdepMin_pos : 0 < depMin := by
    dsimp only [depMin]
    split_ifs with hne
    · refine div_pos ((Finset.lt_inf'_iff _).mpr fun p hp => (Finset.mem_filter.mp hp).2)
        (by norm_num)
    · norm_num
  have hdep_open : ∃ U₂ : Set (AmbVec A s₀), IsOpen U₂ ∧ uStar ∈ U₂ ∧
      ∀ u ∈ U₂, ∀ p ∈ posLines, depMin ≤ lineDepart G s₀ (rowProj u) p.1 p.2 := by
    have hper : ∀ p ∈ posLines, ∃ W : Set (AmbVec A s₀), IsOpen W ∧ uStar ∈ W ∧
        ∀ u ∈ W, depMin ≤ lineDepart G s₀ (rowProj u) p.1 p.2 := fun p hp => by
      have hcont : Continuous fun u : AmbVec A s₀ => lineDepart G s₀ (rowProj u) p.1 p.2 := by
        unfold lineDepart menuMass
        exact (continuous_const.sub (continuous_finsetSum _ fun a _ => hQ_cont p.1 a)).add
          (continuous_finsetSum _ fun j _ => continuous_const.sub (hQ_cont j (p.2 j)))
      let W := {u : AmbVec A s₀ |
        3 / 4 * lineDepart G s₀ xStar p.1 p.2 < lineDepart G s₀ (rowProj u) p.1 p.2}
      have hWo : IsOpen W := isOpen_lt continuous_const hcont
      have huW : uStar ∈ W := by
        change 3 / 4 * lineDepart G s₀ xStar p.1 p.2 <
          lineDepart G s₀ (rowProj (rowToAmb xStar)) p.1 p.2
        rw [rowProj_rowToAmb]
        have := (Finset.mem_filter.mp hp).2; linarith
      refine ⟨W, hWo, huW, fun u hu => ?_⟩
      change 3 / 4 * lineDepart G s₀ xStar p.1 p.2 <
        lineDepart G s₀ (rowProj u) p.1 p.2 at hu
      have hne : posLines.Nonempty := ⟨p, hp⟩
      have h1 : depMin ≤ lineDepart G s₀ xStar p.1 p.2 / 2 := by
        dsimp only [depMin]; simp only [hne, ↓reduceDIte]
        exact div_le_div_of_nonneg_right
          (Finset.inf'_le (fun q : Σ i : I, JointAction A s₀ => lineDepart G s₀ xStar q.1 q.2) hp)
          (by norm_num)
      linarith
    let W_of (p : Σ i : I, JointAction A s₀) : Set (AmbVec A s₀) :=
      if hp : p ∈ posLines then (hper p hp).choose else Set.univ
    refine ⟨⋂ p ∈ posLines, W_of p,
      isOpen_biInter_finset fun p hp => by dsimp only [W_of]; simp [hp, (hper p hp).choose_spec.1],
      Set.mem_iInter₂.mpr fun p hp => by dsimp only [W_of]; simp [hp, (hper p hp).choose_spec.2.1],
      fun u hu p hp => by
        have hmem := Set.mem_iInter₂.mp hu p hp
        dsimp only [W_of] at hmem; simp only [hp, ↓reduceDIte] at hmem
        exact (hper p hp).choose_spec.2.2 u hmem⟩
  -- 3. Exterior score bound `soloScore (rowProj u) i a (D' i) ≤ -c_ext` on `extPairs`,
  --    strictness `xStar ∈ strictLabels ... D'`, and `|soloScore ... (refAct i)| < c_ext / 6`:
  have hsc_open : ∃ (U₃ : Set (AmbVec A s₀)) (U_D : Set (I → ℝ)),
      IsOpen U₃ ∧ uStar ∈ U₃ ∧ IsOpen U_D ∧ D ∈ U_D ∧
      (∀ D' ∈ U_D, xStar ∈ strictLabels G s₀ (safeLabels G s₀ ℓ) D') ∧
      (∀ u ∈ U₃, ∀ D' ∈ U_D,
        (∀ p ∈ extPairs, soloScore G s₀ (rowProj u) p.1 p.2 (D' p.1) ≤ -c_ext) ∧
        (∀ i : I, |soloScore G s₀ (rowProj u) i (refAct i) (D' i)| < c_ext / 6)) := by
    -- Joint continuity of `(D', u) ↦ soloScore (rowProj u) i a (D' i)` at `(D, uStar)`:
    have hcont_sc : ∀ (i : I) (a : A s₀ i),
        Continuous fun q : (I → ℝ) × AmbVec A s₀ =>
          soloScore G s₀ (rowProj q.2) i a (q.1 i) := fun i a => by
      have hsolo := continuous_soloRow_pmf s₀ (fun q : (I → ℝ) × AmbVec A s₀ => rowProj q.2)
        (fun k d => (hQ_cont k d).comp continuous_snd) i a
      exact continuous_productD_expect s₀ _ hsolo
        (fun q b => exitReward G s₀ i b - exitProb G s₀ b * q.1 i)
        (fun _ => continuous_const.sub (continuous_const.mul
          ((continuous_apply i).comp continuous_fst)))
    -- Open `W_prod ⊆ (I → ℝ) × AmbVec A s₀` containing `(D, uStar)`:
    let W_ext : Set ((I → ℝ) × AmbVec A s₀) :=
      ⋂ p ∈ extPairs,
        {q | soloScore G s₀ (rowProj q.2) p.1 p.2 (q.1 p.1) < -c_ext}
    have hWext_o : IsOpen W_ext :=
      isOpen_biInter_finset fun p _ => isOpen_lt (hcont_sc p.1 p.2) continuous_const
    have hWext_mem : (D, uStar) ∈ W_ext := Set.mem_iInter₂.mpr fun p hp => by
      change soloScore G s₀ (rowProj (rowToAmb xStar)) p.1 p.2 (D p.1) < -c_ext
      rw [rowProj_rowToAmb]
      have hne : extPairs.Nonempty := ⟨p, hp⟩
      have h1 : c_ext ≤ (-soloScore G s₀ xStar p.1 p.2 (D p.1)) / 2 := by
        dsimp only [c_ext]; simp only [hne, ↓reduceDIte]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (Finset.inf'_le (fun p' : AmbIdx A s₀ => -soloScore G s₀ xStar p'.1 p'.2 (D p'.1)) hp)
          (by norm_num))
      have hlt := hx_strict p.1 p.2 (Finset.mem_filter.mp hp).2
      linarith
    let W_ref : Set ((I → ℝ) × AmbVec A s₀) :=
      ⋂ i : I, {q | |soloScore G s₀ (rowProj q.2) i (refAct i) (q.1 i)| < c_ext / 6}
    have hWref_o : IsOpen W_ref :=
      isOpen_iInter_of_finite fun i => isOpen_lt (hcont_sc i (refAct i)).abs continuous_const
    have hWref_mem : (D, uStar) ∈ W_ref := Set.mem_iInter.mpr fun i => by
      change |soloScore G s₀ (rowProj (rowToAmb xStar)) i (refAct i) (D i)| < c_ext / 6
      rw [rowProj_rowToAmb, href_sc0 i, abs_zero]
      linarith
    obtain ⟨U_D, U₃, hUD_o, hU3_o, hD_UD, hu_U3, hprod_sub⟩ :=
      isOpen_prod_iff.mp (hWext_o.inter hWref_o) D uStar ⟨hWext_mem, hWref_mem⟩
    refine ⟨U₃, U_D, hU3_o, hu_U3, hUD_o, hD_UD, fun D' hD' => ?_,
      fun u hu D' hD' => ?_⟩
    · unfold strictLabels
      refine Finset.mem_filter.mpr ⟨hx_safe_lbl, fun i a ha_pos => ?_⟩
      have hp : (⟨i, a⟩ : AmbIdx A s₀) ∈ extPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩
      have hq := (Set.mem_iInter₂.mp (hprod_sub (Set.mk_mem_prod hD' hu_U3)).1) ⟨i, a⟩ hp
      change soloScore G s₀ (rowProj (rowToAmb xStar)) i a (D' i) < -c_ext at hq
      rw [rowProj_rowToAmb] at hq
      linarith
    · have hboth := hprod_sub (Set.mk_mem_prod hD' hu)
      refine ⟨fun p hp => ?_, fun i => ?_⟩
      · have h1 := Set.mem_iInter₂.mp hboth.1 p hp
        change soloScore G s₀ (rowProj u) p.1 p.2 (D' p.1) < -c_ext at h1
        exact h1.le
      · have h2 := Set.mem_iInter.mp hboth.2 i
        exact h2
  -- 4. Active line correction bound (if `xStar` has a line `(i₀, bg)` with `lineDepart = 0`):
  --    Ensure `|singleLineCorr δ (rowProj u) i₀ bg (refAct i₀)| < c_ext / 6` for ALL `δ`!
  let zeroLines : Finset (Σ i : I, JointAction A s₀) :=
    (Finset.univ.sigma fun i => validLines G s₀ ℓ i).filter
      fun p => lineDepart G s₀ xStar p.1 p.2 = 0
  have hzero_open : ∃ U₄ : Set (AmbVec A s₀), IsOpen U₄ ∧ uStar ∈ U₄ ∧
      ∀ u ∈ U₄, ∀ p ∈ zeroLines, ∀ δ : ℝ,
        |singleLineCorr G s₀ ℓ δ (rowProj u) p.1 p.2 (refAct p.1)| < c_ext / 6 := by
    have hper : ∀ p ∈ zeroLines, ∃ W : Set (AmbVec A s₀), IsOpen W ∧ uStar ∈ W ∧
        ∀ u ∈ W, ∀ δ : ℝ,
          |singleLineCorr G s₀ ℓ δ (rowProj u) p.1 p.2 (refAct p.1)| < c_ext / 6 := by
      intro p hp
      obtain ⟨hbg_mem, hdep0⟩ := Finset.mem_filter.mp hp
      have hbg_v : p.2 ∈ validLines G s₀ ℓ p.1 := (Finset.mem_sigma.mp hbg_mem).2
      obtain ⟨_, _, hsupp_m, _⟩ := isSafe_and_controller_of_lineDepart_eq_zero hbg_v hdep0
      -- Note `xStar p.1 = lineTarget G s₀ ℓ p.1 p.2`!
      have hx_eq_t : xStar p.1 = lineTarget G s₀ ℓ p.1 p.2 := by
        rcases hx_cases with ⟨hno, _⟩ | ⟨i₀, bg₀, _, _, _, _, hxi₀, _, hpos_other⟩
        · exfalso
          exact hno p.1 (isSafe_and_controller_of_lineDepart_eq_zero hbg_v hdep0).2.2.2
        · by_cases heq : p.1 = i₀ ∧ p.2 = bg₀
          · obtain ⟨rfl, rfl⟩ := heq; exact hxi₀
          · exfalso
            have hor : p.1 ≠ i₀ ∨ p.2 ≠ bg₀ := by tauto
            exact (hpos_other p.1 p.2 hbg_v hor).ne' hdep0
      -- The `δ`-independent factor `corrBody u`:
      let corrBody (u : AmbVec A s₀) : ℝ :=
        (lineTarget G s₀ ℓ p.1 p.2).pmf (refAct p.1) -
          menuCond G s₀ (rowProj u) p.1 p.2 (refAct p.1) -
          ∑ b ∈ lineMenu G s₀ p.1 p.2,
            menuCond G s₀ (rowProj u) p.1 p.2 b *
              ((lineTarget G s₀ ℓ p.1 p.2).pmf b - menuCond G s₀ (rowProj u) p.1 p.2 b)
      have hcond_c : ∀ b : A s₀ p.1,
          Continuous fun u : AmbVec A s₀ => menuCond G s₀ (rowProj u) p.1 p.2 b := fun b => by
        unfold menuCond
        by_cases hb : b ∈ lineMenu G s₀ p.1 p.2
        · simp only [hb, ↓reduceIte]
          have hm : Continuous fun u : AmbVec A s₀ => menuMass G s₀ (rowProj u) p.1 p.2 :=
            continuous_finsetSum _ fun a _ => hQ_cont p.1 a
          exact (hQ_cont p.1 b).div (hm.max continuous_const) fun u =>
            ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
        · simp only [hb, ↓reduceIte]; exact continuous_const
      have hbody_c : Continuous corrBody :=
        (continuous_const.sub (hcond_c _)).sub
          (continuous_finsetSum _ fun b _ =>
            (hcond_c b).mul (continuous_const.sub (hcond_c b)))
      have hbody_uStar : corrBody uStar = 0 := by
        dsimp only [corrBody, uStar]
        rw [rowProj_rowToAmb]
        have hm1 : menuMass G s₀ xStar p.1 p.2 = 1 := by
          unfold menuMass; rw [hx_eq_t]; exact lineTarget_sum_menu hbg_v
        have hmc : ∀ b ∈ lineMenu G s₀ p.1 p.2,
            menuCond G s₀ xStar p.1 p.2 b = (lineTarget G s₀ ℓ p.1 p.2).pmf b := fun b hb => by
          unfold menuCond
          simp only [hb, ↓reduceIte, hm1, hx_eq_t]
          rw [max_eq_left (by norm_num), div_one]
        have href_m : refAct p.1 ∈ lineMenu G s₀ p.1 p.2 := hsupp_m _ (href_pos p.1)
        rw [hmc _ href_m, sub_self, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [hmc b hb, sub_self, mul_zero]
      let W := {u : AmbVec A s₀ | |corrBody u| < c_ext / 6}
      refine ⟨W, isOpen_lt hbody_c.abs continuous_const, ?_, fun u hu δ => ?_⟩
      · change |corrBody uStar| < c_ext / 6; rw [hbody_uStar, abs_zero]; linarith
      · change |corrBody u| < c_ext / 6 at hu
        unfold singleLineCorr
        by_cases hm : refAct p.1 ∈ lineMenu G s₀ p.1 p.2
        · simp only [hm, ↓reduceIte]
          change |lineLambda G s₀ δ (rowProj u) p.1 p.2 * corrBody u| < c_ext / 6
          have hlam_nn : 0 ≤ lineLambda G s₀ δ (rowProj u) p.1 p.2 := le_max_right _ _
          have hlam_le1 : lineLambda G s₀ δ (rowProj u) p.1 p.2 ≤ 1 := by
            unfold lineLambda
            exact max_le (sub_le_self 1 (div_nonneg (lineDepart_nonneg G s₀ _ _ _) (sq_nonneg δ)))
              zero_le_one
          rw [abs_mul, abs_of_nonneg hlam_nn]
          calc lineLambda G s₀ δ (rowProj u) p.1 p.2 * |corrBody u|
              ≤ 1 * |corrBody u| := mul_le_mul_of_nonneg_right hlam_le1 (abs_nonneg _)
            _ < c_ext / 6 := by linarith
        · simp only [hm, ↓reduceIte, abs_zero]; linarith
    let Wz_of (p : Σ i : I, JointAction A s₀) : Set (AmbVec A s₀) :=
      if hp : p ∈ zeroLines then (hper p hp).choose else Set.univ
    refine ⟨⋂ p ∈ zeroLines, Wz_of p,
      isOpen_biInter_finset fun p hp => by dsimp only [Wz_of]; simp [hp, (hper p hp).choose_spec.1],
      Set.mem_iInter₂.mpr fun p hp => by dsimp only [Wz_of]; simp [hp, (hper p hp).choose_spec.2.1],
      fun u hu p hp δ => by
        have hmem := Set.mem_iInter₂.mp hu p hp
        dsimp only [Wz_of] at hmem; simp only [hp, ↓reduceDIte] at hmem
        exact (hper p hp).choose_spec.2.2 u hmem δ⟩
  obtain ⟨U₁, hU1_o, hu_U1, hU1_sp⟩ := hmp_open
  obtain ⟨U₂, hU2_o, hu_U2, hU2_sp⟩ := hdep_open
  obtain ⟨U₃, U_D, hU3_o, hu_U3, hUD_o, hD_UD, hUD_strict, hU3_sp⟩ := hsc_open
  obtain ⟨U₄, hU4_o, hu_U4, hU4_sp⟩ := hzero_open
  -- Intersect `U₁ ∩ U₂ ∩ U₃ ∩ U₄` and fit `ambClosedBall xStar rStar` inside it!
  let U_all := U₁ ∩ (U₂ ∩ (U₃ ∩ U₄))
  have hUall_o : IsOpen U_all := hU1_o.inter (hU2_o.inter (hU3_o.inter hU4_o))
  have hu_Uall : uStar ∈ U_all := ⟨hu_U1, hu_U2, hu_U3, hu_U4⟩
  obtain ⟨r_open, hropen_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUall_o uStar hu_Uall
  let rStar : ℝ := min r_cap (min (r_open / 2) (c_ext / 6))
  have hrStar_pos : 0 < rStar :=
    lt_min hrcap_pos (lt_min (half_pos hropen_pos) (by linarith))
  have hrStar_le_cap : rStar ≤ r_cap := min_le_left _ _
  have hrStar_le1 : rStar ≤ 1 :=
    (hrStar_le_cap.trans (hrcap_le.trans (safeSepRadius_pos_and_le G s₀ ℓ).2)).trans (by norm_num)
  have hclosed_sub_Uall : ambClosedBall xStar rStar ⊆ U_all := by
    intro u hu
    refine hball_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt_ro : rStar < r_open :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hropen_pos))
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hrStar_pos.le).mpr fun p => ?_) hlt_ro
    obtain ⟨h1, h2⟩ := hu p trivial
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    dsimp only [uStar]
    exact ⟨by linarith, by linarith⟩
  let δStar : ℝ := min (1 / 4) (Real.sqrt depMin)
  have hδStar_pos : 0 < δStar := lt_min (by norm_num) (Real.sqrt_pos.mpr hdepMin_pos)
  have hδStar_half : δStar < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨rStar, U_D, δStar, hrStar_pos, hrStar_le_cap, hUD_o, hD_UD,
    hδStar_pos, hδStar_half, fun D' hD' => ⟨hUD_strict D' hD', fun δ hδ0 hδ_lt => ?_⟩⟩
  -- Key Lemma: For ALL `s ∈ [0, 1]` and `u ∈ ambClosedBall xStar rStar`,
  -- `isolatorHomotopyMap G s₀ ℓ D' h δ xStar (s, u) = 0 ↔ u = rowToAmb xStar`!
  have hhom_unique : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ ambClosedBall xStar rStar,
      isolatorHomotopyMap G s₀ ℓ D' h δ xStar (s, u) = 0 ↔ u = rowToAmb xStar := by
    rintro s ⟨hs0, hs1⟩ u hu_ball
    constructor
    · intro h0
      have hroot_ex := (ambEq_zero_iff_isScoreRoot
        (fun y i a => isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y i a) u).mp h0
      obtain ⟨y, hu_eq, hroot⟩ := hroot_ex
      have hy_eq_Q : rowProj u = y := by rw [hu_eq, rowProj_rowToAmb]
      have hu_all : u ∈ U_all := hclosed_sub_Uall hu_ball
      have hchi0 : chiCutoff G s₀ ℓ y = 0 := by
        rw [← hy_eq_Q]
        exact chiCutoff_eq_zero_of_manyPenalty_ge G s₀ ℓ (hU1_sp u hu_all.1)
      have hprelim_eq : ∀ i a, prelimScore G s₀ ℓ D' h δ y i a =
          soloScore G s₀ y i a (D' i) := fun i a => by
        unfold prelimScore; rw [hchi0, mul_zero, zero_mul, add_zero]
      have hpos_inact : ∀ (i : I) (bg' : JointAction A s₀),
          bg' ∈ validLines G s₀ ℓ i → 0 < lineDepart G s₀ xStar i bg' →
          ∀ a, singleLineCorr G s₀ ℓ δ y i bg' a = 0 := by
        intro i bg' hbg' hpos_dep a
        have hp_mem : (⟨i, bg'⟩ : Σ k : I, JointAction A s₀) ∈ posLines :=
          Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hbg'⟩, hpos_dep⟩
        have hdep_ge : depMin ≤ lineDepart G s₀ y i bg' := by
          rw [← hy_eq_Q]; exact hU2_sp u hu_all.2.1 _ hp_mem
        have hδ2_le : δ ^ 2 ≤ depMin := by
          have h1 : δ < Real.sqrt depMin := hδ_lt.trans_le (min_le_right _ _)
          have h2 := pow_le_pow_left₀ hδ0.le h1.le 2
          rwa [Real.sq_sqrt hdepMin_pos.le] at h2
        have hlam0 : lineLambda G s₀ δ y i bg' = 0 := by
          unfold lineLambda
          have hdiv : 1 ≤ lineDepart G s₀ y i bg' / δ ^ 2 :=
            (one_le_div (sq_pos_of_pos hδ0)).mpr (hδ2_le.trans hdep_ge)
          exact max_eq_right (by linarith)
        unfold singleLineCorr
        by_cases hm : a ∈ lineMenu G s₀ i bg' <;> simp [hm, hlam0]
      obtain ⟨hext_sc, href_sc⟩ := hU3_sp u hu_all.2.2.1 D' hD'
      rw [hy_eq_Q] at hext_sc href_sc
      -- Step A: Every exterior action `(i, a)` (`0 < soloHazard G s₀ xStar i a`) has
      -- `isolatorHomotopyScore ... y i a ≤ -c_ext`, while `refAct i` has `> -c_ext`,
      -- forcing `(y i).pmf a = 0`!
      have hy_ext0 : ∀ (i : I) (a : A s₀ i),
          0 < soloHazard G s₀ xStar i a → (y i).pmf a = 0 := by
        intro i a hsh_pos
        have hp_ext : (⟨i, a⟩ : AmbIdx A s₀) ∈ extPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh_pos⟩
        -- Every line `(i, bg')` has `singleLineCorr δ y i bg' a = 0`!
        have hcorr_a0 : ∑ bg' ∈ validLines G s₀ ℓ i,
            singleLineCorr G s₀ ℓ δ y i bg' a = 0 :=
          Finset.sum_eq_zero fun bg' hbg' => by
            rcases (lineDepart_nonneg G s₀ xStar i bg').eq_or_lt with h0 | hpos
            · obtain ⟨_, hop_p, _, _⟩ := isSafe_and_controller_of_lineDepart_eq_zero hbg' h0.symm
              have hanot : a ∉ lineMenu G s₀ i bg' := fun hm => by
                have hsr : soloRow xStar i a = soloRow (canonBg s₀ i bg') i a := by
                  funext k; unfold soloRow canonBg
                  by_cases hki : k = i
                  · subst hki; simp
                  · simp only [Function.update_of_ne hki, hop_p k hki]
                have hm0 := (Finset.mem_filter.mp hm).2
                unfold soloHazard at hsh_pos hm0; rw [hsr] at hsh_pos
                exact hsh_pos.ne' hm0
              unfold singleLineCorr; simp [hanot]
            · exact hpos_inact i bg' hbg' hpos a
        have hSa_le : perturbedScore G s₀ ℓ D' h δ y i a ≤ -c_ext := by
          unfold perturbedScore
          rw [hprelim_eq, hcorr_a0, add_zero]
          exact hext_sc ⟨i, a⟩ hp_ext
        have htar_a : isolatorTargetScore G s₀ xStar y i a ≤ -2 := by
          unfold isolatorTargetScore
          simp only [hsh_pos, ↓reduceIte]
          have hx0 : (xStar i).pmf a = 0 := by
            by_contra! hne0
            have hp : 0 < (xStar i).pmf a := lt_of_le_of_ne ((xStar i).nonneg a) hne0.symm
            exact hsh_pos.ne' (soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe hp)
          linarith [(y i).nonneg a]
        have hHa_le : isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y i a ≤ -c_ext := by
          unfold isolatorHomotopyScore
          have h1 : (1 - s) * perturbedScore G s₀ ℓ D' h δ y i a ≤ (1 - s) * (-c_ext) :=
            mul_le_mul_of_nonneg_left hSa_le (by linarith)
          have h2 : s * isolatorTargetScore G s₀ xStar y i a ≤ s * (-c_ext) :=
            mul_le_mul_of_nonneg_left (htar_a.trans (by linarith [hcext_le1])) hs0
          linarith
        -- Now bound `isolatorHomotopyScore ... y i (refAct i) > -c_ext / 2 > -c_ext`!
        have hSref_gt : -(c_ext / 3) < perturbedScore G s₀ ℓ D' h δ y i (refAct i) := by
          unfold perturbedScore
          rw [hprelim_eq]
          -- At most one line `(i, bg')` has `lineDepart xStar i bg' = 0`!
          have hcorr_ref : |∑ bg' ∈ validLines G s₀ ℓ i,
              singleLineCorr G s₀ ℓ δ y i bg' (refAct i)| ≤ c_ext / 6 := by
            have hsub_z : ∑ bg' ∈ validLines G s₀ ℓ i,
                singleLineCorr G s₀ ℓ δ y i bg' (refAct i) =
                ∑ bg' ∈ (validLines G s₀ ℓ i).filter
                  (fun bg' => lineDepart G s₀ xStar i bg' = 0),
                  singleLineCorr G s₀ ℓ δ y i bg' (refAct i) := by
              refine (Finset.sum_subset (Finset.filter_subset _ _) fun bg' hbg' hnot => ?_).symm
              have hne0 : lineDepart G s₀ xStar i bg' ≠ 0 :=
                fun h0 => hnot (Finset.mem_filter.mpr ⟨hbg', h0⟩)
              exact hpos_inact i bg' hbg'
                (lt_of_le_of_ne (lineDepart_nonneg G s₀ xStar i bg') hne0.symm) (refAct i)
            rw [hsub_z]
            have hcard_le1 : ((validLines G s₀ ℓ i).filter
                (fun bg' => lineDepart G s₀ xStar i bg' = 0)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
              by_contra hne
              have h1 := one_le_add_lineDepart_of_ne xStar
                (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hne
              linarith [(Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0c | h1c
            · rw [Finset.card_eq_zero.mp h0c, Finset.sum_empty, abs_zero]; linarith
            · obtain ⟨bg₀, hbg₀_eq⟩ := Finset.card_eq_one.mp h1c
              have hbg₀_mem : bg₀ ∈ (validLines G s₀ ℓ i).filter
                  (fun bg' => lineDepart G s₀ xStar i bg' = 0) := by
                rw [hbg₀_eq]; exact Finset.mem_singleton_self bg₀
              rw [hbg₀_eq, Finset.sum_singleton]
              have hpz : (⟨i, bg₀⟩ : Σ k : I, JointAction A s₀) ∈ zeroLines :=
                Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
                  ⟨Finset.mem_univ i, (Finset.mem_filter.mp hbg₀_mem).1⟩,
                  (Finset.mem_filter.mp hbg₀_mem).2⟩
              have hlt6 := hU4_sp u hu_all.2.2.2 ⟨i, bg₀⟩ hpz δ
              rw [hy_eq_Q] at hlt6
              exact hlt6.le
          linarith [(abs_lt.mp (href_sc i)).1, (abs_le.mp hcorr_ref).1]
        have htar_ref : -(c_ext / 6) ≤ isolatorTargetScore G s₀ xStar y i (refAct i) := by
          unfold isolatorTargetScore
          have hnot_pos : ¬ (0 < soloHazard G s₀ xStar i (refAct i)) := by simp [href_sh0 i]
          simp only [hnot_pos, ↓reduceIte, sub_zero]
          have hball_ref := hu_ball ⟨i, refAct i⟩ trivial
          rw [hu_eq] at hball_ref
          change uStar ⟨i, refAct i⟩ - rStar ≤ (y i).pmf (refAct i) ∧
            (y i).pmf (refAct i) ≤ uStar ⟨i, refAct i⟩ + rStar at hball_ref
          have hr_c6 : rStar ≤ c_ext / 6 :=
            (min_le_right _ _).trans (min_le_right _ _)
          dsimp only [uStar] at hball_ref
          change (xStar i).pmf (refAct i) - rStar ≤ _ ∧
            _ ≤ (xStar i).pmf (refAct i) + rStar at hball_ref
          linarith [hball_ref.2]
        have hHref_gt : -(c_ext / 2) <
            isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y i (refAct i) := by
          unfold isolatorHomotopyScore
          rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
          · simp only [sub_self, zero_mul, one_mul, zero_add]
            linarith
          · have h1 : (1 - s) * (-(c_ext / 3)) <
                (1 - s) * perturbedScore G s₀ ℓ D' h δ y i (refAct i) :=
              mul_lt_mul_of_pos_left hSref_gt (by linarith)
            have h2 : s * (-(c_ext / 3)) ≤ s * isolatorTargetScore G s₀ xStar y i (refAct i) :=
              mul_le_mul_of_nonneg_left (by linarith) hs0
            linarith
        -- If `0 < (y i).pmf a`, `hroot i a` would give `Href ≤ Ha`, impossible!
        by_contra! hne0
        have hy_pos : 0 < (y i).pmf a := lt_of_le_of_ne ((y i).nonneg a) hne0.symm
        have hmax := hroot i a hy_pos (refAct i)
        linarith
      -- Step B: Every non-controller `j` of `xStar` satisfies `y j = xStar j`!
      have hy_nonctrl : ∀ j : I, ¬ IsController G s₀ xStar j → y j = xStar j := by
        intro j hnot_cj
        obtain ⟨b_j, hbj_eq, hbj_pos⟩ := unique_safe_reply hx_safe hnot_cj
        have hy_bj1 : (y j).pmf b_j = 1 := by
          rw [← (y j).sum_one]
          refine (Finset.sum_eq_single b_j
            (fun a _ ha => hy_ext0 j a (hbj_pos a ha)) (by simp)).symm
        have hx_bj : xStar j = FinDist.pure b_j := by
          have hj_eq := congrFun hbj_eq j
          exact (by simpa [soloRow] using hj_eq : FinDist.pure b_j = _).symm
        rw [hx_bj]
        exact eq_pure_of_pmf_eq_one (y j) hy_bj1
      -- Step C: Finish by `hx_cases` (pure vertex vs single-controller line)!
      suffices hy_eq : y = xStar by rw [hu_eq, hy_eq]
      rcases hx_cases with ⟨hno_c, _⟩ |
        ⟨i₀, bg, hci₀, hnot_c, hbg_v, hop_pure, hxi₀_eq, hdep_x0, hpos_other⟩
      · funext j; exact hy_nonctrl j (hno_c j)
      · have hy_op : ∀ j ≠ i₀, y j = xStar j := fun j hji => hy_nonctrl j (hnot_c j hji)
        funext k
        by_cases hki : k = i₀
        · subst hki
          -- Every `a ∉ lineMenu G s₀ k bg` has `0 < soloHazard`, so `(y k).pmf a = 0`!
          have hsolo_x_bg : ∀ a : A s₀ k,
              soloRow y k a = soloRow xStar k a ∧
              soloRow xStar k a = soloRow (canonBg s₀ k bg) k a := fun a => by
            constructor
            · funext j; unfold soloRow
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [Function.update_of_ne hjk, hy_op j hjk]
            · funext j; unfold soloRow canonBg
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [Function.update_of_ne hjk, hop_pure j hjk]
          have hy_off0 : ∀ a : A s₀ k, a ∉ lineMenu G s₀ k bg → (y k).pmf a = 0 := by
            intro a hanot
            refine hy_ext0 k a (lt_of_le_of_ne (soloHazard_nonneg G s₀ xStar k a) fun h0 => ?_)
            apply hanot
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
            unfold soloHazard at h0 ⊢
            rw [← (hsolo_x_bg a).2]
            exact h0.symm
          have hmenu_y1 : menuMass G s₀ y k bg = 1 := by
            unfold menuMass
            rw [← (y k).sum_one]
            exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy_off0 a ha
          have hdep_y0 : lineDepart G s₀ y k bg = 0 := by
            unfold lineDepart
            have hop0 : ∑ j ∈ Finset.univ.erase k, (1 - (y j).pmf (bg j)) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hjk := (Finset.mem_erase.mp hj).1
                rw [hy_op j hjk, hop_pure j hjk]; simp [FinDist.pure]
            linarith
          have hlam1 : lineLambda G s₀ δ y k bg = 1 := by
            unfold lineLambda; rw [hdep_y0, zero_div, sub_zero]; exact max_eq_left zero_le_one
          have hmc_eq : ∀ a ∈ lineMenu G s₀ k bg,
              menuCond G s₀ y k bg a = (y k).pmf a := fun a ha => by
            unfold menuCond
            simp only [ha, ↓reduceIte, hmenu_y1, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
              div_one]
          -- On `a ∈ lineMenu G s₀ k bg`, `isolatorHomotopyScore` simplifies to
          -- `((xStar k).pmf a - (y k).pmf a) - (1 - s) * dot`!
          let dot := ∑ b ∈ lineMenu G s₀ k bg,
            (y k).pmf b * ((xStar k).pmf b - (y k).pmf b)
          have hH_menu : ∀ a ∈ lineMenu G s₀ k bg,
              isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a =
                ((xStar k).pmf a - (y k).pmf a) - (1 - s) * dot := by
            intro a ha
            have hsh_x0 : soloHazard G s₀ xStar k a = 0 := by
              have hm0 := (Finset.mem_filter.mp ha).2
              unfold soloHazard at hm0 ⊢; rwa [(hsolo_x_bg a).2]
            have hsc_y0 : soloScore G s₀ y k a (D' k) = 0 := by
              have heq_sc : soloScore G s₀ y k a (D' k) = soloScore G s₀ xStar k a (D' k) := by
                unfold soloScore; rw [(hsolo_x_bg a).1]
              have hrew0 : soloExitReward G s₀ xStar k a = 0 :=
                expectedExitReward_eq_zero_of_isSafeProduct hsh_x0 k
              rw [heq_sc, soloScore_eq_sub, hrew0, hsh_x0]
              ring
            have hcorr_sum : ∑ bg' ∈ validLines G s₀ ℓ k, singleLineCorr G s₀ ℓ δ y k bg' a =
                singleLineCorr G s₀ ℓ δ y k bg a :=
              Finset.sum_eq_single bg
                (fun bg' hbg' hne => hpos_inact k bg' hbg'
                  (hpos_other k bg' hbg' (Or.inr hne)) a)
                (fun hnot => absurd hbg_v hnot)
            have hcorr_bg : singleLineCorr G s₀ ℓ δ y k bg a =
                ((xStar k).pmf a - (y k).pmf a) - dot := by
              unfold singleLineCorr
              simp only [ha, ↓reduceIte, hlam1, one_mul, ← hxi₀_eq, hmc_eq a ha]
              congr 1
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [hmc_eq b hb]
            have hSa : perturbedScore G s₀ ℓ D' h δ y k a =
                ((xStar k).pmf a - (y k).pmf a) - dot := by
              unfold perturbedScore
              rw [hprelim_eq, hsc_y0, zero_add, hcorr_sum, hcorr_bg]
            have htar_a : isolatorTargetScore G s₀ xStar y k a =
                (xStar k).pmf a - (y k).pmf a := by
              unfold isolatorTargetScore; simp [hsh_x0]
            unfold isolatorHomotopyScore
            rw [hSa, htar_a]; ring
          -- Multiply by `(xStar k).pmf a - (y k).pmf a` and sum over `lineMenu`:
          have hmenu_x1 : ∑ a ∈ lineMenu G s₀ k bg, (xStar k).pmf a = 1 := by
            rw [hxi₀_eq]; exact lineTarget_sum_menu hbg_v
          obtain ⟨hM_eq, hsupp_M⟩ := isScoreRoot_max_eq_expect hroot k
          let M_k := Finset.univ.sup' Finset.univ_nonempty
            (isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k)
          have hsum_le0 : ∑ a ∈ lineMenu G s₀ k bg,
              ((xStar k).pmf a - (y k).pmf a) *
                isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a ≤ 0 := by
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib]
            have hx_le : ∑ a ∈ lineMenu G s₀ k bg,
                (xStar k).pmf a * isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a ≤ M_k := by
              calc ∑ a ∈ lineMenu G s₀ k bg,
                    (xStar k).pmf a * isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a
                  ≤ ∑ a ∈ lineMenu G s₀ k bg, (xStar k).pmf a * M_k :=
                    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                      (Finset.le_sup' _ (Finset.mem_univ a)) ((xStar k).nonneg a)
                _ = (∑ a ∈ lineMenu G s₀ k bg, (xStar k).pmf a) * M_k :=
                    (Finset.sum_mul _ _ _).symm
                _ = M_k := by rw [hmenu_x1, one_mul]
            have hy_eq_M : ∑ a ∈ lineMenu G s₀ k bg,
                (y k).pmf a * isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a = M_k := by
              dsimp only [M_k]; rw [hM_eq]; unfold FinDist.expect
              exact Finset.sum_subset (Finset.subset_univ _) fun a _ hanot => by
                rw [hy_off0 a hanot, zero_mul]
            linarith
          have hsum_sq : ∑ a ∈ lineMenu G s₀ k bg,
              ((xStar k).pmf a - (y k).pmf a) *
                isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a =
              ∑ a ∈ lineMenu G s₀ k bg, ((xStar k).pmf a - (y k).pmf a) ^ 2 := by
            have hrw : ∑ a ∈ lineMenu G s₀ k bg,
                ((xStar k).pmf a - (y k).pmf a) *
                  isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y k a =
                (∑ a ∈ lineMenu G s₀ k bg, ((xStar k).pmf a - (y k).pmf a) ^ 2) -
                  (∑ a ∈ lineMenu G s₀ k bg, ((xStar k).pmf a - (y k).pmf a)) *
                    ((1 - s) * dot) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hH_menu a ha]; ring
            rw [hrw, Finset.sum_sub_distrib, hmenu_x1]
            change _ - (1 - menuMass G s₀ y k bg) * ((1 - s) * dot) = _
            rw [hmenu_y1]; ring
          rw [hsum_sq] at hsum_le0
          have hsq0 : ∑ a ∈ lineMenu G s₀ k bg, ((xStar k).pmf a - (y k).pmf a) ^ 2 = 0 :=
            le_antisymm hsum_le0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          ext a
          by_cases ha : a ∈ lineMenu G s₀ k bg
          · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
              sq_nonneg ((xStar k).pmf b - (y k).pmf b)).mp hsq0 a ha
            linarith [sq_eq_zero_iff.mp h0]
          · have hy0 := hy_off0 a ha
            have hx0 : (xStar k).pmf a = 0 := by
              rw [hxi₀_eq]
              exact le_antisymm (not_lt.mp fun hp => ha (lineTarget_supp_in_menu hbg_v hp))
                ((lineTarget G s₀ ℓ k bg).nonneg a)
            rw [hy0, hx0]
        · exact hy_op k hki
    · -- Conversely, `u = rowToAmb xStar` IS a zero of `isolatorHomotopyMap` for all `s ∈ [0, 1]`!
      rintro rfl
      refine (ambEq_zero_iff_isScoreRoot
        (fun y i a => isolatorHomotopyScore G s₀ ℓ D' h δ s xStar y i a) (rowToAmb xStar)).mpr
        ⟨xStar, rfl, ?_⟩
      intro i a ha_pos b
      -- Note `soloHazard G s₀ xStar i a = 0` since `0 < (xStar i).pmf a` and `xStar` is safe!
      have hsh_a0 := soloHazard_eq_zero_of_isSafeProduct_of_pos hx_safe ha_pos
      have hsc_a0 : soloScore G s₀ xStar i a (D' i) = 0 := by
        have hrew0 : soloExitReward G s₀ xStar i a = 0 :=
          expectedExitReward_eq_zero_of_isSafeProduct hsh_a0 i
        rw [soloScore_eq_sub, hrew0, hsh_a0]; ring
      have hchi_x0 : chiCutoff G s₀ ℓ xStar = 0 := by
        have h23 : 2 * chiScale G s₀ ℓ ≤ 3 * chiScale G s₀ ℓ := by
          have := chiScale_pos G s₀ ℓ; linarith
        exact chiCutoff_eq_zero_of_manyPenalty_ge G s₀ ℓ
          (h23.trans (manyPenalty_ge_three_chiScale_of_mem_safeLabels G s₀ ℓ hx_safe_lbl))
      have hcorr_x0 : ∀ c : A s₀ i,
          ∑ bg' ∈ validLines G s₀ ℓ i, singleLineCorr G s₀ ℓ δ xStar i bg' c = 0 := fun c =>
        Finset.sum_eq_zero fun bg' hbg' => by
          rcases (lineDepart_nonneg G s₀ xStar i bg').eq_or_lt with h0 | hpos
          · -- `lineDepart xStar i bg' = 0` implies `xStar i = lineTarget G s₀ ℓ i bg'`!
            have hx_eq_t : xStar i = lineTarget G s₀ ℓ i bg' := by
              rcases hx_cases with ⟨hno, _⟩ | ⟨i₀, bg₀, _, _, _, _, hxi₀, _, hpos_other⟩
              · exfalso
                exact hno i (isSafe_and_controller_of_lineDepart_eq_zero hbg' h0.symm).2.2.2
              · by_cases heq : i = i₀ ∧ bg' = bg₀
                · obtain ⟨rfl, rfl⟩ := heq; exact hxi₀
                · exfalso
                  exact (hpos_other i bg' hbg' (by tauto)).ne' h0.symm
            have hm1 : menuMass G s₀ xStar i bg' = 1 := by
              unfold menuMass; rw [hx_eq_t]; exact lineTarget_sum_menu hbg'
            unfold singleLineCorr
            by_cases hc : c ∈ lineMenu G s₀ i bg'
            · simp only [hc, ↓reduceIte]
              have hmc : ∀ d ∈ lineMenu G s₀ i bg',
                  menuCond G s₀ xStar i bg' d = (lineTarget G s₀ ℓ i bg').pmf d := fun d hd => by
                unfold menuCond
                simp only [hd, ↓reduceIte, hm1, hx_eq_t,
                  max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]
              rw [hmc c hc, sub_self, zero_sub]
              have h0s : ∑ d ∈ lineMenu G s₀ i bg',
                  menuCond G s₀ xStar i bg' d *
                    ((lineTarget G s₀ ℓ i bg').pmf d - menuCond G s₀ xStar i bg' d) = 0 :=
                Finset.sum_eq_zero fun d hd => by rw [hmc d hd, sub_self, mul_zero]
              rw [h0s, neg_zero, mul_zero]
            · simp [hc]
          · have hp_mem : (⟨i, bg'⟩ : Σ k : I, JointAction A s₀) ∈ posLines :=
              Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hbg'⟩, hpos⟩
            have hdep_ge : depMin ≤ lineDepart G s₀ xStar i bg' := by
              simpa [uStar, rowProj_rowToAmb] using hU2_sp uStar hu_Uall.2.1 _ hp_mem
            have hδ2_le : δ ^ 2 ≤ depMin := by
              have hlt_sq : δ < Real.sqrt depMin := hδ_lt.trans_le (min_le_right _ _)
              have h2 := pow_le_pow_left₀ hδ0.le hlt_sq.le 2
              rwa [Real.sq_sqrt hdepMin_pos.le] at h2
            have hlam0 : lineLambda G s₀ δ xStar i bg' = 0 := by
              unfold lineLambda
              have hdiv : 1 ≤ lineDepart G s₀ xStar i bg' / δ ^ 2 :=
                (one_le_div (sq_pos_of_pos hδ0)).mpr (hδ2_le.trans hdep_ge)
              exact max_eq_right (by linarith)
            unfold singleLineCorr
            by_cases hc : c ∈ lineMenu G s₀ i bg' <;> simp [hc, hlam0]
      have hSa0 : isolatorHomotopyScore G s₀ ℓ D' h δ s xStar xStar i a = 0 := by
        unfold isolatorHomotopyScore perturbedScore prelimScore isolatorTargetScore
        simp [hchi_x0, hcorr_x0 a, hsc_a0, hsh_a0]
      dsimp only
      rw [hSa0]
      -- Show `isolatorHomotopyScore ... xStar xStar i b ≤ 0`:
      unfold isolatorHomotopyScore perturbedScore prelimScore isolatorTargetScore
      rw [hchi_x0, mul_zero, zero_mul, add_zero, hcorr_x0 b, add_zero]
      rcases (soloHazard_nonneg G s₀ xStar i b).eq_or_lt with hsh_b0 | hsh_bp
      · have hrew0 : soloExitReward G s₀ xStar i b = 0 :=
          expectedExitReward_eq_zero_of_isSafeProduct hsh_b0.symm i
        have hsc_b0 : soloScore G s₀ xStar i b (D' i) = 0 := by
          rw [soloScore_eq_sub, hrew0, ← hsh_b0]
          ring
        have hnp : ¬ (0 < soloHazard G s₀ xStar i b) := by linarith
        simp [hsc_b0, hnp]
      · simp only [hsh_bp, ↓reduceIte, sub_self, zero_sub]
        have hsc_bn : soloScore G s₀ xStar i b (D' i) ≤ 0 :=
          ((Finset.mem_filter.mp (hUD_strict D' hD')).2 i b hsh_bp).le
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hsc_bn)
          (mul_nonpos_of_nonneg_of_nonpos hs0 (by norm_num))
  -- Now verify (1), (2), and (3)!
  have hunique0 : ∀ u ∈ ambClosedBall xStar rStar,
      perturbedMap G s₀ ℓ D' h δ u = 0 ↔ u = rowToAmb xStar := fun u hu => by
    rw [← isolatorHomotopyMap_zero G s₀ ℓ D' h δ xStar u]
    exact hhom_unique 0 ⟨le_rfl, zero_le_one⟩ u hu
  have hfr_ne0 : ∀ u ∈ frontier (ambBall xStar rStar),
      perturbedMap G s₀ ℓ D' h δ u ≠ 0 := fun u hu h0 => by
    have hdiff := frontier_ambBall_subset xStar rStar hu
    have heq := (hunique0 u hdiff.1).mp h0
    exact hdiff.2 (heq ▸ mem_ambBall_self xStar hrStar_pos)
  -- Continuity of `isolatorHomotopyMap`:
  have hH_cont : Continuous (isolatorHomotopyMap G s₀ ℓ D' h δ xStar) := by
    unfold isolatorHomotopyMap
    have hQ (i : I) (a : A s₀ i) :
        Continuous fun su : ℝ × AmbVec A s₀ => (rowProj su.2 i).pmf a :=
      (continuous_rowProj_pmf i a).comp continuous_snd
    refine continuous_snd.sub (continuous_pi fun p => ?_)
    refine (continuous_simplexProj_pmf p.2).comp (continuous_pi fun b => ?_)
    refine (hQ p.1 b).add ?_
    unfold isolatorHomotopyScore isolatorTargetScore
    have hpert := continuous_perturbedScore_on G s₀ ℓ h
      (fun _ : ℝ × AmbVec A s₀ => D') continuous_const
      (fun _ => δ) continuous_const (fun _ => hδ0.ne')
      (fun su => rowProj su.2) hQ p.1 b
    have htar : Continuous fun su : ℝ × AmbVec A s₀ =>
        (xStar p.1).pmf b - (rowProj su.2 p.1).pmf b -
          if 0 < soloHazard G s₀ xStar p.1 b then (2 : ℝ) else 0 :=
      (continuous_const.sub (hQ p.1 b)).sub continuous_const
    exact ((continuous_const.sub continuous_fst).mul hpert).add (continuous_fst.mul htar)
  have hfr_H : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier (ambBall xStar rStar),
      isolatorHomotopyMap G s₀ ℓ D' h δ xStar (s, u) ≠ 0 := fun s hs u hu h0 => by
    have hdiff := frontier_ambBall_subset xStar rStar hu
    have heq := (hhom_unique s hs u hdiff.1).mp h0
    exact hdiff.2 (heq ▸ mem_ambBall_self xStar hrStar_pos)
  refine ⟨hunique0, hfr_ne0, ?_⟩
  have hbdd_ball := isBounded_ambBall xStar rStar
  have hhom := finiteOpenDeg_homotopy (isOpen_ambBall xStar rStar) hbdd_ball hH_cont hfr_H
  have h0_fn : (fun u => isolatorHomotopyMap G s₀ ℓ D' h δ xStar (0, u)) =
      perturbedMap G s₀ ℓ D' h δ := funext (isolatorHomotopyMap_zero G s₀ ℓ D' h δ xStar)
  have h1_fn : (fun u => isolatorHomotopyMap G s₀ ℓ D' h δ xStar (1, u)) =
      fun u => u - rowToAmb xStar := funext (isolatorHomotopyMap_one ℓ D' h δ hx_safe)
  rw [h0_fn, h1_fn] at hhom
  rw [← hhom]
  exact finiteOpenDeg_sub_const (isOpen_ambBall xStar rStar) hbdd_ball
    (mem_ambBall_self xStar hrStar_pos) (rowToAmb_mem_Icc xStar)

end LocalDegreeOne

end Uniform.Frontier.Cardozo
