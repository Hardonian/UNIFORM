/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Uniform.Frontier.Cardozo.CubeDegree
public import Uniform.Frontier.Cardozo.TreePrice

/-!
# Auxiliary equilibria and protected products

A continuous excess-payoff update on the product of simplices gives a Nash row
for every array of stage scores. This supplies actual equilibria at the price
minimum and handles the degenerate game with no exits.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991
namespace Uniform.Frontier.Cardozo

section Simplex

variable {B : Type} [Fintype B]

/-- Retract to the simplex by filling any missing mass from a reference distribution. -/
def toSimplex (p : FinDist B) (x : B → ℝ) : FinDist B :=
  let m := ∑ a, max (x a) 0
  { pmf := fun a => (max (x a) 0 + max (1 - m) 0 * p.pmf a) / max m 1
    nonneg := fun a => div_nonneg (add_nonneg (le_max_right _ _)
      (mul_nonneg (le_max_right _ _) (p.nonneg a))) (zero_le_one.trans (le_max_right _ _))
    sum_one := by
      rw [← sum_div, sum_add_distrib, ← mul_sum, p.sum_one, mul_one]
      change (m + max (1 - m) 0) / max m 1 = 1
      have hp : 0 < max m 1 := zero_lt_one.trans_le (le_max_right _ _)
      rw [div_eq_iff hp.ne', one_mul]
      rcases le_total m 1 with h | h
      · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero] }

lemma toSimplex_pmf (p q : FinDist B) : toSimplex p q.pmf = q := by
  ext a
  simp only [toSimplex, max_eq_left (q.nonneg _), q.sum_one, sub_self, max_self, zero_mul,
    add_zero, div_one]

lemma continuous_toSimplex (p : FinDist B) (a : B) :
    Continuous fun x => (toSimplex p x).pmf a := by
  have hm : Continuous fun x : B → ℝ => ∑ b, max (x b) 0 :=
    continuous_finsetSum _ fun b _ => (continuous_apply b).max continuous_const
  exact (((continuous_apply a).max continuous_const).add
    (((continuous_const.sub hm).max continuous_const).mul continuous_const)).div
      (hm.max continuous_const) fun _ => ne_of_gt (lt_max_of_lt_right zero_lt_one)

/-- Nash's excess-payoff normalization. -/
def gainUpdate (p : FinDist B) (v : B → ℝ) : FinDist B :=
  let g := fun a => max (v a - p.expect v) 0
  { pmf := fun a => (p.pmf a + g a) / (1 + ∑ b, g b)
    nonneg := fun a => div_nonneg (add_nonneg (p.nonneg a) (le_max_right _ _))
      (add_nonneg zero_le_one (sum_nonneg fun _ _ => le_max_right _ _))
    sum_one := by
      rw [← sum_div, sum_add_distrib, p.sum_one]
      exact div_self (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun _ _ => le_max_right _ _))) }

/-- At a fixed point the total positive gain vanishes. Otherwise each supported
action would earn strictly more than the mean. -/
lemma gainUpdate_optimal (p : FinDist B) (v : B → ℝ) (hp : p = gainUpdate p v) :
    ∀ a, v a ≤ p.expect v := by
  let g := fun a => max (v a - p.expect v) 0
  let m := ∑ b, g b
  have hn : 0 ≤ m := sum_nonneg fun _ _ => le_max_right _ _
  have he (a : B) : p.pmf a * m = g a := by
    have h : p.pmf a = (p.pmf a + g a) / (1 + m) := congrArg (fun q => q.pmf a) hp
    rw [eq_div_iff (by positivity : (1 + m : ℝ) ≠ 0)] at h
    linarith
  have hz : m = 0 := by
    by_contra hne
    have hm : 0 < m := lt_of_le_of_ne hn (Ne.symm hne)
    have hle (a : B) (ha : 0 < p.pmf a) : p.expect v < v a := by
      by_contra! h
      have h0 : g a = 0 := max_eq_right (sub_nonpos.mpr h)
      exact (mul_pos ha hm).ne' ((he a).trans h0)
    obtain ⟨a, ha⟩ : ∃ a, 0 < p.pmf a := by
      by_contra! hall
      have h := sum_nonpos (s := univ) (fun b _ => hall b)
      rw [p.sum_one] at h
      linarith
    have hlt : (∑ b, p.pmf b * p.expect v) < ∑ b, p.pmf b * v b := by
      refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, mul_lt_mul_of_pos_left (hle a ha) ha⟩
      rcases (p.nonneg b).eq_or_lt with hb | hb
      · rw [← hb, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hle b hb) hb).le
    rw [← sum_mul, p.sum_one, one_mul] at hlt
    exact (lt_irrefl (p.expect v)) hlt
  intro a
  have h := he a
  rw [hz, mul_zero] at h
  exact sub_nonpos.mp ((le_max_left _ _).trans h.ge)

variable {X : Type} [TopologicalSpace X]

lemma continuous_gainUpdate (p : X → FinDist B) (v : X → B → ℝ)
    (hp : ∀ a, Continuous fun x => (p x).pmf a) (hv : ∀ a, Continuous fun x => v x a)
    (a : B) : Continuous fun x => (gainUpdate (p x) (v x)).pmf a := by
  have he : Continuous fun x => (p x).expect (v x) :=
    continuous_finsetSum _ fun b _ => (hp b).mul (hv b)
  have hg (b : B) := ((hv b).sub he).max (continuous_const (y := (0 : ℝ)))
  exact ((hp a).add (hg a)).div (continuous_const.add
    (continuous_finsetSum _ fun b _ => hg b)) fun _ => ne_of_gt
      (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_right _ _))

end Simplex

variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- The finite normal-form Nash theorem for independent rows at a state. -/
theorem exists_stage_nash (s₀ : S) [∀ i, Nonempty (A s₀ i)]
    (f : I → JointAction A s₀ → ℝ) :
    ∃ x : MixedRow A s₀, ∀ i a,
      (FinDist.productD (soloRow x i a)).expect (f i) ≤ (FinDist.productD x).expect (f i) := by
  classical
  let J := Σ i, A s₀ i
  let p : MixedRow A s₀ := fun i => FinDist.pure (Classical.arbitrary _)
  let R := fun (u : J → ℝ) (i : I) => toSimplex (p i) (fun a => u ⟨i, a⟩)
  let v := fun (u : J → ℝ) (i : I) (a : A s₀ i) =>
    (FinDist.productD (soloRow (R u) i a)).expect (f i)
  have hR (i : I) (a : A s₀ i) : Continuous fun u => (R u i).pmf a :=
    (continuous_toSimplex (p i) a).comp (continuous_pi fun b => continuous_apply (⟨i, b⟩ : J))
  have hv (i : I) (a : A s₀ i) : Continuous fun u => v u i a := by
    refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ continuous_const
    refine continuous_finsetProd _ fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [soloRow, Function.update_self]
      exact continuous_const
    · simp only [soloRow, Function.update_of_ne hj]
      exact hR j (b j)
  let Q := fun (u : J → ℝ) (i : I) => gainUpdate (R u i) (v u i)
  let F := fun (u : J → ℝ) (j : J) => (Q u j.1).pmf j.2
  have hF : Continuous F := continuous_pi fun j => continuous_gainUpdate
    (fun u => R u j.1) (fun u => v u j.1) (hR j.1) (hv j.1) j.2
  have hb (u : J → ℝ) (j : J) : F u j ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨(Q u j.1).nonneg _, (single_le_sum (fun a _ => (Q u j.1).nonneg a)
      (mem_univ j.2)).trans (Q u j.1).sum_one.le⟩
  obtain ⟨u, hu⟩ := finite_fixedPoint F hF hb
  refine ⟨R u, fun i a => ?_⟩
  have hi : R u i = Q u i := by
    have he : (fun b : A s₀ i => u ⟨i, b⟩) = (Q u i).pmf := funext fun b => congrFun hu ⟨i, b⟩
    unfold R
    rw [he]
    exact toSimplex_pmf _ _
  have hm := FinDist.expect_productD_update (R u) i (R u i) (f i)
  rw [Function.update_eq_self] at hm
  rw [hm]
  exact gainUpdate_optimal (R u i) (v u i) hi a

variable [Fintype S] [DecidableEq S] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}

/-- Every continuation vector has an auxiliary Nash equilibrium. -/
theorem exists_auxNash (G : Game A) (s₀ : S) (D : I → ℝ) :
    ∃ x, AuxNash G s₀ x D := by
  let f := fun i b => exitReward G s₀ i b - exitProb G s₀ b * D i
  obtain ⟨x, hx⟩ := exists_stage_nash s₀ f
  refine ⟨x, fun i => le_antisymm ?_ ?_⟩
  · exact Finset.sup'_le _ _ fun a _ => add_le_add le_rfl (hx i a)
  · have hm := FinDist.expect_productD_update x i (x i) (f i)
    rw [Function.update_eq_self] at hm
    change D i + (FinDist.productD x).expect (f i) ≤ _
    rw [hm, ← FinDist.expect_const (x i) (D i), ← FinDist.expect_add]
    refine FinDist.expect_le_const _ fun a => ?_
    rw [FinDist.expect_const]
    exact Finset.le_sup' (f := fun b => D i + soloScore G s₀ x i b (D i)) (mem_univ a)

/-- The price minimum therefore supplies an actual safe product. -/
theorem PriceMinimum.exists_safe (hm : PriceMinimum G s₀ ℓ h W D) :
    ∃ x, IsSafeProduct G s₀ x ∧ ∀ i, bestSoloReceiptLe G s₀ x i (D i) := by
  obtain ⟨x, hx⟩ := exists_auxNash G s₀ D
  exact ⟨x, hm.safe x hx⟩

/-- A game with no exits needs no component argument: a live Nash equilibrium
passes the live test by the lower minmax inequality, and all exit scores vanish. -/
theorem strict_floor_no_exit (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    (hz : ∀ b, exitProb G s₀ b = 0) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2) := by
  have hs (y : MixedRow A s₀) : IsSafeProduct G s₀ y := by
    unfold IsSafeProduct hazard
    rw [show exitProb G s₀ = fun _ => 0 from funext hz, FinDist.expect_const]
  have he (y : MixedRow A s₀) (i : I) (z : ℝ) :
      (FinDist.productD y).expect (fun b => exitReward G s₀ i b - exitProb G s₀ b * z) = 0 := by
    have hr (b) := exitReward_eq_zero_of_exitProb_eq_zero (hz b) i
    simp only [hr, hz, zero_mul, sub_zero, FinDist.expect_const]
  obtain ⟨x, hx⟩ := exists_stage_nash s₀ (G.stageGame s₀).payoff
  refine ⟨x, ⟨hs x, fun i _ => ⟨?_, fun j _ c => (he (soloRow x j c) i _).ge⟩⟩,
    fun i a ha => absurd (hs (soloRow x i a)) ha.ne'⟩
  obtain ⟨u, hu, hr⟩ := (hl i).2.2 (ℓ i - h / 4) (by linarith)
  obtain ⟨a, ha⟩ := hr u hu.le le_rfl x
  unfold soloScore at ha
  rw [he, zero_add] at ha
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right ha hu)).trans (hx i a)

/-- The two-guarantee distribution can only be the existing row when the
player has just one safe reply. Thus every noncontroller passes protection. -/
theorem protects_noncontroller {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    {i : I} (hi : ¬ IsController G s₀ x i) (hl : HasLowerMinmax G s₀ i (ℓ i))
    {z : I → ℝ} (hz : z i ≤ ℓ i) (hr : bestSoloReceiptLt G s₀ x i (z i)) :
    ProtectsPlayer G s₀ x z i := by
  have hlt : bestSoloReceiptLt G s₀ x i (ℓ i) := fun a ha =>
    (soloScore_anti_z G s₀ x i a hz).trans_lt (hr a ha)
  obtain ⟨t, ht, hm, ho⟩ := exists_two_guarantees_of_hasLowerMinmax hx hlt hl
  obtain ⟨c, hc, hp⟩ := unique_safe_reply hx hi
  have he : t = x i := by
    have hsingle (p : FinDist (A s₀ i))
        (hs : ∀ a, 0 < p.pmf a → soloHazard G s₀ x i a = 0) :
        p = (soloRow x i c) i := by
      classical
      have h0 (a) (ha : a ≠ c) : p.pmf a = 0 := by
        refine le_antisymm (not_lt.mp fun h => ?_) (p.nonneg a)
        exact (hp a ha).ne' (hs a h)
      have h1 := p.sum_one
      rw [sum_eq_single c (fun a _ ha => h0 a ha) (by simp)] at h1
      ext a
      rw [soloRow, Function.update_self]
      by_cases h : a = c
      · subst a; simp [FinDist.pure, h1]
      · simp [FinDist.pure, Ne.symm h, h0 a h]
    exact (hsingle t ht).trans (congrFun hc i)
  subst t
  rw [expect_soloLiveMean_eq_liveMean] at hm
  refine ⟨hz.trans hm, fun j hji c' => ?_⟩
  have h := ho j hji c'
  have hu : Function.update (soloRow x j c') i (x i) = soloRow x j c' := by
    have heq : soloRow x j c' i = x i := Function.update_of_ne hji.symm _ _
    exact (congrArg (Function.update (soloRow x j c') i) heq.symm).trans
      (Function.update_eq_self ..)
  rw [hu] at h
  exact h.trans (FinDist.expect_mono _ fun b => sub_le_sub_left
    (mul_le_mul_of_nonneg_left hz (exitProb_nonneg G s₀ b)) _)

/-- On a face with no controllers, the price-minimizing equilibrium is protected.
The solo receipt bound here is at D, and may still exceed the lower corner. -/
theorem protected_at_minimum_of_no_controllers
    (hm : PriceMinimum G s₀ ℓ h W D) (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    (hiso : ∀ y, IsSafeProduct G s₀ y → ∀ i, ¬ IsController G s₀ y i) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLe G s₀ x i (D i) := by
  obtain ⟨x, hx, hv⟩ := hm.exists_safe
  exact ⟨x, ⟨hx, fun i => protects_noncontroller (z := fun i => ℓ i - h / 4) hx (hiso x hx i)
    (hl i).2.2 (show ℓ i - h / 4 ≤ ℓ i by linarith)⟩, hv⟩

/-- Controller tests suffice, since the lower minmax argument handles the remaining players. -/
theorem protected_of_controller_tests {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    (hc : ∀ i, IsController G s₀ x i → bestSoloReceiptLt G s₀ x i (ℓ i - h / 4) →
      ProtectsPlayer G s₀ x (fun j => ℓ j - h / 4) i) :
    IsProtectedSafe G s₀ x (fun j => ℓ j - h / 4) := by
  refine ⟨hx, fun i hi => ?_⟩
  by_cases hci : IsController G s₀ x i
  · exact hc i hci hi
  · exact protects_noncontroller (z := fun j => ℓ j - h / 4) hx hci (hl i).2.2
      (by linarith) hi

/-- Section 4.2, inequality (4) for two realizable suffixes. The signaling
player can force either suffix. Only that player's coordinate must agree.
The hypotheses describe the outcomes of the signal, including off-path replies. -/
theorem slice_price_le {E : I → ℝ} {k : I} (hk : D k = E k)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : 0 ≤ W)
    {d e m : ℕ} {r s u : History A → MixedRow A s₀}
    (hD : ∀ i, treeBestResp G s₀ r ℓ i d [] ≤ D i + h)
    (hE : ∀ i, treeBestResp G s₀ s ℓ i e [] ≤ E i + h)
    (hb : treeStayProb G s₀ u m [] ≤
      (1 - t) * treeStayProb G s₀ r d [] + t * treeStayProb G s₀ s e [])
    (hp : ∀ i, treePayoff G s₀ u ℓ i m [] =
      (1 - t) * treePayoff G s₀ r ℓ i d [] + t * treePayoff G s₀ s ℓ i e [])
    (hs : treeBestResp G s₀ u ℓ k m [] ≤
      max (treeBestResp G s₀ r ℓ k d []) (treeBestResp G s₀ s ℓ k e []))
    (ho : ∀ i, i ≠ k → treeBestResp G s₀ u ℓ i m [] ≤
      (1 - t) * treeBestResp G s₀ r ℓ i d [] + t * treeBestResp G s₀ s ℓ i e []) :
    treePrice G s₀ ℓ (fun i => (1 - t) * D i + t * E i) h W ≤
      (1 - t) * treeBase G s₀ ℓ D d r + t * treeBase G s₀ ℓ E e s := by
  have ht0 := sub_nonneg.mpr ht'
  let F := fun i => (1 - t) * D i + t * E i
  have hresp (i) : treeBestResp G s₀ u ℓ i m [] ≤ F i + h := by
    unfold F
    by_cases hi : i = k
    · subst i
      rw [hk, show (1 - t) * E k + t * E k = E k by ring]
      exact hs.trans (max_le (hk ▸ hD k) (hE k))
    · refine (ho i hi).trans ?_
      convert add_le_add (mul_le_mul_of_nonneg_left (hD i) ht0)
        (mul_le_mul_of_nonneg_left (hE i) ht) using 1
      ring
  have hz : treePenalty G s₀ ℓ F h m u = 0 := by
    exact sum_eq_zero fun i _ => max_eq_right (by linarith [hresp i])
  refine (treePrice_le_cost G s₀ ℓ F h hw m u).trans ?_
  rw [treeCost, hz, mul_zero, add_zero]
  unfold treeBase
  rw [mul_add, mul_add t, add_add_add_comm, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine add_le_add hb (sum_le_sum fun i _ => ?_)
  rw [hp, show (1 - t) * treePayoff G s₀ r ℓ i d [] + t * treePayoff G s₀ s ℓ i e [] - F i =
    (1 - t) * (treePayoff G s₀ r ℓ i d [] - D i) +
    t * (treePayoff G s₀ s ℓ i e [] - E i) by unfold F; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht]

/-- Continuous local descent through feasible prices, including boundary inputs. -/
def PriceDescentAt (P : Set (I → ℝ)) (L : (I → ℝ) → ℝ) (D : I → ℝ) : Prop :=
  ∃ U : Set (I → ℝ), IsOpen U ∧ D ∈ U ∧ ∃ τ : ℝ, 0 < τ ∧
    ∃ Y : ((I → ℝ) × ℝ) → I → ℝ, Continuous Y ∧
      ∀ z ∈ P ∩ U, Y (z, 0) = z ∧ ∀ t ∈ Set.Ioc 0 τ, Y (z, t) ∈ P ∧ L (Y (z, t)) < L z

omit [DecidableEq S] [∀ s i, Nonempty (A s i)] in
/-- Section 4.2 after (4). A cheaper endpoint on the same slice can be
moved continuously with the input, even on a lower or upper face. -/
theorem slice_min_of_no_descent {L : (I → ℝ) → ℝ} (hc : Continuous L)
    (hnd : ¬ PriceDescentAt (priceBox G ℓ h) L D)
    {U : Set (I → ℝ)} (hu : IsOpen U) (hd : D ∈ U)
    {τ : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) {k : I}
    (hj : ∀ z ∈ priceBox G ℓ h ∩ U, ∀ w ∈ priceBox G ℓ h ∩ U, z k = w k →
      ∀ t ∈ Set.Ioc 0 τ, L ((1 - t) • z + t • w) ≤ (1 - t) * L z + t * L w)
    {E : I → ℝ} (he : E ∈ priceBox G ℓ h ∩ U) (hk : D k = E k) :
    L D ≤ L E := by
  by_contra! hlt
  let w (z : I → ℝ) := Function.update E k (z k)
  have hw : Continuous w :=
    (continuous_update (A := fun _ : I => ℝ) k).comp
      (continuous_const.prodMk (continuous_apply k))
  have hdw : w D = E := by unfold w; rw [hk, Function.update_eq_self]
  let Y := fun p : (I → ℝ) × ℝ => (1 - p.2) • p.1 + p.2 • w p.1
  have hY : Continuous Y := ((continuous_const.sub continuous_snd).smul continuous_fst).add
    (continuous_snd.smul (hw.comp continuous_fst))
  apply hnd
  refine ⟨U ∩ (w ⁻¹' U ∩ {z | L (w z) < L z}),
    hu.inter ((hu.preimage hw).inter (isOpen_lt (hc.comp hw) hc)),
    ⟨hd, show w D ∈ U by rw [hdw]; exact he.2, show L (w D) < L D by rwa [hdw]⟩,
    τ, ht, Y, hY, ?_⟩
  rintro z ⟨hz, hzU, hwU, hcheaper⟩
  have hbox : w z ∈ priceBox G ℓ h := by
    constructor <;> intro i <;> by_cases hi : i = k
    · subst i; simpa [w] using hz.1 k
    · simpa [w, hi] using he.1.1 i
    · subst i; simpa [w] using hz.2 k
    · simpa [w, hi] using he.1.2 i
  refine ⟨by simp [Y], fun t htime => ?_⟩
  have hconv : Convex ℝ (priceBox G ℓ h) := convex_Icc _ _
  refine ⟨hconv hz hbox (sub_nonneg.mpr (htime.2.trans ht1)) htime.1.le (by ring), ?_⟩
  refine (hj z ⟨hz, hzU⟩ (w z) ⟨hbox, hwU⟩ (by simp [w]) t htime).trans_lt ?_
  change L (w z) < L z at hcheaper
  linarith [mul_lt_mul_of_pos_left hcheaper htime.1]

/-- Hit the first binding floor on the segment to the joint exit receipt.
All harmed binding coordinates stay feasible and at least one controller ties.
The two named players are controllers already, so the first-floor implication
only needs to handle a third player. -/
theorem first_floor_segment (hf : FirstFloor G s₀ ℓ h) (hd : D ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    {i j : I} (hij : i ≠ j) (hi : IsController G s₀ x i) (hj : IsController G s₀ x j)
    (a : A s₀ i) (b : A s₀ j) (ha : soloHazard G s₀ x i a = 0)
    (hb : soloHazard G s₀ x j b = 0)
    (hp : 0 < hazard G s₀ (soloRow (soloRow x i a) j b))
    {R z : I → ℝ} (hr : ∀ k, expectedExitReward G s₀ (soloRow (soloRow x i a) j b) k =
      hazard G s₀ (soloRow (soloRow x i a) j b) * R k)
    (hz : z ∈ priceBox G ℓ h) (hne : ∃ k, D k = ℓ k - h / 2 ∧ R k < D k) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      (∀ l, D l = ℓ l - h / 2 → D l ≤ (1 - t) * z l + t * R l) ∧
      ∃ k, IsController G s₀ x k ∧ D k = ℓ k - h / 2 ∧
        (1 - t) * z k + t * R k = D k := by
  classical
  let T := univ.filter fun k => D k = ℓ k - h / 2 ∧ R k < D k
  let ratio (l) := (z l - D l) / (z l - R l)
  have hT : T.Nonempty := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
  obtain ⟨k, hk, hmin⟩ := T.exists_min_image ratio hT
  obtain ⟨he, hlt⟩ := (mem_filter.mp hk).2
  have hzk : D k ≤ z k := by rw [he]; exact hz.1 k
  have hpos : 0 < z k - R k := by linarith
  have hc : IsController G s₀ x k := by
    by_cases hik : i = k
    · exact hik ▸ hi
    by_cases hjk : j = k
    · exact hjk ▸ hj
    exact hf D hd x hx hv i j k hij hik hjk he a b ha hb hp
      ((hr k).trans_lt (mul_lt_mul_of_pos_left hlt hp))
  have ht := div_nonneg (sub_nonneg.mpr hzk) hpos.le
  have ht' : ratio k < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  refine ⟨ratio k, ⟨ht, ht'⟩, ?_, k, hc, he, ?_⟩
  · intro l hl
    have hzl : D l ≤ z l := by rw [hl]; exact hz.1 l
    by_cases hrl : R l < D l
    · have hm := hmin l (mem_filter.mpr ⟨mem_univ _, hl, hrl⟩)
      have hmul : ratio k * (z l - R l) ≤ z l - D l :=
        (le_div_iff₀ (by linarith : 0 < z l - R l)).mp hm
      linarith
    · have h0 : 0 ≤ ratio k := ht
      nlinarith
  · have hmul : ratio k * (z k - R k) = z k - D k := div_mul_cancel₀ _ hpos.ne'
    linarith

/-- Choose the controller's split on a safe line. The choice is made before
testing whether the new product has acquired a second controller. -/
theorem exists_line_target {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hl : HasLimitingMinmax G s₀ ℓ) (i : I) :
    ∃ t : FinDist (A s₀ i), IsSafeProduct G s₀ (Function.update x i t) ∧
      (bestSoloReceiptLt G s₀ (Function.update x i t) i (ℓ i) →
        ProtectsPlayer G s₀ (Function.update x i t) ℓ i) := by
  by_cases hrec : bestSoloReceiptLt G s₀ x i (ℓ i)
  · obtain ⟨t, hs, hm, ho⟩ :=
      exists_two_guarantees_of_hasLowerMinmax hx hrec (hl i).2.2
    refine ⟨t, ?_, fun _ => ⟨?_, ?_⟩⟩
    · unfold IsSafeProduct hazard
      rw [FinDist.expect_productD_update]
      refine sum_eq_zero fun a _ => ?_
      rcases (t.nonneg a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul]
      · exact mul_eq_zero_of_right _ (hs a ha)
    · unfold liveMean
      rw [FinDist.expect_productD_update]
      exact hm
    · intro j hji c
      unfold soloRow
      rw [Function.update_comm hji.symm]
      exact ho j hji c
  · exact ⟨x i, by rw [Function.update_eq_self]; exact hx,
      by rw [Function.update_eq_self]; exact fun h => (hrec h).elim⟩

end Uniform.Frontier.Cardozo
