/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Fractional
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Convergence after ramification and real-analytic implicit branches -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology Polynomial
open Uniform.MathEconLib991 Uniform.Phase11.SemialgCurve
namespace Uniform.Phase12

/-- A geometric majorant gives absolute convergence in the ramified coordinate. -/
theorem rootSeries {a : ℕ → ℝ} {C R t : ℝ}
    (ha : ∀ n, |a n| ≤ C * R ^ n) (ht : R * |t| < 1) (hr : 0 ≤ R) :
    Summable (fun n => |a n * t ^ n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg hr (abs_nonneg t)) ht).mul_left C)
  intro n
  rw [abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

/-- A geometric coefficient bound `|a n| ≤ C * R ^ n` (`0 ≤ R`) guarantees that the real
power series `t ↦ ∑' n, a n * t ^ n` is real-analytic at `0`. -/
theorem analyticAt_tsum_of_geom_bound {a : ℕ → ℝ} {C R : ℝ}
    (ha : ∀ n, |a n| ≤ C * R ^ n) (hr : 0 ≤ R) :
    AnalyticAt ℝ (fun t : ℝ => ∑' n, a n * t ^ n) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let r₀ : NNReal := ⟨1 / (2 * (R + 1)), by positivity⟩
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
    change 0 < 1 / (2 * (R + 1))
    positivity
  have hmul_lt : R * |(r₀ : ℝ)| < 1 := by
    rw [abs_of_pos hr₀_pos]
    change R * (1 / (2 * (R + 1))) < 1
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  have hr_le : (r₀ : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    have hsum := rootSeries ha hmul_lt hr
    refine hsum.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos hr₀_pos]
  have hball : HasFPowerSeriesOnBall (fun t : ℝ => ∑' n, a n * t ^ n) p 0 r₀ :=
    { r_le := hr_le
      r_pos := ENNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos)
      hasSum := fun {y} hy => by
        rw [zero_add]
        have hy_abs : |y| < (r₀ : ℝ) := by
          simpa [Metric.mem_eball, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_lt_coe_iff] using hy
        have hyt : R * |y| < 1 := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hy_abs.le hr)
          (by simpa [abs_of_pos hr₀_pos] using hmul_lt)
        have hsum : Summable (fun n => a n * y ^ n) :=
          (rootSeries ha hyt hr).of_abs
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
          hsum.hasSum }
  exact hball.analyticAt

/-- Any ramified curve `v (t ^ q)` matching a geometrically bounded power series on `(0, r₀)`
admits an analytic extension `f` at `0` satisfying the frontier ramification target. -/
theorem ramifiedBranch_analyticAt_of_geom_bound (v : ℝ → ℝ) {q : ℕ} {d r₀ C R : ℝ}
    {a : ℕ → ℝ} (hq : 0 < q) (hd : 0 < d) (hr₀ : 0 < r₀) (hr : 0 ≤ R)
    (ha : ∀ n, |a n| ≤ C * R ^ n)
    (heq : ∀ t ∈ Set.Ioo 0 r₀, v (t ^ q) = ∑' n, a n * t ^ n) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  let r : ℝ := min r₀ (min (d / 2) 1)
  have hr_pos : 0 < r := lt_min hr₀ (lt_min (half_pos hd) one_pos)
  refine ⟨r, fun t => ∑' n, a n * t ^ n, hr_pos, analyticAt_tsum_of_geom_bound ha hr, ?_⟩
  intro t ht
  have ht_r₀ : t < r₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_d2 : t < d / 2 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_one : t < 1 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have htq_le : t ^ q ≤ t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hpow : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht_one.le
    nlinarith [ht.1]
  exact ⟨lt_of_le_of_lt htq_le (by linarith), heq t ⟨ht.1, ht_r₀⟩⟩

/-- Every bivariate polynomial `P ∈ ℝ[λ][Y]` defines a real-analytic function on `ℝ × ℝ`. -/
theorem analyticAt_evalBiv (P : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => evalBiv P w.1 w.2) z := by
  have hfun : (fun w : ℝ × ℝ => evalBiv P w.1 w.2) =
      fun w : ℝ × ℝ =>
        ∑ j ∈ Finset.range (P.natDegree + 1),
          (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
            (P.coeff j).coeff k * w.1 ^ k) * w.2 ^ j := by
    funext w
    rw [evalBiv_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine AnalyticAt.mul ?_ (analyticAt_snd.pow j)
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  exact analyticAt_const.mul (analyticAt_fst.pow k)

/-- Exact Fréchet derivative of `w ↦ evalBiv P w.1 w.2` at `(t₀, y₀)`. -/
theorem hasFDerivAt_evalBiv (P : Polynomial (Polynomial ℝ)) (t₀ y₀ : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => evalBiv P w.1 w.2)
      (evalBiv (derivL P) t₀ y₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        evalBiv (derivY P) t₀ y₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t₀, y₀) := by
  have hfun : (fun w : ℝ × ℝ => evalBiv P w.1 w.2) =
      fun w : ℝ × ℝ =>
        ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval w.1 * w.2 ^ j := by
    funext w
    exact evalBiv_eq_sum P w.1 w.2
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      HasFDerivAt (fun w : ℝ × ℝ => (P.coeff j).eval w.1 * w.2 ^ j)
        (((Polynomial.derivative (P.coeff j)).eval t₀ * y₀ ^ j) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((P.coeff j).eval t₀ * ((j : ℝ) * y₀ ^ (j - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t₀, y₀) := by
    intro j _
    have hf1 : HasFDerivAt (fun w : ℝ × ℝ => (P.coeff j).eval w.1)
        ((Polynomial.derivative (P.coeff j)).eval t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, y₀) := by
      have hd1 : HasDerivAt (fun x : ℝ => (P.coeff j).eval x)
          ((Polynomial.derivative (P.coeff j)).eval t₀) t₀ :=
        Polynomial.hasDerivAt (P.coeff j) t₀
      have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, y₀))
      exact hd1.comp_hasFDerivAt (t₀, y₀) hf
    have hf2 : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ j)
        (((j : ℝ) * y₀ ^ (j - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, y₀) := by
      have hd2 : HasDerivAt (fun y : ℝ => y ^ j) ((j : ℝ) * y₀ ^ (j - 1)) y₀ :=
        hasDerivAt_pow j y₀
      have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, y₀))
      exact hd2.comp_hasFDerivAt (t₀, y₀) hs
    convert hf1.mul hf2 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  convert hsum using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have hdy : evalBiv (derivY P) t₀ y₀ =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval t₀ * ((j : ℝ) * y₀ ^ (j - 1)) := by
    unfold derivY evalBiv
    have hderiv_map :
        (Polynomial.derivative (P.map (Polynomial.evalRingHom t₀))).eval y₀ =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * ((j : ℝ) * y₀ ^ (j - 1)) := by
      have hhd := Polynomial.hasDerivAt (P.map (Polynomial.evalRingHom t₀)) y₀
      have hsum_d : HasDerivAt
          (fun y : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * y ^ j)
          (∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * ((j : ℝ) * y₀ ^ (j - 1))) y₀ := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        simpa using (hasDerivAt_pow j y₀).const_mul ((P.map (Polynomial.evalRingHom t₀)).coeff j)
      have hfeq : (fun y : ℝ => (P.map (Polynomial.evalRingHom t₀)).eval y) =
          fun y : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * y ^ j := by
        funext y
        exact Polynomial.eval_eq_sum_range' (p := P.map (Polynomial.evalRingHom t₀))
          (n := P.natDegree + 1)
          (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)) y
      rw [hfeq] at hhd
      exact hhd.unique hsum_d
    rw [← Polynomial.derivative_map]
    simpa [Polynomial.coeff_map] using hderiv_map
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [evalBiv_derivL, hdy, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-- **Real-Analytic Implicit Function Theorem for Simple Bivariate Polynomial Branches:**
If `P(0, y₀) = 0`, `∂_Y P(0, y₀) ≠ 0`, and a curve `u` on `(0, d)` satisfies `u t → y₀` as
`t → 0⁺` and `P(t, u t) = 0`, then there exist `r > 0` and a real-analytic function `f` at `0`
with `f 0 = y₀` such that `u t = f t` on `(0, r)`. -/
theorem analyticBranch_of_simple_root
    (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) {d y₀ : ℝ}
    (hd : 0 < d)
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 y₀))
    (hroot : evalBiv P 0 y₀ = 0)
    (hderiv : evalBiv (derivY P) 0 y₀ ≠ 0)
    (hvan : ∀ t ∈ Set.Ioo 0 d, evalBiv P t (u t) = 0) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧ f 0 = y₀ ∧
      ∀ t ∈ Set.Ioo 0 r, t < d ∧ u t = f t := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, evalBiv P w.1 w.2)
  have hΦ_an : AnalyticAt ℝ Φ (0, y₀) :=
    (analyticAt_fst (𝕜 := ℝ)).prod (analyticAt_evalBiv P (0, y₀))
  obtain ⟨p, hp⟩ := hΦ_an
  let a : ℝ := evalBiv (derivL P) 0 y₀
  let b : ℝ := evalBiv (derivY P) 0 y₀
  have hb : b ≠ 0 := hderiv
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w => (w.1, a * w.1 + b * w.2)
        map_add' := fun x y => by
          ext
          · rfl
          · dsimp; ring
        map_smul' := fun c x => by
          ext
          · rfl
          · dsimp; ring
        invFun := fun w => (w.1, (w.2 - a * w.1) / b)
        left_inv := fun w => by
          ext
          · rfl
          · dsimp; field_simp [hb]; ring
        right_inv := fun w => by
          ext
          · rfl
          · dsimp; field_simp [hb]; ring }
  have hΦ_fderiv : HasFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, y₀) := by
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, y₀))
    have h2 := hasFDerivAt_evalBiv P 0 y₀
    convert h1.prodMk h2 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [e, a, b]
  have hp_strict := hp.hasStrictFDerivAt
  have hlin_eq : continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ) (p 1) =
      (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    hp_strict.hasFDerivAt.unique hΦ_fderiv
  have hΦ_strict : HasStrictFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, y₀) := by
    rwa [hlin_eq] at hp_strict
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm e := by
    have := congrArg (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm hlin_eq
    simpa using this
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hmem_src : (0, y₀) ∈ φ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hφ_eq : ∀ w, φ w = Φ w := fun _ => rfl
  have hφ_0 : φ (0, y₀) = (0, 0) := by
    simp [hφ_eq, Φ, hroot]
  have hsymm_ps : HasFPowerSeriesAt φ.symm (p.leftInv e (0, y₀)) (φ (0, y₀)) :=
    φ.hasFPowerSeriesAt_symm hmem_src hp hp1
  have hsymm_an : AnalyticAt ℝ φ.symm (0, 0) := by
    rw [hφ_0] at hsymm_ps
    exact hsymm_ps.analyticAt
  let f : ℝ → ℝ := fun t => (φ.symm (t, 0)).2
  have hf_an : AnalyticAt ℝ f 0 := by
    have hpair : AnalyticAt ℝ (fun t : ℝ => (t, (0 : ℝ))) 0 :=
      (analyticAt_id (𝕜 := ℝ)).prod (analyticAt_const (𝕜 := ℝ))
    have hcomp : AnalyticAt ℝ (fun t : ℝ => φ.symm (t, (0 : ℝ))) 0 :=
      hsymm_an.comp (f := fun t : ℝ => (t, (0 : ℝ))) hpair
    exact (analyticAt_snd (𝕜 := ℝ)).comp (f := fun t : ℝ => φ.symm (t, (0 : ℝ))) hcomp
  have hf_0 : f 0 = y₀ := by
    dsimp only [f]
    rw [← hφ_0, φ.left_inv hmem_src]
  have htend_pair : Tendsto (fun t : ℝ => (t, u t)) (𝓝[>] 0) (𝓝 (0, y₀)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).prodMk_nhds hlim
  have hev_src : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t, u t) ∈ φ.source :=
    htend_pair.eventually (φ.open_source.mem_nhds hmem_src)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_src)
  let r : ℝ := min d δ
  have hr_pos : 0 < r := lt_min hd hδ_pos
  refine ⟨r, f, hr_pos, hf_an, hf_0, fun t ht => ?_⟩
  have ht_d : t < d := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht_δ
  have hsrc_t : (t, u t) ∈ φ.source := hδ hdist ht.1
  have hval_t : φ (t, u t) = (t, 0) := by
    simp [hφ_eq, Φ, hvan t ⟨ht.1, ht_d⟩]
  have hinv := φ.left_inv hsrc_t
  rw [hval_t] at hinv
  exact ⟨ht_d, by simp [f, hinv]⟩

/-- **Ramified Real-Analytic Implicit Branch Theorem:**
If after ramification `l = t ^ q` (`0 < q`) a curve `v` satisfies a bivariate polynomial
relation `P(t, v (t ^ q)) = 0` with `P(0, y₀) = 0` and simple root `∂_Y P(0, y₀) ≠ 0`, then
there exist `r > 0` and a real-analytic function `f` at `0` such that `t ^ q < d` and
`v (t ^ q) = f t` for all `t ∈ Set.Ioo 0 r`. -/
theorem analyticRamifiedBranch_of_simple_root
    (P : Polynomial (Polynomial ℝ)) (v : ℝ → ℝ) {q : ℕ} {d y₀ : ℝ}
    (hq : 0 < q) (hd : 0 < d)
    (hlim : Tendsto v (𝓝[>] 0) (𝓝 y₀))
    (hroot : evalBiv P 0 y₀ = 0)
    (hderiv : evalBiv (derivY P) 0 y₀ ≠ 0)
    (hvan : ∀ t : ℝ, 0 < t → t ^ q < d → evalBiv P t (v (t ^ q)) = 0) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧ f 0 = y₀ ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  let d₁ : ℝ := min (d / 2) 1
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hd) one_pos
  have hpow_lt : ∀ {t : ℝ}, 0 < t → t < d₁ → t ^ q < d := by
    intro t ht0 htd₁
    have ht1 : t < 1 := lt_of_lt_of_le htd₁ (min_le_right _ _)
    have htd2 : t < d / 2 := lt_of_lt_of_le htd₁ (min_le_left _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hm : t ^ m ≤ 1 := pow_le_one₀ ht0.le ht1.le
    nlinarith
  have hpow_tend : Tendsto (fun t : ℝ => t ^ q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun t : ℝ => t ^ q) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) :=
        (continuous_pow q).continuousAt
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hq)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos ht q
  obtain ⟨r, f, hr_pos, hf_an, hf_0, hmatch⟩ :=
    analyticBranch_of_simple_root P (fun t => v (t ^ q)) hd₁_pos
      (hlim.comp hpow_tend) hroot hderiv
      (fun t ht => hvan t ht.1 (hpow_lt ht.1 ht.2))
  exact ⟨r, f, hr_pos, hf_an, hf_0, fun t ht =>
    ⟨hpow_lt ht.1 (hmatch t ht).1, (hmatch t ht).2⟩⟩

end Uniform.Phase12
