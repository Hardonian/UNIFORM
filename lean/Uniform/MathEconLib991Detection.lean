/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core
public import Mathlib.Analysis.Real.Sqrt

/-!
# One-step deviator identification via a weighted supermartingale

A finite one-step decision tree (root with an owner -- a player or Nature -- a finite
transition distribution to leaves, and marked/unmarked leaves) carrying the weighted
supermartingale potential of Alon, Gunby, He, Shmaya and Solan (2024).

The root potential is `c^2 * p + (n - 1)`, the leaf potential at a marked leaf blamed on
another player is at least `2 * c`, and optimizing `c` gives the
`sqrt((n - 1) * p)` detection bound.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u

/-- One-step finite decision tree with an owner (`none` means Nature), a finite
transition distribution to leaves, and a Boolean marking of leaves. -/
structure OneStepTree (N : ℕ) (A : Type u) [Fintype A] where
  /-- Owner of the root move; `none` denotes Nature. -/
  owner : Option (Fin N)
  /-- Baseline transition distribution over the leaves. -/
  trans : FinDist A
  /-- Marked (`true`) or unmarked (`false`) leaf. -/
  marked : A → Bool

namespace OneStepTree

variable {N : ℕ} {A : Type u} [Fintype A]

/-- Root weight vector: all players start with factor `1`. -/
def rootLambda (N : ℕ) : Fin N → ℝ := fun _ => 1

/-- Indicator of a marked leaf as a real number. -/
def markIndicator (T : OneStepTree N A) (a : A) : ℝ :=
  if T.marked a then 1 else 0

/-- Baseline mark probability `p`. -/
def baselineMarkProb (T : OneStepTree N A) : ℝ :=
  T.trans.expect T.markIndicator

/-- Edge likelihood factor `pi(h') / pi(h)`, with the convention `1` when `p = 0`. -/
def edgeFactor (T : OneStepTree N A) (a : A) : ℝ :=
  if T.baselineMarkProb = 0 then 1 else T.markIndicator a / T.baselineMarkProb

/-- Leaf weight vector: the root weight of the owner is multiplied by the edge factor. -/
def leafLambda (T : OneStepTree N A) (a : A) : Fin N → ℝ :=
  match T.owner with
  | none => rootLambda N
  | some k => fun j => if j = k then rootLambda N j * T.edgeFactor a else rootLambda N j

/-- Weighted supermartingale potential for deviator `i` and scale `c`. -/
def potential (i : Fin N) (c π : ℝ) (lam : Fin N → ℝ) : ℝ :=
  (if π = 0 then 0 else c ^ 2 * π / lam i) + ∑ j ∈ Finset.univ.erase i, lam j

/-- Root potential `M_0`. -/
def rootPotential (T : OneStepTree N A) (i : Fin N) (c : ℝ) : ℝ :=
  potential i c T.baselineMarkProb (rootLambda N)

/-- Leaf potential. -/
def leafPotential (T : OneStepTree N A) (i : Fin N) (c : ℝ) (a : A) : ℝ :=
  potential i c (T.markIndicator a) (T.leafLambda a)

/-- A player maximizing a weight vector over `Fin N`. -/
def blameLeaf (hN : 0 < N) (lam : Fin N → ℝ) : Fin N :=
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Classical.choose (Finset.exists_max_image Finset.univ lam Finset.univ_nonempty)

lemma blameLeaf_spec (hN : 0 < N) (lam : Fin N → ℝ) :
    ∀ j, lam j ≤ lam (blameLeaf hN lam) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_max_image Finset.univ lam Finset.univ_nonempty)
  intro j
  exact hspec.2 j (Finset.mem_univ j)

/-- Public blame rule: the first zero-probability draw names its owner (player `0` if
Nature); otherwise the leaf names a player maximizing the product of likelihood factors. -/
def blameAtLeaf (T : OneStepTree N A) (hN : 0 < N) (a : A) : Fin N :=
  if T.trans.pmf a = 0 then
    match T.owner with
    | some k => k
    | none => ⟨0, hN⟩
  else
    blameLeaf hN (T.leafLambda a)

/-- Indicator of the event "mark and blame a player different from `i`". -/
def goodIndicator (T : OneStepTree N A) (hN : 0 < N) (i : Fin N) (a : A) : ℝ :=
  if T.marked a then (if T.blameAtLeaf hN a ≠ i then 1 else 0) else 0

/-- Transition distribution under a deviation by player `i`: at an `i`-owned root the
deviator may choose any distribution; at other roots the baseline transition is used. -/
def nextDist (T : OneStepTree N A) (i : Fin N) (dev : FinDist A) : FinDist A :=
  match T.owner with
  | some k => if k = i then dev else T.trans
  | none => T.trans

lemma markIndicator_nonneg (T : OneStepTree N A) (a : A) : 0 ≤ T.markIndicator a := by
  unfold markIndicator
  split_ifs <;> norm_num

lemma markIndicator_le_one (T : OneStepTree N A) (a : A) : T.markIndicator a ≤ 1 := by
  unfold markIndicator
  split_ifs <;> norm_num

lemma baselineMarkProb_nonneg (T : OneStepTree N A) : 0 ≤ T.baselineMarkProb := by
  unfold baselineMarkProb
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (T.trans.nonneg a) (T.markIndicator_nonneg a)

lemma baselineMarkProb_le_one (T : OneStepTree N A) : T.baselineMarkProb ≤ 1 := by
  unfold baselineMarkProb
  calc ∑ a, T.trans.pmf a * T.markIndicator a
      ≤ ∑ a, T.trans.pmf a * 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (T.markIndicator_le_one a) (T.trans.nonneg a)
    _ = 1 := by simp [T.trans.sum_one]

lemma edgeFactor_nonneg (T : OneStepTree N A) (a : A) : 0 ≤ T.edgeFactor a := by
  unfold edgeFactor
  split_ifs with h
  · norm_num
  · exact div_nonneg (T.markIndicator_nonneg a)
      (le_of_lt (lt_of_le_of_ne T.baselineMarkProb_nonneg (Ne.symm h)))

lemma edgeFactor_pos_of_marked (T : OneStepTree N A) (a : A) (ha : T.marked a = true) :
    0 < T.edgeFactor a := by
  unfold edgeFactor
  split_ifs with hp
  · norm_num
  · have hpos : 0 < T.baselineMarkProb :=
      lt_of_le_of_ne T.baselineMarkProb_nonneg (Ne.symm hp)
    have hmi : T.markIndicator a = 1 := by simp [markIndicator, ha]
    rw [hmi]
    exact div_pos one_pos hpos

lemma leafLambda_nonneg (T : OneStepTree N A) (a : A) :
    ∀ j, 0 ≤ T.leafLambda a j := by
  intro j
  cases h : T.owner with
  | none =>
      simp [leafLambda, h, rootLambda]
  | some k =>
      simp only [leafLambda, h]
      split_ifs with hjk
      · simp only [rootLambda]
        have := T.edgeFactor_nonneg a
        linarith
      · simp [rootLambda]

lemma leafLambda_self_pos (T : OneStepTree N A) (i : Fin N) (a : A)
    (ha : T.marked a = true) :
    0 < T.leafLambda a i := by
  cases h : T.owner with
  | none =>
      simp [leafLambda, h, rootLambda]
  | some k =>
      simp only [leafLambda, h]
      split_ifs with hik
      · subst hik
        simp only [rootLambda]
        have hfac := T.edgeFactor_pos_of_marked a ha
        simpa using hfac
      · simp [rootLambda]

lemma sum_erase_one (i : Fin N) (hN : 0 < N) :
    ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.sum_const]
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [hcard, nsmul_eq_mul]
  rw [mul_one]
  have hN1 : 1 ≤ N := hN
  rw [Nat.cast_sub hN1]
  ring

lemma rootPotential_eq_of_pos (T : OneStepTree N A) (i : Fin N) (c : ℝ)
    (hp : 0 < T.baselineMarkProb) (hN : 0 < N) :
    T.rootPotential i c = c ^ 2 * T.baselineMarkProb + ((N : ℝ) - 1) := by
  unfold rootPotential potential
  have hli : rootLambda N i = (1 : ℝ) := rfl
  simp only [hli, div_one, ite_eq_right (ne_of_gt hp)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (rootLambda N j : ℝ) = (N : ℝ) - 1 := by
    simpa [rootLambda] using sum_erase_one (N := N) i hN
  rw [hsum]

lemma rootPotential_eq_of_zero (T : OneStepTree N A) (i : Fin N) (c : ℝ)
    (hp : T.baselineMarkProb = 0) (hN : 0 < N) :
    T.rootPotential i c = ((N : ℝ) - 1) := by
  unfold rootPotential potential
  simp only [ite_eq_left hp]
  have hsum : ∑ j ∈ Finset.univ.erase i, (rootLambda N j : ℝ) = (N : ℝ) - 1 := by
    simpa [rootLambda] using sum_erase_one (N := N) i hN
  rw [hsum]
  ring


lemma sum_erase_other_update (i k : Fin N) (hk : k ≠ i) (hN : 0 < N) (x : ℝ) :
    ∑ j ∈ Finset.univ.erase i, (if j = k then x else (1 : ℝ)) =
      x + ((N : ℝ) - 2) := by
  have hk_mem : k ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  have hsum := Finset.add_sum_erase (Finset.univ.erase i)
    (fun j => if j = k then x else (1 : ℝ)) hk_mem
  rw [← hsum]
  have hkterm : (if k = k then x else (1 : ℝ)) = x := by simp
  rw [hkterm]
  congr 1
  have hsingle : ∀ j ∈ (Finset.univ.erase i).erase k, (if j = k then x else (1 : ℝ)) = 1 := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [hjk]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const]
  have hcard : ((Finset.univ.erase i).erase k).card = N - 2 := by
    rw [Finset.card_erase_of_mem hk_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
    omega
  rw [hcard, nsmul_eq_mul, mul_one]
  have hKval : k.val < N := k.isLt
  have hIval : i.val < N := i.isLt
  have hne_val : k.val ≠ i.val := by
    intro h; exact hk (Fin.ext h)
  have hN2 : 2 ≤ N := by omega
  rw [Nat.cast_sub hN2]
  ring

lemma leafPotential_owner_self (T : OneStepTree N A) (i : Fin N)
    (howner : T.owner = some i) (c : ℝ) (hN : 0 < N)
    (hp : 0 < T.baselineMarkProb) (a : A) :
    T.leafPotential i c a = c ^ 2 * T.baselineMarkProb * T.markIndicator a +
      ((N : ℝ) - 1) := by
  unfold leafPotential potential
  have hsum : ∑ j ∈ Finset.univ.erase i, (T.leafLambda a j) = ((N : ℝ) - 1) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i, T.leafLambda a j = (1 : ℝ) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [leafLambda, howner, rootLambda, hji]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_erase_one i hN
  rw [hsum]
  by_cases hm : T.marked a
  · have hmi : T.markIndicator a = 1 := by simp [markIndicator, hm]
    have hlam : T.leafLambda a i = 1 / T.baselineMarkProb := by
      simp [leafLambda, howner, rootLambda, edgeFactor, ne_of_gt hp, hmi]
    rw [hmi, hlam]
    simp only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
    have hpne : T.baselineMarkProb ≠ 0 := ne_of_gt hp
    field_simp [hpne]
  · have hmi : T.markIndicator a = 0 := by simp [markIndicator, hm]
    rw [hmi]
    simp

lemma leafPotential_owner_other (T : OneStepTree N A) (hN : 0 < N) (i : Fin N)
    (c : ℝ) (hp : 0 < T.baselineMarkProb) (a : A) {k : Fin N}
    (howner : T.owner = some k) (hk : k ≠ i) :
    T.leafPotential i c a = (c ^ 2 + 1 / T.baselineMarkProb) * T.markIndicator a +
      ((N : ℝ) - 2) := by
  unfold leafPotential potential
  have hsum : ∑ j ∈ Finset.univ.erase i, T.leafLambda a j =
      T.edgeFactor a + ((N : ℝ) - 2) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        T.leafLambda a j = (if j = k then T.edgeFactor a else (1 : ℝ)) := by
      intro j _
      simp [leafLambda, howner, rootLambda]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_erase_other_update i k hk hN (T.edgeFactor a)
  rw [hsum]
  have hli : T.leafLambda a i = (1 : ℝ) := by
    have hik : i ≠ k := Ne.symm hk
    simp [leafLambda, howner, rootLambda, hik]
  rw [hli]
  by_cases hm : T.marked a
  · have hmi : T.markIndicator a = 1 := by simp [markIndicator, hm]
    have hef : T.edgeFactor a = 1 / T.baselineMarkProb := by
      simp [edgeFactor, ne_of_gt hp, hmi]
    rw [hmi, hef]
    simp only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
    have hpne : T.baselineMarkProb ≠ 0 := ne_of_gt hp
    field_simp [hpne]
    ring
  · have hmi : T.markIndicator a = 0 := by simp [markIndicator, hm]
    have hef : T.edgeFactor a = 0 := by
      simp [edgeFactor, ne_of_gt hp, hmi]
    rw [hmi, hef]
    simp

lemma leafPotential_owner_none (T : OneStepTree N A) (hN : 0 < N) (i : Fin N)
    (c : ℝ) (howner : T.owner = none) (a : A) :
    T.leafPotential i c a = c ^ 2 * T.markIndicator a + ((N : ℝ) - 1) := by
  unfold leafPotential potential
  have hsum : ∑ j ∈ Finset.univ.erase i, T.leafLambda a j = ((N : ℝ) - 1) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i, T.leafLambda a j = (1 : ℝ) := by
      intro j _
      simp [leafLambda, howner, rootLambda]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_erase_one i hN
  rw [hsum]
  have hli : T.leafLambda a i = (1 : ℝ) := by
    simp [leafLambda, howner, rootLambda]
  rw [hli]
  by_cases hm : T.marked a
  · have hmi : T.markIndicator a = 1 := by simp [markIndicator, hm]
    rw [hmi]
    simp only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
    ring
  · have hmi : T.markIndicator a = 0 := by simp [markIndicator, hm]
    rw [hmi]; simp

lemma expect_markIndicator_le_one (T : OneStepTree N A) (d : FinDist A) :
    d.expect T.markIndicator ≤ 1 := by
  calc d.expect T.markIndicator ≤ d.expect (fun _ => (1 : ℝ)) :=
        FinDist.expect_mono d (fun a => T.markIndicator_le_one a)
    _ = 1 := FinDist.expect_const d 1

lemma supermartingale_expectation (T : OneStepTree N A) (hN : 0 < N) (i : Fin N)
    (dev : FinDist A) (c : ℝ) (hc : 0 < c) (hp : 0 < T.baselineMarkProb) :
    (T.nextDist i dev).expect (fun a => T.leafPotential i c a) ≤
      T.rootPotential i c := by
  rw [T.rootPotential_eq_of_pos i c hp hN]
  cases howner : T.owner with
  | none =>
      have hd : T.nextDist i dev = T.trans := by simp [nextDist, howner]
      rw [hd]
      have hcongr : ∀ a, T.leafPotential i c a =
          c ^ 2 * T.markIndicator a + ((N : ℝ) - 1) :=
        fun a => T.leafPotential_owner_none hN i c howner a
      rw [FinDist.expect_congr T.trans hcongr]
      rw [FinDist.expect_add, FinDist.expect_mul_const, FinDist.expect_const]
      rw [show T.baselineMarkProb = T.trans.expect T.markIndicator from rfl]
  | some k =>
      by_cases hki : k = i
      · rw [hki] at howner
        have hd : T.nextDist i dev = dev := by simp [nextDist, howner]
        rw [hd]
        have hcongr : ∀ a, T.leafPotential i c a =
            c ^ 2 * T.baselineMarkProb * T.markIndicator a + ((N : ℝ) - 1) :=
          fun a => T.leafPotential_owner_self i howner c hN hp a
        rw [FinDist.expect_congr dev hcongr]
        rw [FinDist.expect_add]
        rw [FinDist.expect_mul_const]
        have hle := T.expect_markIndicator_le_one dev
        have hnn : 0 ≤ c ^ 2 * T.baselineMarkProb := by positivity
        have hmul := mul_le_mul_of_nonneg_left hle hnn
        rw [FinDist.expect_const]
        linarith [hmul]
      · have hd : T.nextDist i dev = T.trans := by
          simp [nextDist, howner, hki]
        rw [hd]
        have hcongr : ∀ a, T.leafPotential i c a =
            (c ^ 2 + 1 / T.baselineMarkProb) * T.markIndicator a + ((N : ℝ) - 2) :=
          fun a => T.leafPotential_owner_other hN i c hp a howner hki
        rw [FinDist.expect_congr T.trans hcongr]
        rw [FinDist.expect_add, FinDist.expect_mul_const, FinDist.expect_const]
        have hpne : T.baselineMarkProb ≠ 0 := ne_of_gt hp
        rw [show T.trans.expect T.markIndicator = T.baselineMarkProb from rfl]
        field_simp [hpne]
        linarith


lemma two_mul_le_sq_div_add {c x : ℝ} (hx : 0 < x) :
    2 * c ≤ c ^ 2 / x + x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hnonneg : 0 ≤ (x - c) ^ 2 / x := div_nonneg (sq_nonneg _) (le_of_lt hx)
  have heq : c ^ 2 / x + x - 2 * c = (x - c) ^ 2 / x := by
    field_simp [hxne]
    ring
  linarith

lemma leafPotential_nonneg (T : OneStepTree N A) (i : Fin N)
    (c : ℝ) (a : A) : 0 ≤ T.leafPotential i c a := by
  unfold leafPotential potential
  by_cases hm : T.marked a
  · have hmi : T.markIndicator a = 1 := by simp [markIndicator, hm]
    rw [hmi]
    simp only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0), mul_one]
    have hli := T.leafLambda_self_pos i a hm
    have hfirst : 0 ≤ c ^ 2 / T.leafLambda a i :=
      div_nonneg (sq_nonneg c) (le_of_lt hli)
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, T.leafLambda a j :=
      Finset.sum_nonneg fun j _ => T.leafLambda_nonneg a j
    linarith
  · have hmi : T.markIndicator a = 0 := by simp [markIndicator, hm]
    rw [hmi]
    simpa using Finset.sum_nonneg (s := Finset.univ.erase i)
      (f := fun j => T.leafLambda a j) (fun j _ => T.leafLambda_nonneg a j)

lemma leafLambda_blamed_ge (T : OneStepTree N A) (hN : 0 < N) (i : Fin N) (a : A)
    (hmark : T.marked a = true) (hblame : T.blameAtLeaf hN a ≠ i) :
    T.leafLambda a i ≤ T.leafLambda a (T.blameAtLeaf hN a) := by
  let k := T.blameAtLeaf hN a
  have hkne : k ≠ i := hblame
  have hmi : T.markIndicator a = 1 := by simp [markIndicator, hmark]
  by_cases hpmf : T.trans.pmf a = 0
  · have hk_eq : k = (match T.owner with | some j => j | none => ⟨0, hN⟩) := by
      simp [k, blameAtLeaf, hpmf]
    cases howner : T.owner with
    | none =>
        have hki : k = ⟨0, hN⟩ := by simpa [howner] using hk_eq
        have hli : T.leafLambda a i = 1 := by
          simp [leafLambda, howner, rootLambda]
        have hlk : T.leafLambda a k = 1 := by
          simp [leafLambda, howner, rootLambda]
        rw [hli, hlk]
      | some j =>
        have hkj : k = j := by simpa [howner] using hk_eq
        have hji : j ≠ i := by
          intro h; exact hkne (by rwa [hkj])
        have hli : T.leafLambda a i = 1 := by
          have hik : i ≠ j := Ne.symm hji
          simp [leafLambda, howner, rootLambda, hik]
        have hlk : T.leafLambda a k = T.edgeFactor a := by
          rw [hkj]
          simp [leafLambda, howner, rootLambda]
        rw [hli, hlk]
        have hef_ge : 1 ≤ T.edgeFactor a := by
          unfold edgeFactor
          by_cases hp0 : T.baselineMarkProb = 0
          · simp [hp0]
          · have hppos : 0 < T.baselineMarkProb :=
              lt_of_le_of_ne T.baselineMarkProb_nonneg (Ne.symm hp0)
            have hp_le : T.baselineMarkProb ≤ 1 := T.baselineMarkProb_le_one
            simp only [hp0, ite_false, hmi]
            rw [le_div_iff₀ hppos, one_mul]
            exact hp_le
        linarith
  · have hkb : T.blameAtLeaf hN a = blameLeaf hN (T.leafLambda a) := by
      simp [blameAtLeaf, hpmf]
    rw [hkb]
    exact blameLeaf_spec hN (T.leafLambda a) i

lemma marked_leaf_potential_lower_bound (T : OneStepTree N A) (hN : 0 < N)
    (i : Fin N) (c : ℝ) (a : A)
    (hmark : T.marked a = true) (hblame : T.blameAtLeaf hN a ≠ i) :
    c ^ 2 / T.leafLambda a i + T.leafLambda a i ≤ T.leafPotential i c a ∧
      2 * c ≤ T.leafPotential i c a := by
  have hmi : T.markIndicator a = 1 := by simp [markIndicator, hmark]
  have hli_pos : 0 < T.leafLambda a i := T.leafLambda_self_pos i a hmark
  have hsum_ge : T.leafLambda a i ≤ ∑ j ∈ Finset.univ.erase i, T.leafLambda a j := by
    let k := T.blameAtLeaf hN a
    have hkne : k ≠ i := hblame
    have hk_mem : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩
    have hk_ge : T.leafLambda a i ≤ T.leafLambda a k :=
      T.leafLambda_blamed_ge hN i a hmark hblame
    have hsingle : T.leafLambda a k ≤
        ∑ j ∈ Finset.univ.erase i, T.leafLambda a j :=
      Finset.single_le_sum (f := fun j => T.leafLambda a j)
        (fun j _ => T.leafLambda_nonneg a j) hk_mem
    exact le_trans hk_ge hsingle
  have hpot : T.leafPotential i c a = c ^ 2 / T.leafLambda a i +
      ∑ j ∈ Finset.univ.erase i, T.leafLambda a j := by
    unfold leafPotential potential
    rw [hmi]
    simp only [ite_eq_right (by norm_num : (1 : ℝ) ≠ 0), mul_one]
  refine ⟨?_, ?_⟩
  · rw [hpot]
    linarith [hsum_ge]
  · have hamgm := two_mul_le_sq_div_add (c := c) hli_pos
    have h1 : c ^ 2 / T.leafLambda a i + T.leafLambda a i ≤ T.leafPotential i c a := by
      rw [hpot]
      linarith [hsum_ge]
    linarith


lemma goodIndicator_nonneg (T : OneStepTree N A) (hN : 0 < N) (i : Fin N) (a : A) :
    0 ≤ T.goodIndicator hN i a := by
  unfold goodIndicator
  split_ifs <;> norm_num

lemma goodIndicator_le_one (T : OneStepTree N A) (hN : 0 < N) (i : Fin N) (a : A) :
    T.goodIndicator hN i a ≤ 1 := by
  unfold goodIndicator
  split_ifs <;> norm_num

lemma marked_pmf_zero_of_baseline_zero (T : OneStepTree N A) (a : A)
    (ha : T.marked a = true) (hp : T.baselineMarkProb = 0) :
    T.trans.pmf a = 0 := by
  unfold baselineMarkProb at hp
  have hnonneg : ∀ b ∈ (Finset.univ : Finset A),
      0 ≤ T.trans.pmf b * T.markIndicator b := fun b _ =>
    mul_nonneg (T.trans.nonneg b) (T.markIndicator_nonneg b)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun b => T.trans.pmf b * T.markIndicator b) hnonneg).mp hp
  have hterm := hzero a (Finset.mem_univ a)
  have hmi : T.markIndicator a = 1 := by simp [markIndicator, ha]
  rw [hmi, mul_one] at hterm
  exact hterm

lemma prob_bound_of_quadratic {P p m : ℝ} (hp : 0 < p) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → 2 * c * P ≤ c ^ 2 * p + m) :
    P ≤ Real.sqrt (m * p) := by
  have hmp : 0 < m / p := div_pos hm hp
  let c : ℝ := Real.sqrt (m / p)
  have hc : 0 < c := Real.sqrt_pos.mpr hmp
  have hc2 : c ^ 2 = m / p := Real.sq_sqrt (le_of_lt hmp)
  have hineq := h c hc
  have hPdiv : P ≤ (c ^ 2 * p + m) / (2 * c) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
    linarith [hineq]
  have hm_eq : m = c ^ 2 * p := by
    rw [hc2]
    field_simp [ne_of_gt hp]
  have hcp_eq : c * p = Real.sqrt (m * p) := by
    have hnonneg : 0 ≤ m * p := le_of_lt (mul_pos hm hp)
    have hcp_nonneg : 0 ≤ c * p := le_of_lt (mul_pos hc hp)
    have hsq : m * p = (c * p) ^ 2 := by
      rw [hm_eq, mul_pow]
      ring
    exact ((Real.sqrt_eq_iff_eq_sq hnonneg hcp_nonneg).mpr hsq).symm
  have hrhs : (c ^ 2 * p + m) / (2 * c) = Real.sqrt (m * p) := by
    calc
      (c ^ 2 * p + m) / (2 * c) = c * p := by
        rw [hm_eq]
        have hcne : c ≠ 0 := ne_of_gt hc
        field_simp [hcne]
        ring
      _ = Real.sqrt (m * p) := hcp_eq
  rwa [hrhs] at hPdiv

theorem detection_bound (T : OneStepTree N A) (hN : 0 < N) (i : Fin N)
    (dev : FinDist A) :
    (T.nextDist i dev).expect (fun a => T.goodIndicator hN i a) ≤
      Real.sqrt (((N : ℝ) - 1) * T.baselineMarkProb) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hzero : ∀ a, T.goodIndicator hN i a = 0 := by
      intro a
      have hbl : T.blameAtLeaf hN a = i := by
        apply Fin.ext
        have h1 : (T.blameAtLeaf hN a).val < 1 := (T.blameAtLeaf hN a).isLt
        have h2 : i.val < 1 := i.isLt
        omega
      simp [goodIndicator, hbl]
    have hlhs : (T.nextDist i dev).expect (fun a => T.goodIndicator hN i a) = 0 := by
      rw [FinDist.expect_congr (T.nextDist i dev) (fun a => hzero a)]
      exact FinDist.expect_const (T.nextDist i dev) 0
    rw [hlhs]
    have hNsub : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
    rw [hNsub, zero_mul, Real.sqrt_zero]
  · have hN2 : 2 ≤ N := by omega
    by_cases hp0 : T.baselineMarkProb = 0
    · have hR0 : Real.sqrt (((N : ℝ) - 1) * T.baselineMarkProb) = 0 := by
        rw [hp0, mul_zero, Real.sqrt_zero]
      rw [hR0]
      have hlhs : (T.nextDist i dev).expect (fun a => T.goodIndicator hN i a) = 0 := by
        cases howner : T.owner with
        | none =>
            have hd : T.nextDist i dev = T.trans := by simp [nextDist, howner]
            rw [hd]
            unfold FinDist.expect
            apply Finset.sum_eq_zero
            intro a _
            by_cases hm : T.marked a
            · have hpz := T.marked_pmf_zero_of_baseline_zero a hm hp0
              simp [hpz]
            · have hgi : T.goodIndicator hN i a = 0 := by
                simp [goodIndicator, hm]
              simp [hgi]
        | some k =>
            by_cases hki : k = i
            · rw [hki] at howner
              have hd : T.nextDist i dev = dev := by simp [nextDist, howner]
              rw [hd]
              have hgi0 : ∀ a, T.goodIndicator hN i a = 0 := by
                intro a
                by_cases hm : T.marked a
                · have hpz := T.marked_pmf_zero_of_baseline_zero a hm hp0
                  have hbl : T.blameAtLeaf hN a = i := by
                    simp [blameAtLeaf, hpz, howner]
                  simp [goodIndicator, hm, hbl]
                · simp [goodIndicator, hm]
              rw [FinDist.expect_congr dev (fun a => hgi0 a)]
              exact FinDist.expect_const dev 0
            · have hd : T.nextDist i dev = T.trans := by
                simp [nextDist, howner, hki]
              rw [hd]
              unfold FinDist.expect
              apply Finset.sum_eq_zero
              intro a _
              by_cases hm : T.marked a
              · have hpz := T.marked_pmf_zero_of_baseline_zero a hm hp0
                simp [hpz]
              · have hgi : T.goodIndicator hN i a = 0 := by
                  simp [goodIndicator, hm]
                simp [hgi]
      rw [hlhs]
    · have hp : 0 < T.baselineMarkProb :=
        lt_of_le_of_ne T.baselineMarkProb_nonneg (Ne.symm hp0)
      have hm : 0 < ((N : ℝ) - 1) := by
        have hNcast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have hquad : ∀ c : ℝ, 0 < c →
          2 * c * (T.nextDist i dev).expect (fun a => T.goodIndicator hN i a) ≤
            c ^ 2 * T.baselineMarkProb + ((N : ℝ) - 1) := by
        intro c hc
        let d := T.nextDist i dev
        have hscale : 2 * c * d.expect (fun a => T.goodIndicator hN i a) =
            d.expect (fun a => 2 * c * T.goodIndicator hN i a) := by
          rw [FinDist.expect_mul_const]
        rw [hscale]
        calc d.expect (fun a => 2 * c * T.goodIndicator hN i a)
            ≤ d.expect (fun a => T.leafPotential i c a * T.goodIndicator hN i a) := by
              apply FinDist.expect_mono
              intro a
              by_cases hm : T.marked a
              · by_cases hbl : T.blameAtLeaf hN a ≠ i
                · have hgi : T.goodIndicator hN i a = 1 := by
                    simp [goodIndicator, hm, hbl]
                  rw [hgi]
                  have hlow := (T.marked_leaf_potential_lower_bound hN i c a hm hbl).2
                  linarith
                · have hgi : T.goodIndicator hN i a = 0 := by
                    simp [goodIndicator, hm, hbl]
                  simp [hgi]
              · have hgi : T.goodIndicator hN i a = 0 := by
                  simp [goodIndicator, hm]
                simp [hgi]
          _ ≤ d.expect (fun a => T.leafPotential i c a) := by
              apply FinDist.expect_mono
              intro a
              have hnn := T.leafPotential_nonneg i c a
              have hle1 := T.goodIndicator_le_one hN i a
              have := mul_le_mul_of_nonneg_left hle1 hnn
              simpa using this
          _ ≤ T.rootPotential i c := by
              exact T.supermartingale_expectation hN i dev c hc hp
          _ = c ^ 2 * T.baselineMarkProb + ((N : ℝ) - 1) :=
              T.rootPotential_eq_of_pos i c hp hN
      exact prob_bound_of_quadratic hp hm hquad

end OneStepTree

end Uniform.MathEconLib991
