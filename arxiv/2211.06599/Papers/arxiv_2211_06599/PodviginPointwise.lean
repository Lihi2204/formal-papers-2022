module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06599.Defs
public import Papers.arxiv_2211_06599.ErgodicSurgery
public import Papers.arxiv_2211_06599.PointwiseLimit

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Slow Almost-Everywhere Pointwise Convergence for Any Target Measure

This module formalizes Theorem 3 of `arXiv:2211.06599` (lines 105–165), answering Podvigin's
question: for every positive null sequence `ψ(N) → +0` and every target measure `a ∈ (0, 1)`,
there exist a measurable set `A` with `μ(A) = a` and an ergodic measure-preserving automorphism `T`
such that for `f = χ_A` and `μ`-almost every `x`,
$$\limsup_{N \to \infty} \frac{|f_N(T, x) - \mu(A)|}{\psi(N)} = \infty.$$

## Main declarations

- `Papers.«arxiv-2211.06599».podviginWeights`: countable probability weights `a_0 = a` and
  `a_j = (1 - a) 2^{-j}` (`j ≥ 1`).
- `Papers.«arxiv-2211.06599».theorem3_podvigin_slow_pointwise_convergence`: Theorem 3 of
  `arXiv:2211.06599`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2211_06599

/-! ### 1. Partition Weights, Partial Sums, and Conditional Means `c_j` -/

section PartitionWeights

/-- Countable probability weights `a_0 = a` and `a_j = (1 - a) * 2^{-j}` (`j ≥ 1`) for
constructing the partition `X = ⋃ j, A j` in Theorem 3 (`arXiv:2211.06599`, line 110). -/
noncomputable def podviginWeights (a : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a else (1 - a) * (1 / 2 : ℝ) ^ j

lemma podviginWeights_zero (a : ℝ) : podviginWeights a 0 = a := by
  simp [podviginWeights]

lemma podviginWeights_succ (a : ℝ) (k : ℕ) :
    podviginWeights a (k + 1) = (1 - a) * (1 / 2 : ℝ) ^ (k + 1) := by
  simp [podviginWeights]

lemma podviginWeights_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    0 < podviginWeights a j := by
  cases j with
  | zero => exact ha0
  | succ k =>
    rw [podviginWeights_succ]
    have : 0 < 1 - a := by linarith
    positivity

lemma podviginWeights_hasSum (a : ℝ) : HasSum (podviginWeights a) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := hasSum_geometric_two
  have hmul : HasSum (fun k : ℕ ↦ ((1 - a) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k)
      (((1 - a) * (1 / 2 : ℝ)) * 2) := hgeom.mul_left _
  have heq : (fun k : ℕ ↦ ((1 - a) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k) =
      fun k : ℕ ↦ podviginWeights a (k + 1) := by
    ext k; rw [podviginWeights_succ, pow_succ]; ring
  rw [heq] at hmul
  convert hmul using 1
  simp only [Finset.sum_range_one, podviginWeights_zero]
  ring

private noncomputable def podviginPartialSum (a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Iic n, podviginWeights a j

private lemma podviginPartialSum_eq (a : ℝ) (n : ℕ) :
    podviginPartialSum a n = 1 - (1 - a) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    have h0 : Finset.Iic 0 = {0} := rfl
    rw [podviginPartialSum, h0, Finset.sum_singleton, podviginWeights_zero]
    ring
  | succ k ih =>
    dsimp only [podviginPartialSum] at ih ⊢
    have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), ih, podviginWeights_succ, pow_succ]
    ring

private lemma podviginPartialSum_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    0 < podviginPartialSum a n := by
  rw [podviginPartialSum_eq]
  have h1 : (1 - a) * (1 / 2 : ℝ) ^ n ≤ 1 - a :=
    mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by positivity) (by norm_num))
  linarith

private lemma podviginPartialSum_lt_one {a : ℝ} (ha1 : a < 1) (n : ℕ) :
    podviginPartialSum a n < 1 := by
  rw [podviginPartialSum_eq]
  have : 0 < 1 - a := by linarith
  have : 0 < (1 - a) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Conditional mean `c_n = μ(A_0) / μ(U_n)` on `U_n = A_0 ∪ … ∪ A_n`
(`arXiv:2211.06599`, line 112). -/
private noncomputable def cSeq (a : ℝ) (n : ℕ) : ℝ :=
  a / podviginPartialSum a n

private lemma cSeq_sub_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    0 < cSeq a n - a := by
  have hpos := podviginPartialSum_pos ha0 ha1 n
  have hlt := podviginPartialSum_lt_one ha1 n
  dsimp only [cSeq]
  rw [sub_pos, lt_div_iff₀ hpos]
  nlinarith

/-- Fast-decaying tolerance `ε_n ≤ min((c_n - a)/2, 2^{-(n+2)})` (`arXiv:2211.06599`, line 116). -/
private noncomputable def epsSeq (a : ℝ) (n : ℕ) : ℝ :=
  min ((cSeq a n - a) / 2) ((1 / 2 : ℝ) ^ (n + 2))

private lemma epsSeq_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) : 0 < epsSeq a n :=
  lt_min (half_pos (cSeq_sub_pos ha0 ha1 n)) (by positivity)

end PartitionWeights

/-! ### 2. Piecewise-Ergodic Base Automorphism `T_0` -/

section PiecewiseBase

private noncomputable def partIndex {X : Type*} (A : ℕ → Set X) (hA_union : (⋃ j, A j) = Set.univ)
    (x : X) : ℕ :=
  Classical.choose (mem_iUnion.mp (hA_union ▸ mem_univ x))

private lemma mem_partIndex {X : Type*} {A : ℕ → Set X} (hA_union : (⋃ j, A j) = Set.univ)
    (x : X) : x ∈ A (partIndex A hA_union x) :=
  Classical.choose_spec (mem_iUnion.mp (hA_union ▸ mem_univ x))

private lemma partIndex_eq_of_mem {X : Type*} {A : ℕ → Set X} (hA_disj : Pairwise (Disjoint on A))
    (hA_union : (⋃ j, A j) = Set.univ) {j : ℕ} {x : X} (hx : x ∈ A j) :
    partIndex A hA_union x = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hA_disj hne) (mem_partIndex hA_union x) hx

private lemma subtype_coe_apply_eq {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    (R : ∀ j : ℕ, A j ≃ᵐ A j) {j₁ j₂ : ℕ} (hj : j₁ = j₂) (x : X) (h₁ : x ∈ A j₁) (h₂ : x ∈ A j₂) :
    (R j₁ ⟨x, h₁⟩).1 = (R j₂ ⟨x, h₂⟩).1 := by
  subst hj; rfl

private lemma subtype_coe_symm_apply_eq {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    (R : ∀ j : ℕ, A j ≃ᵐ A j) {j₁ j₂ : ℕ} (hj : j₁ = j₂) (x : X) (h₁ : x ∈ A j₁) (h₂ : x ∈ A j₂) :
    ((R j₁).symm ⟨x, h₁⟩).1 = ((R j₂).symm ⟨x, h₂⟩).1 := by
  subst hj; rfl

private noncomputable def piecewiseMeasurableEquiv {X : Type*} [MeasurableSpace X]
    (A : ℕ → Set X) (hAm : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_union : (⋃ j, A j) = Set.univ) (R : ∀ j : ℕ, A j ≃ᵐ A j) : X ≃ᵐ X where
  toFun x := (R (partIndex A hA_union x) ⟨x, mem_partIndex hA_union x⟩).1
  invFun y := ((R (partIndex A hA_union y)).symm ⟨y, mem_partIndex hA_union y⟩).1
  left_inv x := by
    dsimp only
    set j := partIndex A hA_union x
    let y : A j := R j ⟨x, mem_partIndex hA_union x⟩
    have hidx : partIndex A hA_union y.1 = j := partIndex_eq_of_mem hA_disj hA_union y.2
    rw [subtype_coe_symm_apply_eq R hidx y.1 (mem_partIndex hA_union y.1) y.2]
    exact congrArg Subtype.val ((R j).symm_apply_apply ⟨x, mem_partIndex hA_union x⟩)
  right_inv y := by
    dsimp only
    set j := partIndex A hA_union y
    let x : A j := (R j).symm ⟨y, mem_partIndex hA_union y⟩
    have hidx : partIndex A hA_union x.1 = j := partIndex_eq_of_mem hA_disj hA_union x.2
    rw [subtype_coe_apply_eq R hidx x.1 (mem_partIndex hA_union x.1) x.2]
    exact congrArg Subtype.val ((R j).apply_symm_apply ⟨y, mem_partIndex hA_union y⟩)
  measurable_toFun := by
    intro s hs
    have hpre : (fun x ↦ (R (partIndex A hA_union x) ⟨x, mem_partIndex hA_union x⟩).1) ⁻¹' s =
        ⋃ j : ℕ, (Subtype.val : A j → X) '' ((R j) ⁻¹' ((Subtype.val : A j → X) ⁻¹' s)) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun hx ↦ ⟨partIndex A hA_union x, mem_partIndex hA_union x, hx⟩, ?_⟩
      rintro ⟨j, hxA, hxR⟩
      have hidx := partIndex_eq_of_mem hA_disj hA_union hxA
      rwa [subtype_coe_apply_eq R hidx x (mem_partIndex hA_union x) hxA]
    change MeasurableSet
      ((fun x ↦ (R (partIndex A hA_union x) ⟨x, mem_partIndex hA_union x⟩).1) ⁻¹' s)
    rw [hpre]
    refine MeasurableSet.iUnion fun j ↦ ?_
    exact (MeasurableEmbedding.subtype_coe (hAm j)).measurableSet_image.mpr
      ((R j).measurable (hs.preimage measurable_subtype_coe))
  measurable_invFun := by
    intro s hs
    have hpre :
        (fun y ↦ ((R (partIndex A hA_union y)).symm ⟨y, mem_partIndex hA_union y⟩).1) ⁻¹' s =
        ⋃ j : ℕ, (Subtype.val : A j → X) '' ((R j).symm ⁻¹' ((Subtype.val : A j → X) ⁻¹' s)) := by
      ext y; simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun hy ↦ ⟨partIndex A hA_union y, mem_partIndex hA_union y, hy⟩, ?_⟩
      rintro ⟨j, hyA, hyR⟩
      have hidx := partIndex_eq_of_mem hA_disj hA_union hyA
      rwa [subtype_coe_symm_apply_eq R hidx y (mem_partIndex hA_union y) hyA]
    change MeasurableSet
      ((fun y ↦ ((R (partIndex A hA_union y)).symm ⟨y, mem_partIndex hA_union y⟩).1) ⁻¹' s)
    rw [hpre]
    refine MeasurableSet.iUnion fun j ↦ ?_
    exact (MeasurableEmbedding.subtype_coe (hAm j)).measurableSet_image.mpr
      ((R j).symm.measurable (hs.preimage measurable_subtype_coe))

private lemma piecewiseMeasurableEquiv_apply_of_mem {X : Type*} [MeasurableSpace X]
    (A : ℕ → Set X) (hAm : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_union : (⋃ j, A j) = Set.univ) (R : ∀ j : ℕ, A j ≃ᵐ A j)
    {j : ℕ} {x : X} (hx : x ∈ A j) :
    piecewiseMeasurableEquiv A hAm hA_disj hA_union R x = (R j ⟨x, hx⟩).1 :=
  subtype_coe_apply_eq R (partIndex_eq_of_mem hA_disj hA_union hx) x (mem_partIndex hA_union x) hx

private lemma piecewiseMeasurableEquiv_image_eq {X : Type*} [MeasurableSpace X]
    (A : ℕ → Set X) (hAm : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_union : (⋃ j, A j) = Set.univ) (R : ∀ j : ℕ, A j ≃ᵐ A j) (j : ℕ) :
    piecewiseMeasurableEquiv A hAm hA_disj hA_union R '' A j = A j := by
  ext y; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [piecewiseMeasurableEquiv_apply_of_mem A hAm hA_disj hA_union R hx]
    exact (R j ⟨x, hx⟩).2
  · refine ⟨((R j).symm ⟨y, hy⟩).1, ((R j).symm ⟨y, hy⟩).2, ?_⟩
    rw [piecewiseMeasurableEquiv_apply_of_mem A hAm hA_disj hA_union R ((R j).symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val ((R j).apply_symm_apply ⟨y, hy⟩)

private lemma exists_piecewise_ergodic_equiv
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : ℕ → Set X) (hAm : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_union : (⋃ j, A j) = Set.univ) (hA_pos : ∀ j, 0 < μ (A j)) :
    ∃ T₀ : X ≃ᵐ X,
      MeasurePreserving T₀ μ μ ∧
      ∀ j : ℕ, ∃ hAj : T₀ '' A j = A j,
        Ergodic (MapsTo.restrict T₀ (A j) (A j) (mapsTo_of_image_eq hAj))
          (μ.comap (Subtype.val : A j → X)) := by
  have hpiece : ∀ j : ℕ, ∃ Rj : A j ≃ᵐ A j,
      MeasurePreserving Rj (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      Ergodic Rj (μ.comap Subtype.val) := by
    intro j
    have : StandardBorelSpace (A j) := (hAm j).standardBorel
    let μ_j : Measure (A j) := μ.comap (Subtype.val : A j → X)
    have hemb_j := MeasurableEmbedding.subtype_coe (hAm j)
    have hμj_pos : 0 < μ_j Set.univ := by
      dsimp only [μ_j]; rw [hemb_j.comap_apply, Set.image_univ, Subtype.range_val]; exact hA_pos j
    have hμj_ne_top : μ_j Set.univ ≠ ⊤ := measure_ne_top μ_j Set.univ
    let ν_j : Measure (A j) := (μ_j Set.univ)⁻¹ • μ_j
    have : IsProbabilityMeasure ν_j := ⟨by
      dsimp only [ν_j]; rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμj_pos.ne' hμj_ne_top]⟩
    have : NullSingletonClass ν_j := ⟨fun y ↦ by
      have h0 : μ_j {y} ≤ μ {y.1} := by
        dsimp only [μ_j]; rw [hemb_j.comap_apply]; exact measure_mono (by simp)
      have h1 : μ_j {y} = 0 := nonpos_iff_eq_zero.mp (h0.trans (by simp))
      rw [smul_apply, smul_eq_mul, h1, mul_zero]⟩
    obtain ⟨Rj, hRj_mp, hRj_erg⟩ := exists_ergodic_measurableEquiv_standardBorel ν_j
    refine ⟨Rj, ?_, ?_⟩
    · have hsc := hRj_mp.smul_measure (μ_j Set.univ); dsimp only [ν_j] at hsc
      rwa [smul_smul, ENNReal.mul_inv_cancel hμj_pos.ne' hμj_ne_top, one_smul] at hsc
    · have hsc := ergodic_smul_measure hRj_erg (μ_j Set.univ); dsimp only [ν_j] at hsc
      rwa [smul_smul, ENNReal.mul_inv_cancel hμj_pos.ne' hμj_ne_top, one_smul] at hsc
  let R : ∀ j : ℕ, A j ≃ᵐ A j := fun j ↦ Classical.choose (hpiece j)
  have hR_mp : ∀ j : ℕ, MeasurePreserving (R j) (μ.comap Subtype.val) (μ.comap Subtype.val) :=
    fun j ↦ (Classical.choose_spec (hpiece j)).1
  have hR_erg : ∀ j : ℕ, Ergodic (R j) (μ.comap Subtype.val) :=
    fun j ↦ (Classical.choose_spec (hpiece j)).2
  let T₀ := piecewiseMeasurableEquiv A hAm hA_disj hA_union R
  refine ⟨T₀, ⟨T₀.measurable, ?_⟩, fun j ↦ ?_⟩
  · ext s hs
    rw [Measure.map_apply T₀.measurable hs]
    have hsplit : ∀ E : Set X, MeasurableSet E → μ E = ∑' j : ℕ, μ (E ∩ A j) := by
      intro E hEm
      have hEq : E = ⋃ j : ℕ, E ∩ A j := by rw [← inter_iUnion, hA_union, inter_univ]
      conv_lhs => rw [hEq]
      exact measure_iUnion (fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
        (fun j ↦ hEm.inter (hAm j))
    rw [hsplit (T₀ ⁻¹' s) (T₀.measurable hs), hsplit s hs]
    congr 1; ext j
    have hemb_j := MeasurableEmbedding.subtype_coe (hAm j)
    have hpre_j : T₀ ⁻¹' s ∩ A j =
        (Subtype.val : A j → X) '' ((R j) ⁻¹' ((Subtype.val : A j → X) ⁻¹' s)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun ⟨hxT, hxA⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hxR⟩ ↦ ⟨?_, hxA⟩⟩
      · rwa [piecewiseMeasurableEquiv_apply_of_mem A hAm hA_disj hA_union R hxA] at hxT
      · rwa [piecewiseMeasurableEquiv_apply_of_mem A hAm hA_disj hA_union R hxA]
    have hs_j : s ∩ A j = (Subtype.val : A j → X) '' ((Subtype.val : A j → X) ⁻¹' s) := by
      ext x; simp only [mem_inter_iff, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        mem_preimage]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [hpre_j, hs_j, ← hemb_j.comap_apply, ← hemb_j.comap_apply,
      (hR_mp j).measure_preimage ((hs.preimage measurable_subtype_coe).nullMeasurableSet)]
  · refine ⟨piecewiseMeasurableEquiv_image_eq A hAm hA_disj hA_union R j, ?_⟩
    have hrest_eq : MapsTo.restrict T₀ (A j) (A j)
        (mapsTo_of_image_eq (piecewiseMeasurableEquiv_image_eq A hAm hA_disj hA_union R j)) =
        R j := by
      ext x
      exact piecewiseMeasurableEquiv_apply_of_mem A hAm hA_disj hA_union R x.2
    rw [hrest_eq]
    exact hR_erg j

end PiecewiseBase

/-! ### 3. Inductive Surgery Sequence and Finite-Horizon Estimates -/

section InductiveConstruction

private lemma exists_birkhoff_slow_index
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} {U A₀ : Set X} (hUm : MeasurableSet U) (hA₀m : MeasurableSet A₀)
    (hU_img : T '' U = U)
    (hU_erg : Ergodic (MapsTo.restrict T U U (mapsTo_of_image_eq hU_img))
      (μ.comap (Subtype.val : U → X)))
    (hU_pos : 0 < μ U) {ψ : ℕ → ℝ} (hψ : IsPositiveNullSeq ψ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ψ N < η ∧
      μ.real U - ε <
        μ.real {x ∈ U | |ergodicAverage T (A₀.indicator 1) N x -
          (μ.real (A₀ ∩ U) / μ.real U)| < ε} := by
  have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
  let μ_U : Measure U := μ.comap (Subtype.val : U → X)
  have hemb_U := MeasurableEmbedding.subtype_coe hUm
  let ν_U : Measure U := (μ U)⁻¹ • μ_U
  have : IsProbabilityMeasure ν_U := ⟨by
    dsimp only [ν_U, μ_U]; rw [smul_apply, hemb_U.comap_apply, Set.image_univ, Subtype.range_val,
      smul_eq_mul, ENNReal.inv_mul_cancel hU_pos.ne' hU_ne_top]⟩
  let T_U : U ≃ᵐ U := restrictMeasurableEquiv T hU_img
  have hT_U_erg : Ergodic T_U ν_U := ergodic_smul_measure hU_erg _
  let A_U : Set U := (Subtype.val : U → X) ⁻¹' A₀
  have hAU_m : MeasurableSet A_U := hA₀m.preimage hemb_U.measurable
  have hreal_AU : ν_U.real A_U = μ.real (A₀ ∩ U) / μ.real U := by
    have himg : (Subtype.val : U → X) '' A_U = A₀ ∩ U := by
      ext x; simp only [A_U, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        mem_preimage, mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    dsimp only [Measure.real, ν_U, μ_U]
    rw [smul_apply, hemb_U.comap_apply, himg, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul]
  let ε' : ℝ := min ε (ε / 2)
  have hev_birk := tendsto_measure_ergodicAverage_indicator hT_U_erg hAU_m MeasurableSet.univ
    (lt_min hε (by linarith) : 0 < ε')
  have hev_ψ := (tendsto_order.mp hψ.2).2 η hη
  obtain ⟨N, hN_all⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hev_birk.and hev_ψ))
  obtain ⟨hN1, hM_lt, hψN⟩ := hN_all N le_rfl
  refine ⟨N, hN1, hψN, ?_⟩
  let c : ℝ := μ.real (A₀ ∩ U) / μ.real U
  let G_U : Set U := {u ∈ Set.univ | |ergodicAverage T_U (A_U.indicator 1) N u - ν_U.real A_U| < ε'}
  have havg_eq : ∀ u : U,
      ergodicAverage T_U (A_U.indicator 1) N u = ergodicAverage T (A₀.indicator 1) N u.1 := by
    intro u; rw [ergodicAverage_apply, ergodicAverage_apply]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← restrictMeasurableEquiv_iterate_val T hU_img i u]; rfl
  have hG_sub : (Subtype.val : U → X) '' G_U ⊆
      {x ∈ U | |ergodicAverage T (A₀.indicator 1) N x - c| < ε} := by
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    refine ⟨u.2, ?_⟩
    rw [← havg_eq u]; dsimp only [c]; rw [← hreal_AU]
    exact lt_of_lt_of_le hu (min_le_left _ _)
  have hGU_gt : 1 - ε' < ν_U.real G_U := by
    rw [measure_univ] at hM_lt
    have hle := ENNReal.toReal_strict_mono (by finiteness) hM_lt
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top ν_U G_U) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (lt_min hε (by linarith)).le] at hle
    dsimp only [Measure.real]; linarith
  have himg_real : μ.real ((Subtype.val : U → X) '' G_U) = μ.real U * ν_U.real G_U := by
    dsimp only [Measure.real]
    rw [← hemb_U.comap_apply, show μ_U G_U = μ U * ν_U G_U by
      dsimp only [ν_U]; rw [smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hU_pos.ne' hU_ne_top, one_mul], ENNReal.toReal_mul]
  have hU_nonneg : 0 ≤ μ.real U := measureReal_nonneg
  have hU_le1 : μ.real U ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
  have hGU_le1 : ν_U.real G_U ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν_U))
  have hε'_le : ε' ≤ ε / 2 := min_le_right _ _
  have hcalc : μ.real U - ε < μ.real ((Subtype.val : U → X) '' G_U) := by
    rw [himg_real]
    nlinarith
  exact lt_of_lt_of_le hcalc (measureReal_mono hG_sub)

private lemma measureReal_good_perturb_ge
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T₁ T₂ : X ≃ᵐ X} (hT₁ : MeasurePreserving T₁ μ μ)
    {D : Set X} (hDm : MeasurableSet D) (hagree : ∀ x, x ∉ D → T₂ x = T₁ x)
    (U A₀ : Set X) (c ε : ℝ) (N : ℕ) :
    μ.real {x ∈ U | |ergodicAverage T₁ (A₀.indicator 1) N x - c| < ε} - (N : ℝ) * μ.real D ≤
      μ.real {x ∈ U | |ergodicAverage T₂ (A₀.indicator 1) N x - c| < ε} := by
  let G₁ : Set X := {x ∈ U | |ergodicAverage T₁ (A₀.indicator 1) N x - c| < ε}
  let G₂ : Set X := {x ∈ U | |ergodicAverage T₂ (A₀.indicator 1) N x - c| < ε}
  let Tube : Set X := ⋃ k ∈ Finset.range N, (T₁ : X → X)^[k] ⁻¹' D
  have hsub : G₁ ⊆ G₂ ∪ Tube := by
    intro x ⟨hxU, hxlt⟩
    by_cases hxT : x ∈ Tube
    · exact Or.inr hxT
    · refine Or.inl ⟨hxU, ?_⟩
      have havoid : ∀ k < N, (T₁ : X → X)^[k] x ∉ D := fun k hk hmem ↦
        hxT (mem_biUnion (Finset.mem_range.mpr hk) hmem)
      rwa [ergodicAverage_eq_of_iterates_notMem hagree _ N havoid]
  have hμ_le : μ.real G₁ ≤ μ.real G₂ + μ.real Tube :=
    (measureReal_mono hsub).trans (measureReal_union_le G₂ Tube)
  have hTube_le : μ.real Tube ≤ (N : ℝ) * μ.real D := by
    have h1 := ENNReal.toReal_mono (by finiteness) (measure_badTube_le hT₁ hDm N)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  linarith

private structure PodviginStage {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℕ → Set X) (U : ℕ → Set X) (E : ℕ → Set X) (ψ : ℕ → ℝ) (a : ℝ) (n : ℕ) where
  T : X ≃ᵐ X
  N : ℕ
  M : ℕ
  hT_mp : MeasurePreserving T μ μ
  hU_img : T '' U n = U n
  hU_erg : Ergodic (MapsTo.restrict T (U n) (U n) (mapsTo_of_image_eq hU_img))
    (μ.comap (Subtype.val : U n → X))
  hA_img : ∀ (k : ℕ), n < k → T '' A k = A k
  hA_erg : ∀ (k : ℕ) (hk : n < k),
    Ergodic (MapsTo.restrict T (A k) (A k) (mapsTo_of_image_eq (hA_img k hk)))
      (μ.comap (Subtype.val : A k → X))
  hN_pos : 1 ≤ N
  hψN : ψ N < (cSeq a n - a) / ((n + 1 : ℕ) : ℝ)
  hN_good : μ.real (U n) - epsSeq a n <
    μ.real {x ∈ U n | |ergodicAverage T ((A 0).indicator 1) N x - cSeq a n| < epsSeq a n}
  hM_pos : 1 ≤ M
  hM_birk : ∀ m ≤ n,
    μ {x ∈ U n | (1 / ((n + 1 : ℕ) : ℝ)) ≤
      |ergodicAverage T ((E m).indicator 1) M x - (μ.real (E m ∩ U n) / μ.real (U n))|} <
      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ))

private noncomputable def stageBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A U E : ℕ → Set X} {ψ : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (s : PodviginStage μ A U E ψ a n) : ℝ :=
  min (1 / ((s.M : ℝ) + 1))
    ((μ.real {x ∈ U n | |ergodicAverage s.T ((A 0).indicator 1) s.N x - cSeq a n| < epsSeq a n} -
      (μ.real (U n) - epsSeq a n)) / ((s.N : ℝ) + 1))

private lemma stageBound_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A U E : ℕ → Set X} {ψ : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (s : PodviginStage μ A U E ψ a n) : 0 < stageBound s :=
  lt_min (by positivity) (div_pos (sub_pos.mpr s.hN_good) (by positivity))

private structure PodviginPrefix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ℕ → Set X) (U : ℕ → Set X) (E : ℕ → Set X) (ψ : ℕ → ℝ) (a : ℝ) (n : ℕ) where
  stages : ∀ k ≤ n, PodviginStage μ A U E ψ a k
  Δ : ∀ k < n, Set X
  hΔm : ∀ k (hk : k < n), MeasurableSet (Δ k hk)
  hΔ_sub : ∀ k (hk : k < n), Δ k hk ⊆ U (k + 1)
  hΔ_disj : ∀ i (hi : i < n) j (hj : j < n), i ≠ j → Disjoint (Δ i hi) (Δ j hj)
  hΔ_agree : ∀ k (hk : k < n) (x : X), x ∉ Δ k hk →
    (stages (k + 1) (Nat.succ_le_of_lt hk)).T x = (stages k (le_of_lt hk)).T x
  hΔ_small : ∀ k (hk : k < n),
    μ.real (Δ k hk) ≤
      (1 / 2 : ℝ) ^ (k + 2) *
        min (μ.real (U 0))
          (Finset.inf' (Finset.Iic k) Finset.nonempty_Iic fun i ↦
            if hi : i ≤ k then stageBound (stages i (hi.trans (le_of_lt hk))) else 1)

private theorem exists_podviginPrefix_zero
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A U E : ℕ → Set X} (hAm : ∀ j, MeasurableSet (A j)) (hUm : ∀ n, MeasurableSet (U n))
    (hEm : ∀ m, MeasurableSet (E m)) (hU0_eq : U 0 = A 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU_meas : ∀ n, μ.real (U n) = podviginPartialSum a n)
    (hA0_U : ∀ n, A 0 ∩ U n = A 0) (hA0_real : μ.real (A 0) = a)
    {ψ : ℕ → ℝ} (hψ : IsPositiveNullSeq ψ)
    (T₀ : X ≃ᵐ X) (hT₀_mp : MeasurePreserving T₀ μ μ)
    (hT₀_erg : ∀ j : ℕ, ∃ hAj : T₀ '' A j = A j,
      Ergodic (MapsTo.restrict T₀ (A j) (A j) (mapsTo_of_image_eq hAj))
        (μ.comap (Subtype.val : A j → X))) :
    Nonempty (PodviginPrefix μ A U E ψ a 0) := by
  have hU0_img : T₀ '' U 0 = U 0 := hU0_eq ▸ (hT₀_erg 0).1
  have hU0_erg : Ergodic (MapsTo.restrict T₀ (U 0) (U 0) (mapsTo_of_image_eq hU0_img))
      (μ.comap (Subtype.val : U 0 → X)) := by
    have h0 := (hT₀_erg 0).2
    revert hU0_img
    rw [hU0_eq]
    intro _
    exact h0
  have hU0_pos : 0 < μ (U 0) := by
    by_contra h0
    have h0' : μ (U 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hr : μ.real (U 0) = 0 := by simp [Measure.real, h0']
    rw [hU_meas 0] at hr
    linarith [podviginPartialSum_pos ha0 ha1 0]
  have hc0_eq : μ.real (A 0 ∩ U 0) / μ.real (U 0) = cSeq a 0 := by
    rw [hA0_U 0, hA0_real, hU_meas 0]; rfl
  obtain ⟨N₀, hN₀1, hψN₀, hN₀_good⟩ := exists_birkhoff_slow_index (hUm 0) (hAm 0) hU0_img hU0_erg
    hU0_pos hψ (epsSeq_pos ha0 ha1 0)
    (div_pos (cSeq_sub_pos ha0 ha1 0) (by norm_num : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)))
  rw [hc0_eq] at hN₀_good
  obtain ⟨M₀, hM₀1, hM₀_birk⟩ := exists_birkhoff_horizon_on_subset hT₀_mp (hUm 0) hU0_img hU0_erg
    E hEm 0 (by norm_num : (0 : ℝ) < 1 / ((0 + 1 : ℕ) : ℝ))
  let s₀ : PodviginStage μ A U E ψ a 0 :=
    { T := T₀, N := N₀, M := M₀, hT_mp := hT₀_mp, hU_img := hU0_img, hU_erg := hU0_erg,
      hA_img := fun k _ ↦ (hT₀_erg k).1, hA_erg := fun k _ ↦ (hT₀_erg k).2,
      hN_pos := hN₀1, hψN := hψN₀, hN_good := hN₀_good,
      hM_pos := hM₀1, hM_birk := fun m hm ↦ hM₀_birk hU0_pos m hm }
  exact ⟨
    { stages := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        exact s₀
      Δ := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      hΔm := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      hΔ_sub := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      hΔ_disj := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
      hΔ_agree := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      hΔ_small := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim }⟩

private theorem exists_podviginPrefix_succ
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {A U E : ℕ → Set X} (hAm : ∀ j, MeasurableSet (A j))
    (hUm : ∀ n, MeasurableSet (U n)) (hEm : ∀ m, MeasurableSet (E m))
    (hU_mono : Monotone U)
    (hU_sub_A : ∀ {i k : ℕ}, i < k → Disjoint (U i) (A k))
    (hU_succ : ∀ n, U (n + 1) = U n ∪ A (n + 1))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU_meas : ∀ n, μ.real (U n) = podviginPartialSum a n)
    (hA0_U : ∀ n, A 0 ∩ U n = A 0) (hA0_real : μ.real (A 0) = a)
    (hA_pos : ∀ j, 0 < μ (A j))
    {ψ : ℕ → ℝ} (hψ : IsPositiveNullSeq ψ)
    (n : ℕ) (p : PodviginPrefix μ A U E ψ a n) :
    ∃ p' : PodviginPrefix μ A U E ψ a (n + 1),
      (∀ k (hk : k ≤ n), p'.stages k (Nat.le_succ_of_le hk) = p.stages k hk) ∧
      (∀ k (hk : k < n), p'.Δ k (Nat.lt_succ_of_lt hk) = p.Δ k hk) := by
  let sn := p.stages n le_rfl
  let PrevΔ : Set X := ⋃ r : Fin n, p.Δ r.1 r.2
  have hPrevΔ_m : MeasurableSet PrevΔ := MeasurableSet.iUnion fun r ↦ p.hΔm r.1 r.2
  have hPrevΔ_sub_U : PrevΔ ⊆ U n := by
    rintro x hx; rcases mem_iUnion.mp hx with ⟨r, hxr⟩
    exact hU_mono r.2 (p.hΔ_sub r.1 r.2 hxr)
  have hPrevΔ_real : μ.real PrevΔ ≤ (1 / 2 : ℝ) * μ.real (U 0) := by
    have hsum_le : μ.real PrevΔ ≤ ∑ r : Fin n, μ.real (p.Δ r.1 r.2) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun (r : Fin n) _ ↦ measure_ne_top μ (p.Δ r.1 r.2))
        (measure_biUnion_finset_le (Finset.univ : Finset (Fin n)) (fun r ↦ p.Δ r.1 r.2))
      simpa [PrevΔ, biUnion_univ, Measure.real,
        ENNReal.toReal_sum (fun (r : Fin n) _ ↦ measure_ne_top μ (p.Δ r.1 r.2))] using h1
    have hterm : ∀ r : Fin n, μ.real (p.Δ r.1 r.2) ≤ (1 / 2 : ℝ) ^ (r.1 + 2) * μ.real (U 0) :=
      fun r ↦ (p.hΔ_small r.1 r.2).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    have hgeom : (∑ r : Fin n, (1 / 2 : ℝ) ^ (r.1 + 2)) ≤ 1 / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 2)) n]
      have hshift : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_add]; ring
      rw [hshift]
      have hpart := sum_le_hasSum (Finset.range n) (fun k _ ↦ by positivity) hasSum_geometric_two
      linarith
    calc
      μ.real PrevΔ ≤ ∑ r : Fin n, μ.real (p.Δ r.1 r.2) := hsum_le
      _ ≤ ∑ r : Fin n, (1 / 2 : ℝ) ^ (r.1 + 2) * μ.real (U 0) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin n, (1 / 2 : ℝ) ^ (r.1 + 2)) * μ.real (U 0) := by rw [Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * μ.real (U 0) := mul_le_mul_of_nonneg_right hgeom measureReal_nonneg
  let W : Set X := U n \ PrevΔ
  have hWm : MeasurableSet W := (hUm n).diff hPrevΔ_m
  have hWU : W ⊆ U n := Set.sdiff_subset
  have hW_pos : 0 < μ W := by
    have hU_eq_union : U n = W ∪ PrevΔ := (Set.sdiff_union_of_subset hPrevΔ_sub_U).symm
    have hU_le : μ.real (U n) ≤ μ.real W + μ.real PrevΔ := by
      rw [hU_eq_union]; exact measureReal_union_le W PrevΔ
    have hU0_pos : 0 < μ.real (U 0) := by
      rw [hU_meas 0]; exact podviginPartialSum_pos ha0 ha1 0
    have hW_real_pos : 0 < μ.real W := by
      have hmono : μ.real (U 0) ≤ μ.real (U n) := measureReal_mono (hU_mono (Nat.zero_le n))
      linarith
    by_contra h0
    have h0' : μ W = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hr : μ.real W = 0 := by simp [Measure.real, h0']
    linarith
  let sb : ℕ → ℝ := fun i ↦ if hi : i ≤ n then stageBound (p.stages i hi) else 1
  have hsb_pos : ∀ i ∈ Finset.Iic n, 0 < sb i := by
    intro i hi
    have hin : i ≤ n := Finset.mem_Iic.mp hi
    simp only [sb, hin, ↓reduceDIte]
    exact stageBound_pos (p.stages i hin)
  let bnd : ℝ := min (μ.real (U 0)) (Finset.inf' (Finset.Iic n) Finset.nonempty_Iic sb)
  have hbnd_pos : 0 < bnd := by
    refine lt_min ?_ ?_
    · rw [hU_meas 0]; exact podviginPartialSum_pos ha0 ha1 0
    · rw [Finset.lt_inf'_iff]; exact hsb_pos
  let δ : ℝ := (1 / 2 : ℝ) ^ (n + 2) * bnd
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨T_next, Δ_n, hΔnm, hΔn_sub_WA, hT_next_mp, hΔn_lt, hT_next_agree,
      hU1_img_raw, hU1_erg_raw⟩ :=
    exists_ergodic_top_level_step (hUm n) hWm (hAm (n + 1)) hWU (hU_sub_A (Nat.lt_succ_self n))
      hW_pos (hA_pos (n + 1)) sn.hT_mp sn.hU_img sn.hU_erg
      (sn.hA_img (n + 1) (Nat.lt_succ_self n)) (sn.hA_erg (n + 1) (Nat.lt_succ_self n)) hδ_pos
  have hΔn_sub_U1 : Δ_n ⊆ U (n + 1) := by
    rw [hU_succ n]; exact hΔn_sub_WA.trans (union_subset_union hWU Subset.rfl)
  have hΔn_disj_prev : ∀ r (hr : r < n), Disjoint (p.Δ r hr) Δ_n := by
    intro r hr
    refine Set.disjoint_left.mpr fun x hxr hxΔn ↦ ?_
    rcases hΔn_sub_WA hxΔn with hxW | hxA
    · exact hxW.2 (mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩)
    · exact Set.disjoint_left.mp (hU_sub_A (by omega : r + 1 < n + 1)) (p.hΔ_sub r hr hxr) hxA
  have hΔn_real : μ.real Δ_n ≤ (1 / 2 : ℝ) ^ (n + 2) * bnd := by
    have h1 := (ENNReal.toReal_le_toReal (measure_ne_top μ Δ_n) ENNReal.ofReal_ne_top).mpr hΔn_lt.le
    rwa [ENNReal.toReal_ofReal hδ_pos.le] at h1
  have hU1_img : T_next '' U (n + 1) = U (n + 1) := by
    simpa only [← hU_succ n] using hU1_img_raw
  have hU1_erg :
      Ergodic (MapsTo.restrict T_next (U (n + 1)) (U (n + 1)) (mapsTo_of_image_eq hU1_img))
        (μ.comap (Subtype.val : U (n + 1) → X)) := by
    revert hU1_img_raw hU1_erg_raw
    rw [← hU_succ n]
    intro _ h
    exact h
  have hU1_pos : 0 < μ (U (n + 1)) := by
    by_contra h0
    have h0' : μ (U (n + 1)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hr : μ.real (U (n + 1)) = 0 := by simp [Measure.real, h0']
    rw [hU_meas (n + 1)] at hr
    linarith [podviginPartialSum_pos ha0 ha1 (n + 1)]
  have hc1_eq : μ.real (A 0 ∩ U (n + 1)) / μ.real (U (n + 1)) = cSeq a (n + 1) := by
    rw [hA0_U (n + 1), hA0_real, hU_meas (n + 1)]; rfl
  obtain ⟨N₁, hN₁1, hψN₁, hN₁_good⟩ := exists_birkhoff_slow_index (hUm (n + 1)) (hAm 0)
    hU1_img hU1_erg hU1_pos hψ (epsSeq_pos ha0 ha1 (n + 1))
    (div_pos (cSeq_sub_pos ha0 ha1 (n + 1)) (by positivity : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ)))
  rw [hc1_eq] at hN₁_good
  obtain ⟨M₁, hM₁1, hM₁_birk⟩ := exists_birkhoff_horizon_on_subset hT_next_mp (hUm (n + 1))
    hU1_img hU1_erg E hEm (n + 1) (by positivity : (0 : ℝ) < 1 / ((n + 1 + 1 : ℕ) : ℝ))
  have hAk_img : ∀ (k : ℕ) (hk : n + 1 < k), T_next '' A k = A k := by
    intro k hk
    have hdisj : Disjoint Δ_n (A k) := (hU_sub_A hk).mono_left hΔn_sub_U1
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hT_next_agree x (Set.disjoint_right.mp hdisj hx)]
      exact sn.hA_img k (by omega) ▸ mem_image_of_mem sn.T hx
    · obtain ⟨x, hxA, hxy⟩ := (sn.hA_img k (by omega)).symm ▸ hy
      refine ⟨x, hxA, ?_⟩
      rw [hT_next_agree x (Set.disjoint_right.mp hdisj hxA), hxy]
  have hAk_erg : ∀ (k : ℕ) (hk : n + 1 < k),
      Ergodic (MapsTo.restrict T_next (A k) (A k) (mapsTo_of_image_eq (hAk_img k hk)))
        (μ.comap (Subtype.val : A k → X)) := by
    intro k hk
    have hdisj : Disjoint Δ_n (A k) := (hU_sub_A hk).mono_left hΔn_sub_U1
    have hrest : MapsTo.restrict T_next (A k) (A k) (mapsTo_of_image_eq (hAk_img k hk)) =
        MapsTo.restrict sn.T (A k) (A k) (mapsTo_of_image_eq (sn.hA_img k (by omega))) := by
      ext x; exact hT_next_agree x.1 (Set.disjoint_right.mp hdisj x.2)
    rw [hrest]; exact sn.hA_erg k (by omega)
  let s_next : PodviginStage μ A U E ψ a (n + 1) :=
    { T := T_next, N := N₁, M := M₁, hT_mp := hT_next_mp, hU_img := hU1_img, hU_erg := hU1_erg,
      hA_img := hAk_img, hA_erg := hAk_erg, hN_pos := hN₁1, hψN := hψN₁, hN_good := hN₁_good,
      hM_pos := hM₁1, hM_birk := fun m hm ↦ hM₁_birk hU1_pos m hm }
  let stages' : ∀ k ≤ n + 1, PodviginStage μ A U E ψ a k := fun k hk ↦
    if hkn : k ≤ n then p.stages k hkn
    else by
      obtain rfl : k = n + 1 := by omega
      exact s_next
  let Δ' : ∀ k < n + 1, Set X := fun k hk ↦
    if hkn : k < n then p.Δ k hkn else Δ_n
  have hstages_le : ∀ k (hkn : k ≤ n), stages' k (Nat.le_succ_of_le hkn) = p.stages k hkn :=
    fun k hkn ↦ by simp only [stages', hkn, ↓reduceDIte]
  have hstages_top : stages' (n + 1) le_rfl = s_next := by
    simp only [stages', Nat.not_succ_le_self, ↓reduceDIte]
  have hΔ'_lt : ∀ k (hkn : k < n), Δ' k (Nat.lt_succ_of_lt hkn) = p.Δ k hkn :=
    fun k hkn ↦ by simp only [Δ', hkn, ↓reduceDIte]
  have hΔ'_top : Δ' n (Nat.lt_succ_self n) = Δ_n := by
    simp only [Δ', lt_irrefl, ↓reduceDIte]
  refine ⟨
    { stages := stages'
      Δ := Δ'
      hΔm := fun k hk ↦ by
        dsimp only [Δ']; split_ifs with hkn
        exacts [p.hΔm k hkn, hΔnm]
      hΔ_sub := fun k hk ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkn_eq | hkn
        · subst k; rw [hΔ'_top]; exact hΔn_sub_U1
        · rw [hΔ'_lt k hkn]; exact p.hΔ_sub k hkn
      hΔ_disj := fun i hi j hj hij ↦ by
        dsimp only [Δ']; split_ifs with hin hjn hjn'
        · exact p.hΔ_disj i hin j hjn hij
        · exact hΔn_disj_prev i hin
        · exact (hΔn_disj_prev j hjn').symm
        · exact (hij (by omega)).elim
      hΔ_agree := fun k hk x hx ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkn_eq | hkn
        · subst k
          rw [hstages_top, hstages_le n le_rfl]
          rw [hΔ'_top] at hx
          exact hT_next_agree x hx
        · rw [hstages_le k (le_of_lt hkn), hstages_le (k + 1) hkn]
          rw [hΔ'_lt k hkn] at hx
          exact p.hΔ_agree k hkn x hx
      hΔ_small := fun k hk ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkn_eq | hkn
        · subst k
          rw [hΔ'_top]
          refine hΔn_real.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          dsimp only [bnd]
          refine min_le_min le_rfl (Finset.le_inf' _ _ fun i hi ↦ ?_)
          have hin : i ≤ n := Finset.mem_Iic.mp hi
          simp only [hin, ↓reduceDIte, hstages_le i hin]
          exact (Finset.inf'_le sb hi).trans_eq (by simp only [sb, hin, ↓reduceDIte])
        · rw [hΔ'_lt k hkn]
          refine (p.hΔ_small k hkn).trans_eq ?_
          congr 3
          ext i
          split_ifs with hik
          · rw [hstages_le i (hik.trans (le_of_lt hkn))]
          · rfl },
    hstages_le, hΔ'_lt⟩

end InductiveConstruction

/-! ### 4. Main Theorem (Theorem 3 of `arXiv:2211.06599`) -/

section MainTheorem

/-- **Theorem 3** (`arXiv:2211.06599`, lines 105–165): for every positive null sequence
`ψ(N) → +0` (`IsPositiveNullSeq ψ`) and every target measure `a ∈ (0, 1)`, there exist a
measurable set `A` with `μ A = ENNReal.ofReal a` and an ergodic measure-preserving measurable
automorphism `T : X ≃ᵐ X` of any atomless standard Borel probability space `(X, μ)` such that
for `f = χ_A` and `μ`-almost every `x`,
`limsup_{N → ∞} |f_N(T, x) - μ(A)| / ψ(N) = ∞`. -/
theorem theorem3_podvigin_slow_pointwise_convergence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {ψ : ℕ → ℝ} (hψ : IsPositiveNullSeq ψ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (A : Set X) (T : X ≃ᵐ X),
      MeasurableSet A ∧ μ A = ENNReal.ofReal a ∧
      MeasurePreserving T μ μ ∧ Ergodic T μ ∧
      ∀ᵐ x ∂μ,
        Filter.limsup (fun N : ℕ ↦
          ((|ergodicAverage T (A.indicator (1 : X → ℝ)) N x - μ.real A| / ψ N : ℝ) : EReal))
          Filter.atTop = ⊤ := by
  have hw_pos : ∀ j : ℕ, 0 < podviginWeights a j := podviginWeights_pos ha0 ha1
  have hw_sum : ∑' j : ℕ, podviginWeights a j = 1 := (podviginWeights_hasSum a).tsum_eq
  obtain ⟨A, hAm, hA_disj, hA_union, hA_meas⟩ :=
    exists_countable_measurable_partition_pos μ (podviginWeights a) hw_pos hw_sum
  have hA0_meas : μ (A 0) = ENNReal.ofReal a := hA_meas 0
  have hA0_real : μ.real (A 0) = a := by simp [Measure.real, hA0_meas, ha0.le]
  have hA_pos : ∀ j : ℕ, 0 < μ (A j) := fun j ↦ by
    rw [hA_meas j]; exact ENNReal.ofReal_pos.mpr (hw_pos j)
  let U : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.Iic n, A j
  have hUm : ∀ n : ℕ, MeasurableSet (U n) := fun n ↦
    Finset.measurableSet_biUnion _ fun j _ ↦ hAm j
  have hU_mono : Monotone U := fun m n hmn x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨hj', hxj⟩
    exact mem_biUnion (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj').trans hmn)) hxj
  have hU_union : (⋃ n : ℕ, U n) = Set.univ := by
    rw [← hA_union]; ext x; simp only [U, mem_iUnion, Finset.mem_Iic]
    exact ⟨fun ⟨_, j, _, hxj⟩ ↦ ⟨j, hxj⟩, fun ⟨j, hxj⟩ ↦ ⟨j, j, le_rfl, hxj⟩⟩
  have hU0_eq : U 0 = A 0 := by ext x; simp [U]
  have hU_succ : ∀ n : ℕ, U (n + 1) = U n ∪ A (n + 1) := by
    intro n; ext x; simp only [U, Finset.mem_Iic, mem_iUnion, mem_union]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ by
        rcases Nat.of_le_succ hj with hle | rfl
        exacts [Or.inl ⟨j, hle, hxj⟩, Or.inr hxj],
      by rintro (⟨j, hle, hxj⟩ | hxj)
         exacts [⟨j, Nat.le_succ_of_le hle, hxj⟩, ⟨n + 1, le_rfl, hxj⟩]⟩
  have hU_sub_A : ∀ {i k : ℕ}, i < k → Disjoint (U i) (A k) := by
    intro i k hik; refine Set.disjoint_left.mpr fun x hxi hxk ↦ ?_
    rcases mem_iUnion.mp hxi with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨hj', hxj⟩
    have hjk : j ≠ k := by have := Finset.mem_Iic.mp hj'; omega
    exact Set.disjoint_left.mp (hA_disj hjk) hxj hxk
  have hA0_U : ∀ n : ℕ, A 0 ∩ U n = A 0 := fun n ↦
    inter_eq_left.mpr fun _ hx ↦ mem_biUnion (Finset.mem_Iic.mpr (Nat.zero_le n)) hx
  have hU_meas : ∀ n : ℕ, μ.real (U n) = podviginPartialSum a n := by
    intro n
    have hmu : μ (U n) = ∑ j ∈ Finset.Iic n, μ (A j) :=
      measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun j _ ↦ hAm j)
    dsimp only [Measure.real, podviginPartialSum]
    rw [hmu, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ (A j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_meas j, ENNReal.toReal_ofReal (hw_pos j).le]
  obtain ⟨E, hEm, hE_pi, hE_gen⟩ := exists_countable_piSystem_generating X
  obtain ⟨T₀, hT₀_mp, hT₀_erg⟩ :=
    exists_piecewise_ergodic_equiv μ A hAm hA_disj hA_union hA_pos
  have hex0 : Nonempty (PodviginPrefix μ A U E ψ a 0) :=
    exists_podviginPrefix_zero hAm hUm hEm hU0_eq ha0 ha1 hU_meas hA0_U hA0_real hψ
      T₀ hT₀_mp hT₀_erg
  have hex_succ : ∀ (n : ℕ) (p : PodviginPrefix μ A U E ψ a n),
      ∃ p' : PodviginPrefix μ A U E ψ a (n + 1),
        (∀ k (hk : k ≤ n), p'.stages k (Nat.le_succ_of_le hk) = p.stages k hk) ∧
        (∀ k (hk : k < n), p'.Δ k (Nat.lt_succ_of_lt hk) = p.Δ k hk) :=
    fun n p ↦ exists_podviginPrefix_succ hAm hUm hEm hU_mono hU_sub_A hU_succ ha0 ha1
      hU_meas hA0_U hA0_real hA_pos hψ n p
  let pref : ∀ n : ℕ, PodviginPrefix μ A U E ψ a n :=
    Nat.rec (Classical.choice hex0) (fun n pn ↦ Classical.choose (hex_succ n pn))
  have hpref_stages_succ : ∀ (n k : ℕ) (hk : k ≤ n),
      (pref (n + 1)).stages k (Nat.le_succ_of_le hk) = (pref n).stages k hk :=
    fun n k hk ↦ (Classical.choose_spec (hex_succ n (pref n))).1 k hk
  have hpref_Δ_succ : ∀ (n k : ℕ) (hk : k < n),
      (pref (n + 1)).Δ k (Nat.lt_succ_of_lt hk) = (pref n).Δ k hk :=
    fun n k hk ↦ (Classical.choose_spec (hex_succ n (pref n))).2 k hk
  have hpref_stages_eq : ∀ (m n : ℕ) (hmn : m ≤ n) (k : ℕ) (hkm : k ≤ m),
      (pref n).stages k (hkm.trans hmn) = (pref m).stages k hkm := by
    intro m n hmn k hkm
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ r hmr ih => rw [hpref_stages_succ r k (hkm.trans hmr), ih]
  have hpref_Δ_eq : ∀ (m n : ℕ) (hmn : m ≤ n) (k : ℕ) (hkm : k < m),
      (pref n).Δ k (lt_of_lt_of_le hkm hmn) = (pref m).Δ k hkm := by
    intro m n hmn k hkm
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ r hmr ih => rw [hpref_Δ_succ r k (lt_of_lt_of_le hkm hmr), ih]
  let st : ∀ n : ℕ, PodviginStage μ A U E ψ a n := fun n ↦ (pref n).stages n le_rfl
  let T_seq : ℕ → (X ≃ᵐ X) := fun n ↦ (st n).T
  let Δ : ℕ → Set X := fun n ↦ (pref (n + 1)).Δ n (Nat.lt_succ_self n)
  have hΔm : ∀ n : ℕ, MeasurableSet (Δ n) := fun n ↦ (pref (n + 1)).hΔm n (Nat.lt_succ_self n)
  have hΔ_disj : Pairwise (Disjoint on Δ) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    dsimp only [Δ, Function.onFun]
    rw [← hpref_Δ_eq (i + 1) (j + 1) (by omega) i (Nat.lt_succ_self i)]
    exact (pref (j + 1)).hΔ_disj i (by omega) j (Nat.lt_succ_self j) hij
  have hagree : ∀ (n : ℕ) (x : X), x ∉ Δ n → T_seq (n + 1) x = T_seq n x := by
    intro n x hx
    dsimp only [T_seq, st, Δ] at hx ⊢
    rw [← hpref_stages_succ n n le_rfl]
    exact (pref (n + 1)).hΔ_agree n (Nat.lt_succ_self n) x hx
  have hΔ_small_stage : ∀ (n k : ℕ), μ.real (Δ (n + k)) ≤
      (1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n) := by
    intro n k
    have h1 := (pref (n + k + 1)).hΔ_small (n + k) (Nat.lt_succ_self (n + k))
    refine h1.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity))
    have hmem : n ∈ Finset.Iic (n + k) := Finset.mem_Iic.mpr (Nat.le_add_right n k)
    have hle := Finset.inf'_le (f := fun i ↦
      if hi : i ≤ n + k then
        stageBound ((pref (n + k + 1)).stages i (hi.trans (le_of_lt (Nat.lt_succ_self (n + k)))))
      else 1) hmem
    simp only [Nat.le_add_right n k, ↓reduceDIte] at hle
    rwa [hpref_stages_eq n (n + k + 1) (by omega) n le_rfl] at hle
  have htail_real : ∀ (n : ℕ),
      μ.real (⋃ k : ℕ, Δ (n + k)) ≤ (1 / 2 : ℝ) ^ (n + 1) * stageBound (st n) := by
    intro n
    have hgeom_summ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n)) := by
      have h1 :=
        (hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ (n + 2) * stageBound (st n))).summable
      have heq : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2) * stageBound (st n)) * (1 / 2 : ℝ) ^ k) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n) := by
        ext k; rw [show n + k + 2 = (n + 2) + k by omega, pow_add]; ring
      rwa [heq] at h1
    have hgeom_tsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n) =
        (1 / 2 : ℝ) ^ (n + 1) * stageBound (st n) := by
      have h1 := hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ (n + 2) * stageBound (st n))
      have heq : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2) * stageBound (st n)) * (1 / 2 : ℝ) ^ k) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n) := by
        ext k; rw [show n + k + 2 = (n + 2) + k by omega, pow_add]; ring
      rw [heq] at h1
      rw [h1.tsum_eq, show n + 2 = (n + 1) + 1 by omega, pow_succ]
      ring
    have hmeas_le : μ (⋃ k : ℕ, Δ (n + k)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * stageBound (st n)) := by
      refine (measure_iUnion_le _).trans ?_
      have hterm_le : ∀ k : ℕ, μ (Δ (n + k)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k + 2) * stageBound (st n)) := fun k ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Δ (n + k)))]
        exact ENNReal.ofReal_le_ofReal (hΔ_small_stage n k)
      refine (tsum_le_tsum hterm_le).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by
        have := (stageBound_pos (st n)).le; positivity) hgeom_summ, hgeom_tsum]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (stageBound_pos (st n)).le)] at h1
  let T : X ≃ᵐ X := limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree
  have hT_mp : MeasurePreserving T μ μ :=
    measurePreserving_limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree
      (fun n ↦ (st n).hT_mp)
  have hM_decay : Tendsto (fun n : ℕ ↦ ((st n).M : ℝ) * (μ (⋃ k : ℕ, Δ (n + k))).toReal)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
    have h1 : ((st n).M : ℝ) * μ.real (⋃ k : ℕ, Δ (n + k)) ≤
        ((st n).M : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * (1 / (((st n).M : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left
        ((htail_real n).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
        (by positivity)
    have hM_frac : ((st n).M : ℝ) * (1 / (((st n).M : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hprod : ((st n).M : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * (1 / (((st n).M : ℝ) + 1))) ≤
        1 * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [show ((st n).M : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * (1 / (((st n).M : ℝ) + 1))) =
        (((st n).M : ℝ) * (1 / (((st n).M : ℝ) + 1))) * (1 / 2 : ℝ) ^ (n + 1) by ring]
      exact mul_le_mul_of_nonneg_right hM_frac (by positivity)
    dsimp only [Measure.real] at h1
    linarith
  have hT_erg : Ergodic T μ :=
    ergodic_limitMeasurableEquiv_of_pairwiseDisjoint T_seq Δ hΔm hΔ_disj hagree
      (fun n ↦ (st n).hT_mp) U hUm hU_mono hU_union E hEm hE_pi hE_gen
      (fun n ↦ (st n).M) (fun n ↦ (st n).hM_pos)
      (fun n m hm _ ↦ (st n).hM_birk m hm) hM_decay
  refine ⟨A 0, T, hAm 0, hA0_meas, hT_mp, hT_erg, ?_⟩
  have hlim_good : ∀ i : ℕ,
      μ.real (U i) - epsSeq a i ≤
        μ.real {x ∈ U i | |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| ≤
          epsSeq a i} := by
    intro i
    let R_i : Set X := ⋃ k : ℕ, Δ (i + k)
    have hRim : MeasurableSet R_i := MeasurableSet.iUnion fun k ↦ hΔm (i + k)
    have hagree_i : ∀ x ∉ R_i, T x = T_seq i x := fun x hxR ↦
      limitMeasurableEquiv_of_pairwiseDisjoint_apply_of_forall_notMem T_seq Δ hΔm hΔ_disj hagree
        fun k hk hxk ↦ hxR (mem_iUnion.mpr ⟨k - i, by rwa [Nat.add_sub_of_le hk]⟩)
    have hpert := measureReal_good_perturb_ge (st i).hT_mp hRim hagree_i (U i) (A 0)
      (cSeq a i) (epsSeq a i) (st i).N
    have hslack_bound : ((st i).N : ℝ) * μ.real R_i ≤
        μ.real {x ∈ U i | |ergodicAverage (T_seq i) ((A 0).indicator 1) (st i).N x - cSeq a i| <
          epsSeq a i} - (μ.real (U i) - epsSeq a i) := by
      have hR_le : μ.real R_i ≤ stageBound (st i) := by
        refine (htail_real i).trans ?_
        have hpow_le : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        nlinarith [stageBound_pos (st i)]
      have hN_le : ((st i).N : ℝ) * μ.real R_i ≤ ((st i).N : ℝ) * stageBound (st i) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
      have hsb_le := (min_le_right _ _ : stageBound (st i) ≤ _)
      have hdiv_le : ((st i).N : ℝ) * stageBound (st i) ≤
          (((st i).N : ℝ) + 1) * stageBound (st i) :=
        mul_le_mul_of_nonneg_right (by linarith) (stageBound_pos (st i)).le
      have hclear : (((st i).N : ℝ) + 1) * stageBound (st i) ≤
          μ.real {x ∈ U i |
            |ergodicAverage (T_seq i) ((A 0).indicator 1) (st i).N x - cSeq a i| < epsSeq a i} -
            (μ.real (U i) - epsSeq a i) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < ((st i).N : ℝ) + 1)).mp hsb_le
        dsimp only [stageBound]
        linarith
      linarith
    have hmono_le :
        μ.real {x ∈ U i | |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| <
          epsSeq a i} ≤
        μ.real {x ∈ U i | |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| ≤
          epsSeq a i} :=
      measureReal_mono fun _ ⟨hxU, hxlt⟩ ↦ ⟨hxU, hxlt.le⟩
    dsimp only [T_seq] at hslack_bound
    linarith
  let Bad : ℕ → Set X := fun i ↦
    (U i)ᶜ ∪ {x ∈ U i | epsSeq a i < |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i|}
  have hBad_m : ∀ i : ℕ, MeasurableSet (Bad i) := fun i ↦
    (hUm i).compl.union ((hUm i).inter (measurableSet_lt measurable_const
      ((measurable_ergodicAverage hT_mp.measurable (measurable_const.indicator (hAm 0))
        (st i).N).sub measurable_const).norm))
  have hBad_le : ∀ i : ℕ, μ (Bad i) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ i) := by
    intro i
    let Good_i : Set X :=
      {x ∈ U i | |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| ≤ epsSeq a i}
    let Err_i : Set X :=
      {x ∈ U i | epsSeq a i < |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i|}
    have hErr_m : MeasurableSet Err_i := (hUm i).inter (measurableSet_lt measurable_const
      ((measurable_ergodicAverage hT_mp.measurable (measurable_const.indicator (hAm 0))
        (st i).N).sub measurable_const).norm)
    have hU_split : U i = Good_i ∪ Err_i := by
      ext x; simp only [Good_i, Err_i, mem_union, mem_ofPred_eq]
      exact ⟨fun hxU ↦ if hle : _ ≤ epsSeq a i then Or.inl ⟨hxU, hle⟩
          else Or.inr ⟨hxU, lt_of_not_ge hle⟩,
        by rintro (⟨hxU, _⟩ | ⟨hxU, _⟩) <;> exact hxU⟩
    have hU_disj_GE : Disjoint Good_i Err_i :=
      Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ not_lt_of_ge h1 h2
    have hU_eq_sum : μ.real (U i) = μ.real Good_i + μ.real Err_i := by
      have h1 : μ (U i) = μ Good_i + μ Err_i := by
        rw [hU_split]; exact measure_union hU_disj_GE hErr_m
      simp only [Measure.real, h1]
      exact ENNReal.toReal_add (measure_ne_top μ Good_i) (measure_ne_top μ Err_i)
    have hErr_real : μ.real Err_i ≤ epsSeq a i := by linarith [hlim_good i]
    have hUc_real : μ.real (U i)ᶜ = (1 - a) * (1 / 2 : ℝ) ^ i := by
      dsimp only [Measure.real]
      rw [prob_compl_eq_one_sub (hUm i), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
      have hUi := hU_meas i
      dsimp only [Measure.real] at hUi
      rw [hUi, podviginPartialSum_eq]
      ring
    have hBad_real : μ.real (Bad i) ≤ 2 * (1 / 2 : ℝ) ^ i := by
      have h1 : μ.real (Bad i) ≤ μ.real (U i)ᶜ + μ.real Err_i := measureReal_union_le _ _
      have heps_le : epsSeq a i ≤ (1 / 2 : ℝ) ^ (i + 2) := min_le_right _ _
      have hpow2 : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2 : ℝ) ^ i := by
        rw [pow_add]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
      have h1a : (1 - a) * (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Bad i))]
    exact ENNReal.ofReal_le_ofReal hBad_real
  have hBC : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∉ Bad i := by
    let Tail : ℕ → Set X := fun K ↦ ⋃ i ≥ K, Bad i
    have hTail_m : ∀ K, MeasurableSet (Tail K) := fun K ↦
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hBad_m i
    have hTail_anti : Antitone Tail := fun m n hmn x hx ↦ by
      rcases mem_iUnion.mp hx with ⟨i, hi⟩; rcases mem_iUnion.mp hi with ⟨him, hxi⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨le_trans hmn him, hxi⟩⟩
    have hTail_tendsto : Tendsto (fun K ↦ μ (Tail K)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun K ↦ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ K)) ?_
        (Eventually.of_forall fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Eventually.of_forall fun K ↦ ?_)
      · rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.tendsto 0 |>.comp ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
      · have hsub : Tail K ⊆ ⋃ r : ℕ, Bad (K + r) := by
          intro x hx; rcases mem_iUnion.mp hx with ⟨i, hi⟩; rcases mem_iUnion.mp hi with ⟨hiK, hxi⟩
          exact mem_iUnion.mpr ⟨i - K, by rwa [Nat.add_sub_of_le hiK]⟩
        refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
        have hgeom_summ : Summable (fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (K + r)) := by
          have h1 := (hasSum_geometric_two.mul_left (2 * (1 / 2 : ℝ) ^ K)).summable
          have heq : (fun r : ℕ ↦ (2 * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ r) =
              fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (K + r) := by
            ext r; rw [pow_add]; ring
          rwa [heq] at h1
        have hgeom_tsum : ∑' r : ℕ, 2 * (1 / 2 : ℝ) ^ (K + r) = 4 * (1 / 2 : ℝ) ^ K := by
          have h1 := hasSum_geometric_two.mul_left (2 * (1 / 2 : ℝ) ^ K)
          have heq : (fun r : ℕ ↦ (2 * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ r) =
              fun r : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (K + r) := by
            ext r; rw [pow_add]; ring
          rw [heq] at h1; rw [h1.tsum_eq]; ring
        refine (tsum_le_tsum fun r ↦ hBad_le (K + r)).trans ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_summ, hgeom_tsum]
    have hInter_null : μ (⋂ K : ℕ, Tail K) = 0 := by
      have ht := tendsto_measure_iInter_atTop (fun K ↦ (hTail_m K).nullMeasurableSet) hTail_anti
        ⟨0, measure_ne_top μ _⟩
      exact tendsto_nhds_unique ht hTail_tendsto
    rw [measure_eq_zero_iff_ae_notMem] at hInter_null
    filter_upwards [hInter_null] with x hx
    rw [mem_iInter, not_forall] at hx
    obtain ⟨K, hK⟩ := hx
    rw [eventually_atTop]
    exact ⟨K, fun i hi hxi ↦ hK (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxi⟩⟩)⟩
  have hN_tendsto : Tendsto (fun i : ℕ ↦ (st i).N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let η₀ : ℝ := ((Finset.Icc 1 (max 1 M)).image ψ).min'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 M⟩⟩ _)
    have hη₀_pos : 0 < η₀ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact hψ.1 k (Finset.mem_Icc.mp hk).1
    obtain ⟨I, hI⟩ := exists_nat_gt (1 / η₀)
    refine ⟨I, fun i hi ↦ ?_⟩
    by_contra hlt
    have hleM : (st i).N ≤ max 1 M := le_trans (Nat.le_of_not_ge hlt) (le_max_right 1 M)
    have hmem : ψ (st i).N ∈ (Finset.Icc 1 (max 1 M)).image ψ :=
      Finset.mem_image_of_mem ψ (Finset.mem_Icc.mpr ⟨(st i).hN_pos, hleM⟩)
    have hη_le : η₀ ≤ ψ (st i).N := Finset.min'_le _ _ hmem
    have hψ_lt : ψ (st i).N < 1 / ((i : ℝ) + 1) := by
      refine (st i).hψN.trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hc_le_one : cSeq a i ≤ 1 := by
        have hpos := podviginPartialSum_pos ha0 ha1 i
        dsimp only [cSeq]
        rw [div_le_one hpos, podviginPartialSum_eq]
        have h1 : (1 - a) * (1 / 2 : ℝ) ^ i ≤ 1 - a :=
          mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by positivity) (by norm_num))
        linarith
      have hc_lt : cSeq a i - a < 1 := by linarith
      nlinarith [(by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    have h1 : 1 / ((i : ℝ) + 1) < η₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have hi_real : (I : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      have h2 := (div_lt_iff₀ hη₀_pos).mp hI
      nlinarith
    linarith
  filter_upwards [hBC] with x hx_ev
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hle_succ : ((r + 1 : ℝ) : EReal) ≤
      Filter.limsup (fun N : ℕ ↦
        ((|ergodicAverage T ((A 0).indicator (1 : X → ℝ)) N x - μ.real (A 0)| / ψ N : ℝ) :
          EReal)) Filter.atTop := by
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun M ↦ ?_)
      ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
    obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp hx_ev
    obtain ⟨I₂, hI₂⟩ := tendsto_atTop_atTop.mp hN_tendsto M
    obtain ⟨I₃, hI₃⟩ := exists_nat_ge (2 * (r + 1))
    let i := max I₁ (max I₂ I₃)
    have hi_good : x ∉ Bad i := hI₁ i (le_max_left _ _)
    have hxUi : x ∈ U i := by
      by_contra hnot; exact hi_good (Or.inl hnot)
    have hdiff_le : |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| ≤ epsSeq a i := by
      by_contra hgt; exact hi_good (Or.inr ⟨hxUi, lt_of_not_ge hgt⟩)
    have htri : (cSeq a i - a) - epsSeq a i ≤
        |ergodicAverage T ((A 0).indicator 1) (st i).N x - a| := by
      have hsub : cSeq a i - a =
          (ergodicAverage T ((A 0).indicator 1) (st i).N x - a) -
          (ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i) := by ring
      have habs : cSeq a i - a ≤
          |ergodicAverage T ((A 0).indicator 1) (st i).N x - a| +
          |ergodicAverage T ((A 0).indicator 1) (st i).N x - cSeq a i| :=
        (le_abs_self _).trans (by rw [hsub]; exact abs_sub _ _)
      linarith
    have heps_half : epsSeq a i ≤ (cSeq a i - a) / 2 := min_le_left _ _
    have hψi_pos : 0 < ψ (st i).N := hψ.1 (st i).N (st i).hN_pos
    have hψi_lt : ψ (st i).N < (cSeq a i - a) / ((i + 1 : ℕ) : ℝ) := (st i).hψN
    have hratio : ((i + 1 : ℕ) : ℝ) / 2 ≤
        |ergodicAverage T ((A 0).indicator (1 : X → ℝ)) (st i).N x - μ.real (A 0)| /
          ψ (st i).N := by
      rw [hA0_real, le_div_iff₀ hψi_pos]
      have hmul : ((i + 1 : ℕ) : ℝ) * ψ (st i).N ≤ cSeq a i - a := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ))).mp hψi_lt
        linarith
      linarith
    refine ⟨(st i).N, hI₂ i (le_trans (le_max_left I₂ I₃) (le_max_right _ _)), ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hi3 : (I₃ : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast le_trans (le_max_right I₂ I₃) (le_max_right _ _)
    push_cast at hratio
    linarith
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle_succ

end MainTheorem

end Papers.arxiv_2211_06599
