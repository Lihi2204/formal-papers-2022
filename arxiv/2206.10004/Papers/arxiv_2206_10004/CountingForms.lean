module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Multilinear Simplex Counting Forms and Zero-Smoothing Limit

This module defines the sharp and smoothed multilinear counting forms `countingFormZero`
($\mathcal{N}^0_\lambda$) and `countingFormSmooth` ($\mathcal{N}^\varepsilon_\lambda$), together
with the heat-equation error integral form `errorIntegralForm` ($N(v, \lambda, a, b, A)$), and
establishes simplex detection (`simplexCopy_of_countingFormZero_pos`), Fubini/shift formulas,
and the zero-smoothing limit (`tendsto_countingFormSmooth_zero`).

## Main declarations

- `diffConfig`, `configOfOriginDiff`, `volume_preserving_configOriginDiffEquiv`
- `simplexMeasureProd`, `hypergraphProdInd`
- `simplexMeasureConvGaussian`, `simplexMeasureConvLaplacian`
- `countingFormZero`, `countingFormSmooth`, `errorIntegralForm`
- `simplexCopy_of_countingFormZero_pos`
- `integrable_countingFormSmooth`, `tendsto_countingFormSmooth_zero`

## Source correspondence

Formalizes Section 2, Section 4, and the zero-smoothing
limit statement of `main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal InnerProductSpace

/-! ### Configuration Space Coordinate Change -/

section Coordinates

/-- The tuple of simplex edge differences `(x_i^r - x_i^0)_{r=1}^{l_i}` extracted from a
configuration `x : ConfigSpace k l` at factor `i`. -/
def diffConfig {n : ℕ} {k l : Fin n → ℕ} (x : ConfigSpace k l) (i : Fin n)
    (r : Fin (l i)) : EuclideanSpace ℝ (Fin (k i + 1)) :=
  x i r.succ - x i 0

/-- Definitional unfolding of `diffConfig`. -/
lemma diffConfig_def {n : ℕ} {k l : Fin n → ℕ} (x : ConfigSpace k l) (i : Fin n) :
    diffConfig x i = fun r ↦ x i r.succ - x i 0 :=
  (rfl)

/-- Evaluation formula for `diffConfig`. -/
@[simp, grind =]
lemma diffConfig_apply {n : ℕ} {k l : Fin n → ℕ} (x : ConfigSpace k l) (i : Fin n)
    (r : Fin (l i)) : diffConfig x i r = x i r.succ - x i 0 :=
  (rfl)

/-- Continuity of `x ↦ diffConfig x i`. -/
theorem continuous_diffConfig {n : ℕ} {k l : Fin n → ℕ} (i : Fin n) :
    Continuous fun x : ConfigSpace k l ↦ diffConfig x i := by
  rw [show (fun x : ConfigSpace k l ↦ diffConfig x i) = fun x r ↦ x i r.succ - x i 0 by
    ext x r; rfl]
  refine continuous_pi fun r ↦ ?_
  have h1 : Continuous fun x : ConfigSpace k l ↦ x i r.succ :=
    (continuous_apply r.succ).comp (continuous_apply i)
  have h0 : Continuous fun x : ConfigSpace k l ↦ x i 0 :=
    (continuous_apply 0).comp (continuous_apply i)
  exact h1.sub h0

/-- Measurability of `x ↦ diffConfig x i`. -/
@[fun_prop]
theorem measurable_diffConfig {n : ℕ} {k l : Fin n → ℕ} (i : Fin n) :
    Measurable fun x : ConfigSpace k l ↦ diffConfig x i :=
  (continuous_diffConfig i).measurable

/-- Reconstructs a configuration `ConfigSpace k l` from base point `x₀ : TargetSpace k` and
displacement tuples `y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))`. -/
def configOfOriginDiff {n : ℕ} {k l : Fin n → ℕ} (x₀ : TargetSpace k)
    (y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) : ConfigSpace k l :=
  fun i ↦ Fin.cons (x₀ i) (fun r ↦ x₀ i + y i r)

/-- Definitional unfolding of `configOfOriginDiff`. -/
lemma configOfOriginDiff_def {n : ℕ} {k l : Fin n → ℕ} (x₀ : TargetSpace k)
    (y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    configOfOriginDiff x₀ y = fun i ↦ Fin.cons (x₀ i) (fun r ↦ x₀ i + y i r) :=
  (rfl)

/-- The base vertex `(configOfOriginDiff x₀ y) i 0` equals `x₀ i`. -/
@[simp]
lemma configOfOriginDiff_apply_zero {n : ℕ} {k l : Fin n → ℕ} (x₀ : TargetSpace k)
    (y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) (i : Fin n) :
    configOfOriginDiff x₀ y i 0 = x₀ i := by
  rw [configOfOriginDiff_def]; simp

/-- The `r.succ`-th vertex `(configOfOriginDiff x₀ y) i r.succ` equals `x₀ i + y i r`. -/
@[simp]
lemma configOfOriginDiff_apply_succ {n : ℕ} {k l : Fin n → ℕ} (x₀ : TargetSpace k)
    (y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) (i : Fin n)
    (r : Fin (l i)) : configOfOriginDiff x₀ y i r.succ = x₀ i + y i r := by
  rw [configOfOriginDiff_def]; simp

/-- Recovering edge displacements from `configOfOriginDiff`. -/
@[simp]
lemma diffConfig_configOfOriginDiff {n : ℕ} {k l : Fin n → ℕ} (x₀ : TargetSpace k)
    (y : (i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) (i : Fin n) :
    diffConfig (configOfOriginDiff x₀ y) i = y i := by
  ext r; simp

/-- Rebuilding a configuration from its base vertex and edge displacements. -/
@[simp]
lemma configOfOriginDiff_origin_diff {n : ℕ} {k l : Fin n → ℕ} (x : ConfigSpace k l) :
    configOfOriginDiff (fun i ↦ x i 0) (diffConfig x) = x := by
  ext i r j
  induction r using Fin.cases with
  | zero => simp
  | succ r => simp

/-- Joint continuity of `(x₀, y) ↦ configOfOriginDiff x₀ y`. -/
theorem continuous_configOfOriginDiff {n : ℕ} (k l : Fin n → ℕ) :
    Continuous (fun p : TargetSpace k ×
        ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
      configOfOriginDiff p.1 p.2) := by
  rw [show (fun p : TargetSpace k ×
      ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        configOfOriginDiff p.1 p.2) =
      fun p i r ↦ Fin.cases (p.1 i) (fun s ↦ p.1 i + p.2 i s) r by
    ext p i r j
    induction r using Fin.cases with
    | zero => simp
    | succ r => simp]
  refine continuous_pi fun i ↦ continuous_pi fun r ↦ ?_
  induction r using Fin.cases with
  | zero => exact (continuous_apply i).comp continuous_fst
  | succ r =>
    exact ((continuous_apply i).comp continuous_fst).add
      ((continuous_apply r).comp ((continuous_apply i).comp continuous_snd))

/-- Joint measurability of `(x₀, y) ↦ configOfOriginDiff x₀ y`. -/
@[fun_prop]
theorem measurable_configOfOriginDiff {n : ℕ} (k l : Fin n → ℕ) :
    Measurable (fun p : TargetSpace k ×
        ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
      configOfOriginDiff p.1 p.2) :=
  (continuous_configOfOriginDiff k l).measurable

private def singleOriginDiffEquiv (d m : ℕ) :
    EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  let shear : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1, fun r ↦ p.1 + p.2 r)
      invFun := fun p ↦ (p.1, fun r ↦ p.2 r - p.1)
      left_inv := fun ⟨x₀, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x₀, y⟩ ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk
        (Measurable.of_eval fun r ↦
          measurable_fst.add ((measurable_pi_apply r).comp measurable_snd))
      measurable_invFun := measurable_fst.prodMk
        (Measurable.of_eval fun r ↦
          ((measurable_pi_apply r).comp measurable_snd).sub measurable_fst) }
  shear.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm

private lemma singleOriginDiffEquiv_apply (d m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    singleOriginDiffEquiv d m (x₀, y) = Fin.cons x₀ (fun r ↦ x₀ + y r) := by
  ext r j
  induction r using Fin.cases with
  | zero => simp [singleOriginDiffEquiv]
  | succ r => simp [singleOriginDiffEquiv]

private lemma volume_preserving_singleOriginDiffEquiv (d m : ℕ) :
    MeasurePreserving (singleOriginDiffEquiv d m) volume volume := by
  let shear : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ (p.1, fun r ↦ p.1 + p.2 r)
  have hshear_meas : Measurable shear := measurable_fst.prodMk
    (Measurable.of_eval fun r ↦ measurable_fst.add ((measurable_pi_apply r).comp measurable_snd))
  have hshear_mp : MeasurePreserving shear volume volume := by
    refine ⟨hshear_meas, ?_⟩
    rw [Measure.volume_eq_prod]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hshear_meas hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hshear_meas hs)]
    rw [lintegral_prod _ (measurable_one.indicator hs).aemeasurable,
      lintegral_prod _ (measurable_one.indicator (hshear_meas hs)).aemeasurable]
    refine lintegral_congr fun x₀ ↦ ?_
    change ∫⁻ y, (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x₀, (fun _ ↦ x₀) + y) ∂volume =
      ∫⁻ y, (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x₀, y) ∂volume
    exact lintegral_add_left_eq_self (fun y ↦ (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x₀, y))
      (fun _ ↦ x₀)
  have hcons_mp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm
  exact hcons_mp.comp hshear_mp

private def piProdEquiv {ι : Type*} (α β : ι → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] :
    ((i : ι) → α i) × ((i : ι) → β i) ≃ᵐ ((i : ι) → α i × β i) where
  toFun p i := (p.1 i, p.2 i)
  invFun q := (fun i ↦ (q i).1, fun i ↦ (q i).2)
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma piProdEquiv_apply {ι : Type*} (α β : ι → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (p : ((i : ι) → α i) × ((i : ι) → β i)) (i : ι) :
    piProdEquiv α β p i = (p.1 i, p.2 i) :=
  (rfl)

private lemma volume_preserving_piProdEquiv {ι : Type*} [Fintype ι] (α β : ι → Type*)
    [∀ i, MeasureSpace (α i)] [∀ i, MeasureSpace (β i)]
    [∀ i, SigmaFinite (volume : Measure (α i))] [∀ i, SigmaFinite (volume : Measure (β i))] :
    MeasurePreserving (piProdEquiv α β) volume volume := by
  refine ⟨(piProdEquiv α β).measurable, ?_⟩
  rw [volume_pi]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (piProdEquiv α β).measurable (MeasurableSet.univ_pi hs),
    ← setLIntegral_one,
    ← lintegral_indicator ((piProdEquiv α β).measurable (MeasurableSet.univ_pi hs))]
  have hind : (piProdEquiv α β ⁻¹' Set.pi Set.univ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      fun p ↦ ∏ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 i, p.2 i) := by
    ext ⟨x, y⟩
    by_cases h : ∀ i : ι, (x i, y i) ∈ s i
    · have hmem : (x, y) ∈ piProdEquiv α β ⁻¹' Set.pi Set.univ s := fun i _ ↦ h i
      rw [Set.indicator_of_mem hmem]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (h i)]
    · push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      have hnot : (x, y) ∉ piProdEquiv α β ⁻¹' Set.pi Set.univ s :=
        fun hmem ↦ hi₀ (hmem i₀ trivial)
      rw [Set.indicator_of_notMem hnot]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [hind, Measure.volume_eq_prod]
  have hm_prod : Measurable fun p : ((i : ι) → α i) × ((i : ι) → β i) ↦
      ∏ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 i, p.2 i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_one.indicator (hs i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  rw [lintegral_prod _ hm_prod.aemeasurable]
  have hinner : ∀ x : (i : ι) → α i,
      ∫⁻ y : (i : ι) → β i, ∏ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i, y i) ∂volume =
      ∏ i : ι, ∫⁻ b : β i, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i, b) ∂volume := by
    intro x
    rw [volume_pi]
    exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume) fun i ↦
      (measurable_one.indicator (hs i)).comp (measurable_const.prodMk measurable_id)
  simp_rw [hinner, volume_pi]
  have houter := TauCeti.lintegral_fintype_prod_eq_prod (μ := fun i : ι ↦ (volume : Measure (α i)))
    (f := fun i a ↦ ∫⁻ b : β i, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂volume)
    fun i ↦ ((measurable_one.indicator (hs i)).lintegral_prod_right')
  rw [houter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← lintegral_prod _ (measurable_const.indicator (hs i)).aemeasurable,
    lintegral_indicator (hs i), setLIntegral_const, one_mul, Measure.volume_eq_prod]

/-- Measurable equivalence identifying `TargetSpace k × ((i : Fin n) → Fin (l i) → ...)` with
`ConfigSpace k l` via `configOfOriginDiff`. -/
def configOriginDiffEquiv {n : ℕ} (k l : Fin n → ℕ) :
    TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))) ≃ᵐ
      ConfigSpace k l :=
  (piProdEquiv (fun i : Fin n ↦ EuclideanSpace ℝ (Fin (k i + 1)))
    (fun i : Fin n ↦ Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))).trans
    (MeasurableEquiv.piCongrRight fun i ↦ singleOriginDiffEquiv (k i + 1) (l i))

/-- Applying `configOriginDiffEquiv` yields `configOfOriginDiff`. -/
@[simp]
lemma configOriginDiffEquiv_apply {n : ℕ} (k l : Fin n → ℕ)
    (p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))) :
    configOriginDiffEquiv k l p = configOfOriginDiff p.1 p.2 := by
  ext i r j
  have h1 : configOriginDiffEquiv k l p i =
      singleOriginDiffEquiv (k i + 1) (l i) (p.1 i, p.2 i) := rfl
  rw [h1, singleOriginDiffEquiv_apply, configOfOriginDiff_def]

/-- The change of variables `configOriginDiffEquiv k l` preserves Lebesgue measure. -/
theorem volume_preserving_configOriginDiffEquiv {n : ℕ} (k l : Fin n → ℕ) :
    MeasurePreserving (configOriginDiffEquiv k l) volume volume := by
  have h1 : MeasurePreserving
      (piProdEquiv (fun i : Fin n ↦ EuclideanSpace ℝ (Fin (k i + 1)))
        (fun i : Fin n ↦ Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1)))) volume volume :=
    volume_preserving_piProdEquiv _ _
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun i ↦ singleOriginDiffEquiv (k i + 1) (l i))
      volume volume := by
    rw [volume_pi, volume_pi]
    exact measurePreserving_pi _ _ fun i ↦ volume_preserving_singleOriginDiffEquiv (k i + 1) (l i)
  exact h2.comp h1

/-- Change of variables in Bochner integrals over `ConfigSpace k l` to base vertex and edge
displacements. -/
theorem integral_configSpace_eq_integral_originDiff {n : ℕ} (k l : Fin n → ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ConfigSpace k l → E) :
    ∫ x : ConfigSpace k l, f x =
      ∫ p : TargetSpace k × ((i : Fin n) → Fin (l i) → EuclideanSpace ℝ (Fin (k i + 1))),
        f (configOfOriginDiff p.1 p.2) := by
  rw [← (volume_preserving_configOriginDiffEquiv k l).integral_comp' f]
  simp only [configOriginDiffEquiv_apply]

end Coordinates

/-! ### Product Simplex Measures and Counting Forms -/

section Forms

/-- Product of the iterated simplex measures `simplexMeasure (v i) lam` over `i : Fin n`. -/
def simplexMeasureProd {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (lam : ℝ) :
    Measure ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :=
  Measure.pi fun i ↦ simplexMeasure (v i) lam

/-- Definitional unfolding of `simplexMeasureProd`. -/
lemma simplexMeasureProd_def {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (lam : ℝ) :
    simplexMeasureProd v lam = Measure.pi fun i ↦ simplexMeasure (v i) lam :=
  (rfl)

/-- `simplexMeasureProd v lam` is a probability measure. -/
instance isProbabilityMeasure_simplexMeasureProd {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (lam : ℝ) :
    IsProbabilityMeasure (simplexMeasureProd v lam) := by
  rw [simplexMeasureProd_def]
  infer_instance

/-- Almost every tuple `y` under `simplexMeasureProd v lam` has the exact Gram matrix of
`lam • v i` on every factor `i : Fin n`. -/
theorem ae_inner_simplexMeasureProd {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    (hv : ∀ i, LinearIndependent ℝ (v i)) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ y ∂simplexMeasureProd v lam,
      ∀ (i : Fin n) (l m : Fin (k i)), ⟪y i l, y i m⟫_ℝ = ⟪lam • v i l, lam • v i m⟫_ℝ := by
  rw [simplexMeasureProd_def, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun j ↦ simplexMeasure (v j) lam) i).quasiMeasurePreserving.ae
    (ae_inner_simplexMeasure (hv i) hlam)

/-- The hypergraph product indicator `∏_{h ∈ ℋ_L} 1_A(Π_h x)` on `ConfigSpace k l`. -/
def hypergraphProdInd {n : ℕ} {k l : Fin n → ℕ} (A : Set (TargetSpace k))
    (x : ConfigSpace k l) : ℝ :=
  ∏ h : HypergraphIndex l, A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h x)

/-- Definitional unfolding of `hypergraphProdInd`. -/
lemma hypergraphProdInd_def {n : ℕ} {k l : Fin n → ℕ} (A : Set (TargetSpace k))
    (x : ConfigSpace k l) :
    hypergraphProdInd A x =
      ∏ h : HypergraphIndex l, A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h x) :=
  (rfl)

/-- `hypergraphProdInd A x` equals `1` if and only if `∀ h, simplexProj h x ∈ A`. -/
lemma hypergraphProdInd_eq_one_iff {n : ℕ} {k l : Fin n → ℕ} {A : Set (TargetSpace k)}
    {x : ConfigSpace k l} :
    hypergraphProdInd A x = 1 ↔ ∀ h : HypergraphIndex l, simplexProj h x ∈ A := by
  rw [hypergraphProdInd_def]
  constructor
  · intro h1 h
    by_contra hmem
    have h0 : ∏ h' : HypergraphIndex l, A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h' x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h) (Set.indicator_of_notMem hmem _)
    linarith
  · intro h
    exact Finset.prod_eq_one fun h' _ ↦ Set.indicator_of_mem (h h') _

/-- `hypergraphProdInd A x` equals `0` if and only if `∃ h, simplexProj h x ∉ A`. -/
lemma hypergraphProdInd_eq_zero_iff {n : ℕ} {k l : Fin n → ℕ} {A : Set (TargetSpace k)}
    {x : ConfigSpace k l} :
    hypergraphProdInd A x = 0 ↔ ∃ h : HypergraphIndex l, simplexProj h x ∉ A := by
  rw [hypergraphProdInd_def]
  constructor
  · intro h0
    by_contra! h
    have h1 : ∏ h' : HypergraphIndex l, A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h' x) = 1 :=
      Finset.prod_eq_one fun h' _ ↦ Set.indicator_of_mem (h h') _
    linarith
  · rintro ⟨h, hh⟩
    exact Finset.prod_eq_zero (Finset.mem_univ h) (Set.indicator_of_notMem hh _)

/-- `hypergraphProdInd A x` is nonnegative. -/
lemma hypergraphProdInd_nonneg {n : ℕ} {k l : Fin n → ℕ} (A : Set (TargetSpace k))
    (x : ConfigSpace k l) : 0 ≤ hypergraphProdInd A x := by
  rw [hypergraphProdInd_def]
  exact Finset.prod_nonneg fun h _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `hypergraphProdInd A x` is at most `1`. -/
lemma hypergraphProdInd_le_one {n : ℕ} {k l : Fin n → ℕ} (A : Set (TargetSpace k))
    (x : ConfigSpace k l) : hypergraphProdInd A x ≤ 1 := by
  by_cases h : ∀ h : HypergraphIndex l, simplexProj h x ∈ A
  · rw [hypergraphProdInd_eq_one_iff.2 h]
  · push Not at h
    rw [hypergraphProdInd_eq_zero_iff.2 h]
    exact zero_le_one

/-- If `hypergraphProdInd A x ≠ 0`, then `simplexProj h x ∈ A` for every `h : HypergraphIndex l`. -/
lemma mem_of_hypergraphProdInd_ne_zero {n : ℕ} {k l : Fin n → ℕ} {A : Set (TargetSpace k)}
    {x : ConfigSpace k l} (hx : hypergraphProdInd A x ≠ 0) (h : HypergraphIndex l) :
    simplexProj h x ∈ A := by
  by_contra hmem
  exact hx (hypergraphProdInd_eq_zero_iff.2 ⟨h, hmem⟩)

/-- If `A ⊆ unitCubeProd k`, then
`hypergraphProdInd A x ≤ (unitCubeProd k).indicator 1 (fun i ↦ x i 0)`. -/
lemma hypergraphProdInd_le_unitCubeProd_origin {n : ℕ} {k l : Fin n → ℕ}
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (x : ConfigSpace k l) :
    hypergraphProdInd A x ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i 0) := by
  by_cases hx : hypergraphProdInd A x = 0
  · rw [hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · have hmem : simplexProj (fun _ : Fin n ↦ (0 : Fin (l _ + 1))) x ∈ A :=
      mem_of_hypergraphProdInd_ne_zero hx _
    have hcube : (fun i ↦ x i 0) ∈ unitCubeProd k := hA hmem
    rw [Set.indicator_of_mem hcube]
    exact hypergraphProdInd_le_one A x

/-- Measurability of `hypergraphProdInd A` when `A` is measurable. -/
@[fun_prop]
theorem measurable_hypergraphProdInd {n : ℕ} {k l : Fin n → ℕ} {A : Set (TargetSpace k)}
    (hA : MeasurableSet A) : Measurable (hypergraphProdInd (l := l) A) := by
  rw [show hypergraphProdInd (l := l) A = fun x ↦
      ∏ h : HypergraphIndex l, A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h x) by
    ext x; exact hypergraphProdInd_def A x]
  exact Finset.measurable_prod Finset.univ fun h _ ↦
    (measurable_const.indicator hA).comp (measurable_simplexProj h)

/-- Convolution `(σ_{Δ, λ} * g_t)(z)` of the iterated simplex measure `simplexMeasure v lam`
against the product rescaled Gaussian `prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t`. -/
def simplexMeasureConvGaussian {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam t : ℝ) (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t (z - p) ∂simplexMeasure v lam

/-- Definitional unfolding of `simplexMeasureConvGaussian`. -/
lemma simplexMeasureConvGaussian_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam t : ℝ) (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexMeasureConvGaussian v lam t z =
      ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t (z - p) ∂simplexMeasure v lam :=
  (rfl)

/-- Nonnegativity of `simplexMeasureConvGaussian` for `0 ≤ t`. -/
lemma simplexMeasureConvGaussian_nonneg {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ simplexMeasureConvGaussian v lam t z := by
  rw [simplexMeasureConvGaussian_def]
  exact integral_nonneg fun p ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) ht (z - p)

/-- Convolution `(σ_{Δ, λ} * (Δ g)_t)(z)` of `simplexMeasure v lam` against the product
rescaled Gaussian Laplacian `prodRescaledGaussianLaplacian`. -/
def simplexMeasureConvLaplacian {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam t : ℝ) (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∫ p, prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) t (z - p) ∂simplexMeasure v lam

/-- Definitional unfolding of `simplexMeasureConvLaplacian`. -/
lemma simplexMeasureConvLaplacian_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam t : ℝ) (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexMeasureConvLaplacian v lam t z =
      ∫ p, prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) t (z - p) ∂simplexMeasure v lam :=
  (rfl)

/-- The sharp multilinear simplex counting form `𝓝⁰_λ(A)`. -/
def countingFormZero {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (lam : ℝ)
    (A : Set (TargetSpace k)) : ℝ :=
  ∫ x₀ : TargetSpace k, ∫ y, hypergraphProdInd A (configOfOriginDiff x₀ y)
    ∂simplexMeasureProd v lam

/-- Definitional unfolding of `countingFormZero`. -/
lemma countingFormZero_def {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (lam : ℝ)
    (A : Set (TargetSpace k)) :
    countingFormZero v lam A =
      ∫ x₀ : TargetSpace k, ∫ y, hypergraphProdInd A (configOfOriginDiff x₀ y)
        ∂simplexMeasureProd v lam :=
  (rfl)

/-- The smoothed multilinear simplex counting form `𝓝^ε_λ(A)`. -/
def countingFormSmooth {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (eps lam : ℝ)
    (A : Set (TargetSpace k)) : ℝ :=
  ∫ x : ConfigSpace k k, hypergraphProdInd A x *
    ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (eps * lam) (diffConfig x i)

/-- Definitional unfolding of `countingFormSmooth`. -/
lemma countingFormSmooth_def {n : ℕ} {k : Fin n → ℕ}
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (eps lam : ℝ)
    (A : Set (TargetSpace k)) :
    countingFormSmooth v eps lam A =
      ∫ x : ConfigSpace k k, hypergraphProdInd A x *
        ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (eps * lam) (diffConfig x i) :=
  (rfl)

/-- The error-part heat-derivative integral form `N(v, λ, a, b, A)`. -/
def errorIntegralForm {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n)
    (lam a b : ℝ) (A : Set (TargetSpace k)) : ℝ :=
  ∫ t in a..b, t⁻¹ * ∫ x : ConfigSpace k k, hypergraphProdInd A x *
    (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
      ∏ i ∈ Finset.univ.erase v,
        simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))

/-- Definitional unfolding of `errorIntegralForm`. -/
lemma errorIntegralForm_def {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n)
    (lam a b : ℝ) (A : Set (TargetSpace k)) :
    errorIntegralForm V v lam a b A =
      ∫ t in a..b, t⁻¹ * ∫ x : ConfigSpace k k, hypergraphProdInd A x *
        (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i)) :=
  (rfl)

end Forms

/-! ### Simplex Detection from `countingFormZero` -/

section Detection

private lemma exists_pos_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : 0 < ∫ x, f x ∂μ) : ∃ x, 0 < f x := by
  by_contra! h
  by_cases hint : Integrable f μ
  · have hnn : 0 ≤ᵐ[μ] fun x ↦ -f x := Filter.Eventually.of_forall fun x ↦ neg_nonneg.2 (h x)
    have hint_neg : 0 ≤ ∫ x, -f x ∂μ := integral_nonneg_of_ae hnn
    rw [integral_neg] at hint_neg
    linarith
  · rw [integral_undef hint] at hf
    exact lt_irrefl 0 hf

/-- If `0 < countingFormZero v lam A` for linearly independent `v i` and `0 < lam`, then `A`
contains a Cartesian product `Δ₁' × ⋯ × Δₙ'` where each `Δᵢ'` is an isometric copy of
`lam • Δᵢ`. -/
theorem simplexCopy_of_countingFormZero_pos {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    (hv : ∀ i, LinearIndependent ℝ (v i)) {lam : ℝ} (hlam : 0 < lam)
    {A : Set (TargetSpace k)} (hpos : 0 < countingFormZero v lam A) :
    ∃ (x : TargetSpace k)
      (y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))),
      (∀ (i : Fin n) (l m : Fin (k i)), ⟪y i l, y i m⟫_ℝ = ⟪lam • v i l, lam • v i m⟫_ℝ) ∧
      ∀ p : TargetSpace k,
        (∀ i : Fin n, p i = x i ∨ ∃ l : Fin (k i), p i = x i + y i l) → p ∈ A := by
  classical
  rw [countingFormZero_def] at hpos
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_integral_pos hpos
  let S := {y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)) |
    ∀ (i : Fin n) (l m : Fin (k i)), ⟪y i l, y i m⟫_ℝ = ⟪lam • v i l, lam • v i m⟫_ℝ}
  have hae : ∀ᵐ y ∂simplexMeasureProd v lam, y ∈ S := ae_inner_simplexMeasureProd hv hlam
  have heq : ∫ y, hypergraphProdInd A (configOfOriginDiff x₀ y) ∂simplexMeasureProd v lam =
      ∫ y, (if y ∈ S then hypergraphProdInd A (configOfOriginDiff x₀ y) else 0)
        ∂simplexMeasureProd v lam := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    simp [hy]
  rw [heq] at hx₀
  obtain ⟨y, hy⟩ := exists_pos_of_integral_pos hx₀
  by_cases hyS : y ∈ S
  · simp only [hyS, ↓reduceIte] at hy
    refine ⟨x₀, y, hyS, fun p hp ↦ ?_⟩
    let h : HypergraphIndex k := fun i ↦
      if h0 : p i = x₀ i then 0 else (Classical.choose ((hp i).resolve_left h0)).succ
    have hproj : simplexProj h (configOfOriginDiff x₀ y) = p := by
      ext i j
      simp only [simplexProj_apply, h]
      split_ifs with h0
      · rw [configOfOriginDiff_apply_zero, h0]
      · rw [configOfOriginDiff_apply_succ,
          (Classical.choose_spec ((hp i).resolve_left h0)).symm]
    rw [← hproj]
    exact mem_of_hypergraphProdInd_ne_zero hy.ne' h
  · simp only [hyS, ↓reduceIte] at hy
    exact absurd hy (lt_irrefl 0)

end Detection

/-! ### Fubini Representation, Integrability, and Zero-Smoothing Limit -/

section AnalyticProperties

/-- Product of `L¹`-normalized rescaled Gaussians across all `n` simplex factors. -/
def prodGaussianKernel {n : ℕ} (k : Fin n → ℕ) (t : ℝ)
    (z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) : ℝ :=
  ∏ i : Fin n, prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) t (z i)

/-- Definitional unfolding of `prodGaussianKernel`. -/
lemma prodGaussianKernel_def {n : ℕ} (k : Fin n → ℕ) (t : ℝ) :
    prodGaussianKernel k t = fun z ↦
      ∏ i : Fin n, prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) t (z i) :=
  (rfl)

/-- Evaluation formula for `prodGaussianKernel`. -/
@[grind =]
lemma prodGaussianKernel_apply {n : ℕ} (k : Fin n → ℕ) (t : ℝ)
    (z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    prodGaussianKernel k t z =
      ∏ i : Fin n, prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) t (z i) :=
  (rfl)

/-- Nonnegativity of `prodGaussianKernel` when `0 ≤ t`. -/
lemma prodGaussianKernel_nonneg {n : ℕ} (k : Fin n → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    0 ≤ prodGaussianKernel k t z :=
  Finset.prod_nonneg fun i _ ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) ht (z i)

/-- Continuity of `prodGaussianKernel`. -/
@[fun_prop]
lemma continuous_prodGaussianKernel {n : ℕ} (k : Fin n → ℕ) (t : ℝ) :
    Continuous (prodGaussianKernel k t) := by
  rw [prodGaussianKernel_def]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hi : Continuous (prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) t) := by
    rw [prodRescaledGaussian_def]
    refine continuous_finsetProd Finset.univ fun r _ ↦ ?_
    have hr : Continuous (rescaledKernel (k i + 1) (t * 1) (unitGaussian (k i + 1))) := by
      rw [rescaledKernel_def]
      exact continuous_const.mul
        ((continuous_unitGaussian (k i + 1)).comp (continuous_const_smul _))
    exact hr.comp (continuous_apply r)
  exact hi.comp (continuous_apply i)

/-- Measurability of `prodGaussianKernel`. -/
@[fun_prop]
lemma measurable_prodGaussianKernel {n : ℕ} (k : Fin n → ℕ) (t : ℝ) :
    Measurable (prodGaussianKernel k t) :=
  (continuous_prodGaussianKernel k t).measurable

/-- Integrability of `prodGaussianKernel`. -/
lemma integrable_prodGaussianKernel {n : ℕ} (k : Fin n → ℕ) (t : ℝ) :
    Integrable (prodGaussianKernel k t) := by
  rw [prodGaussianKernel_def, volume_pi]
  exact Integrable.fintype_prod_dep fun i ↦
    integrable_prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) t

/-- Total integral of `prodGaussianKernel` is `1` when `0 < t`. -/
@[simp]
lemma integral_prodGaussianKernel {n : ℕ} (k : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ z, prodGaussianKernel k t z = 1 := by
  rw [prodGaussianKernel_def, integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦
    integral_prodRescaledGaussian (fun _ ↦ zero_lt_one) ht

private def edgeFlatEquiv {n : ℕ} (k : Fin n → ℕ) :
    ((q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) ≃ᵐ
      ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :=
  let eA : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ≃ᵐ
      ((i : Fin n) → Fin (k i) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCongrRight fun i ↦ MeasurableEquiv.piCongrRight fun _ ↦
      (MeasurableEquiv.toLp 2 (Fin (k i + 1) → ℝ)).symm
  let eB : ((p : (i : Fin n) × Fin (k i)) → (Fin (k p.1 + 1) → ℝ)) ≃ᵐ
      ((i : Fin n) → Fin (k i) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ Fin (k i + 1) → ℝ)
  let eC : ((q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) ≃ᵐ
      ((p : (i : Fin n) × Fin (k i)) → (Fin (k p.1 + 1) → ℝ)) :=
    MeasurableEquiv.piCurry (fun (p : (i : Fin n) × Fin (k i)) (_ : Fin (k p.1 + 1)) ↦ ℝ)
  (eC.trans eB).trans eA.symm

private lemma volume_preserving_edgeFlatEquiv {n : ℕ} (k : Fin n → ℕ) :
    MeasurePreserving (edgeFlatEquiv k) volume volume := by
  let eA : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ≃ᵐ
      ((i : Fin n) → Fin (k i) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCongrRight fun i ↦ MeasurableEquiv.piCongrRight fun _ ↦
      (MeasurableEquiv.toLp 2 (Fin (k i + 1) → ℝ)).symm
  let eB : ((p : (i : Fin n) × Fin (k i)) → (Fin (k p.1 + 1) → ℝ)) ≃ᵐ
      ((i : Fin n) → Fin (k i) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i)) ↦ Fin (k i + 1) → ℝ)
  let eC : ((q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) ≃ᵐ
      ((p : (i : Fin n) × Fin (k i)) → (Fin (k p.1 + 1) → ℝ)) :=
    MeasurableEquiv.piCurry (fun (p : (i : Fin n) × Fin (k i)) (_ : Fin (k p.1 + 1)) ↦ ℝ)
  have heA : MeasurePreserving eA volume volume := by
    change MeasurePreserving
      (fun (x : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) i r ↦
        (MeasurableEquiv.toLp 2 (Fin (k i + 1) → ℝ)).symm (x i r)) volume volume
    exact volume_preserving_pi fun i ↦ volume_preserving_pi fun _ ↦
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k i + 1))
  have heB : MeasurePreserving eB volume volume := by
    rw [volume_pi, volume_pi]
    simp_rw [volume_pi]
    exact TauCeti.measurePreserving_piCurry
      (fun (i : Fin n) (_ : Fin (k i)) ↦ (volume : Measure (Fin (k i + 1) → ℝ)))
  have heC : MeasurePreserving eC volume volume := by
    rw [volume_pi, volume_pi]
    simp_rw [volume_pi]
    exact TauCeti.measurePreserving_piCurry
      (fun (p : (i : Fin n) × Fin (k i)) (_ : Fin (k p.1 + 1)) ↦ (volume : Measure ℝ))
  exact (heA.symm.comp heB).comp heC

private lemma edgeFlatEquiv_add {n : ℕ} (k : Fin n → ℕ)
    (w₁ w₂ : (q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) :
    edgeFlatEquiv k (w₁ + w₂) = edgeFlatEquiv k w₁ + edgeFlatEquiv k w₂ := by
  ext i r j; rfl

private lemma edgeFlatEquiv_sub {n : ℕ} (k : Fin n → ℕ)
    (w₁ w₂ : (q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) :
    edgeFlatEquiv k (w₁ - w₂) = edgeFlatEquiv k w₁ - edgeFlatEquiv k w₂ := by
  ext i r j; rfl

private lemma edgeFlatEquiv_smul {n : ℕ} (k : Fin n → ℕ) (a : ℝ)
    (w : (q : (p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) → ℝ) :
    edgeFlatEquiv k (a • w) = a • edgeFlatEquiv k w := by
  ext i r j; rfl

private lemma integrable_edge_comp_sub_right {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ}
    (hf : Integrable f)
    (p : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    Integrable fun y ↦ f (y - p) := by
  have h1 : Integrable fun w ↦ f (edgeFlatEquiv k w) :=
    ((volume_preserving_edgeFlatEquiv k).integrable_comp_emb
      (edgeFlatEquiv k).measurableEmbedding).mpr hf
  have h2 := h1.comp_sub_right ((edgeFlatEquiv k).symm p)
  have h3 : (fun w ↦ f (edgeFlatEquiv k (w - (edgeFlatEquiv k).symm p))) =
      fun w ↦ f (edgeFlatEquiv k w - p) := by
    ext w; rw [edgeFlatEquiv_sub, (edgeFlatEquiv k).apply_symm_apply]
  rw [h3] at h2
  exact ((volume_preserving_edgeFlatEquiv k).integrable_comp_emb
    (edgeFlatEquiv k).measurableEmbedding).mp h2

private lemma integral_edge_sub_right_eq_self {n : ℕ} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ)
    (p : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    ∫ y, f (y - p) = ∫ y, f y := by
  rw [← (volume_preserving_edgeFlatEquiv k).integral_comp' (fun y ↦ f (y - p)),
    ← (volume_preserving_edgeFlatEquiv k).integral_comp' f]
  have h1 : (fun w ↦ f (edgeFlatEquiv k w - p)) =
      fun w ↦ f (edgeFlatEquiv k (w - (edgeFlatEquiv k).symm p)) := by
    ext w; rw [edgeFlatEquiv_sub, (edgeFlatEquiv k).apply_symm_apply]
  rw [h1, integral_sub_right_eq_self (fun w ↦ f (edgeFlatEquiv k w)) ((edgeFlatEquiv k).symm p)]

private lemma integral_edge_add_left_eq_self {n : ℕ} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ)
    (p : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    ∫ y, f (p + y) = ∫ y, f y := by
  rw [← (volume_preserving_edgeFlatEquiv k).integral_comp' (fun y ↦ f (p + y)),
    ← (volume_preserving_edgeFlatEquiv k).integral_comp' f]
  have h1 : (fun w ↦ f (p + edgeFlatEquiv k w)) =
      fun w ↦ f (edgeFlatEquiv k ((edgeFlatEquiv k).symm p + w)) := by
    ext w; rw [edgeFlatEquiv_add, (edgeFlatEquiv k).apply_symm_apply]
  rw [h1, integral_add_left_eq_self (fun w ↦ f (edgeFlatEquiv k w)) ((edgeFlatEquiv k).symm p)]

/-- Joint integrability of `hypergraphProdInd A (configOfOriginDiff x₀ y) * φ (y - p)` over
Lebesgue measure on `(x₀, y)` times `simplexMeasureProd v lam` on `p`, for any nonnegative
integrable `φ`. -/
theorem integrable_hypergraphProdInd_mul_of_bound {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))} {lam : ℝ}
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    {φ : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ}
    (hφm : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ) :
    Integrable (fun q : (TargetSpace k × ((i : Fin n) → Fin (k i) →
        EuclideanSpace ℝ (Fin (k i + 1)))) ×
        ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) * φ (q.1.2 - q.2))
      (volume.prod (simplexMeasureProd v lam)) := by
  let Y := (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))
  let F : (TargetSpace k × Y) × Y → ℝ := fun q ↦
    hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) * φ (q.1.2 - q.2)
  have hm1 : Measurable fun q : (TargetSpace k × Y) × Y ↦
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) :=
    (measurable_hypergraphProdInd hAm).comp
      ((measurable_configOfOriginDiff k k).comp measurable_fst)
  have hm2 : Measurable fun q : (TargetSpace k × Y) × Y ↦ φ (q.1.2 - q.2) :=
    hφm.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hFm : Measurable F := hm1.mul hm2
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm_eq : (fun q : (TargetSpace k × Y) × Y ↦ ENNReal.ofReal ‖F q‖) =
      fun q ↦ ENNReal.ofReal (F q) := by
    ext q
    have hnn : 0 ≤ F q := mul_nonneg (hypergraphProdInd_nonneg A _) (hφ_nn _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hnorm_eq, lintegral_prod_symm' (fun q ↦ ENNReal.ofReal (F q))
    (ENNReal.measurable_ofReal.comp hFm)]
  have hslice : ∀ p : Y, ∫⁻ r : TargetSpace k × Y, ENNReal.ofReal (F (r, p)) ∂volume ≤
      ENNReal.ofReal (∫ y : Y, φ y) := by
    intro p
    let G : TargetSpace k × Y → ℝ := fun r ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) r.1 * φ (r.2 - p)
    have hle : ∀ r : TargetSpace k × Y, ENNReal.ofReal (F (r, p)) ≤ ENNReal.ofReal (G r) := by
      intro ⟨x₀, y⟩
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_right ?_ (hφ_nn _)
      simpa only [configOfOriginDiff_apply_zero] using
        hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff x₀ y)
    have hG_eq : ∫⁻ r : TargetSpace k × Y, ENNReal.ofReal (G r) ∂volume =
        ENNReal.ofReal (∫ y : Y, φ y) := by
      have hmG : Measurable fun r : TargetSpace k × Y ↦ ENNReal.ofReal (G r) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_const.indicator (measurableSet_unitCubeProd k)).comp measurable_fst).mul
            (hφm.comp (measurable_snd.sub measurable_const)))
      rw [Measure.volume_eq_prod, lintegral_prod _ hmG.aemeasurable]
      have hfactor : ∀ x₀ : TargetSpace k,
          ∫⁻ y : Y, ENNReal.ofReal (G (x₀, y)) ∂volume =
            (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x₀ *
              ENNReal.ofReal (∫ y : Y, φ y) := by
        intro x₀
        by_cases hx₀ : x₀ ∈ unitCubeProd k
        · have hsub : Integrable (fun y : Y ↦ φ (y - p)) := integrable_edge_comp_sub_right hφ_int p
          have hsub_nn : 0 ≤ᵐ[(volume : Measure Y)] fun y ↦ φ (y - p) :=
            Filter.Eventually.of_forall fun y ↦ hφ_nn _
          have h1 : (fun y : Y ↦ ENNReal.ofReal (G (x₀, y))) =
              fun y ↦ ENNReal.ofReal (φ (y - p)) := by
            ext y; simp [G, Set.indicator_of_mem hx₀]
          rw [h1, ← ofReal_integral_eq_lintegral_ofReal hsub hsub_nn,
            integral_edge_sub_right_eq_self φ p, Set.indicator_of_mem hx₀, one_mul]
        · have h0 : (fun y : Y ↦ ENNReal.ofReal (G (x₀, y))) = fun _ ↦ 0 := by
            ext y; simp [G, Set.indicator_of_notMem hx₀]
          rw [h0, lintegral_zero, Set.indicator_of_notMem hx₀, zero_mul]
      simp_rw [hfactor]
      rw [lintegral_mul_const _ (measurable_const.indicator (measurableSet_unitCubeProd k)),
        lintegral_indicator (measurableSet_unitCubeProd k), setLIntegral_const,
        one_mul, volume_unitCubeProd, one_mul]
    exact (lintegral_mono hle).trans_eq hG_eq
  calc ∫⁻ p, ∫⁻ r : TargetSpace k × Y, ENNReal.ofReal (F (r, p)) ∂volume ∂simplexMeasureProd v lam
      ≤ ∫⁻ _p, ENNReal.ofReal (∫ y : Y, φ y) ∂simplexMeasureProd v lam :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (∫ y : Y, φ y) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

private lemma integrable_countingFormSmooth_originDiff {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Integrable (fun p : TargetSpace k ×
        ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
      hypergraphProdInd A (configOfOriginDiff p.1 p.2) *
        ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (eps * lam) (p.2 i)) := by
  have hj := integrable_hypergraphProdInd_mul_of_bound (v := v) (lam := lam) hA hAm
    (measurable_prodGaussianKernel k (eps * lam))
    (prodGaussianKernel_nonneg k (mul_pos heps hlam).le)
    (integrable_prodGaussianKernel k (eps * lam))
  refine hj.integral_prod_left.congr (Filter.Eventually.of_forall fun ⟨x₀, y⟩ ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  simp only [simplexMeasureConvGaussian_def, simplexMeasureProd_def, prodGaussianKernel_apply,
    Pi.sub_apply]
  exact integral_fintype_prod_eq_prod
    (μ := fun i ↦ simplexMeasure (v i) lam)
    (fun i p_i ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (eps * lam) (y i - p_i))

/-- Integrability of the integrand of `countingFormSmooth v eps lam A` on `ConfigSpace k k`. -/
theorem integrable_countingFormSmooth {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Integrable (fun x : ConfigSpace k k ↦ hypergraphProdInd A x *
      ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (eps * lam) (diffConfig x i)) := by
  have hint := integrable_countingFormSmooth_originDiff (v := v) heps hlam hA hAm
  rw [← (volume_preserving_configOriginDiffEquiv k k).integrable_comp_emb
    (configOriginDiffEquiv k k).measurableEmbedding]
  refine hint.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, configOriginDiffEquiv_apply, diffConfig_configOfOriginDiff]

/-- Product-measure Fubini representation of `countingFormSmooth v eps lam A`. -/
theorem countingFormSmooth_eq_fubini {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    countingFormSmooth v eps lam A =
      ∫ q : (TargetSpace k × ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)))) ×
          ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))),
        hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          prodGaussianKernel k (eps * lam) (q.1.2 - q.2)
        ∂(volume.prod (simplexMeasureProd v lam)) := by
  have hj := integrable_hypergraphProdInd_mul_of_bound (v := v) (lam := lam) hA hAm
    (measurable_prodGaussianKernel k (eps * lam))
    (prodGaussianKernel_nonneg k (mul_pos heps hlam).le)
    (integrable_prodGaussianKernel k (eps * lam))
  rw [integral_prod _ hj, countingFormSmooth_def, integral_configSpace_eq_integral_originDiff]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x₀, y⟩ ↦ ?_)
  simp only [diffConfig_configOfOriginDiff, integral_const_mul]
  congr 1
  simp only [simplexMeasureConvGaussian_def, simplexMeasureProd_def, prodGaussianKernel_apply,
    Pi.sub_apply]
  exact (integral_fintype_prod_eq_prod
    (μ := fun i ↦ simplexMeasure (v i) lam)
    (fun i p_i ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (eps * lam) (y i - p_i))).symm

private lemma countingFormSmooth_eq_shifted_integral {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    countingFormSmooth v eps lam A =
      ∫ p : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
        (∫ x₀ : TargetSpace k,
          ∫ z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
            hypergraphProdInd A (configOfOriginDiff x₀ (p + z)) *
              prodGaussianKernel k (eps * lam) z)
          ∂simplexMeasureProd v lam := by
  let Y := (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))
  have hj := integrable_hypergraphProdInd_mul_of_bound (v := v) (lam := lam) hA hAm
    (measurable_prodGaussianKernel k (eps * lam))
    (prodGaussianKernel_nonneg k (mul_pos heps hlam).le)
    (integrable_prodGaussianKernel k (eps * lam))
  rw [countingFormSmooth_eq_fubini heps hlam hA hAm, integral_prod_symm _ hj]
  refine integral_congr_ae (G := ℝ) ?_
  filter_upwards [hj.prod_left_ae] with p hp
  rw [Measure.volume_eq_prod] at hp
  rw [Measure.volume_eq_prod, integral_prod _ hp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [← integral_edge_add_left_eq_self (fun y : Y ↦
    hypergraphProdInd A (configOfOriginDiff x₀ y) *
      prodGaussianKernel k (eps * lam) (y - p)) p]
  simp

private lemma integral_edge_comp_smul {n : ℕ} (k : Fin n → ℕ) {c : ℝ} (hc : 0 < c)
    (f : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ) :
    ∫ z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)), f z =
      c ^ (∑ i : Fin n, k i * (k i + 1)) *
        ∫ u : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)), f (c • u) := by
  have hcard : Fintype.card ((p : (i : Fin n) × Fin (k i)) × Fin (k p.1 + 1)) =
      ∑ i : Fin n, k i * (k i + 1) := by
    simp [Fintype.card_sigma, Fintype.sum_sigma]
  rw [← (volume_preserving_edgeFlatEquiv k).integral_comp' f,
    ← (volume_preserving_edgeFlatEquiv k).integral_comp' (fun u ↦ f (c • u))]
  simp_rw [← edgeFlatEquiv_smul k c]
  have hsm := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun w ↦ f (edgeFlatEquiv k w)) c (hR := hc.le)
  rw [Module.finrank_pi, hcard, smul_eq_mul] at hsm
  rw [hsm, ← mul_assoc, mul_inv_cancel₀ (pow_pos hc _).ne', one_mul]

private lemma abs_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have hbi := hb i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hprod_b : |∏ j ∈ s, b j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j hj ↦ (hb_s j hj).1)]
      exact Finset.prod_le_one₀ (fun j hj ↦ (hb_s j hj).1) (fun j hj ↦ (hb_s j hj).2)
    have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        ≤ |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| + |(a i - b i) * ∏ j ∈ s, b j| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| + |a i - b i| * |∏ j ∈ s, b j| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ j ∈ s, |a j - b j|) + |a i - b i| * 1 := by
          gcongr
          · rw [abs_of_nonneg hai.1]; exact hai.2
          · exact ih ha_s hb_s
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

private lemma integrable_hypergraphProdInd_originDiff_fixed {n : ℕ} {k : Fin n → ℕ}
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    (y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    Integrable fun x₀ : TargetSpace k ↦ hypergraphProdInd A (configOfOriginDiff x₀ y) := by
  refine (integrableOn_const (C := (1 : ℝ))
    (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)
    |>.integrable_indicator (measurableSet_unitCubeProd k)).mono' ?_
    (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  · exact ((measurable_hypergraphProdInd hAm).comp
      ((measurable_configOfOriginDiff k k).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
    simpa only [configOfOriginDiff_apply_zero] using
      hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff x₀ y)

private lemma integral_hypergraphProdInd_originDiff_le_one {n : ℕ} {k : Fin n → ℕ}
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k)
    (y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) :
    ∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ y) ≤ 1 := by
  calc ∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ y)
      ≤ ∫ x₀ : TargetSpace k, (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) x₀ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x₀ ↦ hypergraphProdInd_nonneg A _) ?_
          (Filter.Eventually.of_forall fun x₀ ↦ ?_)
        · exact (integrableOn_const (C := (1 : ℝ))
            (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)).integrable_indicator
            (measurableSet_unitCubeProd k)
        · simpa only [configOfOriginDiff_apply_zero] using
            hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff x₀ y)
    _ = 1 := by
        rw [integral_indicator (measurableSet_unitCubeProd k), setIntegral_const, smul_eq_mul,
          mul_one, volume_real_unitCubeProd]

private def targetFlatEquiv {n : ℕ} (k : Fin n → ℕ) :
    ((q : (i : Fin n) × Fin (k i + 1)) → ℝ) ≃ᵐ TargetSpace k :=
  let eA : TargetSpace k ≃ᵐ ((i : Fin n) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.toLp 2 _).symm
  let eB : ((q : (i : Fin n) × Fin (k i + 1)) → ℝ) ≃ᵐ ((i : Fin n) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i + 1)) ↦ ℝ)
  eB.trans eA.symm

private lemma volume_preserving_targetFlatEquiv {n : ℕ} (k : Fin n → ℕ) :
    MeasurePreserving (targetFlatEquiv k) volume volume := by
  let eA : TargetSpace k ≃ᵐ ((i : Fin n) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.toLp 2 _).symm
  let eB : ((q : (i : Fin n) × Fin (k i + 1)) → ℝ) ≃ᵐ ((i : Fin n) → Fin (k i + 1) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin n) (_ : Fin (k i + 1)) ↦ ℝ)
  have heA : MeasurePreserving eA volume volume := by
    change MeasurePreserving
      (fun (x : TargetSpace k) i ↦ (MeasurableEquiv.toLp 2 (Fin (k i + 1) → ℝ)).symm (x i))
      volume volume
    exact volume_preserving_pi fun i ↦
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k i + 1))
  have heB : MeasurePreserving eB volume volume := by
    rw [volume_pi, volume_pi]
    simp_rw [volume_pi]
    exact TauCeti.measurePreserving_piCurry
      (fun (i : Fin n) (_ : Fin (k i + 1)) ↦ (volume : Measure ℝ))
  exact heA.symm.comp heB

private lemma targetFlatEquiv_add {n : ℕ} (k : Fin n → ℕ)
    (w₁ w₂ : (q : (i : Fin n) × Fin (k i + 1)) → ℝ) :
    targetFlatEquiv k (w₁ + w₂) = targetFlatEquiv k w₁ + targetFlatEquiv k w₂ := by
  ext i j; rfl

private lemma targetFlatEquiv_smul {n : ℕ} (k : Fin n → ℕ) (a : ℝ)
    (w : (q : (i : Fin n) × Fin (k i + 1)) → ℝ) :
    targetFlatEquiv k (a • w) = a • targetFlatEquiv k w := by
  ext i j; rfl

/-- **Zero-smoothing limit.** For `0 < lam` and a measurable set `A ⊆ unitCubeProd k`,
`countingFormSmooth v eps lam A → countingFormZero v lam A` as `eps → 0⁺`. -/
theorem tendsto_countingFormSmooth_zero {n : ℕ} {k : Fin n → ℕ}
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    {lam : ℝ} (hlam : 0 < lam) {A : Set (TargetSpace k)}
    (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Tendsto (fun eps ↦ countingFormSmooth v eps lam A) (𝓝[>] 0)
      (𝓝 (countingFormZero v lam A)) := by
  let Y := (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))
  let μ : Measure (Y × Y) := (simplexMeasureProd v lam).prod volume
  let Φ : ℝ → (Y × Y) → ℝ := fun eps q ↦
    (∫ x₀ : TargetSpace k,
      hypergraphProdInd A (configOfOriginDiff x₀ (q.1 + (eps * lam) • q.2))) *
      prodGaussianKernel k 1 q.2
  let Φ₀ : (Y × Y) → ℝ := fun q ↦
    (∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ q.1)) *
      prodGaussianKernel k 1 q.2
  have hPhi_meas : ∀ eps : ℝ, Measurable (Φ eps) := fun eps ↦ by
    have hm0 : Measurable fun p : (Y × Y) × TargetSpace k ↦
        hypergraphProdInd A (configOfOriginDiff p.2 (p.1.1 + (eps * lam) • p.1.2)) :=
      (measurable_hypergraphProdInd hAm).comp
        ((measurable_configOfOriginDiff k k).comp (measurable_snd.prodMk
          ((measurable_fst.comp measurable_fst).add
            ((measurable_snd.comp measurable_fst).const_smul (eps * lam)))))
    have hm1 : Measurable fun q : Y × Y ↦
        ∫ x₀ : TargetSpace k,
          hypergraphProdInd A (configOfOriginDiff x₀ (q.1 + (eps * lam) • q.2)) :=
      hm0.stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.mul ((measurable_prodGaussianKernel k 1).comp measurable_snd)
  have hPhi_eq : ∀ eps : ℝ, 0 < eps → countingFormSmooth v eps lam A = ∫ q, Φ eps q ∂μ := by
    intro eps heps
    rw [countingFormSmooth_eq_shifted_integral heps hlam hA hAm]
    have hmul : ∀ p : Y,
        ∫ x₀ : TargetSpace k, ∫ z : Y,
            hypergraphProdInd A (configOfOriginDiff x₀ (p + z)) *
              prodGaussianKernel k (eps * lam) z =
          ∫ u : Y, (∫ x₀ : TargetSpace k,
              hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u))) *
            prodGaussianKernel k 1 u := by
      intro p
      have hc : 0 < eps * lam := mul_pos heps hlam
      have hscale : ∀ u : Y,
          (eps * lam) ^ (∑ i : Fin n, k i * (k i + 1)) *
            prodGaussianKernel k (eps * lam) ((eps * lam) • u) =
          prodGaussianKernel k 1 u := by
        intro u
        simp only [prodGaussianKernel_apply, prodRescaledGaussian_apply, rescaledKernel_apply,
          mul_one]
        have hsm : ∀ i r, (eps * lam)⁻¹ • (((eps * lam) • u) i r) = u i r := fun i r ↦ by
          change (eps * lam)⁻¹ • ((eps * lam) • u i r) = u i r
          rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        have hfac : ∀ i : Fin n,
            (∏ r : Fin (k i),
              (eps * lam) ^ (-((k i + 1 : ℕ) : ℝ)) *
                unitGaussian (k i + 1) ((eps * lam)⁻¹ • (((eps * lam) • u) i r))) =
              ((eps * lam) ^ (k i * (k i + 1)))⁻¹ *
                ∏ r : Fin (k i), unitGaussian (k i + 1) (u i r) := by
          intro i
          simp_rw [hsm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          congr 1
          rw [Real.rpow_neg hc.le, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm (k i + 1)]
        simp_rw [hfac]
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
        have hpow_ne : (eps * lam) ^ (∑ i : Fin n, k i * (k i + 1)) ≠ 0 := (pow_pos hc _).ne'
        have hrhs : ∏ i : Fin n, ∏ r : Fin (k i),
            (1 : ℝ) ^ (-((k i + 1 : ℕ) : ℝ)) * unitGaussian (k i + 1) ((1 : ℝ)⁻¹ • u i r) =
            ∏ i : Fin n, ∏ r : Fin (k i), unitGaussian (k i + 1) (u i r) := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
          simp only [inv_one, one_smul, Real.one_rpow, one_mul]
        rw [hrhs, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      have hinner : ∀ x₀ : TargetSpace k,
          ∫ z : Y, hypergraphProdInd A (configOfOriginDiff x₀ (p + z)) *
              prodGaussianKernel k (eps * lam) z =
            ∫ u : Y, hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) *
              prodGaussianKernel k 1 u := by
        intro x₀
        rw [integral_edge_comp_smul k hc, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        calc (eps * lam) ^ (∑ i : Fin n, k i * (k i + 1)) *
              (hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) *
                prodGaussianKernel k (eps * lam) ((eps * lam) • u))
            = hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) *
                ((eps * lam) ^ (∑ i : Fin n, k i * (k i + 1)) *
                  prodGaussianKernel k (eps * lam) ((eps * lam) • u)) := by ring
          _ = hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) *
                prodGaussianKernel k 1 u := by rw [hscale u]
      rw [integral_congr_ae (G := ℝ) (Filter.Eventually.of_forall hinner)]
      have h_int_x₀u : Integrable (fun r : TargetSpace k × Y ↦
          hypergraphProdInd A (configOfOriginDiff r.1 (p + (eps * lam) • r.2)) *
            prodGaussianKernel k 1 r.2) := by
        let G : TargetSpace k × Y → ℝ := fun r ↦
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) r.1 * prodGaussianKernel k 1 r.2
        have hG : Integrable G :=
          ((integrableOn_const (C := (1 : ℝ))
            (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)).integrable_indicator
            (measurableSet_unitCubeProd k)).mul_prod (integrable_prodGaussianKernel k 1)
        refine hG.mono' ?_ (Filter.Eventually.of_forall fun ⟨x₀, u⟩ ↦ ?_)
        · exact (((measurable_hypergraphProdInd hAm).comp
            ((measurable_configOfOriginDiff k k).comp
              (measurable_fst.prodMk (measurable_const.add
                (measurable_snd.const_smul (eps * lam)))))).mul
            ((measurable_prodGaussianKernel k 1).comp measurable_snd)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hypergraphProdInd_nonneg A _)
            (prodGaussianKernel_nonneg k zero_le_one _))]
          refine mul_le_mul_of_nonneg_right ?_ (prodGaussianKernel_nonneg k zero_le_one _)
          simpa only [configOfOriginDiff_apply_zero] using
            hypergraphProdInd_le_unitCubeProd_origin hA
              (configOfOriginDiff x₀ (p + (eps * lam) • u))
      rw [Measure.volume_eq_prod] at h_int_x₀u
      rw [integral_integral_swap h_int_x₀u]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      exact integral_mul_const _ _
    have h_eq_outer :
        (∫ p : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
          (∫ x₀ : TargetSpace k,
            ∫ z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
              hypergraphProdInd A (configOfOriginDiff x₀ (p + z)) *
                prodGaussianKernel k (eps * lam) z) ∂simplexMeasureProd v lam) =
          ∫ p : Y, (∫ u : Y, Φ eps (p, u)) ∂simplexMeasureProd v lam :=
      integral_congr_ae (G := ℝ) (Filter.Eventually.of_forall hmul)
    rw [h_eq_outer]
    have h_int_pu : Integrable (Φ eps) μ := by
      have hdom : Integrable (fun q : Y × Y ↦ prodGaussianKernel k 1 q.2) μ :=
        (((integrable_const (1 : ℝ) : Integrable (fun _ : Y ↦ (1 : ℝ))
          (simplexMeasureProd v lam)).mul_prod (integrable_prodGaussianKernel k 1)).congr
          (Filter.Eventually.of_forall fun q ↦ one_mul _))
      refine hdom.mono' (hPhi_meas eps).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨p, u⟩ ↦ ?_)
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodGaussianKernel_nonneg k zero_le_one u)]
      refine mul_le_of_le_one_left (prodGaussianKernel_nonneg k zero_le_one u) ?_
      rw [abs_of_nonneg (integral_nonneg fun x₀ ↦ hypergraphProdInd_nonneg A _)]
      exact integral_hypergraphProdInd_originDiff_le_one hA _
    rw [integral_prod _ h_int_pu]
  have hPhi0_eq : countingFormZero v lam A = ∫ q, Φ₀ q ∂μ := by
    have h_int_x0p : Integrable (fun r : TargetSpace k × Y ↦
        hypergraphProdInd A (configOfOriginDiff r.1 r.2))
        (volume.prod (simplexMeasureProd v lam)) := by
      have hdom : Integrable (fun r : TargetSpace k × Y ↦
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) r.1)
          (volume.prod (simplexMeasureProd v lam)) :=
        (((integrableOn_const (C := (1 : ℝ))
          (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)).integrable_indicator
          (measurableSet_unitCubeProd k)).mul_prod
          (integrable_const (1 : ℝ) : Integrable (fun _ : Y ↦ (1 : ℝ))
            (simplexMeasureProd v lam))).congr (Filter.Eventually.of_forall fun r ↦ mul_one _)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x₀, p⟩ ↦ ?_)
      · exact ((measurable_hypergraphProdInd hAm).comp
          (measurable_configOfOriginDiff k k)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
        simpa only [configOfOriginDiff_apply_zero] using
          hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff x₀ p)
    rw [countingFormZero_def, integral_integral_swap h_int_x0p]
    have hunit : ∀ p : Y,
        ∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ p) =
          ∫ u : Y, (∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ p)) *
            prodGaussianKernel k 1 u := by
      intro p
      rw [integral_const_mul, integral_prodGaussianKernel k zero_lt_one, mul_one]
    have h_eq_outer0 :
        (∫ p : Y, (∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ p))
            ∂simplexMeasureProd v lam) =
          ∫ p : Y, (∫ u : Y, Φ₀ (p, u)) ∂simplexMeasureProd v lam :=
      integral_congr_ae (G := ℝ) (Filter.Eventually.of_forall hunit)
    rw [h_eq_outer0]
    have h_int_pu0 : Integrable Φ₀ μ := by
      have hdom : Integrable (fun q : Y × Y ↦ prodGaussianKernel k 1 q.2) μ :=
        (((integrable_const (1 : ℝ) : Integrable (fun _ : Y ↦ (1 : ℝ))
          (simplexMeasureProd v lam)).mul_prod (integrable_prodGaussianKernel k 1)).congr
          (Filter.Eventually.of_forall fun q ↦ one_mul _))
      have h0m : Measurable Φ₀ := by
        simpa only [Φ, zero_mul, zero_smul, add_zero] using hPhi_meas 0
      refine hdom.mono' h0m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨p, u⟩ ↦ ?_)
      dsimp only [Φ₀]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodGaussianKernel_nonneg k zero_le_one u)]
      refine mul_le_of_le_one_left (prodGaussianKernel_nonneg k zero_le_one u) ?_
      rw [abs_of_nonneg (integral_nonneg fun x₀ ↦ hypergraphProdInd_nonneg A _)]
      exact integral_hypergraphProdInd_originDiff_le_one hA _
    rw [integral_prod _ h_int_pu0]
  have hev : (fun eps ↦ countingFormSmooth v eps lam A) =ᶠ[𝓝[>] 0] fun eps ↦ ∫ q, Φ eps q ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact hPhi_eq eps heps
  rw [tendsto_congr' hev, hPhi0_eq]
  have hdom_all : Integrable (fun q : Y × Y ↦ prodGaussianKernel k 1 q.2) μ :=
    (((integrable_const (1 : ℝ) : Integrable (fun _ : Y ↦ (1 : ℝ))
      (simplexMeasureProd v lam)).mul_prod (integrable_prodGaussianKernel k 1)).congr
      (Filter.Eventually.of_forall fun q ↦ one_mul _))
  refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ prodGaussianKernel k 1 q.2)
    ?_ ?_ hdom_all ?_
  · filter_upwards [self_mem_nhdsWithin] with eps (_heps : 0 < eps)
    exact (hPhi_meas eps).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with eps (_heps : 0 < eps)
    refine Filter.Eventually.of_forall fun ⟨p, u⟩ ↦ ?_
    dsimp only [Φ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodGaussianKernel_nonneg k zero_le_one u)]
    refine mul_le_of_le_one_left (prodGaussianKernel_nonneg k zero_le_one u) ?_
    rw [abs_of_nonneg (integral_nonneg fun x₀ ↦ hypergraphProdInd_nonneg A _)]
    exact integral_hypergraphProdInd_originDiff_le_one hA _
  · refine Filter.Eventually.of_forall fun ⟨p, u⟩ ↦ ?_
    dsimp only [Φ, Φ₀]
    refine Tendsto.mul ?_ tendsto_const_nhds
    let shift : Y → HypergraphIndex k → TargetSpace k := fun y h i ↦ Fin.cases 0 (y i) (h i)
    have hshift_eq : ∀ (x₀ : TargetSpace k) (y : Y) (h : HypergraphIndex k),
        simplexProj h (configOfOriginDiff x₀ y) = x₀ + shift y h := by
      intro x₀ y h
      ext i j
      simp only [simplexProj_apply, Pi.add_apply, shift]
      induction h i using Fin.cases with
      | zero => simp
      | succ r => simp
    have hshift_lin : ∀ (c : ℝ) (h : HypergraphIndex k),
        shift (p + c • u) h = shift p h + c • shift u h := by
      intro c h
      dsimp only [Y] at p u ⊢
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, shift]
      induction h i using Fin.cases with
      | zero => simp
      | succ r => simp
    let indA : TargetSpace k → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hindA_int : Integrable indA :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)).mono_set hA
        |>.integrable_indicator hAm
    have hindA_shift : ∀ w : TargetSpace k,
        Integrable fun x₀ : TargetSpace k ↦ indA (x₀ + w) :=
      fun w ↦ hindA_int.comp_add_right w
    let indFlat : ((q : (i : Fin n) × Fin (k i + 1)) → ℝ) → ℝ := indA ∘ targetFlatEquiv k
    have hindFlat_int : Integrable indFlat :=
      ((volume_preserving_targetFlatEquiv k).integrable_comp_emb
        (targetFlatEquiv k).measurableEmbedding).mpr hindA_int
    have htrans_each : ∀ h : HypergraphIndex k,
        Tendsto (fun eps : ℝ ↦ ∫ x₀ : TargetSpace k,
          ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖) (𝓝[>] 0) (𝓝 0) := by
      intro h
      let w₀ : (q : (i : Fin n) × Fin (k i + 1)) → ℝ := (targetFlatEquiv k).symm (shift u h)
      let c : ℝ → (q : (i : Fin n) × Fin (k i + 1)) → ℝ := fun eps ↦ -((eps * lam) • w₀)
      have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by
        have h' : Tendsto c (𝓝 0) (𝓝 (-((0 * lam) • w₀))) :=
          (((continuous_id.mul continuous_const).smul continuous_const).neg).continuousAt
        rw [zero_mul, zero_smul, neg_zero] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      have hflat := hindFlat_int.tendsto_integral_norm_translate_sub hc
      have heq_int : ∀ eps : ℝ,
          (∫ z : (q : (i : Fin n) × Fin (k i + 1)) → ℝ, ‖indFlat (z - c eps) - indFlat (z - 0)‖) =
            ∫ x₀ : TargetSpace k, ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖ := by
        intro eps
        rw [← (volume_preserving_targetFlatEquiv k).integral_comp'
          (fun x₀ : TargetSpace k ↦ ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        have hz : targetFlatEquiv k (z - c eps) =
            targetFlatEquiv k z + (eps * lam) • shift u h := by
          simp only [c, sub_neg_eq_add, targetFlatEquiv_add, targetFlatEquiv_smul, w₀,
            (targetFlatEquiv k).apply_symm_apply]
        simp only [indFlat, Function.comp_apply, sub_zero, hz]
      simpa only [heq_int] using hflat
    have hbound : ∀ eps : ℝ,
        ‖(∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u))) -
          ∫ x₀ : TargetSpace k, hypergraphProdInd A (configOfOriginDiff x₀ p)‖ ≤
        ∑ h : HypergraphIndex k, ∫ x₀ : TargetSpace k,
          ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖ := by
      intro eps
      rw [Real.norm_eq_abs, ← integral_sub
        (integrable_hypergraphProdInd_originDiff_fixed hA hAm _)
        (integrable_hypergraphProdInd_originDiff_fixed hA hAm _)]
      calc |∫ x₀ : TargetSpace k,
              (hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) -
                hypergraphProdInd A (configOfOriginDiff x₀ p))|
          ≤ ∫ x₀ : TargetSpace k,
              |hypergraphProdInd A (configOfOriginDiff x₀ (p + (eps * lam) • u)) -
                hypergraphProdInd A (configOfOriginDiff x₀ p)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x₀ : TargetSpace k, ∑ h : HypergraphIndex k,
              ‖indA (x₀ + shift (p + (eps * lam) • u) h) - indA (x₀ + shift p h)‖ := by
            simp_rw [Real.norm_eq_abs]
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x₀ ↦ abs_nonneg _) ?_
              (Filter.Eventually.of_forall fun x₀ ↦ ?_)
            · refine integrable_finsetSum Finset.univ fun h _ ↦ ?_
              exact ((hindA_shift _).sub (hindA_shift _)).abs
            · simp only [hypergraphProdInd_def, hshift_eq]
              exact abs_finset_prod_sub_prod_le Finset.univ _ _
                (fun h _ ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
                  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩)
                (fun h _ ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
                  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩)
        _ = ∑ h : HypergraphIndex k, ∫ x₀ : TargetSpace k,
              ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖ := by
            rw [integral_finsetSum Finset.univ
              (f := fun (h : HypergraphIndex k) (x₀ : TargetSpace k) ↦
                ‖indA (x₀ + shift (p + (eps * lam) • u) h) - indA (x₀ + shift p h)‖)
              fun h _ ↦ ((hindA_shift _).sub (hindA_shift _)).norm]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp_rw [hshift_lin, ← add_assoc]
            exact integral_add_right_eq_self
              (fun x₀ : TargetSpace k ↦ ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖)
              (shift p h)
    have hsum_lim : Tendsto (fun eps : ℝ ↦ ∑ h : HypergraphIndex k,
        ∫ x₀ : TargetSpace k, ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖) (𝓝[>] 0) (𝓝 0) := by
      have hsub : ∀ s : Finset (HypergraphIndex k),
          Tendsto (fun eps : ℝ ↦ ∑ h ∈ s,
            ∫ x₀ : TargetSpace k, ‖indA (x₀ + (eps * lam) • shift u h) - indA x₀‖)
            (𝓝[>] 0) (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert h s hs ih =>
          simp only [Finset.sum_insert hs]
          simpa only [add_zero] using (htrans_each h).add ih
      exact hsub Finset.univ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ norm_nonneg _) hbound

end AnalyticProperties

end Papers.arxiv_2206_10004
