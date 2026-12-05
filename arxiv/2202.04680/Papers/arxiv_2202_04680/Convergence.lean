module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v1), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04680.ReducedFormulation
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.BoundedVariation.Ball

/-!
# Convergence Analysis for Exact Binary Multiclass Segmentation Data

Formalizes Section 2.5 (`Convergence`, lines 457–529) of Gruber et al. (`arXiv:2202.04680v1`),
under standard Lean axioms: problem `(2.4)` (`zeroRegObjective`, `dataFittingMinimizers`,
`limitingSolutions`), Remark 2.6 (`indicatorBV`, `binaryChannelFn`, `binaryChannelLp`,
`binaryFeatureTuple`, `totalVariationOn_binaryChannelFn`), Lemma 2.7
(`limitingSolutions_binaryFeatureTuple_nonempty`, `mem_limitingSolutions_of_admissible_binary`,
`mem_limitingSolutions_binaryFeatureTuple_iff`), equations `(2.6)`–`(2.7)` and Theorem 2.8
(`tendsto_dataFidelity_zero_of_argmin`, `limsup_tvRegularizer_le_of_argmin`,
`convergence_reducedEnergy`, `convergence_reducedEnergy_planar`), and `(0, 1)²` counterexamples
and non-vacuity (`not_mem_limitingSolutions_compl_pair_unitSquare`,
`half_constBV_mem_limitingSolutions_empty_region`, `nonvacuity_binarySegmentation_unitSquare`).

## Source correspondence & errata

* `main.tex`, Section 2.5 (lines 457–529).
* **Lemma 2.7 (`\label{lem:exact}`, `arXiv:2202.04680v1`, lines 489–496)**: (1) Problem `(2.4)`
  constrains `u* ∈ 𝔸` (`∑_k u*_k ≤ 1` a.e.), omitted when listing all `u*_k ∈ {1_{Σ_k}, 1_{Ω\Σ_k}}`
  (`not_mem_limitingSolutions_compl_pair_unitSquare` on `(0, 1)²`, `K = 2`). (2) Necessity needs
  `0 < μ(Σ_k)` and `0 < μ(Ω \ Σ_k)` (`half_constBV_mem_limitingSolutions_empty_region`, `K = 1`,
  `Σ_0 = ∅`, `u*_0 = 1 / 2`). Sufficiency for `u* ∈ 𝔸` and nonemptiness via `(1_{Σ_k})_k` hold
  unconditionally, so Theorem 2.8 holds verbatim; the sharp equivalence holds under channel
  positivity (`mem_limitingSolutions_binaryFeatureTuple_iff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2202_04680
open MeasureTheory Set Filter TopologicalSpace Function TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Limiting Constrained Optimization Problem `(2.4)` -/

section LimitingProblem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-- Unregularized objective `i_𝔸(u) + inf_{a, b} 𝒟_φ(u, a, b)` on `BV(Ω)^K`, valued in `[0, ∞]`. -/
def zeroRegObjective {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (u : Fin K → BV μ Ω) : ℝ≥0∞ :=
  admissibleIndicator u + ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2)
theorem zeroRegObjective_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (u : Fin K → BV μ Ω) :
    zeroRegObjective φ u = admissibleIndicator u +
      ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2) := by rfl
theorem zeroRegObjective_of_mem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) : zeroRegObjective φ u =
      ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2) := by
  rw [zeroRegObjective_def, admissibleIndicator_of_mem hu, zero_add]
@[simp] theorem zeroRegObjective_of_notMem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    {u : Fin K → BV μ Ω} (hu : u ∉ admissibleSet μ Ω K) : zeroRegObjective φ u = ∞ := by
  rw [zeroRegObjective_def, admissibleIndicator_of_notMem hu, top_add]
/-- `zeroRegObjective φ` coincides with the zero-regularization energy `reducedEnergy φ 0`. -/
theorem zeroRegObjective_eq_reducedEnergy_zero {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : zeroRegObjective φ u = reducedEnergy φ 0 u := by
  by_cases hu : u ∈ admissibleSet μ Ω K
  · rw [zeroRegObjective_of_mem φ hu, reducedEnergy_of_mem φ 0 hu, zero_mul, ENNReal.ofReal_zero,
      zero_add]
  · rw [zeroRegObjective_of_notMem φ hu, reducedEnergy_of_notMem φ 0 hu]

/-- Set of proper minimizers `argmin (i_𝔸 + inf_{a, b} 𝒟_φ(·, a, b))` in `BV(Ω)^K`. -/
def dataFittingMinimizers {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) : Set (Fin K → BV μ Ω) :=
  argminENNReal (zeroRegObjective φ)
theorem dataFittingMinimizers_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) :
    dataFittingMinimizers φ = argminENNReal (zeroRegObjective φ) := by rfl
@[simp] theorem mem_dataFittingMinimizers_iff {K : ℕ} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {u : Fin K → BV μ Ω} : u ∈ dataFittingMinimizers φ ↔
      zeroRegObjective φ u ≠ ∞ ∧ ∀ v, zeroRegObjective φ u ≤ zeroRegObjective φ v := by
  rw [dataFittingMinimizers_def, mem_argminENNReal_iff]
theorem dataFittingMinimizers_subset_admissibleSet {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) :
    dataFittingMinimizers φ ⊆ admissibleSet μ Ω K := by
  rw [dataFittingMinimizers_def, (funext (zeroRegObjective_eq_reducedEnergy_zero φ) :
    zeroRegObjective φ = reducedEnergy φ 0)]
  exact argmin_reducedEnergy_subset_admissibleSet φ 0
theorem mem_dataFittingMinimizers_of_zero {K : ℕ} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {u : Fin K → BV μ Ω} (hu : zeroRegObjective φ u = 0) : u ∈ dataFittingMinimizers φ := by
  rw [mem_dataFittingMinimizers_iff, hu]; exact ⟨ENNReal.zero_ne_top, fun _ ↦ zero_le⟩

/-- Limiting minimal-TV solutions: elements `u ∈ dataFittingMinimizers φ` minimizing
`tvRegularizer u` over `dataFittingMinimizers φ`. -/
def limitingSolutions {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) : Set (Fin K → BV μ Ω) :=
  {u ∈ dataFittingMinimizers φ | ∀ v ∈ dataFittingMinimizers φ, tvRegularizer u ≤ tvRegularizer v}
theorem limitingSolutions_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) : limitingSolutions φ =
    {u ∈ dataFittingMinimizers φ | ∀ v ∈ dataFittingMinimizers φ,
      tvRegularizer u ≤ tvRegularizer v} := by rfl
@[simp] theorem mem_limitingSolutions_iff {K : ℕ} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {u : Fin K → BV μ Ω} : u ∈ limitingSolutions φ ↔ u ∈ dataFittingMinimizers φ ∧
      ∀ v ∈ dataFittingMinimizers φ, tvRegularizer u ≤ tvRegularizer v := by rfl
theorem limitingSolutions_subset_admissibleSet {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) :
    limitingSolutions φ ⊆ admissibleSet μ Ω K :=
  fun _ hu ↦ dataFittingMinimizers_subset_admissibleSet φ hu.1
end LimitingProblem

/-! ### 2. Exact Binary Feature Maps and Perimeter Identity (`Remark 2.6`) -/

section BinaryChannel
variable {E : Type*} [TopologicalSpace E] {Ω : Opens E}
/-- Pointwise two-valued binary feature channel `a* 1_S + b* 1_{Ω \ S} : E → ℝ`. -/
def binaryChannelFn (Ω : Opens E) (S : Set E) (aStar bStar : ℝ) : E → ℝ :=
  S.indicator (fun _ ↦ aStar) + ((Ω : Set E) \ S).indicator (fun _ ↦ bStar)
theorem binaryChannelFn_def (Ω : Opens E) (S : Set E) (aStar bStar : ℝ) : binaryChannelFn Ω S
    aStar bStar = S.indicator (fun _ ↦ aStar) + ((Ω : Set E) \ S).indicator (fun _ ↦ bStar) := by
  rfl
theorem binaryChannelFn_of_mem {S : Set E} {aStar bStar : ℝ} {x : E} (hx : x ∈ S) :
    binaryChannelFn Ω S aStar bStar x = aStar := by
  simp [binaryChannelFn_def, indicator_of_mem hx,
    indicator_of_notMem (fun h : x ∈ (Ω : Set E) \ S ↦ h.2 hx)]
theorem binaryChannelFn_of_mem_sdiff {S : Set E} {aStar bStar : ℝ} {x : E}
    (hx : x ∈ (Ω : Set E) \ S) : binaryChannelFn Ω S aStar bStar x = bStar := by
  simp [binaryChannelFn_def, indicator_of_notMem hx.2, indicator_of_mem hx]

variable [MeasurableSpace E] [BorelSpace E]
theorem memLp_top_binaryChannelFn (μ : Measure E) (Ω : Opens E) {S : Set E}
    (hS_meas : MeasurableSet S) (aStar bStar : ℝ) :
    MemLp (binaryChannelFn Ω S aStar bStar) ∞ (μ.restrict Ω) := by
  refine memLp_top_of_bound ((measurable_const.indicator hS_meas).add
    (measurable_const.indicator (Ω.isOpen.measurableSet.diff hS_meas))).aestronglyMeasurable
    (|aStar| + |bStar|) (Eventually.of_forall fun x ↦ ?_)
  rw [binaryChannelFn_def, Pi.add_apply, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (by by_cases hx : x ∈ S <;> simp [hx])
    (by by_cases hx : x ∈ (Ω : Set E) \ S <;> simp [hx]))
/-- Single-channel binary `L^∞(Ω)` feature `a* 1_S + b* 1_{Ω \ S} ∈ L^∞(Ω)`. -/
def binaryChannelLp (μ : Measure E) (Ω : Opens E) {S : Set E} (hS_meas : MeasurableSet S)
    (aStar bStar : ℝ) : Lp ℝ ∞ (μ.restrict Ω) :=
  (memLp_top_binaryChannelFn μ Ω hS_meas aStar bStar).toLp (binaryChannelFn Ω S aStar bStar)
theorem binaryChannelLp_def (μ : Measure E) (Ω : Opens E) {S : Set E} (hS_meas : MeasurableSet S)
    (aStar bStar : ℝ) : binaryChannelLp μ Ω hS_meas aStar bStar =
      (memLp_top_binaryChannelFn μ Ω hS_meas aStar bStar).toLp
        (binaryChannelFn Ω S aStar bStar) := by rfl
theorem coeFn_binaryChannelLp (μ : Measure E) (Ω : Opens E) {S : Set E} (hS_meas : MeasurableSet S)
    (aStar bStar : ℝ) : (binaryChannelLp μ Ω hS_meas aStar bStar : E → ℝ) =ᵐ[μ.restrict Ω]
      binaryChannelFn Ω S aStar bStar :=
  (memLp_top_binaryChannelFn μ Ω hS_meas aStar bStar).coeFn_toLp
/-- Exact `K`-channel binary feature tuple `φ* ∈ L^∞(Ω)^K` with components
`a*_k 1_{S_k} + b*_k 1_{Ω \ S_k}`. -/
def binaryFeatureTuple (μ : Measure E) (Ω : Opens E) {K : ℕ} {S : Fin K → Set E}
    (hS_meas : ∀ k, MeasurableSet (S k)) (aStar bStar : Fin K → ℝ) :
    Fin K → Lp ℝ ∞ (μ.restrict Ω) := fun k ↦ binaryChannelLp μ Ω (hS_meas k) (aStar k) (bStar k)
theorem binaryFeatureTuple_def (μ : Measure E) (Ω : Opens E) {K : ℕ} {S : Fin K → Set E}
    (hS_meas : ∀ k, MeasurableSet (S k)) (aStar bStar : Fin K → ℝ) :
    binaryFeatureTuple μ Ω hS_meas aStar bStar =
      fun k ↦ binaryChannelLp μ Ω (hS_meas k) (aStar k) (bStar k) := by rfl
@[simp] theorem binaryFeatureTuple_apply (μ : Measure E) (Ω : Opens E) {K : ℕ} {S : Fin K → Set E}
    (hS_meas : ∀ k, MeasurableSet (S k)) (aStar bStar : Fin K → ℝ) (k : Fin K) :
    binaryFeatureTuple μ Ω hS_meas aStar bStar k =
      binaryChannelLp μ Ω (hS_meas k) (aStar k) (bStar k) := by rfl
end BinaryChannel

section BinaryBV
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
/-- Indicator `1_S` of a measurable finite-perimeter set `S` belongs to `BV(Ω)` on bounded `Ω`. -/
theorem memBV_indicator (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) : MemBV μ Ω (S.indicator 1) := by
  have h1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω μ :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  rw [memBV_iff, ← perimeter_def]; exact ⟨h1.indicator hS_meas, hS_per⟩

variable [BorelSpace E]
/-- Indicator `1_S` of a measurable finite-perimeter set `S` as an element of `BV(Ω)`. -/
def indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E} (hS_meas : MeasurableSet S)
    (hS_per : perimeter μ Ω S < ∞) : BV μ Ω :=
  BV.ofFunction (S.indicator 1) (memBV_indicator hΩ hS_meas hS_per)
theorem indicatorBV_def (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) : indicatorBV hΩ hS_meas hS_per =
      BV.ofFunction (S.indicator 1) (memBV_indicator hΩ hS_meas hS_per) := by rfl
theorem coeFn_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    (indicatorBV hΩ hS_meas hS_per : E → ℝ) =ᵐ[μ.restrict Ω] S.indicator 1 :=
  BV.coeFn_ofFunction (S.indicator 1) (memBV_indicator hΩ hS_meas hS_per)
@[simp] theorem totalVariationOn_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    totalVariationOn μ Ω (indicatorBV hΩ hS_meas hS_per) = perimeter μ Ω S := by
  rw [indicatorBV_def, BV.totalVariationOn_ofFunction, ← perimeter_def]
theorem indicatorBV_nonneg (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    0 ≤ indicatorBV hΩ hS_meas hS_per := by
  rw [← BV.coeFn_le]; filter_upwards [BV.coeFn_zero, coeFn_indicatorBV hΩ hS_meas hS_per] with
    x hx0 hxi; rw [hx0, hxi]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
private theorem coeFn_one_sub_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    ((constBV μ Ω hΩ 1 - indicatorBV hΩ hS_meas hS_per : BV μ Ω) : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ 1 - (S.indicator (1 : E → ℝ)) x := by
  filter_upwards [BV.coeFn_sub (constBV μ Ω hΩ 1) (indicatorBV hΩ hS_meas hS_per),
    coeFn_constBV hΩ 1, coeFn_indicatorBV hΩ hS_meas hS_per] with x hsub h1 hS
  rw [hsub, Pi.sub_apply, h1, hS]
theorem coeFn_constBV_one_sub_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    ((constBV μ Ω hΩ 1 - indicatorBV hΩ hS_meas hS_per : BV μ Ω) : E → ℝ) =ᵐ[μ.restrict Ω]
      ((Ω : Set E) \ S).indicator 1 := by
  filter_upwards [coeFn_one_sub_indicatorBV hΩ hS_meas hS_per,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx]; by_cases hxS : x ∈ S
  · simp [indicator_of_mem hxS, indicator_of_notMem (fun h : x ∈ (Ω : Set E) \ S ↦ h.2 hxS)]
  · have hxSc : x ∈ (Ω : Set E) \ S := ⟨hxΩ, hxS⟩
    simp [indicator_of_notMem hxS, indicator_of_mem hxSc]
theorem totalVariationOn_constBV_one_sub_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) :
    totalVariationOn μ Ω ((constBV μ Ω hΩ 1 - indicatorBV hΩ hS_meas hS_per : BV μ Ω) : E → ℝ) =
      perimeter μ Ω S := by
  rw [totalVariationOn_congr_ae (coeFn_one_sub_indicatorBV hΩ hS_meas hS_per),
    totalVariationOn_const_sub, ← perimeter_def]
/-- Perimeter identity: `|a* 1_S + b* 1_{Ω \ S}|_{TV} = |b* - a*| * perimeter μ Ω S`. -/
theorem totalVariationOn_binaryChannelFn (S : Set E) (aStar bStar : ℝ) :
    totalVariationOn μ Ω (binaryChannelFn Ω S aStar bStar) =
      ENNReal.ofReal |bStar - aStar| * perimeter μ Ω S := by
  have hae : binaryChannelFn Ω S aStar bStar =ᵐ[μ.restrict Ω]
      fun x ↦ ((aStar - bStar) • S.indicator (1 : E → ℝ)) x + bStar := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ; by_cases hxS : x ∈ S
    · simp [binaryChannelFn_of_mem hxS, indicator_of_mem hxS]
    · have hxSc : x ∈ (Ω : Set E) \ S := ⟨hxΩ, hxS⟩
      simp [binaryChannelFn_of_mem_sdiff hxSc, indicator_of_notMem hxS]
  rw [totalVariationOn_congr_ae hae, totalVariationOn_add_const, totalVariationOn_smul,
    ← perimeter_def, Real.eNorm_eq_ofReal_abs, abs_sub_comm]
@[simp] theorem totalVariationOn_binaryChannelLp {S : Set E} (hS_meas : MeasurableSet S)
    (aStar bStar : ℝ) : totalVariationOn μ Ω (binaryChannelLp μ Ω hS_meas aStar bStar) =
      ENNReal.ofReal |bStar - aStar| * perimeter μ Ω S := by
  rw [totalVariationOn_congr_ae (coeFn_binaryChannelLp μ Ω hS_meas aStar bStar),
    totalVariationOn_binaryChannelFn]
end BinaryBV

/-! ### 3. Solutions of `(2.4)` for Exact Binary Data (`Lemma 2.7`) -/

private theorem not_ae_restrict_false {X : Type*} [MeasurableSpace X] {ν : Measure X} {s : Set X}
    (hs : 0 < ν s) (h : ∀ᵐ _x ∂ν.restrict s, False) : False := by
  rw [ae_iff] at h; simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h
  exact hs.ne' h

private theorem val_of_sq_weighted_eq_zero {p q t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : p ^ 2 * t + q ^ 2 * (1 - t) = 0) : (q ≠ 0 → t = 1) ∧ (p ≠ 0 → t = 0) := by
  have h1 : p ^ 2 * t = 0 := by
    linarith [mul_nonneg (sq_nonneg p) ht0, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr ht1)]
  have h2 : q ^ 2 * (1 - t) = 0 := by linarith
  refine ⟨fun hq ↦ ?_, fun hp ↦ (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hp)⟩
  linarith [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hq)]

private theorem proto_eq_of_ae_zero {X : Type*} [MeasurableSpace X] {ν : Measure X} {U T : Set X}
    (hT_meas : MeasurableSet T) (hT_sub : T ⊆ U) (hT_pos : 0 < ν T) {w : X → ℝ} {a b c : ℝ}
    (hae : ∀ᵐ x ∂ν.restrict U, x ∈ T → (0 ≤ w x ∧ w x ≤ 1) ∧
      (a - c) ^ 2 * w x + (b - c) ^ 2 * (1 - w x) = 0) : a = c ∨ b = c := by
  by_contra hnot; push Not at hnot; refine not_ae_restrict_false hT_pos ?_
  rw [← Measure.restrict_restrict_of_subset hT_sub]
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hT_meas] with x hx hxT
  obtain ⟨h1, h0⟩ := val_of_sq_weighted_eq_zero (hx hxT).1.1 (hx hxT).1.2 (hx hxT).2
  linarith [h1 (sub_ne_zero.mpr hnot.2), h0 (sub_ne_zero.mpr hnot.1)]

private theorem ae_eq_indicator_of_sq_sum_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {S : Set E} {aStar bStar : ℝ} (hab : aStar ≠ bStar) {w : E → ℝ}
    (hae : ∀ᵐ x ∂μ.restrict Ω, x ∈ (Ω : Set E) ∧ (0 ≤ w x ∧ w x ≤ 1) ∧
      (aStar - binaryChannelFn Ω S aStar bStar x) ^ 2 * w x +
        (bStar - binaryChannelFn Ω S aStar bStar x) ^ 2 * (1 - w x) = 0) :
    w =ᵐ[μ.restrict Ω] S.indicator 1 := by
  filter_upwards [hae] with x ⟨hxΩ, hbd, hsum⟩; by_cases hxS : x ∈ S
  · rw [binaryChannelFn_of_mem hxS] at hsum; rw [indicator_of_mem hxS, Pi.one_apply]
    exact (val_of_sq_weighted_eq_zero hbd.1 hbd.2 hsum).1 (sub_ne_zero.mpr hab.symm)
  · rw [binaryChannelFn_of_mem_sdiff ⟨hxΩ, hxS⟩] at hsum; rw [indicator_of_notMem hxS]
    exact (val_of_sq_weighted_eq_zero hbd.1 hbd.2 hsum).2 (sub_ne_zero.mpr hab)

section ExactSolutions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Pairwise disjoint measurable finite-perimeter sets `S_k` define `(1_{S_k})_k ∈ 𝔸`. -/
theorem indicatorTuple_mem_admissibleSet (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k)) (hS_disj : Pairwise (Disjoint on S))
    (hS_per : ∀ k, perimeter μ Ω (S k) < ∞) :
    (fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)) ∈ admissibleSet μ Ω K := by
  rw [mem_admissibleSet_iff]; refine ⟨fun k ↦ indicatorBV_nonneg hΩ (hS_meas k) (hS_per k), ?_⟩
  filter_upwards [eventually_all.mpr fun k ↦ coeFn_indicatorBV hΩ (hS_meas k) (hS_per k)] with x hx
  simp_rw [hx]; classical
  by_cases hex : ∃ k : Fin K, x ∈ S k
  · rcases hex with ⟨k₀, hk₀⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), Finset.sum_eq_zero (fun k hk ↦
      indicator_of_notMem (Set.disjoint_left.mp (hS_disj (Finset.mem_erase.mp hk).1) · hk₀) _),
      add_zero, indicator_of_mem hk₀, Pi.one_apply]
  · push Not at hex; rw [Finset.sum_eq_zero (fun k _ ↦ indicator_of_notMem (hex k) _)]; norm_num

private theorem channelFidelity_binaryChannelLp_indicatorBV (hΩ : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hS_meas : MeasurableSet S) (hS_per : perimeter μ Ω S < ∞) (aStar bStar : ℝ) :
    channelFidelity μ Ω (binaryChannelLp μ Ω hS_meas aStar bStar)
      (indicatorBV hΩ hS_meas hS_per) aStar bStar = 0 := by
  rw [channelFidelity_def]; refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
  filter_upwards [coeFn_binaryChannelLp μ Ω hS_meas aStar bStar,
    coeFn_indicatorBV hΩ hS_meas hS_per, ae_restrict_mem Ω.isOpen.measurableSet] with x hφ hu hxΩ
  rw [hφ, hu]; by_cases hxS : x ∈ S
  · simp [binaryChannelFn_of_mem hxS, indicator_of_mem hxS]
  · have hxSc : x ∈ (Ω : Set E) \ S := ⟨hxΩ, hxS⟩
    simp [binaryChannelFn_of_mem_sdiff hxSc, indicator_of_notMem hxS]

private theorem eq_indicatorBV_or_compl_of_channelFidelity_eq_zero
    (hΩ : Bornology.IsBounded (Ω : Set E)) {S : Set E} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (Ω : Set E)) (hS_per : perimeter μ Ω S < ∞) {aStar bStar : ℝ}
    (hab : aStar ≠ bStar) {w : BV μ Ω}
    (hw_bd : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (w : E → ℝ) x ∧ (w : E → ℝ) x ≤ 1) {a b : ℝ}
    (hcf : channelFidelity μ Ω (binaryChannelLp μ Ω hS_meas aStar bStar) w a b = 0)
    (hS_pos : 0 < μ S) (hSc_pos : 0 < μ ((Ω : Set E) \ S)) :
    w = indicatorBV hΩ hS_meas hS_per ∨
      w = constBV μ Ω hΩ 1 - indicatorBV hΩ hS_meas hS_per := by
  let φ := binaryChannelLp μ Ω hS_meas aStar bStar
  let g : E → ℝ := fun x ↦ (a - φ x) ^ 2 * (w : E → ℝ) x + (b - φ x) ^ 2 * (1 - (w : E → ℝ) x)
  have hg0 : g =ᵐ[μ.restrict Ω] 0 := (integral_eq_zero_iff_of_nonneg_ae (hw_bd.mono fun _ hx ↦
    add_nonneg (mul_nonneg (sq_nonneg _) hx.1) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2)))
    (integrableOn_channelFidelity_integrand hΩ φ w a b).integrable).mp
    (by rwa [← channelFidelity_def])
  have hae : ∀ᵐ x ∂μ.restrict Ω, x ∈ (Ω : Set E) ∧ (0 ≤ (w : E → ℝ) x ∧ (w : E → ℝ) x ≤ 1) ∧
      (a - binaryChannelFn Ω S aStar bStar x) ^ 2 * (w : E → ℝ) x +
        (b - binaryChannelFn Ω S aStar bStar x) ^ 2 * (1 - (w : E → ℝ) x) = 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hw_bd,
      coeFn_binaryChannelLp μ Ω hS_meas aStar bStar, hg0] with x hxΩ hwx hφx hgx
    exact ⟨hxΩ, hwx, by dsimp only [g] at hgx; rwa [hφx] at hgx⟩
  have hS_ab := proto_eq_of_ae_zero hS_meas hS_sub hS_pos (hae.mono fun _ ⟨_, hbd, hsum⟩ hxS ↦
    ⟨hbd, by rwa [binaryChannelFn_of_mem hxS] at hsum⟩)
  have hSc_ab := proto_eq_of_ae_zero (Ω.isOpen.measurableSet.diff hS_meas) sdiff_subset hSc_pos
    (hae.mono fun _ ⟨_, hbd, hsum⟩ hxSc ↦ ⟨hbd, by rwa [binaryChannelFn_of_mem_sdiff hxSc] at hsum⟩)
  rcases hS_ab with rfl | rfl <;> rcases hSc_ab with h2 | rfl
  · exact False.elim (hab h2)
  · exact Or.inl (BV.ext ((ae_eq_indicator_of_sq_sum_zero hab hae).trans
      (coeFn_indicatorBV hΩ hS_meas hS_per).symm))
  · right; apply BV.ext
    have h1w : (fun x ↦ 1 - (w : E → ℝ) x) =ᵐ[μ.restrict Ω] S.indicator 1 :=
      ae_eq_indicator_of_sq_sum_zero hab (hae.mono fun x ⟨hxΩ, hbd, hsum⟩ ↦
        ⟨hxΩ, ⟨by linarith, by linarith⟩, by rw [h2] at hsum; linarith⟩)
    filter_upwards [h1w, coeFn_one_sub_indicatorBV hΩ hS_meas hS_per] with x h1 h2; linarith
  · exact False.elim (hab rfl)

private theorem dataFidelity_eq_zero_of_mem_dataFittingMinimizers_binary
    (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ} {S : Fin K → Set E}
    (hS_meas : ∀ k, MeasurableSet (S k)) (hS_disj : Pairwise (Disjoint on S))
    (hS_per : ∀ k, perimeter μ Ω (S k) < ∞) (aStar bStar : Fin K → ℝ) {v : Fin K → BV μ Ω}
    (hv : v ∈ dataFittingMinimizers (binaryFeatureTuple μ Ω hS_meas aStar bStar)) :
    let φStar := binaryFeatureTuple μ Ω hS_meas aStar bStar
    let p := boundedOptimalConstants φStar v
    v ∈ admissibleSet μ Ω K ∧ ∀ k, channelFidelity μ Ω (φStar k) (v k) (p.1 k) (p.2 k) = 0 := by
  intro φStar p; have hv_adm := dataFittingMinimizers_subset_admissibleSet φStar hv
  let uRef : Fin K → BV μ Ω := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
  have huRef_df : dataFidelity φStar uRef aStar bStar = 0 := by
    rw [dataFidelity_def]; exact Finset.sum_eq_zero fun k _ ↦
      channelFidelity_binaryChannelLp_indicatorBV hΩ (hS_meas k) (hS_per k) (aStar k) (bStar k)
  have huRef_obj : zeroRegObjective φStar uRef = 0 := nonpos_iff_eq_zero.mp <| by
    rw [zeroRegObjective_of_mem φStar (indicatorTuple_mem_admissibleSet hΩ hS_meas hS_disj hS_per)]
    exact (iInf_le _ (aStar, bStar)).trans_eq (ENNReal.ofReal_eq_zero.mpr huRef_df.le)
  have hv_obj := nonpos_iff_eq_zero.mp (((mem_dataFittingMinimizers_iff.mp hv).2 uRef).trans_eq
    huRef_obj)
  have heq := reducedEnergy_eq_segmentationEnergy_of_mem_optimalConstantsSet hΩ φStar 0 hv_adm
    (boundedOptimalConstants_mem φStar v)
  rw [← zeroRegObjective_eq_reducedEnergy_zero, hv_obj,
    segmentationEnergy_of_mem φStar le_rfl hv_adm, zero_mul, zero_add] at heq
  have hv_df : dataFidelity φStar v p.1 p.2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp heq.symm)
    (dataFidelity_nonneg_of_mem_admissibleSet φStar hv_adm _ _)
  rw [dataFidelity_def] at hv_df
  exact ⟨hv_adm, fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ channelFidelity_nonneg_of_ae
    _ _ (ae_nonneg_and_le_one_of_mem_admissibleSet hv_adm j)).mp hv_df k (Finset.mem_univ k)⟩

/-- Admissible binary choices solve the unregularized minimal-TV problem: for pairwise disjoint
finite-perimeter subsets `S_k ⊆ Ω` and `a*_k ≠ b*_k`, every `u* ∈ 𝔸` with
`u*_k ∈ {1_{S_k}, 1 - 1_{S_k}}` belongs to `limitingSolutions φ*` with total variation
`∑ k, perimeter μ Ω (S k)`. -/
theorem mem_limitingSolutions_of_admissible_binary (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k)) (hS_sub : ∀ k, S k ⊆ (Ω : Set E))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    {aStar bStar : Fin K → ℝ} (hab : ∀ k, aStar k ≠ bStar k) {uStar : Fin K → BV μ Ω}
    (hu_adm : uStar ∈ admissibleSet μ Ω K)
    (hu_bin : ∀ k, uStar k = indicatorBV hΩ (hS_meas k) (hS_per k) ∨
      uStar k = constBV μ Ω hΩ 1 - indicatorBV hΩ (hS_meas k) (hS_per k)) :
    uStar ∈ limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar) ∧
      tvRegularizer uStar = ∑ k, (perimeter μ Ω (S k)).toReal := by
  let φStar := binaryFeatureTuple μ Ω hS_meas aStar bStar
  let ind := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
  let aC : Fin K → ℝ := fun k ↦ @ite ℝ (uStar k = ind k) (Classical.propDecidable _)
    (aStar k) (bStar k)
  let bC : Fin K → ℝ := fun k ↦ @ite ℝ (uStar k = ind k) (Classical.propDecidable _)
    (bStar k) (aStar k)
  have hdf : dataFidelity φStar uStar aC bC = 0 := by
    classical rw [dataFidelity_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : uStar k = ind k
    · simp only [aC, bC, hk, ite_true, φStar, binaryFeatureTuple_apply]
      exact channelFidelity_binaryChannelLp_indicatorBV hΩ (hS_meas k) (hS_per k) _ _
    · simp only [aC, bC, hk, ite_false, φStar, binaryFeatureTuple_apply]
      rw [(hu_bin k).resolve_left hk, channelFidelity_def]
      refine (integral_congr_ae ?_).trans (by rw [← channelFidelity_def]; exact
        channelFidelity_binaryChannelLp_indicatorBV hΩ (hS_meas k) (hS_per k) (aStar k) (bStar k))
      filter_upwards [BV.coeFn_sub (constBV μ Ω hΩ 1) (ind k), coeFn_constBV hΩ 1] with x hs h1
      rw [hs, Pi.sub_apply, h1]; ring
  have hobj : zeroRegObjective φStar uStar = 0 := nonpos_iff_eq_zero.mp <| by
    rw [zeroRegObjective_of_mem φStar hu_adm]
    exact (iInf_le _ (aC, bC)).trans_eq (ENNReal.ofReal_eq_zero.mpr hdf.le)
  have htv : tvRegularizer uStar = ∑ k, (perimeter μ Ω (S k)).toReal := by
    rw [tvRegularizer_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hu_bin k with hk | hk
    · rw [hk, totalVariationOn_indicatorBV]
    · rw [hk, totalVariationOn_constBV_one_sub_indicatorBV]
  refine ⟨⟨mem_dataFittingMinimizers_of_zero hobj, fun v hv ↦ ?_⟩, htv⟩
  obtain ⟨hv_adm, hv_cf⟩ := dataFidelity_eq_zero_of_mem_dataFittingMinimizers_binary hΩ
    hS_meas hS_disj hS_per aStar bStar hv
  rw [htv, tvRegularizer_def]; refine Finset.sum_le_sum fun k _ ↦
    (ENNReal.toReal_le_toReal (hS_per k).ne (v k).totalVariationOn_lt_top.ne).mpr ?_
  by_cases hS0 : μ (S k) = 0
  · rw [perimeter_congr_ae (ae_eq_empty.mpr
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Ω (S k)).trans_eq hS0))), perimeter_empty]
    exact zero_le
  · by_cases hSc0 : μ ((Ω : Set E) \ S k) = 0
    · rw [perimeter_congr_ae (ae_eq_univ.mpr (by
        rw [Measure.restrict_apply (hS_meas k).compl, inter_comm]; exact hSc0)), perimeter_univ]
      exact zero_le
    · rcases eq_indicatorBV_or_compl_of_channelFidelity_eq_zero hΩ (hS_meas k) (hS_sub k)
        (hS_per k) (hab k) (ae_nonneg_and_le_one_of_mem_admissibleSet hv_adm k) (hv_cf k)
        (pos_iff_ne_zero.mpr hS0) (pos_iff_ne_zero.mpr hSc0) with hw | hw
      · rw [hw, totalVariationOn_indicatorBV]
      · rw [hw, totalVariationOn_constBV_one_sub_indicatorBV]

/-- For pairwise disjoint finite-perimeter sets `S_k ⊆ Ω` and `a*_k ≠ b*_k`, `(1_{S_k})_{k=1}^K`
unconditionally belongs to `limitingSolutions φ*`. -/
theorem indicatorTuple_mem_limitingSolutions (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k)) (hS_sub : ∀ k, S k ⊆ (Ω : Set E))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    {aStar bStar : Fin K → ℝ} (hab : ∀ k, aStar k ≠ bStar k) :
    (fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)) ∈
      limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar) :=
  (mem_limitingSolutions_of_admissible_binary hΩ hS_meas hS_sub hS_disj hS_per hab
    (indicatorTuple_mem_admissibleSet hΩ hS_meas hS_disj hS_per) (fun _ ↦ Or.inl rfl)).1

/-- For pairwise disjoint finite-perimeter sets `S_k ⊆ Ω` and `a*_k ≠ b*_k`, the limiting
solution set `limitingSolutions φ*` is nonempty. -/
theorem limitingSolutions_binaryFeatureTuple_nonempty (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℕ} {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_sub : ∀ k, S k ⊆ (Ω : Set E)) (hS_disj : Pairwise (Disjoint on S))
    (hS_per : ∀ k, perimeter μ Ω (S k) < ∞) {aStar bStar : Fin K → ℝ}
    (hab : ∀ k, aStar k ≠ bStar k) :
    (limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar)).Nonempty :=
  ⟨_, indicatorTuple_mem_limitingSolutions hΩ hS_meas hS_sub hS_disj hS_per hab⟩

/-- Exact characterization of limiting solutions for binary data: for pairwise disjoint measurable
finite-perimeter sets `S_k ⊆ Ω` with nondegeneracy `0 < μ(S_k)` and `0 < μ(Ω \ S_k)` and
`a*_k ≠ b*_k`, `u* ∈ limitingSolutions φ*` iff `u* ∈ 𝔸` and each channel `u*_k` equals `1_{S_k}`
or `1 - 1_{S_k}` in `BV(Ω)`. -/
theorem mem_limitingSolutions_binaryFeatureTuple_iff (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k)) (hS_sub : ∀ k, S k ⊆ (Ω : Set E))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    {aStar bStar : Fin K → ℝ} (hab : ∀ k, aStar k ≠ bStar k)
    (hS_pos : ∀ k, 0 < μ (S k) ∧ 0 < μ ((Ω : Set E) \ S k)) {uStar : Fin K → BV μ Ω} :
    uStar ∈ limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar) ↔
      uStar ∈ admissibleSet μ Ω K ∧ ∀ k, uStar k = indicatorBV hΩ (hS_meas k) (hS_per k) ∨
        uStar k = constBV μ Ω hΩ 1 - indicatorBV hΩ (hS_meas k) (hS_per k) := by
  refine ⟨fun hu ↦ ?_, fun ⟨hu_adm, hu_bin⟩ ↦ (mem_limitingSolutions_of_admissible_binary hΩ
    hS_meas hS_sub hS_disj hS_per hab hu_adm hu_bin).1⟩
  obtain ⟨hu_adm, hu_cf⟩ := dataFidelity_eq_zero_of_mem_dataFittingMinimizers_binary hΩ
    hS_meas hS_disj hS_per aStar bStar hu.1
  exact ⟨hu_adm, fun k ↦ eq_indicatorBV_or_compl_of_channelFidelity_eq_zero hΩ (hS_meas k)
    (hS_sub k) (hS_per k) (hab k) (ae_nonneg_and_le_one_of_mem_admissibleSet hu_adm k)
    (hu_cf k) (hS_pos k).1 (hS_pos k).2⟩
end ExactSolutions

/-! ### 4. Convergence of Regularized Minimizers (`Theorem 2.8`) -/

section ConvergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem argmin_energy_and_tv_le (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    (aStar bStar : Fin K → ℝ) {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)} {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 ≤ lam) (herr : ‖binaryFeatureTuple μ Ω hS_meas aStar bStar - φ‖ ≤ d)
    {u : Fin K → BV μ Ω} (hu_min : u ∈ argminENNReal (reducedEnergy φ lam)) :
    let uRef : Fin K → BV μ Ω := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
    (∀ a b, (a, b) ∈ argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) →
      lam * tvRegularizer u + dataFidelity φ u a b ≤
        lam * tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * d ^ 2) ∧
      (0 < lam →
        tvRegularizer u ≤ tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * (d ^ 2 / lam)) := by
  intro uRef; let φStar := binaryFeatureTuple μ Ω hS_meas aStar bStar
  have hu_adm := argmin_reducedEnergy_subset_admissibleSet φ lam hu_min
  have huRef_adm := indicatorTuple_mem_admissibleSet hΩ hS_meas hS_disj hS_per
  have huRef_df : dataFidelity φ uRef aStar bStar ≤ (K : ℝ) * (μ Ω).toReal * d ^ 2 := by
    rw [dataFidelity_def]
    refine (Finset.sum_le_sum (g := fun _ : Fin K ↦ (μ Ω).toReal * d ^ 2) fun k _ ↦ ?_).trans_eq
      (by simp [mul_assoc])
    rw [channelFidelity_def]
    have hae : ∀ᵐ x ∂μ.restrict Ω,
        ((aStar k - (φ k : E → ℝ) x) ^ 2 * (uRef k : E → ℝ) x +
          (bStar k - (φ k : E → ℝ) x) ^ 2 * (1 - (uRef k : E → ℝ) x)) ≤ d ^ 2 := by
      have hk_norm : ‖φStar k - φ k‖ ≤ d := by
        simpa only [Pi.sub_apply] using (norm_le_pi_norm (φStar - φ) k).trans herr
      filter_upwards [coeFn_indicatorBV hΩ (hS_meas k) (hS_per k),
        coeFn_binaryChannelLp μ Ω (hS_meas k) (aStar k) (bStar k),
        Lp.coeFn_sub (φStar k) (φ k), ae_abs_le_norm_lp_top (φStar k - φ k),
        ae_restrict_mem Ω.isOpen.measurableSet] with x hu hφStar hsub habs hxΩ
      dsimp only [uRef] at hu ⊢; rw [hu]
      have hsq : ((φStar k : E → ℝ) x - (φ k : E → ℝ) x) ^ 2 ≤ d ^ 2 := by
        rw [hsub, Pi.sub_apply] at habs
        nlinarith [habs.trans hk_norm, abs_nonneg ((φStar k : E → ℝ) x - (φ k : E → ℝ) x),
          sq_abs ((φStar k : E → ℝ) x - (φ k : E → ℝ) x)]
      by_cases hxS : x ∈ S k
      · simp only [indicator_of_mem hxS, Pi.one_apply, mul_one, sub_self, mul_zero, add_zero]
        simpa only [φStar, binaryFeatureTuple_apply, hφStar, binaryChannelFn_of_mem hxS] using hsq
      · have hxSc : x ∈ (Ω : Set E) \ S k := ⟨hxΩ, hxS⟩
        simp only [indicator_of_notMem hxS, mul_zero, sub_zero, mul_one, zero_add]
        simpa only [φStar, binaryFeatureTuple_apply, hφStar,
          binaryChannelFn_of_mem_sdiff hxSc] using hsq
    exact (integral_mono_ae
      (integrableOn_channelFidelity_integrand hΩ (φ k) (uRef k) (aStar k) (bStar k)).integrable
      (integrableOn_const (C := d ^ 2) (hs := hΩ.measure_lt_top.ne)).integrable
      hae).trans_eq (by simp [Measure.real_def, smul_eq_mul])
  have hmain : ∀ a b,
      (a, b) ∈ argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) →
      lam * tvRegularizer u + dataFidelity φ u a b ≤
        lam * tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * d ^ 2 := fun a b hab_opt ↦ by
    have hlhs : reducedEnergy φ lam u =
        ENNReal.ofReal (lam * tvRegularizer u + dataFidelity φ u a b) := by
      rw [reducedEnergy_eq_segmentationEnergy_of_mem_argmin_dataFidelity φ lam hu_adm hab_opt,
        segmentationEnergy_of_mem φ hlam hu_adm]
    have hrhs : reducedEnergy φ lam uRef ≤
        ENNReal.ofReal (lam * tvRegularizer uRef + dataFidelity φ uRef aStar bStar) := by
      rw [← segmentationEnergy_of_mem φ hlam huRef_adm]
      exact reducedEnergy_le_segmentationEnergy φ lam uRef aStar bStar
    have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg hlam (tvRegularizer_nonneg _))
      (dataFidelity_nonneg_of_mem_admissibleSet φ huRef_adm aStar bStar))).mp
      (hlhs.symm.trans_le (((mem_argminENNReal_iff.mp hu_min).2 uRef).trans hrhs))
    linarith
  refine ⟨hmain, fun hpos ↦ ?_⟩
  let p := boundedOptimalConstants φ u
  have hp : p ∈ argminReal (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u q.1 q.2) := by
    rw [argmin_dataFidelity_eq_optimalConstantsSet hΩ φ hu_adm]
    exact boundedOptimalConstants_mem φ u
  rw [← mul_le_mul_iff_right₀ hpos]
  have hmul : lam * (tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * (d ^ 2 / lam)) =
      lam * tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * d ^ 2 := by field_simp [hpos.ne']
  linarith [hmain p.1 p.2 hp, dataFidelity_nonneg_of_mem_admissibleSet φ hu_adm p.1 p.2]

/-- Vanishing data fidelity along regularized minimizers: `𝒟_{φ_n}(u_n, a_n, b_n) → 0` when
`‖φ* - φ_n‖ ≤ δ_n → 0` and `0 < λ_n → 0`. -/
theorem tendsto_dataFidelity_zero_of_argmin (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    (aStar bStar : Fin K → ℝ) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ_err : ∀ n, ‖binaryFeatureTuple μ Ω hS_meas aStar bStar - φ_seq n‖ ≤ δ n)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0))
    {u_seq : ℕ → Fin K → BV μ Ω}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) (lam n)))
    {a_seq b_seq : ℕ → Fin K → ℝ} (hab_opt : ∀ n, (a_seq n, b_seq n) ∈ argminReal
      (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity (φ_seq n) (u_seq n) p.1 p.2)) :
    Tendsto (fun n ↦ dataFidelity (φ_seq n) (u_seq n) (a_seq n) (b_seq n)) atTop (𝓝 0) := by
  let uRef : Fin K → BV μ Ω := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
  have hrhs : Tendsto (fun n ↦ lam n * tvRegularizer uRef +
      (K : ℝ) * (μ Ω).toReal * (δ n) ^ 2) atTop (𝓝 0) := by
    simpa using (hlam_lim.mul_const (tvRegularizer uRef)).add
      ((hδ_lim.pow 2).const_mul ((K : ℝ) * (μ Ω).toReal))
  refine squeeze_zero (fun n ↦ dataFidelity_nonneg_of_mem_admissibleSet (φ_seq n)
      (argmin_reducedEnergy_subset_admissibleSet (φ_seq n) (lam n) (hu_min n)) _ _)
    (fun n ↦ ?_) hrhs
  linarith [(argmin_energy_and_tv_le hΩ hS_meas hS_disj hS_per aStar bStar (hδ_pos n).le
    (hlam_pos n).le (hφ_err n) (hu_min n)).1 _ _ (hab_opt n),
    mul_nonneg (hlam_pos n).le (tvRegularizer_nonneg (u_seq n))]

/-- Asymptotic total variation bound: `limsup_{n → ∞} 𝒬(u_n) ≤ 𝒬((1_{S_k})_k)` for regularized
minimizers `u_n ∈ argmin ℛ_{φ_n, λ_n}` when `‖φ* - φ_n‖ ≤ δ_n` and `δ_n² / λ_n → 0`. -/
theorem limsup_tvRegularizer_le_of_argmin (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    (aStar bStar : Fin K → ℝ) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ_err : ∀ n, ‖binaryFeatureTuple μ Ω hS_meas aStar bStar - φ_seq n‖ ≤ δ n)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n)
    (hratio : Tendsto (fun n ↦ (δ n) ^ 2 / lam n) atTop (𝓝 0)) {u_seq : ℕ → Fin K → BV μ Ω}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) (lam n))) :
    limsup (fun n ↦ tvRegularizer (u_seq n)) atTop ≤
      tvRegularizer (fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)) := by
  let uRef : Fin K → BV μ Ω := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
  let upper : ℕ → ℝ := fun n ↦ tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * ((δ n) ^ 2 / lam n)
  have hupper_lim : Tendsto upper atTop (𝓝 (tvRegularizer uRef)) := by
    simpa [upper] using (tendsto_const_nhds (x := tvRegularizer uRef)).add
      (hratio.const_mul ((K : ℝ) * (μ Ω).toReal))
  refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦
      tvRegularizer_nonneg (u_seq n))) hupper_lim.isBoundedUnder_le).trans_eq hupper_lim.limsup_eq
  exact (argmin_energy_and_tv_le hΩ hS_meas hS_disj hS_per aStar bStar (hδ_pos n).le
    (hlam_pos n).le (hφ_err n) (hu_min n)).2 (hlam_pos n)

/-- Convergence of regularized minimizers on a bounded open domain `Ω` as noise `δ_n → 0` and
regularization `λ_n → 0` satisfy `δ_n² / λ_n → 0`: `u_n ∈ argmin ℛ_{φ_n, λ_n}` admits an
`L¹(Ω)^K`-convergent subsequence, and every `L¹(Ω)^K`-convergent subsequence converges to an
element `u* ∈ limitingSolutions φ*` with `𝒬(u_{τ(n)}) → 𝒬(u*)`. -/
theorem convergence_reducedEnergy (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {S : Fin K → Set E} (hS_meas : ∀ k, MeasurableSet (S k)) (hS_sub : ∀ k, S k ⊆ (Ω : Set E))
    (hS_disj : Pairwise (Disjoint on S)) (hS_per : ∀ k, perimeter μ Ω (S k) < ∞)
    {aStar bStar : Fin K → ℝ} (hab : ∀ k, aStar k ≠ bStar k) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    (hφ_err : ∀ n, ‖binaryFeatureTuple μ Ω hS_meas aStar bStar - φ_seq n‖ ≤ δ n)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hratio : Tendsto (fun n ↦ (δ n) ^ 2 / lam n) atTop (𝓝 0)) {u_seq : ℕ → Fin K → BV μ Ω}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) (lam n))) :
    (∃ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω),
        StrictMono τ ∧ Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0)) ∧
      ∀ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω), StrictMono τ →
        Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0) →
        u_lim ∈ limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar) ∧
          Tendsto (fun n ↦ tvRegularizer (u_seq (τ n))) atTop (𝓝 (tvRegularizer u_lim)) := by
  let φStar := binaryFeatureTuple μ Ω hS_meas aStar bStar
  let uRef : Fin K → BV μ Ω := fun k ↦ indicatorBV hΩ (hS_meas k) (hS_per k)
  have huRef_sol := indicatorTuple_mem_limitingSolutions hΩ hS_meas hS_sub hS_disj hS_per hab
  have hu_adm := fun n ↦ argmin_reducedEnergy_subset_admissibleSet (φ_seq n) (lam n) (hu_min n)
  let p_seq : ℕ → (Fin K → ℝ) × (Fin K → ℝ) := fun n ↦ boundedOptimalConstants (φ_seq n) (u_seq n)
  have hp_opt : ∀ n, p_seq n ∈ argminReal
      (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity (φ_seq n) (u_seq n) q.1 q.2) := fun n ↦ by
    rw [argmin_dataFidelity_eq_optimalConstantsSet hΩ (φ_seq n) (hu_adm n)]
    exact boundedOptimalConstants_mem (φ_seq n) (u_seq n)
  have hdf_lim := tendsto_dataFidelity_zero_of_argmin hΩ hS_meas hS_disj hS_per aStar bStar
    hδ_pos hδ_lim hφ_err hlam_pos hlam_lim hu_min hp_opt
  let upper : ℕ → ℝ := fun n ↦ tvRegularizer uRef + (K : ℝ) * (μ Ω).toReal * ((δ n) ^ 2 / lam n)
  have htv_le_upper := fun n ↦ (argmin_energy_and_tv_le hΩ hS_meas hS_disj hS_per
    aStar bStar (hδ_pos n).le (hlam_pos n).le (hφ_err n) (hu_min n)).2 (hlam_pos n)
  have hupper_lim : Tendsto upper atTop (𝓝 (tvRegularizer uRef)) := by
    simpa [upper] using (tendsto_const_nhds (x := tvRegularizer uRef)).add
      (hratio.const_mul ((K : ℝ) * (μ Ω).toReal))
  obtain ⟨C₀, hC₀⟩ := hupper_lim.bddAbove_range
  refine ⟨rellich_compactness_of_nonneg hΩ (le_max_left 0 C₀) fun n ↦ ?_, fun τ u_lim hτ hL1 ↦ ?_⟩
  · rw [admissibleIndicator_of_mem (hu_adm n), zero_add]
    exact ENNReal.ofReal_le_ofReal
      ((htv_le_upper n).trans ((hC₀ ⟨n, rfl⟩).trans (le_max_right _ _)))
  have hu_lim_adm := mem_admissibleSet_of_tendsto_L1 (fun n ↦ hu_adm (τ n)) hL1
  obtain ⟨σ₁, hσ₁, hae_u⟩ := exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm hL1
  obtain ⟨D₀, hD₀⟩ := hδ_lim.bddAbove_range
  let R : ℝ := ‖φStar‖ + max 0 D₀
  have hp_mem : ∀ n, p_seq n ∈ Metric.closedBall (0 : (Fin K → ℝ) × (Fin K → ℝ)) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hφn : ∀ k, ‖φ_seq n k‖ ≤ R := fun k ↦ by
      have hsub := norm_sub_norm_le (φ_seq n k) (φStar k); rw [norm_sub_rev] at hsub
      have h3 : ‖φStar k - φ_seq n k‖ ≤ δ n := by
        simpa only [Pi.sub_apply] using (norm_le_pi_norm (φStar - φ_seq n) k).trans (hφ_err n)
      dsimp only [R]; linarith [norm_le_pi_norm φStar k, hD₀ ⟨n, rfl⟩, le_max_right 0 D₀]
    have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) (le_max_left 0 D₀)
    refine max_le ((pi_norm_le_iff_of_nonneg hR_nn).mpr fun k ↦ ?_)
      ((pi_norm_le_iff_of_nonneg hR_nn).mpr fun k ↦ ?_) <;> rw [Real.norm_eq_abs]
    · exact (abs_boundedOptimalConstants_le hΩ (φ_seq n) k).1.trans (hφn k)
    · exact (abs_boundedOptimalConstants_le hΩ (φ_seq n) k).2.trans (hφn k)
  obtain ⟨p_lim, _, σ₂, hσ₂, hp_lim⟩ :=
    (isCompact_closedBall (0 : (Fin K → ℝ) × (Fin K → ℝ)) R).tendsto_subseq
      fun m ↦ hp_mem (τ (σ₁ m))
  let ρ : ℕ → ℕ := fun r ↦ τ (σ₁ (σ₂ r))
  have hρ_mono : StrictMono ρ := hτ.comp (hσ₁.comp hσ₂)
  have hu_lim_df : dataFidelity φStar u_lim p_lim.1 p_lim.2 = 0 := by
    rw [dataFidelity_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hae_φ : ∀ᵐ x ∂μ.restrict Ω,
        Tendsto (fun r ↦ (φ_seq (ρ r) k : E → ℝ) x) atTop (𝓝 ((φStar k : E → ℝ) x)) := by
      have hae_bd : ∀ᵐ x ∂μ.restrict Ω, ∀ r,
          |(φStar k : E → ℝ) x - (φ_seq (ρ r) k : E → ℝ) x| ≤ δ (ρ r) := by
        rw [eventually_countable_forall]; intro r
        filter_upwards [Lp.coeFn_sub (φStar k) (φ_seq (ρ r) k),
          ae_abs_le_norm_lp_top (φStar k - φ_seq (ρ r) k)] with x hsub habs
        have hk_err : ‖φStar k - φ_seq (ρ r) k‖ ≤ δ (ρ r) := by
          simpa only [Pi.sub_apply] using
            (norm_le_pi_norm (φStar - φ_seq (ρ r)) k).trans (hφ_err (ρ r))
        rw [hsub, Pi.sub_apply] at habs; exact habs.trans hk_err
      exact hae_bd.mono fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
        (fun _ ↦ norm_nonneg _) (fun r ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hx r)
        (hδ_lim.comp hρ_mono.tendsto_atTop))
    let g_seq : ℕ → E → ℝ := fun r x ↦
      ((p_seq (ρ r)).1 k - (φ_seq (ρ r) k : E → ℝ) x) ^ 2 * (u_seq (ρ r) k : E → ℝ) x +
        ((p_seq (ρ r)).2 k - (φ_seq (ρ r) k : E → ℝ) x) ^ 2 * (1 - (u_seq (ρ r) k : E → ℝ) x)
    let g_lim : E → ℝ := fun x ↦ (p_lim.1 k - (φStar k : E → ℝ) x) ^ 2 * (u_lim k : E → ℝ) x +
      (p_lim.2 k - (φStar k : E → ℝ) x) ^ 2 * (1 - (u_lim k : E → ℝ) x)
    have hg_seq_int : ∀ r, Integrable (g_seq r) (μ.restrict Ω) := fun r ↦
      (integrableOn_channelFidelity_integrand hΩ (φ_seq (ρ r) k) (u_seq (ρ r) k)
        ((p_seq (ρ r)).1 k) ((p_seq (ρ r)).2 k)).integrable
    have hg_seq_nn : ∀ r, 0 ≤ᵐ[μ.restrict Ω] g_seq r := fun r ↦
      (ae_nonneg_and_le_one_of_mem_admissibleSet (hu_adm (ρ r)) k).mono fun _ hx ↦ add_nonneg
        (mul_nonneg (sq_nonneg _) hx.1) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
    have hw_lim := ae_nonneg_and_le_one_of_mem_admissibleSet hu_lim_adm k
    have hg_lim_nn : 0 ≤ᵐ[μ.restrict Ω] g_lim := hw_lim.mono fun _ hx ↦ add_nonneg
      (mul_nonneg (sq_nonneg _) hx.1) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
    have ha_lim := (((continuous_apply k).comp continuous_fst).tendsto p_lim).comp hp_lim
    have hb_lim := (((continuous_apply k).comp continuous_snd).tendsto p_lim).comp hp_lim
    have hpt : ∀ᵐ x ∂μ.restrict Ω,
        Tendsto (fun r ↦ ENNReal.ofReal (g_seq r x)) atTop (𝓝 (ENNReal.ofReal (g_lim x))) := by
      filter_upwards [hae_u, hae_φ] with x hxu hxφ
      have hu_r := (hxu k).comp hσ₂.tendsto_atTop
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((ha_lim.sub hxφ).pow 2).mul hu_r).add
          (((hb_lim.sub hxφ).pow 2).mul (tendsto_const_nhds.sub hu_r)))
    have hdf_enn : Tendsto (fun r ↦ ENNReal.ofReal (dataFidelity (φ_seq (ρ r)) (u_seq (ρ r))
        (p_seq (ρ r)).1 (p_seq (ρ r)).2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hdf_lim.comp hρ_mono.tendsto_atTop)
    have hcf_enn : Tendsto (fun r ↦ ∫⁻ x, ENNReal.ofReal (g_seq r x) ∂μ.restrict Ω)
        atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdf_enn
      (fun _ ↦ zero_le) fun r ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_seq_int r) (hg_seq_nn r),
        ← channelFidelity_def, dataFidelity_def]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (fun j _ ↦ channelFidelity_nonneg_of_ae (φ := (φ_seq (ρ r) j : E → ℝ))
          ((p_seq (ρ r)).1 j) ((p_seq (ρ r)).2 j)
          (ae_nonneg_and_le_one_of_mem_admissibleSet (hu_adm (ρ r)) j)) (Finset.mem_univ k))
    have hfatou : ENNReal.ofReal (channelFidelity μ Ω (φStar k) (u_lim k)
        (p_lim.1 k) (p_lim.2 k)) ≤ 0 := by
      rw [channelFidelity_def, ofReal_integral_eq_lintegral_ofReal
        (integrableOn_channelFidelity_integrand hΩ (φStar k) (u_lim k) _ _).integrable hg_lim_nn,
        lintegral_congr_ae (hpt.mono fun _ hx ↦ hx.liminf_eq.symm)]
      exact (lintegral_liminf_le' fun r ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hg_seq_int r).aestronglyMeasurable.aemeasurable).trans_eq
        (by simpa only [Function.comp_def] using hcf_enn.liminf_eq)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hfatou))
      (channelFidelity_nonneg_of_ae _ _ hw_lim)
  have hu_lim_fit : u_lim ∈ dataFittingMinimizers φStar :=
    mem_dataFittingMinimizers_of_zero <| nonpos_iff_eq_zero.mp <| by
      rw [zeroRegObjective_of_mem φStar hu_lim_adm]
      exact (iInf_le _ p_lim).trans_eq (ENNReal.ofReal_eq_zero.mpr hu_lim_df.le)
  have hupper_sub := hupper_lim.comp hτ.tendsto_atTop
  have htv_eq : tvRegularizer u_lim = tvRegularizer uRef :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_order.mp hupper_sub).2 _ (lt_add_of_pos_right _ hε))
      exact tvRegularizer_le_of_tendsto_L1 (hL1.comp (tendsto_add_atTop_nat N)) fun m ↦
        (htv_le_upper (τ (m + N))).trans (hN (m + N) (Nat.le_add_left N m)).le)
      ((mem_limitingSolutions_iff.mp huRef_sol).2 u_lim hu_lim_fit)
  refine ⟨⟨hu_lim_fit, fun v hv ↦ htv_eq.trans_le
    ((mem_limitingSolutions_iff.mp huRef_sol).2 v hv)⟩, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦
      ((tendsto_order.mp hupper_sub).2 b (htv_eq ▸ hb)).mono fun n hn ↦
        (htv_le_upper (τ n)).trans_lt hn⟩⟩
  by_contra hnot
  obtain ⟨κ, hκ, hκ_le⟩ := extraction_of_frequently_atTop
    (by simpa only [not_eventually, not_lt] using hnot :
      ∃ᶠ n in atTop, tvRegularizer (u_seq (τ n)) ≤ a)
  exact not_le_of_gt ha (tvRegularizer_le_of_tendsto_L1 (hL1.comp hκ.tendsto_atTop) hκ_le)

/-- Convergence of regularized minimizers `u_n ∈ argmin ℛ_{φ_n, λ_n}` as `δ_n → 0`, `λ_n → 0`,
and `δ_n² / λ_n → 0`, specialized to a bounded planar Lipschitz domain `D ⊆ ℝ²`. -/
theorem convergence_reducedEnergy_planar {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hLip : D.IsLipschitzDomain ℝ) (hD : Bornology.IsBounded D)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure] {K : ℕ}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin 2))} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_sub : ∀ k, S k ⊆ (planarLipschitzOpens D hLip : Set (EuclideanSpace ℝ (Fin 2))))
    (hS_disj : Pairwise (Disjoint on S))
    (hS_per : ∀ k, perimeter μ (planarLipschitzOpens D hLip) (S k) < ∞)
    {aStar bStar : Fin K → ℝ} (hab : ∀ k, aStar k ≠ bStar k) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    {φ_seq : ℕ → Fin K → Lp ℝ ∞ (μ.restrict (planarLipschitzOpens D hLip))}
    (hφ_err : ∀ n,
      ‖binaryFeatureTuple μ (planarLipschitzOpens D hLip) hS_meas aStar bStar - φ_seq n‖ ≤ δ n)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hratio : Tendsto (fun n ↦ (δ n) ^ 2 / lam n) atTop (𝓝 0))
    {u_seq : ℕ → Fin K → BV μ (planarLipschitzOpens D hLip)}
    (hu_min : ∀ n, u_seq n ∈ argminENNReal (reducedEnergy (φ_seq n) (lam n))) :
    let Ω := planarLipschitzOpens D hLip
    (∃ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω),
        StrictMono τ ∧ Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0)) ∧
      ∀ (τ : ℕ → ℕ) (u_lim : Fin K → BV μ Ω), StrictMono τ →
        Tendsto (fun n ↦ bvTupleL1Norm (u_seq (τ n) - u_lim)) atTop (𝓝 0) →
        u_lim ∈ limitingSolutions (binaryFeatureTuple μ Ω hS_meas aStar bStar) ∧
          Tendsto (fun n ↦ tvRegularizer (u_seq (τ n))) atTop (𝓝 (tvRegularizer u_lim)) :=
  convergence_reducedEnergy (by simpa only [coe_planarLipschitzOpens] using hD)
    hS_meas hS_sub hS_disj hS_per hab hδ_pos hδ_lim hφ_err hlam_pos hlam_lim hratio hu_min
end ConvergenceTheorem

/-! ### 5. Counterexamples to Literal Lemma 2.7 & Non-Vacuity on `(0, 1)² ⊂ ℝ²` -/

section UnitSquareCounterexamples
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def mkVec2 (x y : ℝ) : E2 := WithLp.toLp 2 fun i ↦ if i = 0 then x else y
@[simp] private theorem mkVec2_zero (x y : ℝ) : mkVec2 x y 0 = x := by rfl
@[simp] private theorem mkVec2_one (x y : ℝ) : mkVec2 x y 1 = y := by rfl
private theorem norm_sq_vec2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  change v 0 * v 0 + v 1 * v 1 = (v 0) ^ 2 + (v 1) ^ 2; ring
private def vec2ProdEquiv : E2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun v := WithLp.toLp 2 (v 0, v 1)
  invFun p := mkVec2 p.fst p.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | n + 2 => omega
  right_inv _ := rfl
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_vec2, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change v 0 * v 0 + v 1 * v 1 = (v 0) ^ 2 + (v 1) ^ 2; ring

/-- The open unit square `(0, 1)²` in `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := (EuclideanSpace.proj (𝕜 := ℝ) 0) ⁻¹' Ioo 0 1 ∩
    (EuclideanSpace.proj (𝕜 := ℝ) 1) ⁻¹' Ioo 0 1
  is_open' := (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
theorem mem_unitSquareOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
  change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ _; tauto
theorem isBounded_unitSquareOpens :
    Bornology.IsBounded (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitSquareOpens_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by rw [norm_sq_vec2]; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  nlinarith [norm_nonneg x]
/-- `(0, 1)² ⊂ ℝ²` is a planar Lipschitz domain, matching the standing domain hypothesis. -/
theorem isLipschitzDomain_unitSquareOpens :
    (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ :=
  Convex.isLipschitzDomain_of_affineIsometryEquiv
    (((convex_Ioo 0 1).linear_preimage (EuclideanSpace.projₗ 0)).inter
      ((convex_Ioo 0 1).linear_preimage (EuclideanSpace.projₗ 1)))
    unitSquareOpens.isOpen vec2ProdEquiv.toAffineIsometryEquiv

/-- Disjoint open disks `B((1/4, 1/2), 1/8)` and `B((3/4, 1/2), 1/8)` inside `(0, 1)²`. -/
def twoDiskRegions : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![Metric.ball (mkVec2 (1 / 4) (1 / 2)) (1 / 8), Metric.ball (mkVec2 (3 / 4) (1 / 2)) (1 / 8)]
private def midUnitDisk : Set E2 := Metric.ball (mkVec2 (1 / 2) (1 / 2)) (1 / 8)
private theorem mem_ball_coord_lt {cx cy r : ℝ} {x : E2} (hx : x ∈ Metric.ball (mkVec2 cx cy) r) :
    |x 0 - cx| < r ∧ |x 1 - cy| < r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx; have hr : 0 ≤ r := (norm_nonneg _).trans hx.le
  have hsq : (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2 < r ^ 2 := by
    simpa [norm_sq_vec2] using pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  exact ⟨by nlinarith [sq_nonneg (x 1 - cy), sq_abs (x 0 - cx), abs_nonneg (x 0 - cx)],
    by nlinarith [sq_nonneg (x 0 - cx), sq_abs (x 1 - cy), abs_nonneg (x 1 - cy)]⟩

theorem measurableSet_twoDiskRegions (k : Fin 2) : MeasurableSet (twoDiskRegions k) := by
  fin_cases k <;> exact Metric.isOpen_ball.measurableSet
theorem perimeter_twoDiskRegions_lt_top (k : Fin 2) :
    perimeter volume unitSquareOpens (twoDiskRegions k) < ∞ := by
  fin_cases k <;> exact (perimeter_mono le_top).trans_lt (by
    dsimp [twoDiskRegions]; rw [perimeter_ball_eq_ofReal_div_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Metric.isBounded_ball : Bornology.IsBounded _).measure_lt_top)
private theorem twoDiskRegions_subset (k : Fin 2) :
    twoDiskRegions k ⊆ (unitSquareOpens : Set E2) := by
  intro x hx; rw [mem_unitSquareOpens_iff]
  fin_cases k <;> { obtain ⟨h0, h1⟩ := mem_ball_coord_lt hx; rw [abs_lt] at h0 h1
                    exact ⟨by linarith, by linarith, by linarith, by linarith⟩ }
private theorem pairwise_disjoint_twoDisks :
    Pairwise (Disjoint on twoDiskRegions) := fun i j hij ↦ by
  have hd : Disjoint (twoDiskRegions 0) (twoDiskRegions 1) := Set.disjoint_left.mpr fun _ hl hr ↦ by
    linarith [(abs_lt.mp (mem_ball_coord_lt hl).1).2, (abs_lt.mp (mem_ball_coord_lt hr).1).1]
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact hd | exact hd.symm
private theorem midUnitDisk_subset_sdiff : midUnitDisk ⊆
    (unitSquareOpens : Set E2) \ (twoDiskRegions 0 ∪ twoDiskRegions 1) := fun _ hx ↦ by
  obtain ⟨hm0, hm1⟩ := mem_ball_coord_lt hx; rw [abs_lt] at hm0 hm1
  refine ⟨mem_unitSquareOpens_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rintro (hl | hr)
  · linarith [(abs_lt.mp (mem_ball_coord_lt hl).1).2]
  · linarith [(abs_lt.mp (mem_ball_coord_lt hr).1).1]
private theorem volume_twoDiskRegions_pos (k : Fin 2) :
    0 < volume (twoDiskRegions k) ∧ 0 < volume ((unitSquareOpens : Set E2) \ twoDiskRegions k) := by
  have hmid : 0 < volume midUnitDisk := Metric.measure_ball_pos volume _ (by norm_num)
  fin_cases k
  · exact ⟨Metric.measure_ball_pos volume _ (by norm_num), hmid.trans_le (measure_mono
      (midUnitDisk_subset_sdiff.trans (sdiff_subset_sdiff_right subset_union_left)))⟩
  · exact ⟨Metric.measure_ball_pos volume _ (by norm_num), hmid.trans_le (measure_mono
      (midUnitDisk_subset_sdiff.trans (sdiff_subset_sdiff_right subset_union_right)))⟩

/-- Counterexample showing the admissibility requirement cannot be omitted from the binary
characterization of limiting solutions: on `Ω = (0, 1)²` (`K = 2`) with disjoint disks `S₀, S₁`,
the complementary pair `(1_{Ω \ S₀}, 1_{Ω \ S₁})` fails `admissibleSet` and hence fails
`limitingSolutions`. -/
theorem not_mem_limitingSolutions_compl_pair_unitSquare :
    let hB := isBounded_unitSquareOpens
    let ind : Fin 2 → BV volume unitSquareOpens := fun k ↦
      indicatorBV hB (measurableSet_twoDiskRegions k) (perimeter_twoDiskRegions_lt_top k)
    let uCompl : Fin 2 → BV volume unitSquareOpens := fun k ↦
      constBV volume unitSquareOpens hB 1 - ind k
    (∀ k, uCompl k = ind k ∨ uCompl k = constBV volume unitSquareOpens hB 1 - ind k) ∧
      uCompl ∉ admissibleSet volume unitSquareOpens 2 ∧
      uCompl ∉ limitingSolutions (binaryFeatureTuple volume unitSquareOpens
        measurableSet_twoDiskRegions (fun _ ↦ 1) (fun _ ↦ 0)) := by
  intro hB ind uCompl
  have hmid_pos : 0 < volume midUnitDisk := Metric.measure_ball_pos volume _ (by norm_num)
  have hnot_adm : uCompl ∉ admissibleSet volume unitSquareOpens 2 := fun hadm ↦ by
    refine not_ae_restrict_false hmid_pos ?_
    rw [← Measure.restrict_restrict_of_subset (midUnitDisk_subset_sdiff.trans sdiff_subset)]
    filter_upwards [ae_restrict_of_ae (mem_admissibleSet_iff.mp hadm).2,
      ae_restrict_of_ae (coeFn_constBV_one_sub_indicatorBV (μ := volume) hB
        (measurableSet_twoDiskRegions 0) (perimeter_twoDiskRegions_lt_top 0)),
      ae_restrict_of_ae (coeFn_constBV_one_sub_indicatorBV (μ := volume) hB
        (measurableSet_twoDiskRegions 1) (perimeter_twoDiskRegions_lt_top 1)),
      ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet midUnitDisk)] with
      x hxsum hx0 hx1 hxmid
    have hd := midUnitDisk_subset_sdiff hxmid
    have hm0 : x ∈ (unitSquareOpens : Set E2) \ twoDiskRegions 0 := ⟨hd.1, fun h ↦ hd.2 (Or.inl h)⟩
    have hm1 : x ∈ (unitSquareOpens : Set E2) \ twoDiskRegions 1 := ⟨hd.1, fun h ↦ hd.2 (Or.inr h)⟩
    rw [Fin.sum_univ_two] at hxsum
    change (uCompl 0 : E2 → ℝ) x + (uCompl 1 : E2 → ℝ) x ≤ 1 at hxsum
    rw [hx0, hx1, indicator_of_mem hm0, indicator_of_mem hm1, Pi.one_apply] at hxsum; linarith
  exact ⟨fun _ ↦ Or.inr rfl, hnot_adm,
    fun h ↦ hnot_adm (limitingSolutions_subset_admissibleSet _ h)⟩

private theorem constBV_ne_of_ae {c d : ℝ} (hcd : c ≠ d) {v : BV volume unitSquareOpens}
    (hv : (v : E2 → ℝ) =ᵐ[volume.restrict unitSquareOpens] fun _ ↦ d) :
    constBV volume unitSquareOpens isBounded_unitSquareOpens c ≠ v := fun heq ↦ by
  refine not_ae_restrict_false ((volume_twoDiskRegions_pos 0).1.trans_le
    (measure_mono (twoDiskRegions_subset 0))) ?_
  have hae : (constBV volume unitSquareOpens isBounded_unitSquareOpens c : E2 → ℝ) =ᵐ[
      volume.restrict unitSquareOpens] v := by rw [heq]
  filter_upwards [hae, coeFn_constBV (μ := volume) isBounded_unitSquareOpens c, hv] with
    _ h1 h2 h3; exact hcd (h2.symm.trans (h1.trans h3))

/-- Counterexample showing nondegeneracy `0 < μ(S_k)` and `0 < μ(Ω \ S_k)` cannot be omitted from
necessity in the binary characterization: on `Ω = (0, 1)²` (`K = 1, S₀ = ∅`), the constant
function `u*₀ = 1 / 2` lies in `limitingSolutions` while differing from `0` and `1`. -/
theorem half_constBV_mem_limitingSolutions_empty_region :
    let hB := isBounded_unitSquareOpens
    let S : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ∅
    let hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦ MeasurableSet.empty
    let hS_per : ∀ k, perimeter volume unitSquareOpens (S k) < ∞ := fun _ ↦ by
      simp [S, perimeter_empty]
    let uHalf : Fin 1 → BV volume unitSquareOpens := fun _ ↦
      constBV volume unitSquareOpens hB (1 / 2)
    (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ ∧
      Bornology.IsBounded (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ k, S k ⊆ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) ∧ Pairwise (Disjoint on S) ∧
      uHalf ∈ limitingSolutions
        (binaryFeatureTuple volume unitSquareOpens hS_meas (fun _ ↦ 1) (fun _ ↦ 0)) ∧
      uHalf 0 ≠ indicatorBV hB (hS_meas 0) (hS_per 0) ∧
      uHalf 0 ≠ constBV volume unitSquareOpens hB 1 - indicatorBV hB (hS_meas 0) (hS_per 0) := by
  intro hB S hS_meas hS_per uHalf
  let μ₂ : Measure E2 := volume
  let φStar := binaryFeatureTuple μ₂ unitSquareOpens hS_meas (fun _ ↦ 1) (fun _ ↦ 0)
  have hu_adm : uHalf ∈ admissibleSet μ₂ unitSquareOpens 1 := by
    rw [mem_admissibleSet_iff]; refine ⟨fun _ ↦ constBV_nonneg hB (by norm_num), ?_⟩
    filter_upwards [coeFn_constBV (μ := μ₂) hB (1 / 2)] with x hx
    rw [Fin.sum_univ_one]
    change (constBV μ₂ unitSquareOpens hB (1 / 2) : E2 → ℝ) x ≤ 1; rw [hx]; norm_num
  have hdf0 : dataFidelity φStar uHalf (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    rw [dataFidelity_def, Fin.sum_univ_one, channelFidelity_def]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [coeFn_binaryChannelLp μ₂ unitSquareOpens (hS_meas 0) 1 0,
      ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hφ hxΩ
    dsimp only [φStar, S] at hφ ⊢; rw [binaryFeatureTuple_apply, hφ,
      binaryChannelFn_of_mem_sdiff (⟨hxΩ, notMem_empty x⟩ : x ∈ (unitSquareOpens : Set E2) \ ∅)]
    ring
  have hobj0 : zeroRegObjective φStar uHalf = 0 := nonpos_iff_eq_zero.mp <| by
    rw [zeroRegObjective_of_mem φStar hu_adm]
    exact (iInf_le _ (fun _ ↦ 0, fun _ ↦ 0)).trans_eq (ENNReal.ofReal_eq_zero.mpr hdf0.le)
  have htv0 : tvRegularizer uHalf = 0 := by rw [tvRegularizer_def, Fin.sum_univ_one]; simp [uHalf]
  have hne0 := constBV_ne_of_ae (c := 1 / 2) (d := 0) (by norm_num)
    ((coeFn_indicatorBV hB (hS_meas 0) (hS_per 0)).trans (by simp [S]))
  have hne1 := constBV_ne_of_ae (c := 1 / 2) (d := 1) (by norm_num)
    ((coeFn_constBV_one_sub_indicatorBV hB (hS_meas 0) (hS_per 0)).trans
      ((ae_restrict_mem unitSquareOpens.isOpen.measurableSet).mono fun x hxΩ ↦ by
        have hxSc : x ∈ (unitSquareOpens : Set E2) \ S 0 := ⟨hxΩ, notMem_empty x⟩
        simp [indicator_of_mem hxSc]))
  exact ⟨isLipschitzDomain_unitSquareOpens, hB, fun _ ↦ empty_subset _,
    fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _)),
    ⟨mem_dataFittingMinimizers_of_zero hobj0, fun v _ ↦ htv0.trans_le (tvRegularizer_nonneg v)⟩,
    hne0, hne1⟩

/-- Joint intended-domain non-vacuity check on `Ω = (0, 1)² ⊂ ℝ²` (`K = 2`) with disjoint open
disks `twoDiskRegions`, prototype vectors `a* = ![1, 2]`, `b* = ![0, 1]`, and explicit noisy
sequences `δ_n = (n + 1)⁻²`, `λ_n = (n + 1)⁻¹`, `φ_n` jointly satisfying all continuous binary
convergence hypotheses. -/
theorem nonvacuity_binarySegmentation_unitSquare :
    let Ω₀ := unitSquareOpens
    ∃ (aStar bStar : Fin 2 → ℝ) (δ lam : ℕ → ℝ)
      (φ_seq : ℕ → Fin 2 → Lp ℝ ∞ ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω₀)),
      (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ ∧
        Bornology.IsBounded (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ k, twoDiskRegions k ⊆ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        Pairwise (Disjoint on twoDiskRegions) ∧
        (∀ k, 0 < volume (twoDiskRegions k) ∧
          0 < volume ((Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) \ twoDiskRegions k)) ∧
        (∀ k, perimeter volume Ω₀ (twoDiskRegions k) < ∞) ∧ (∀ k, aStar k ≠ bStar k) ∧
        ((fun k ↦ indicatorBV isBounded_unitSquareOpens (measurableSet_twoDiskRegions k)
          (perimeter_twoDiskRegions_lt_top k)) ∈ limitingSolutions (binaryFeatureTuple volume Ω₀
            measurableSet_twoDiskRegions aStar bStar)) ∧
        (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < lam n) ∧ Tendsto lam atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (δ n) ^ 2 / lam n) atTop (𝓝 0) ∧
        (∀ n, ‖binaryFeatureTuple volume Ω₀ measurableSet_twoDiskRegions
          aStar bStar - φ_seq n‖ ≤ δ n) := by
  intro Ω₀; let μ₂ : Measure E2 := volume
  let aStar : Fin 2 → ℝ := ![1, 2]; let bStar : Fin 2 → ℝ := ![0, 1]
  have hab : ∀ k, aStar k ≠ bStar k := fun k ↦ by fin_cases k <;> norm_num [aStar, bStar]
  let invSucc : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hinv_pos : ∀ n, 0 < invSucc n := fun n ↦ by dsimp [invSucc]; positivity
  have hinv_lim : Tendsto invSucc atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let δ : ℕ → ℝ := fun n ↦ (invSucc n) ^ 2
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ pow_pos (hinv_pos n) 2
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hinv_lim.pow 2
  have hratio : Tendsto (fun n ↦ (δ n) ^ 2 / invSucc n) atTop (𝓝 0) := by
    have heq : (fun n ↦ (δ n) ^ 2 / invSucc n) = fun n ↦ (invSucc n) ^ 3 :=
      funext fun n ↦ by dsimp [δ]; field_simp [(hinv_pos n).ne']
    rw [heq]; simpa using hinv_lim.pow 3
  let φStar := binaryFeatureTuple μ₂ Ω₀ measurableSet_twoDiskRegions aStar bStar
  let φ_seq : ℕ → Fin 2 → Lp ℝ ∞ (μ₂.restrict Ω₀) := fun n ↦ (1 - δ n / (‖φStar‖ + 1)) • φStar
  have hφ_err : ∀ n, ‖φStar - φ_seq n‖ ≤ δ n := fun n ↦ by
    have hsub : φStar - φ_seq n = (δ n / (‖φStar‖ + 1)) • φStar := by
      dsimp only [φ_seq]; rw [sub_smul, one_smul, sub_sub_cancel]
    have hpos : 0 < ‖φStar‖ + 1 := by positivity
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hδ_pos n) hpos), div_mul_eq_mul_div]
    exact (div_le_iff₀ hpos).mpr (by nlinarith [(hδ_pos n).le])
  exact ⟨aStar, bStar, δ, invSucc, φ_seq, isLipschitzDomain_unitSquareOpens,
    isBounded_unitSquareOpens, twoDiskRegions_subset, pairwise_disjoint_twoDisks,
    volume_twoDiskRegions_pos, perimeter_twoDiskRegions_lt_top, hab,
    indicatorTuple_mem_limitingSolutions isBounded_unitSquareOpens measurableSet_twoDiskRegions
      twoDiskRegions_subset pairwise_disjoint_twoDisks perimeter_twoDiskRegions_lt_top hab,
    hδ_pos, hδ_lim, hinv_pos, hinv_lim, hratio, hφ_err⟩
end UnitSquareCounterexamples
end Papers.arxiv_2202_04680
