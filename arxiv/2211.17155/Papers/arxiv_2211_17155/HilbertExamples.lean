module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import PaperLib.Geometry.Metric.PowerMetric
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Hilbert-Space Quadruple, Bochner Mean, Midpoint NPC, and Covariance Identities

This module formalizes the Hilbert-space specializations (Examples 1–3) from Ho Yun and
Byeong U. Park, *Exponential concentration for geometric-median-of-means in non-positive curvature
spaces* (`arXiv:2211.17155`), under standard Lean axioms.

## Main declarations

- `hilb_quadruple_eq`, `hilb_hasQuadrupleInequality`, `hilb_midpoint_identity`,
  `hilb_isMidpointNPCSpace`, `hilb_bochner_integrable`, `hilb_frechetObjective_eq`,
  `hilb_isGeneralFrechetMean_bochnerMean`, `hilb_variance_eq`,
  `hilb_hasVarianceInequality_bochnerMean`, `hilb_eq_bochnerMean_of_isGeneralFrechetMean`.
- `hilbCovariance`, `hilb_frechetSublevel_eq`, `hilb_centeredFunctional_eq`,
  `hilb_centeredDiff_eq`, `hilb_centeredDiff_l2_sq_eq`, `hilb_tsum_covariance_hilbertBasis`,
  `hilb_frechetVariance_eq_tsum_covariance`, `hilb_classVarianceProxySq_eq`,
  `hilb_classVarianceProxySq_eq_sphere`, `hilbCovBilin`, `hilbCovOp`,
  `hilb_classVarianceProxySq_eq_norm`, `hilb_classVarianceProxySq_eq_maxEigenvalue`.

## Source correspondence

In `Med-Mean-arXiv.tex`:
- `\label{hilb_example1}`: `hilb_quadruple_eq` through
  `hilb_eq_bochnerMean_of_isGeneralFrechetMean`.
- `\label{hilb_example2}`: `hilbCovariance` through `hilb_classVarianceProxySq_eq_maxEigenvalue`.
- `\label{hilb_example3}`: `hilb_midpoint_identity`, `hilb_isMidpointNPCSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### Hilbert-Space Quadruple, Bochner Mean, Variance, and Midpoint NPC Identities -/

section HilbertExamples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact four-point inner-product identity for squared distances in a real inner product
space. -/
theorem hilb_quadruple_eq (y z p q : H) :
    dist y p ^ 2 - dist y q ^ 2 - dist z p ^ 2 + dist z q ^ 2 = 2 * ⟪y - z, q - p⟫_ℝ := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

/-- Squared distance on any real inner product space satisfies `HasQuadrupleInequality` with
growth function `dist`. -/
theorem hilb_hasQuadrupleInequality :
    HasQuadrupleInequality (fun u v : H ↦ dist u v ^ 2) dist := by
  rw [hasQuadrupleInequality_iff]
  refine ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun y z p q ↦ ?_⟩
  rw [hilb_quadruple_eq]
  have hcs := real_inner_le_norm (y - z) (q - p)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q p] at hcs
  linarith

/-- Parallelogram midpoint identity in a real inner product space. -/
theorem hilb_midpoint_identity (x₀ x₁ z : H) :
    (1 / 2 : ℝ) * dist z x₀ ^ 2 + (1 / 2 : ℝ) * dist z x₁ ^ 2 -
        (1 / 4 : ℝ) * dist x₀ x₁ ^ 2 =
      dist z ((1 / 2 : ℝ) • (x₀ + x₁)) ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_smul_right, inner_add_right,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow, norm_add_sq_real]
  ring

/-- Every real inner product space satisfies `Metric.IsMidpointNPCSpace`. -/
theorem hilb_isMidpointNPCSpace : Metric.IsMidpointNPCSpace H :=
  Metric.isMidpointNPCSpace_iff.mpr fun x₀ x₁ ↦
    ⟨(1 / 2 : ℝ) • (x₀ + x₁), fun z ↦ (hilb_midpoint_identity x₀ x₁ z).ge⟩

omit [InnerProductSpace ℝ H] in
/-- Finite second distance moment implies Bochner integrability of the identity map on a
separable real normed space. -/
theorem hilb_bochner_integrable [MeasurableSpace H] [SecondCountableTopology H]
    [OpensMeasurableSpace H] {P : Measure H} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) : Integrable (fun y : H ↦ y) P :=
  (hP2.integrable_dist 0).mono' continuous_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by rw [dist_zero_left])

section HilbertBochner

variable [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {P : Measure H} [IsProbabilityMeasure P]

/-- Exact excess-risk decomposition around the Bochner mean `∫ y, y ∂P` for squared Hilbert
distance. -/
theorem hilb_frechetObjective_eq (hP2 : HasFiniteDistanceMoment 2 P) (x : H) :
    frechetObjective P (fun u v ↦ dist u v ^ 2) x =
      frechetVariance P (∫ y, y ∂P) + dist x (∫ y, y ∂P) ^ 2 := by
  set xStar : H := ∫ y, y ∂P
  have hint : Integrable (fun y : H ↦ y) P := hilb_bochner_integrable hP2
  have hsub_int : Integrable (fun y : H ↦ xStar - y) P := (integrable_const xStar).sub hint
  have hinner_zero : ∫ y, ⟪x - xStar, xStar - y⟫_ℝ ∂P = 0 := by
    rw [integral_inner hsub_int (x - xStar), integral_sub (integrable_const xStar) hint,
      integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  have hinner_int : Integrable (fun y : H ↦ 2 * ⟪x - xStar, xStar - y⟫_ℝ) P :=
    ((innerSL ℝ (x - xStar)).integrable_comp hsub_int).const_mul 2
  have hpt : (fun y : H ↦ dist x y ^ 2) = fun y : H ↦
      (dist xStar y ^ 2 + dist x xStar ^ 2) + 2 * ⟪x - xStar, xStar - y⟫_ℝ := by
    ext y
    simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  have hadd_int : Integrable (fun y : H ↦ dist xStar y ^ 2 + dist x xStar ^ 2) P :=
    (hP2.integrable_dist_sq xStar).add (integrable_const _)
  rw [frechetObjective_apply, hpt, integral_add hadd_int hinner_int,
    integral_add (hP2.integrable_dist_sq xStar) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hinner_zero, mul_zero,
    add_zero, frechetVariance_def]

/-- The Bochner mean `∫ y, y ∂P` is a general Fréchet mean for squared Hilbert distance. -/
theorem hilb_isGeneralFrechetMean_bochnerMean (hP2 : HasFiniteDistanceMoment 2 P) :
    IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) := by
  rw [isGeneralFrechetMean_iff]
  refine ⟨hP2.integrable_dist_sq, fun x ↦ ?_⟩
  rw [hilb_frechetObjective_eq hP2 x, frechetObjective_apply, frechetVariance_def]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Exact variance equality around the Bochner mean for squared Hilbert distance. -/
theorem hilb_variance_eq (hP2 : HasFiniteDistanceMoment 2 P) (x : H) :
    ∫ y, (dist x y ^ 2 - dist (∫ z, z ∂P) y ^ 2) ∂P = dist x (∫ z, z ∂P) ^ 2 := by
  rw [integral_sub (hP2.integrable_dist_sq x) (hP2.integrable_dist_sq (∫ z, z ∂P))]
  have h := hilb_frechetObjective_eq hP2 x
  rw [frechetObjective_apply, frechetVariance_def] at h
  linarith

/-- Squared Hilbert distance satisfies `HasVarianceInequality` with `K = 1` and `β = 1` at the
Bochner mean. -/
theorem hilb_hasVarianceInequality_bochnerMean (hP2 : HasFiniteDistanceMoment 2 P) :
    HasVarianceInequality P (fun u v ↦ dist u v ^ 2) dist (∫ y, y ∂P) 1 1 := by
  rw [hasVarianceInequality_iff]
  refine ⟨zero_lt_one, zero_lt_one, one_lt_two, fun x ↦ ?_⟩
  rw [hilb_variance_eq hP2 x, Real.rpow_one, one_mul]

/-- Uniqueness of the quadratic Fréchet mean in a separable real Hilbert space. -/
theorem hilb_eq_bochnerMean_of_isGeneralFrechetMean (hP2 : HasFiniteDistanceMoment 2 P)
    {x' : H} (hx' : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) x') : x' = ∫ y, y ∂P :=
  eq_of_isGeneralFrechetMean_of_quadruple_variance hilb_hasQuadrupleInequality
    (hilb_hasVarianceInequality_bochnerMean hP2) (hilb_isGeneralFrechetMean_bochnerMean hP2) hx'

end HilbertBochner

/-! ### Covariance Form, Trace Identity, and Localized Variance Proxy -/

section HilbertCovariance

private lemma abs_inner_mul_inner_le (xStar u v y : H) :
    |⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ| ≤ ‖u‖ * ‖v‖ * dist xStar y ^ 2 := by
  have h1 : |⟪u, y - xStar⟫_ℝ| ≤ ‖u‖ * dist xStar y := by
    simpa [dist_eq_norm, norm_sub_rev] using abs_real_inner_le_norm u (y - xStar)
  have h2 : |⟪v, y - xStar⟫_ℝ| ≤ ‖v‖ * dist xStar y := by
    simpa [dist_eq_norm, norm_sub_rev] using abs_real_inner_le_norm v (y - xStar)
  rw [abs_mul]
  calc |⟪u, y - xStar⟫_ℝ| * |⟪v, y - xStar⟫_ℝ|
      ≤ (‖u‖ * dist xStar y) * (‖v‖ * dist xStar y) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) dist_nonneg)
    _ = ‖u‖ * ‖v‖ * dist xStar y ^ 2 := by ring

variable [MeasurableSpace H]

/-- The covariance bilinear form $\Sigma_X(u, v) = \int \langle u, y - x^*\rangle
\langle v, y - x^*\rangle\, dP(y)$ centered at $x^*$. -/
noncomputable def hilbCovariance (P : Measure H) (xStar u v : H) : ℝ :=
  ∫ y, ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ ∂P

/-- Unapplied definitional expansion of `hilbCovariance`. -/
theorem hilbCovariance_def (P : Measure H) (xStar : H) :
    hilbCovariance P xStar = fun u v ↦ ∫ y, ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ ∂P := by rfl

/-- Pointwise evaluation of `hilbCovariance`. -/
@[simp] theorem hilbCovariance_apply (P : Measure H) (xStar u v : H) :
    hilbCovariance P xStar u v = ∫ y, ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ ∂P := by rfl

/-- Zero vector in the left argument of `hilbCovariance`. -/
theorem hilbCovariance_zero_left (P : Measure H) (xStar v : H) :
    hilbCovariance P xStar 0 v = 0 := by simp

/-- Zero vector in the right argument of `hilbCovariance`. -/
theorem hilbCovariance_zero_right (P : Measure H) (xStar u : H) :
    hilbCovariance P xStar u 0 = 0 := by simp

/-- Nonnegativity of the diagonal covariance quadratic form. -/
theorem hilbCovariance_nonneg (P : Measure H) (xStar u : H) :
    0 ≤ hilbCovariance P xStar u u := integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Symmetry of `hilbCovariance` in its vector arguments. -/
theorem hilbCovariance_symm (P : Measure H) (xStar u v : H) :
    hilbCovariance P xStar u v = hilbCovariance P xStar v u := by
  simp only [hilbCovariance_apply, mul_comm]

/-- Left homogeneity of `hilbCovariance`. -/
theorem hilbCovariance_smul_left (P : Measure H) (xStar : H) (c : ℝ) (u v : H) :
    hilbCovariance P xStar (c • u) v = c * hilbCovariance P xStar u v := by
  simp only [hilbCovariance_apply, real_inner_smul_left, mul_assoc, integral_const_mul]

/-- Right homogeneity of `hilbCovariance`. -/
theorem hilbCovariance_smul_right (P : Measure H) (xStar : H) (c : ℝ) (u v : H) :
    hilbCovariance P xStar u (c • v) = c * hilbCovariance P xStar u v := by
  rw [hilbCovariance_symm, hilbCovariance_smul_left, hilbCovariance_symm]

/-- Scaling the diagonal covariance quadratic form. -/
theorem hilbCovariance_smul_self (P : Measure H) (xStar : H) (c : ℝ) (u : H) :
    hilbCovariance P xStar (c • u) (c • u) = c ^ 2 * hilbCovariance P xStar u u := by
  rw [hilbCovariance_smul_left, hilbCovariance_smul_right, sq, mul_assoc]

section CovarianceHilbert

variable [OpensMeasurableSpace H] {P : Measure H} [IsProbabilityMeasure P]

private lemma integrable_inner_mul_inner (hP2 : HasFiniteDistanceMoment 2 P) (xStar u v : H) :
    Integrable (fun y : H ↦ ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ) P := by
  have hmeas : AEStronglyMeasurable (fun y : H ↦ ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ) P :=
    (((continuous_const.inner (continuous_id.sub continuous_const)).mul
      (continuous_const.inner (continuous_id.sub
        continuous_const))).measurable).aestronglyMeasurable
  exact ((hP2.integrable_dist_sq xStar).const_mul (‖u‖ * ‖v‖)).mono' hmeas
    (Filter.Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_inner_mul_inner_le xStar u v y)

/-- Left additivity of `hilbCovariance`. -/
theorem hilbCovariance_add_left (hP2 : HasFiniteDistanceMoment 2 P) (xStar u₁ u₂ v : H) :
    hilbCovariance P xStar (u₁ + u₂) v =
      hilbCovariance P xStar u₁ v + hilbCovariance P xStar u₂ v := by
  simp only [hilbCovariance_apply, inner_add_left, add_mul]
  exact integral_add (integrable_inner_mul_inner hP2 xStar u₁ v)
    (integrable_inner_mul_inner hP2 xStar u₂ v)

/-- Right additivity of `hilbCovariance`. -/
theorem hilbCovariance_add_right (hP2 : HasFiniteDistanceMoment 2 P) (xStar u v₁ v₂ : H) :
    hilbCovariance P xStar u (v₁ + v₂) =
      hilbCovariance P xStar u v₁ + hilbCovariance P xStar u v₂ := by
  rw [hilbCovariance_symm, hilbCovariance_add_left hP2, hilbCovariance_symm,
    hilbCovariance_symm P xStar v₂ u]

/-- Cauchy--Schwarz bound on `hilbCovariance` in terms of `frechetVariance`. -/
theorem hilbCovariance_le_norm_mul_frechetVariance (hP2 : HasFiniteDistanceMoment 2 P)
    (xStar u v : H) :
    |hilbCovariance P xStar u v| ≤ ‖u‖ * ‖v‖ * frechetVariance P xStar := by
  rw [hilbCovariance_apply, frechetVariance_def]
  calc |∫ y, ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ ∂P|
      ≤ ∫ y, ‖⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ‖ ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ ⟪u, y - xStar⟫_ℝ * ⟪v, y - xStar⟫_ℝ)
    _ ≤ ∫ y, (‖u‖ * ‖v‖ * dist xStar y ^ 2) ∂P :=
        integral_mono (integrable_inner_mul_inner hP2 xStar u v).norm
          ((hP2.integrable_dist_sq xStar).const_mul _) fun y ↦ by
            simpa only [Real.norm_eq_abs] using abs_inner_mul_inner_le xStar u v y
    _ = ‖u‖ * ‖v‖ * ∫ y, dist xStar y ^ 2 ∂P := integral_const_mul _ _

/-- Continuous bilinear covariance form associated with `hilbCovariance`. -/
noncomputable def hilbCovBilin (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (hilbCovariance P xStar)
      (fun u₁ u₂ v ↦ hilbCovariance_add_left hP2 xStar u₁ u₂ v)
      (fun c u v ↦ hilbCovariance_smul_left P xStar c u v)
      (fun u v₁ v₂ ↦ hilbCovariance_add_right hP2 xStar u v₁ v₂)
      (fun c u v ↦ hilbCovariance_smul_right P xStar c u v))
    (frechetVariance P xStar)
    (fun u v ↦ by
      simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
        hilbCovariance_le_norm_mul_frechetVariance hP2 xStar u v)

/-- Definitional expansion of `hilbCovBilin`. -/
theorem hilbCovBilin_def (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) :
    hilbCovBilin hP2 xStar = LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (hilbCovariance P xStar)
        (fun u₁ u₂ v ↦ hilbCovariance_add_left hP2 xStar u₁ u₂ v)
        (fun c u v ↦ hilbCovariance_smul_left P xStar c u v)
        (fun u v₁ v₂ ↦ hilbCovariance_add_right hP2 xStar u v₁ v₂)
        (fun c u v ↦ hilbCovariance_smul_right P xStar c u v))
      (frechetVariance P xStar)
      (fun u v ↦ by
        simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
          hilbCovariance_le_norm_mul_frechetVariance hP2 xStar u v) := by rfl

/-- Pointwise evaluation of `hilbCovBilin`. -/
@[simp] theorem hilbCovBilin_apply (hP2 : HasFiniteDistanceMoment 2 P) (xStar u v : H) :
    hilbCovBilin hP2 xStar u v = hilbCovariance P xStar u v := by rfl

private lemma bddAbove_hilbCovariance_closedBall (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) :
    BddAbove ((fun u : H ↦ hilbCovariance P xStar u u) '' Metric.closedBall 0 1) := by
  refine ⟨frechetVariance P xStar, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hbd := hilbCovariance_le_norm_mul_frechetVariance hP2 xStar u u
  rw [abs_of_nonneg (hilbCovariance_nonneg P xStar u)] at hbd
  exact hbd.trans (mul_le_of_le_one_left (frechetVariance_nonneg P xStar)
    (by nlinarith [norm_nonneg u]))

section CovarianceComplete

variable [CompleteSpace H] [SecondCountableTopology H]

/-- Excess-risk sublevel sets around the Bochner mean coincide with closed balls of radius `√δ`
for `δ ≥ 0`. -/
theorem hilb_frechetSublevel_eq (hP2 : HasFiniteDistanceMoment 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    frechetSublevel P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ =
      Metric.closedBall (∫ y, y ∂P) √δ := by
  ext x
  rw [mem_frechetSublevel, hilb_variance_eq hP2 x, Metric.mem_closedBall,
    ← Real.sqrt_le_sqrt_iff hδ, Real.sqrt_sq dist_nonneg]

/-- Exact formula for the centered functional in a separable real Hilbert space. -/
theorem hilb_centeredFunctional_eq (hP2 : HasFiniteDistanceMoment 2 P) (x y : H) :
    centeredFunctional P (fun u v ↦ dist u v ^ 2) x y =
      dist x y ^ 2 - dist x (∫ z, z ∂P) ^ 2 - frechetVariance P (∫ z, z ∂P) := by
  rw [centeredFunctional_apply, ← frechetObjective_apply P (fun u v ↦ dist u v ^ 2) x,
    hilb_frechetObjective_eq hP2 x]
  ring

/-- Exact affine formula for the centered difference function around the Bochner mean. -/
theorem hilb_centeredDiff_eq (hP2 : HasFiniteDistanceMoment 2 P) (x y : H) :
    centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ z, z ∂P) x y =
      2 * ⟪x - ∫ z, z ∂P, ∫ z, z ∂P - y⟫_ℝ := by
  rw [centeredDiff_apply, hilb_centeredFunctional_eq hP2 x y,
    hilb_centeredFunctional_eq hP2 (∫ z, z ∂P) y, dist_self]
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

/-- $L^2(P)$-distance identity between centered difference functions via `hilbCovariance`. -/
theorem hilb_centeredDiff_l2_sq_eq (hP2 : HasFiniteDistanceMoment 2 P) (x y : H) :
    ∫ z, (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ w, w ∂P) x z -
        centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ w, w ∂P) y z) ^ 2 ∂P =
      4 * hilbCovariance P (∫ w, w ∂P) (x - y) (x - y) := by
  set xStar : H := ∫ w, w ∂P
  have hpt : (fun z : H ↦ (centeredDiff P (fun u v ↦ dist u v ^ 2) xStar x z -
      centeredDiff P (fun u v ↦ dist u v ^ 2) xStar y z) ^ 2) =
      fun z : H ↦ 4 * (⟪x - y, z - xStar⟫_ℝ * ⟪x - y, z - xStar⟫_ℝ) := by
    ext z
    rw [hilb_centeredDiff_eq hP2 x z, hilb_centeredDiff_eq hP2 y z]
    have hlin :
        ⟪x - xStar, xStar - z⟫_ℝ - ⟪y - xStar, xStar - z⟫_ℝ = -⟪x - y, z - xStar⟫_ℝ := by
      rw [← inner_sub_left, show (x - xStar) - (y - xStar) = x - y by abel,
        ← inner_neg_right, neg_sub]
    calc (2 * ⟪x - xStar, xStar - z⟫_ℝ - 2 * ⟪y - xStar, xStar - z⟫_ℝ) ^ 2
        = (2 * (⟪x - xStar, xStar - z⟫_ℝ - ⟪y - xStar, xStar - z⟫_ℝ)) ^ 2 := by ring
      _ = 4 * (⟪x - y, z - xStar⟫_ℝ * ⟪x - y, z - xStar⟫_ℝ) := by rw [hlin]; ring
  rw [hpt, integral_const_mul, hilbCovariance_apply]

omit [CompleteSpace H] in
/-- Trace identity: for any Hilbert basis `b`, the diagonal covariance values sum to the Fréchet
variance around `∫ w, w ∂P`. -/
theorem hilb_tsum_covariance_hilbertBasis (hP2 : HasFiniteDistanceMoment 2 P) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    HasSum (fun k ↦ hilbCovariance P (∫ w, w ∂P) (b k) (b k))
      (frechetVariance P (∫ w, w ∂P)) := by
  set xStar : H := ∫ w, w ∂P
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis H
  have hball (i : ι) : ∃ U ∈ B, b i ∈ U ∧ U ⊆ Metric.ball (b i) (1 / 2) :=
    hB.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  choose U hUB hmem hsub using hball
  have : Countable ι := by
    have : Countable B := hBc.to_subtype
    refine Function.Injective.countable (f := fun i ↦ (⟨U i, hUB i⟩ : B)) fun i j hij ↦ ?_
    by_contra hne
    have hij' : U i = U j := congrArg Subtype.val hij
    have hd : dist (b i) (b j) < 1 / 2 :=
      Metric.mem_ball.mp (hsub j (by rw [← hij']; exact hmem i))
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  let F : ι → H → ℝ := fun k y ↦ ⟪b k, y - xStar⟫_ℝ * ⟪b k, y - xStar⟫_ℝ
  have hF_nn (k : ι) (y : H) : 0 ≤ F k y := mul_self_nonneg _
  have hF_int (k : ι) : Integrable (F k) P := integrable_inner_mul_inner hP2 xStar (b k) (b k)
  have hF_norm (k : ι) : ∫ y, ‖F k y‖ ∂P = hilbCovariance P xStar (b k) (b k) := by
    simp only [Real.norm_of_nonneg (hF_nn k _), hilbCovariance_apply, F]
  have hF_sum : Summable fun k ↦ ∫ y, ‖F k y‖ ∂P := by
    refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (c := frechetVariance P xStar) fun s ↦ ?_
    simp_rw [hF_norm, hilbCovariance_apply]
    rw [← integral_finsetSum s fun k _ ↦ hF_int k, frechetVariance_def]
    refine integral_mono (integrable_finsetSum s fun k _ ↦ hF_int k)
      (hP2.integrable_dist_sq xStar) fun y ↦ ?_
    have hhs : HasSum (fun k ↦ F k y) (dist xStar y ^ 2) := by
      simpa [F, real_inner_comm (y - xStar) (b _), real_inner_self_eq_norm_sq, dist_eq_norm,
        norm_sub_rev] using b.hasSum_inner_mul_inner (y - xStar) (y - xStar)
    exact sum_le_hasSum s (fun k _ ↦ hF_nn k y) hhs
  have hres := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : (fun y ↦ ∑' k, F k y) = fun y ↦ dist xStar y ^ 2 := by
    ext y
    simpa [F, real_inner_comm (y - xStar) (b _), real_inner_self_eq_norm_sq, dist_eq_norm,
      norm_sub_rev] using (b.hasSum_inner_mul_inner (y - xStar) (y - xStar)).tsum_eq
  have h1 : (fun k ↦ ∫ y, F k y ∂P) = fun k ↦ hilbCovariance P xStar (b k) (b k) := by
    ext k; rfl
  have h2 : ∫ y, (∑' k, F k y) ∂P = frechetVariance P xStar := by
    rw [htsum_eq, frechetVariance_def]
  rwa [h1, h2] at hres

omit [CompleteSpace H] in
/-- Trace formula for `frechetVariance` in terms of any Hilbert basis `b`. -/
theorem hilb_frechetVariance_eq_tsum_covariance (hP2 : HasFiniteDistanceMoment 2 P) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    frechetVariance P (∫ w, w ∂P) = ∑' k, hilbCovariance P (∫ w, w ∂P) (b k) (b k) :=
  (hilb_tsum_covariance_hilbertBasis hP2 b).tsum_eq.symm

/-- Localized variance proxy formula over the unit closed ball around `0`. -/
theorem hilb_classVarianceProxySq_eq (hP2 : HasFiniteDistanceMoment 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    classVarianceProxySq P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ =
      4 * δ * sSup ((fun u : H ↦ hilbCovariance P (∫ y, y ∂P) u u) ''
        Metric.closedBall 0 1) := by
  set xStar : H := ∫ y, y ∂P
  rw [classVarianceProxySq_def, hilb_frechetSublevel_eq hP2 hδ]
  have hobj (x : H) :
      ∫ y, centeredDiff P (fun u v ↦ dist u v ^ 2) xStar x y ^ 2 ∂P =
        4 * hilbCovariance P xStar (x - xStar) (x - xStar) := by
    have heq := hilb_centeredDiff_l2_sq_eq hP2 x xStar
    have hz : centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ w, w ∂P) xStar = 0 := by
      dsimp only [xStar]; exact centeredDiff_self _ _ _
    simp only [hz, Pi.zero_apply, sub_zero] at heq
    exact heq
  simp_rw [hobj]
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · rw [Real.sqrt_zero, Metric.closedBall_zero, Set.image_singleton, sub_self,
      hilbCovariance_zero_left, mul_zero, csSup_singleton, zero_mul]
  · have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
    set S₁ := (fun x : H ↦ 4 * hilbCovariance P xStar (x - xStar) (x - xStar)) ''
      Metric.closedBall xStar √δ
    set S₂ := (fun u : H ↦ hilbCovariance P xStar u u) '' Metric.closedBall 0 1
    have hS₁_ne : S₁.Nonempty := ⟨0, xStar, Metric.mem_closedBall_self hsqrt_pos.le, by simp⟩
    have hS₂_ne : S₂.Nonempty := ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    have hS₁_bdd : BddAbove S₁ := by
      refine ⟨4 * δ * frechetVariance P xStar, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have hbd := hilbCovariance_le_norm_mul_frechetVariance hP2 xStar (x - xStar) (x - xStar)
      rw [abs_of_nonneg (hilbCovariance_nonneg P xStar _)] at hbd
      have hnsq : ‖x - xStar‖ * ‖x - xStar‖ ≤ δ := by
        nlinarith [norm_nonneg (x - xStar), Real.sq_sqrt hδ]
      calc 4 * hilbCovariance P xStar (x - xStar) (x - xStar)
          ≤ 4 * (‖x - xStar‖ * ‖x - xStar‖ * frechetVariance P xStar) := by gcongr
        _ ≤ 4 * (δ * frechetVariance P xStar) := by
            gcongr; exact frechetVariance_nonneg P xStar
        _ = 4 * δ * frechetVariance P xStar := by ring
    refine le_antisymm (csSup_le hS₁_ne ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      let u : H := (√δ)⁻¹ • (x - xStar)
      have hu : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), ← dist_eq_norm,
          inv_mul_le_one₀ hsqrt_pos]
        exact Metric.mem_closedBall.mp hx
      have hcov : hilbCovariance P xStar (x - xStar) (x - xStar) =
          δ * hilbCovariance P xStar u u := by
        have hxu : x - xStar = √δ • u := by simp [u, smul_smul, hsqrt_pos.ne']
        conv_lhs => rw [hxu, hilbCovariance_smul_self, Real.sq_sqrt hδ]
      dsimp only
      rw [hcov, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_hilbCovariance_closedBall hP2 xStar)
        ⟨u, hu, rfl⟩) (by positivity)
    · rw [← le_div_iff₀' (by positivity : 0 < 4 * δ)]
      refine csSup_le hS₂_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      let x : H := xStar + √δ • u
      have hx : x ∈ Metric.closedBall xStar √δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, show x - xStar = √δ • u by simp [x],
          norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        exact mul_le_of_le_one_right hsqrt_pos.le hu
      have hcov : hilbCovariance P xStar u u =
          (4 * hilbCovariance P xStar (x - xStar) (x - xStar)) / (4 * δ) := by
        rw [show x - xStar = √δ • u by simp [x], hilbCovariance_smul_self, Real.sq_sqrt hδ]
        field_simp
      dsimp only
      rw [hcov]
      exact div_le_div_of_nonneg_right (le_csSup hS₁_bdd ⟨x, hx, rfl⟩) (by positivity)

/-- When `H` is nontrivial, the localized variance proxy supremum over the unit closed ball
coincides with the supremum over the unit sphere. -/
theorem hilb_classVarianceProxySq_eq_sphere [Nontrivial H] (hP2 : HasFiniteDistanceMoment 2 P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    classVarianceProxySq P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ =
      4 * δ * sSup ((fun u : H ↦ hilbCovariance P (∫ y, y ∂P) u u) '' Metric.sphere 0 1) := by
  set xStar : H := ∫ y, y ∂P
  rw [hilb_classVarianceProxySq_eq hP2 hδ]
  congr 1
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
  let w₀ : H := ‖e₀‖⁻¹ • e₀
  have hw₀ : w₀ ∈ Metric.sphere (0 : H) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
  have hne_s : ((fun u : H ↦ hilbCovariance P xStar u u) '' Metric.sphere 0 1).Nonempty :=
    ⟨_, w₀, hw₀, rfl⟩
  have hbdd_b := bddAbove_hilbCovariance_closedBall hP2 xStar
  refine le_antisymm (csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_)
    (csSup_le_csSup hbdd_b hne_s (Set.image_mono Metric.sphere_subset_closedBall))
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  rcases eq_or_ne u 0 with rfl | hu0
  · dsimp only
    rw [hilbCovariance_zero_left]
    exact (hilbCovariance_nonneg P xStar w₀).trans
      (le_csSup (hbdd_b.mono (Set.image_mono Metric.sphere_subset_closedBall)) ⟨w₀, hw₀, rfl⟩)
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : H := ‖u‖⁻¹ • u
    have hw : w ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hun.ne']
    have heq : hilbCovariance P xStar u u = ‖u‖ ^ 2 * hilbCovariance P xStar w w := by
      have huw : u = ‖u‖ • w := by simp [w, smul_smul, hun.ne']
      conv_lhs => rw [huw, hilbCovariance_smul_self]
    exact (heq ▸ mul_le_of_le_one_left (hilbCovariance_nonneg P xStar w)
      (by nlinarith [hun.le])).trans
      (le_csSup (hbdd_b.mono (Set.image_mono Metric.sphere_subset_closedBall)) ⟨w, hw, rfl⟩)

/-- The continuous linear covariance operator $\Sigma_X : H \to_L H$ associated with
`hilbCovariance P xStar` via Riesz representation. -/
noncomputable def hilbCovOp (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) : H →L[ℝ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (hilbCovBilin hP2 xStar)

omit [SecondCountableTopology H] in
/-- Definitional expansion of `hilbCovOp`. -/
theorem hilbCovOp_def (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) :
    hilbCovOp hP2 xStar =
      InnerProductSpace.continuousLinearMapOfBilin (hilbCovBilin hP2 xStar) := by rfl

omit [SecondCountableTopology H] in
/-- Inner-product action of `hilbCovOp` recovers `hilbCovariance`. -/
@[simp] theorem inner_hilbCovOp_left (hP2 : HasFiniteDistanceMoment 2 P) (xStar u v : H) :
    ⟪hilbCovOp hP2 xStar u, v⟫_ℝ = hilbCovariance P xStar u v := by
  rw [hilbCovOp_def, InnerProductSpace.continuousLinearMapOfBilin_apply, hilbCovBilin_apply]

omit [SecondCountableTopology H] in
/-- Symmetry of the covariance operator `hilbCovOp`. -/
theorem isSymmetric_hilbCovOp (hP2 : HasFiniteDistanceMoment 2 P) (xStar : H) :
    ((hilbCovOp hP2 xStar : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
  intro u v
  change ⟪hilbCovOp hP2 xStar u, v⟫_ℝ = ⟪u, hilbCovOp hP2 xStar v⟫_ℝ
  rw [inner_hilbCovOp_left, real_inner_comm, inner_hilbCovOp_left, hilbCovariance_symm]

/-- Localized variance proxy equals `4 * δ * ‖hilbCovOp hP2 (∫ y, y ∂P)‖`. -/
theorem hilb_classVarianceProxySq_eq_norm (hP2 : HasFiniteDistanceMoment 2 P) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    classVarianceProxySq P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ =
      4 * δ * ‖hilbCovOp hP2 (∫ y, y ∂P)‖ := by
  set xStar : H := ∫ y, y ∂P
  set T : H →L[ℝ] H := hilbCovOp hP2 xStar
  rw [hilb_classVarianceProxySq_eq hP2 hδ]
  congr 1
  have hsymm : (T : H →ₗ[ℝ] H).IsSymmetric := isSymmetric_hilbCovOp hP2 xStar
  have hnorm_eq := T.norm_eq_iSup_rayleighQuotient hsymm
  have hray_nonneg (u : H) : 0 ≤ T.rayleighQuotient u := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    refine div_nonneg ?_ (sq_nonneg _)
    dsimp only [T]
    rw [inner_hilbCovOp_left]
    exact hilbCovariance_nonneg P xStar u
  have hray_le (u : H) : |T.rayleighQuotient u| ≤
      sSup ((fun w : H ↦ hilbCovariance P xStar w w) '' Metric.closedBall 0 1) := by
    rw [abs_of_nonneg (hray_nonneg u)]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp only [ContinuousLinearMap.rayleighQuotient_apply_zero]
      exact Real.sSup_nonneg (by rintro _ ⟨w, _, rfl⟩; exact hilbCovariance_nonneg P xStar w)
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let w : H := ‖u‖⁻¹ • u
      have hw : w ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hun.ne']
      have heq : T.rayleighQuotient u = hilbCovariance P xStar w w := by
        simp only [ContinuousLinearMap.rayleighQuotient,
          ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
        dsimp only [T]
        rw [inner_hilbCovOp_left, hilbCovariance_smul_self, inv_pow, inv_mul_eq_div]
      rw [heq]
      exact le_csSup (bddAbove_hilbCovariance_closedBall hP2 xStar) ⟨w, hw, rfl⟩
  refine le_antisymm ?_ (hnorm_eq ▸ ciSup_le hray_le)
  refine csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have h1 : hilbCovariance P xStar u u ≤ ‖T‖ * ‖u‖ ^ 2 := by
    rw [← inner_hilbCovOp_left hP2 xStar u u]
    exact (real_inner_le_norm (T u) u).trans (by nlinarith [T.le_opNorm u, norm_nonneg u])
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg T) (by nlinarith [norm_nonneg u]))

/-- In a nontrivial finite-dimensional Hilbert space, the localized variance proxy equals
`4 * δ` times the largest eigenvalue of `hilbCovOp`. -/
theorem hilb_classVarianceProxySq_eq_maxEigenvalue [FiniteDimensional ℝ H] [Nontrivial H]
    (hP2 : HasFiniteDistanceMoment 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ lamMax : ℝ,
      Module.End.HasEigenvalue ((hilbCovOp hP2 (∫ y, y ∂P) : H →L[ℝ] H) : H →ₗ[ℝ] H)
        lamMax ∧
      (∀ μ : ℝ,
        Module.End.HasEigenvalue ((hilbCovOp hP2 (∫ y, y ∂P) : H →L[ℝ] H) : H →ₗ[ℝ] H) μ →
          μ ≤ lamMax) ∧
      classVarianceProxySq P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ = 4 * δ * lamMax := by
  set xStar : H := ∫ y, y ∂P
  set T : H →L[ℝ] H := hilbCovOp hP2 xStar
  set Tl : H →ₗ[ℝ] H := (T : H →ₗ[ℝ] H)
  have hsymm : Tl.IsSymmetric := isSymmetric_hilbCovOp hP2 xStar
  let lamMax : ℝ := ⨆ x : {x : H // x ≠ 0}, RCLike.re ⟪Tl x, x⟫_ℝ / ‖(x : H)‖ ^ 2
  have hne_sub : Nonempty {x : H // x ≠ 0} :=
    let ⟨e₀, he₀⟩ := exists_ne (0 : H); ⟨⟨e₀, he₀⟩⟩
  have hray_eq (x : H) : RCLike.re ⟪Tl x, x⟫_ℝ / ‖x‖ ^ 2 = T.rayleighQuotient x := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, Tl, ContinuousLinearMap.coe_coe, real_inner_comm x (T x)]
  have hbdd_sub : BddAbove (Set.range fun x : {x : H // x ≠ 0} ↦
      RCLike.re ⟪Tl x, x⟫_ℝ / ‖(x : H)‖ ^ 2) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hray_eq y.1]
    exact (le_abs_self _).trans (T.rayleighQuotient_le_norm y.1)
  have hmax : ∀ μ : ℝ, Module.End.HasEigenvalue Tl μ → μ ≤ lamMax := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have heqv : RCLike.re ⟪Tl v, v⟫_ℝ / ‖v‖ ^ 2 = μ := by
      rw [hv.apply_eq_smul, RCLike.re_to_real, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))]
    exact heqv ▸ le_ciSup hbdd_sub ⟨v, hv_ne⟩
  have hinner_nn (u : H) : 0 ≤ RCLike.re ⟪Tl u, u⟫_ℝ := by
    rw [RCLike.re_to_real]
    change 0 ≤ ⟪T u, u⟫_ℝ
    rw [inner_hilbCovOp_left]
    exact hilbCovariance_nonneg P xStar u
  have hnorm_eq : ‖T‖ = lamMax := by
    rw [T.norm_eq_iSup_rayleighQuotient hsymm]
    refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun x ↦ ?_)
    · rcases eq_or_ne x 0 with rfl | hx0
      · obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
        have hnn : 0 ≤ lamMax :=
          (div_nonneg (hinner_nn e₀) (sq_nonneg _)).trans (le_ciSup hbdd_sub ⟨e₀, he₀⟩)
        simpa using hnn
      · rw [← hray_eq x, abs_of_nonneg (div_nonneg (hinner_nn x) (sq_nonneg _))]
        exact le_ciSup hbdd_sub ⟨x, hx0⟩
    · have h1 : RCLike.re ⟪Tl x.1, x.1⟫_ℝ / ‖(x : H)‖ ^ 2 = |T.rayleighQuotient x.1| := by
        rw [← hray_eq x.1, abs_of_nonneg (div_nonneg (hinner_nn x.1) (sq_nonneg _))]
      exact h1 ▸ le_ciSup T.bddAbove_rayleighQuotient x.1
  exact ⟨lamMax, hsymm.hasEigenvalue_iSup_of_finiteDimensional, hmax,
    by rw [hilb_classVarianceProxySq_eq_norm hP2 hδ, hnorm_eq]⟩

end CovarianceComplete

end CovarianceHilbert

end HilbertCovariance

end HilbertExamples

end Papers.arxiv_2211_17155

end
