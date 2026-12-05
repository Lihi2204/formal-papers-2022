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
public import PaperLib.Probability.EmpiricalProcess.EnvelopeTail

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Empirical Process Chaining and Separable Reduction for Fréchet Sublevel Classes

This module establishes $L^2(P)$ envelope moment bounds, Polish countable dense reduction, and
Rademacher chaining inequalities for localized centered-difference classes
$\mathcal{F}_\eta(\delta)$ under standard Lean axioms.

## Main declarations

- `continuous_integral_dist`, `measurable_frechetEnvelope`, `memLp_frechetEnvelope`,
  `integral_frechetEnvelope_sq_le`, `classVarianceProxySq_le_envelopeScale_sq`,
  `classVarianceProxy_le_envelopeScale`, `integrable_empiricalL2Dist_frechetEnvelope`,
  `integral_empiricalL2Dist_frechetEnvelope_sq_le`, `integral_empiricalL2Dist_frechetEnvelope_le`:
  measurability, $L^2(P)$ membership, and population/empirical second-moment bounds for
  `frechetEnvelope` and `classVarianceProxy`.
- `measurable_centeredDiff`, `exists_countable_frechetSublevel_approx`,
  `exists_countable_frechetSublevel_eq_empiricalSupExcess`:
  separable-metric countable dense reduction preserving `empiricalSupExcess` without continuity
  in $x$.
- `rademacherConstInf`, `infConvConst`, `curvatureRate`, `hasWeakVCEntropy_one_le_A`,
  `rademacher_finset_le_of_weakVC`, `empiricalRademacherComplexity_le_of_weakVC`,
  `empiricalSupExcess_integral_le_of_weakVC`, `rademacher_finset_le_of_curvature`,
  `empiricalRademacherComplexity_le_of_curvature`, `empiricalSupExcess_integral_le_of_curvature`:
  explicit chaining bounds under weak VC-type and curvature entropy conditions.

## Source correspondence

Corresponds to `Med-Mean-arXiv.tex`:
- Lemma S.2: `integral_frechetEnvelope_sq_le`,
  `classVarianceProxySq_le_envelopeScale_sq`, `classVarianceProxy_le_envelopeScale`,
  `integral_empiricalL2Dist_frechetEnvelope_sq_le`, `integral_empiricalL2Dist_frechetEnvelope_le`.
- Section 3 / Appendix A.1: countable reduction and Rademacher chaining
  bounds under (B1) and (B2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Interval NNReal Topology

/-! ### Envelope $L^2$ Moments and Class Variance Proxy -/

section EnvelopeMoments

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- The map $y \mapsto \int_M d(y, z)\,\mathrm{d}P(z)$ is continuous on any pseudometric space
equipped with a finite measure. -/
theorem continuous_integral_dist (P : Measure M) [IsFiniteMeasure P] :
    Continuous (fun y : M ↦ ∫ z, dist y z ∂P) := by
  by_cases hex : ∃ y₀ : M, Integrable (fun z ↦ dist y₀ z) P
  · obtain ⟨y₀, hy₀⟩ := hex
    have hall : ∀ y : M, Integrable (fun z ↦ dist y z) P := fun y ↦
      ((integrable_const (dist y y₀)).add hy₀).mono'
        (continuous_const.dist continuous_id).measurable.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg dist_nonneg]; exact dist_triangle y y₀ z)
    have hlip : ∀ y y' : M,
        |∫ z, dist y' z ∂P - ∫ z, dist y z ∂P| ≤ dist y' y * P.real univ := fun y y' ↦ by
      rw [← integral_sub (hall y') (hall y)]
      calc
        |∫ z, (dist y' z - dist y z) ∂P|
          ≤ ∫ z, |dist y' z - dist y z| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _z : M, dist y' y ∂P := integral_mono ((hall y').sub (hall y)).abs
            (integrable_const _) fun z ↦ abs_dist_sub_le y' y z
        _ = dist y' y * P.real univ := by simp [smul_eq_mul, mul_comm]
    refine continuous_iff_continuousAt.mpr fun y ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / (P.real univ + 1), div_pos hε (by positivity), fun {y'} hy' ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |∫ z, dist y' z ∂P - ∫ z, dist y z ∂P|
        ≤ dist y' y * P.real univ := hlip y y'
      _ ≤ dist y' y * (P.real univ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      _ < ε := (lt_div_iff₀ (by positivity)).mp hy'
  · push Not at hex
    rw [show (fun y : M ↦ ∫ z, dist y z ∂P) = 0 from funext fun y ↦ integral_undef (hex y)]
    exact continuous_zero

/-- Borel measurability of the Fréchet envelope. -/
theorem measurable_frechetEnvelope (P : Measure M) [IsFiniteMeasure P] (K β δ : ℝ) :
    Measurable (frechetEnvelope P K β δ) := by
  rw [frechetEnvelope_def]
  exact (continuous_const.mul (continuous_integral_dist P)).measurable

private lemma frechetEnvelope_sq_le {P : Measure M} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (x₀ y : M) (K β δ : ℝ) :
    frechetEnvelope P K β δ y ^ 2 ≤
      (2 * √(K * δ ^ β)) ^ 2 * (2 * (dist x₀ y ^ 2 + (∫ z, dist x₀ z ∂P) ^ 2)) := by
  let m₀ : ℝ := ∫ z, dist x₀ z ∂P
  have h1 : ∫ z, dist y z ∂P ≤ dist x₀ y + m₀ := by
    have hi := integral_mono (hP2.integrable_dist y)
      ((integrable_const (dist x₀ y)).add (hP2.integrable_dist x₀))
      fun z ↦ by rw [dist_comm x₀ y]; exact dist_triangle y x₀ z
    simp only [Pi.add_apply] at hi
    rw [integral_add (integrable_const _) (hP2.integrable_dist x₀), integral_const,
      probReal_univ, one_smul] at hi
    exact hi
  have hsq1 : frechetEnvelope P K β δ y ^ 2 ≤ (2 * √(K * δ ^ β) * (dist x₀ y + m₀)) ^ 2 :=
    pow_le_pow_left₀ (frechetEnvelope_nonneg P K β δ y) (by
      rw [frechetEnvelope_apply]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))) 2
  have hsq2 : (dist x₀ y + m₀) ^ 2 ≤ 2 * (dist x₀ y ^ 2 + m₀ ^ 2) := by
    nlinarith [sq_nonneg (dist x₀ y - m₀)]
  exact hsq1.trans ((by rw [mul_pow] : _ ≤ (2 * √(K * δ ^ β)) ^ 2 * (dist x₀ y + m₀) ^ 2).trans
    (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)))

/-- Under finite second distance moment, the Fréchet envelope belongs to $L^2(P)$. -/
theorem memLp_frechetEnvelope (P : Measure M) [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (K β δ : ℝ) :
    MemLp (frechetEnvelope P K β δ) 2 P := by
  obtain ⟨x₀, hx₀⟩ := hasFiniteDistanceMoment_two_iff.mp hP2
  have hmeas : AEStronglyMeasurable (frechetEnvelope P K β δ) P :=
    (measurable_frechetEnvelope P K β δ).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  exact (((hx₀.add (integrable_const _)).const_mul 2).const_mul _).mono' (hmeas.pow 2)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact frechetEnvelope_sq_le hP2 x₀ y K β δ)

/-- Population $L^2(P)$ second-moment bound for the Fréchet envelope. -/
theorem integral_frechetEnvelope_sq_le (P : Measure M) [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (xStar : M) {K β δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ y, frechetEnvelope P K β δ y ^ 2 ∂P ≤
      envelopeScale K (frechetStdDev P xStar) β δ ^ 2 := by
  rcases le_or_gt K 0 with hK | hK
  · have hsqrt0 : √(K * δ ^ β) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hK (Real.rpow_nonneg hδ β))
    simp only [frechetEnvelope_apply, hsqrt0, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, sq_nonneg]
  · have hj := ConvexOn.map_integral_le (convexOn_pow 2) (continuousOn_id.pow 2) isClosed_Ici
      (Eventually.of_forall fun _ ↦ dist_nonneg) (hP2.integrable_dist xStar)
      (hP2.integrable_dist_sq xStar)
    have hm1_sq : (∫ z, dist xStar z ∂P) ^ 2 ≤ frechetVariance P xStar := by
      simpa only [Function.comp_apply, frechetVariance_def] using hj
    have hpt : ∀ y : M, frechetEnvelope P K β δ y ^ 2 ≤
        (2 * √(K * δ ^ β)) ^ 2 * (2 * (dist xStar y ^ 2 + frechetVariance P xStar)) :=
      fun y ↦ (frechetEnvelope_sq_le hP2 xStar y K β δ).trans (by gcongr)
    have hmaj : Integrable
        (fun y ↦ (2 * √(K * δ ^ β)) ^ 2 * (2 * (dist xStar y ^ 2 + frechetVariance P xStar)))
        P := (((hP2.integrable_dist_sq xStar).add (integrable_const _)).const_mul 2).const_mul _
    refine (integral_mono (memLp_frechetEnvelope P hP2 K β δ).integrable_sq hmaj hpt).trans_eq ?_
    rw [integral_const_mul, integral_const_mul,
      integral_add (hP2.integrable_dist_sq xStar) (integrable_const _), integral_const,
      probReal_univ, one_smul, ← frechetVariance_def, envelopeScale_sq hK.le hδ, frechetStdDev_sq,
      mul_pow, Real.sq_sqrt (mul_nonneg hK.le (Real.rpow_nonneg hδ β))]
    ring

/-- Squared class variance proxy bound $\sigma_\eta^2(\delta) \le \bar{\sigma}(\delta)^2$. -/
theorem classVarianceProxySq_le_envelopeScale_sq {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hδ : 0 ≤ δ) :
    classVarianceProxySq P η xStar δ ≤ envelopeScale K (frechetStdDev P xStar) β δ ^ 2 := by
  rw [classVarianceProxySq_def]
  refine csSup_le (Set.Nonempty.image _ ⟨xStar, mem_frechetSublevel_self P η xStar hδ⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hH_sq := (memLp_frechetEnvelope P hP2 K β δ).integrable_sq
  have hcd_m : AEStronglyMeasurable (centeredDiff P η xStar x) P := by
    rw [centeredDiff_def, centeredFunctional_def]
    exact (((isGeneralFrechetMean_iff.mp hxStar).1 x).aestronglyMeasurable.sub
      aestronglyMeasurable_const).sub
      (((isGeneralFrechetMean_iff.mp hxStar).1 xStar).aestronglyMeasurable.sub
        aestronglyMeasurable_const)
  have hpt : ∀ y, centeredDiff P η xStar x y ^ 2 ≤ frechetEnvelope P K β δ y ^ 2 := fun y ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_centeredDiff_le_frechetEnvelope hP2 hA1 hA2 hxStar hx y) 2
  have hcd_sq : Integrable (fun y ↦ centeredDiff P η xStar x y ^ 2) P :=
    hH_sq.mono' (hcd_m.pow 2) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
  exact (integral_mono hcd_sq hH_sq hpt).trans (integral_frechetEnvelope_sq_le P hP2 xStar hδ)

/-- Class variance proxy bound $\sigma_\eta(\delta) \le \bar{\sigma}(\delta)$. -/
theorem classVarianceProxy_le_envelopeScale {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hδ : 0 ≤ δ) :
    classVarianceProxy P η xStar δ ≤ envelopeScale K (frechetStdDev P xStar) β δ := by
  rw [classVarianceProxy_def]
  exact Real.sqrt_le_iff.mpr ⟨envelopeScale_nonneg _ _ _ _,
    classVarianceProxySq_le_envelopeScale_sq hP2 hA1 hA2 hxStar hδ⟩

omit [OpensMeasurableSpace M] in
private lemma empiricalL2Dist_frechetEnvelope_sq_eq (P : Measure M) (K β δ : ℝ) (n : ℕ) :
    (fun X : Fin n → M ↦ empiricalL2Dist X (frechetEnvelope P K β δ) 0 ^ 2) =
      fun X ↦ empiricalExpectation X (fun y ↦ frechetEnvelope P K β δ y ^ 2) := by
  ext X; rw [empiricalL2Dist_sq]; simp only [Pi.zero_apply, sub_zero]

/-- Integrability of the empirical $L^2(P_n)$ envelope norm $X \mapsto \|H_{\delta,\eta}\|_{2,P_n}$
under finite second distance moment. -/
theorem integrable_empiricalL2Dist_frechetEnvelope {P : Measure M} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (K β δ : ℝ) (n : ℕ) :
    Integrable (fun X : Fin n → M ↦ empiricalL2Dist X (frechetEnvelope P K β δ) 0)
      (Measure.pi fun _ : Fin n ↦ P) := by
  have hmeas : Measurable (fun X : Fin n → M ↦
      empiricalL2Dist X (frechetEnvelope P K β δ) 0) := by
    simp_rw [empiricalL2Dist_def]
    exact Real.continuous_sqrt.measurable.comp (measurable_empiricalExpectation
      (((measurable_frechetEnvelope P K β δ).sub measurable_const).pow_const 2))
  have hsq : Integrable (fun X : Fin n → M ↦
      empiricalL2Dist X (frechetEnvelope P K β δ) 0 ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
    rw [empiricalL2Dist_frechetEnvelope_sq_eq]
    exact integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq)
      (memLp_frechetEnvelope P hP2 K β δ).integrable_sq
  exact ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq).integrable one_le_two

/-- Product second-moment bound for the empirical $L^2(P_n)$ envelope norm. -/
theorem integral_empiricalL2Dist_frechetEnvelope_sq_le {P : Measure M} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (xStar : M) {K β δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) [NeZero n] :
    ∫ X : Fin n → M, empiricalL2Dist X (frechetEnvelope P K β δ) 0 ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      envelopeScale K (frechetStdDev P xStar) β δ ^ 2 := by
  rw [empiricalL2Dist_frechetEnvelope_sq_eq,
    integral_empiricalExpectation_pi (memLp_frechetEnvelope P hP2 K β δ).integrable_sq]
  exact integral_frechetEnvelope_sq_le P hP2 xStar hδ

/-- First-moment bound for the empirical $L^2(P_n)$ envelope norm. -/
theorem integral_empiricalL2Dist_frechetEnvelope_le {P : Measure M} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (xStar : M) {K β δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) [NeZero n] :
    ∫ X : Fin n → M, empiricalL2Dist X (frechetEnvelope P K β δ) 0
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      envelopeScale K (frechetStdDev P xStar) β δ := by
  let μ_n : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ P
  let W : (Fin n → M) → ℝ := fun X ↦ empiricalL2Dist X (frechetEnvelope P K β δ) 0
  have hW_sq : Integrable (fun X ↦ W X ^ 2) μ_n := by
    simpa only [W, empiricalL2Dist_frechetEnvelope_sq_eq] using
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq)
        (memLp_frechetEnvelope P hP2 K β δ).integrable_sq
  have hj := ConvexOn.map_integral_le (convexOn_pow 2) (continuousOn_id.pow 2) isClosed_Ici
    (Eventually.of_forall fun _ ↦ empiricalL2Dist_nonneg _ _ _)
    (integrable_empiricalL2Dist_frechetEnvelope hP2 K β δ n) hW_sq
  have hj' : (∫ X, W X ∂μ_n) ^ 2 ≤ ∫ X, W X ^ 2 ∂μ_n := by
    simpa only [Function.comp_apply] using hj
  have hsq : (∫ X, W X ∂μ_n) ^ 2 ≤ envelopeScale K (frechetStdDev P xStar) β δ ^ 2 :=
    hj'.trans (integral_empiricalL2Dist_frechetEnvelope_sq_le hP2 xStar hδ n)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (envelopeScale_nonneg _ _ _ _))

end EnvelopeMoments

/-! ### Countable Dense Reduction on Separable Pseudometric Spaces -/

section CountableReduction

/-- Measurability of $y \mapsto f_\eta(x, y)$ from measurability of $\eta(x, \cdot)$ and
$\eta(x^*, \cdot)$. -/
theorem measurable_centeredDiff {M : Type*} [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar x : M)
    (hx : Measurable (η x)) (hxStar : Measurable (η xStar)) :
    Measurable (centeredDiff P η xStar x) := by
  rw [centeredDiff_def, centeredFunctional_def]
  exact (hx.sub measurable_const).sub (hxStar.sub measurable_const)

private lemma abs_centeredDiff_sub_le {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {P : Measure M} {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ}
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) {x : M} (hx : x ∈ frechetSublevel P η xStar δ)
    (y y' : M) :
    |centeredDiff P η xStar x y - centeredDiff P η xStar x y'| ≤
      2 * √(K * δ ^ β) * dist y y' := by
  have hA1' := hasQuadrupleInequality_iff.mp hA1
  have hA2' := hasVarianceInequality_iff.mp hA2
  have hxStar' := isGeneralFrechetMean_iff.mp hxStar
  have hex : 0 ≤ ∫ z, (η x z - η xStar z) ∂P := by
    rw [integral_sub (hxStar'.1 x) (hxStar'.1 xStar)]
    have hmin := hxStar'.2 x; simp only [frechetObjective_apply] at hmin; linarith
  have hl_le : l x xStar ≤ √(K * δ ^ β) := by
    rw [← Real.sqrt_sq (hA1'.1 x xStar)]
    exact Real.sqrt_le_sqrt ((hA2'.2.2.2 x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hex (mem_frechetSublevel.mp hx) hA2'.2.1.le) hA2'.1.le))
  have heq : centeredDiff P η xStar x y - centeredDiff P η xStar x y' =
      η x y - η x y' - η xStar y + η xStar y' := by
    simp only [centeredDiff_apply, centeredFunctional_apply]; ring
  rw [heq]
  exact (abs_quadruple_le hA1 x xStar y y').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le zero_le_two) dist_nonneg)

/-- On a separable pseudometric space, under `(A1)` and `(A2)` (with no continuity assumption on
$x \mapsto \eta(x, y)$), there exists a countable subset $D \subseteq \mathcal{M}_\eta(\delta)$
containing $x^*$ whose centered differences uniformly approximate every
$x_0 \in \mathcal{M}_\eta(\delta)$ on any finite sample $X : \mathrm{Fin}\, n \to M$. -/
theorem exists_countable_frechetSublevel_approx
    {M : Type*} [PseudoMetricSpace M] [TopologicalSpace.SeparableSpace M] [MeasurableSpace M]
    {P : Measure M} {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ}
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hδ : 0 ≤ δ) :
    ∃ D : Set M, D.Countable ∧ xStar ∈ D ∧ D ⊆ frechetSublevel P η xStar δ ∧
      ∀ (n : ℕ) (X : Fin n → M) (x₀ : M), x₀ ∈ frechetSublevel P η xStar δ →
        ∀ ε : ℝ, 0 < ε → ∃ x₁ ∈ D, ∀ i : Fin n,
          |centeredDiff P η xStar x₁ (X i) - centeredDiff P η xStar x₀ (X i)| ≤ ε := by
  classical
  let S : Set M := frechetSublevel P η xStar δ
  obtain ⟨Q₀, hQ₀_count, hQ₀_dense⟩ := TopologicalSpace.exists_countable_dense M
  have : Countable Q₀ := hQ₀_count.to_subtype
  let Φ : S → (Q₀ → ℝ) := fun x q ↦ centeredDiff P η xStar x.1 q.1
  obtain ⟨A₀, hA₀_count, hA₀_sub, hA_cl⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.range Φ)
  have hpre : ∀ f : Q₀ → ℝ,
      ∃ x : M, f ∈ A₀ → x ∈ S ∧ ∀ q : Q₀, centeredDiff P η xStar x q.1 = f q := fun f ↦ by
    by_cases hf : f ∈ A₀
    · obtain ⟨x, hx⟩ := hA₀_sub hf
      exact ⟨x.1, fun _ ↦ ⟨x.2, fun q ↦ congrFun hx q⟩⟩
    · exact ⟨xStar, fun h ↦ absurd h hf⟩
  choose pick hpick using hpre
  let D₀ : Set M := pick '' A₀
  let D : Set M := insert xStar D₀
  have hD_count : D.Countable := (hA₀_count.image pick).insert xStar
  have hD_sub : D ⊆ S := Set.insert_subset (mem_frechetSublevel_self P η xStar hδ)
    (by rintro _ ⟨f, hf, rfl⟩; exact (hpick f hf).1)
  refine ⟨D, hD_count, Set.mem_insert xStar D₀, hD_sub, fun n X x₀ hx₀ ε hε ↦ ?_⟩
  let L : ℝ := 2 * √(K * δ ^ β)
  have hL_nn : 0 ≤ L := by positivity
  let r : ℝ := ε / (3 * (L + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hq_ex : ∀ i : Fin n, ∃ q : M, q ∈ Q₀ ∧ dist (X i) q < r := fun i ↦ by
    have hmem : X i ∈ closure Q₀ := hQ₀_dense.closure_eq ▸ Set.mem_univ (X i)
    exact Metric.mem_closure_iff.mp hmem r hr
  choose q hq_mem hq_dist using hq_ex
  let U : Set (Q₀ → ℝ) :=
    {g | ∀ i : Fin n, |g ⟨q i, hq_mem i⟩ - Φ ⟨x₀, hx₀⟩ ⟨q i, hq_mem i⟩| < ε / 3}
  have hU_eq : U = ⋂ i : Fin n, (fun g : Q₀ → ℝ ↦ g ⟨q i, hq_mem i⟩) ⁻¹'
      Metric.ball (Φ ⟨x₀, hx₀⟩ ⟨q i, hq_mem i⟩) (ε / 3) := by
    ext g; simp [U, Real.dist_eq]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      Metric.isOpen_ball.preimage (continuous_apply (⟨q i, hq_mem i⟩ : Q₀))
  have hΦ_mem : Φ ⟨x₀, hx₀⟩ ∈ U := fun i ↦ by simp [div_pos hε zero_lt_three]
  obtain ⟨f, hfU, hfA₀⟩ := mem_closure_iff.mp (hA_cl (Set.mem_range_self ⟨x₀, hx₀⟩)) U hU_open
    hΦ_mem
  refine ⟨pick f, Set.mem_insert_of_mem xStar ⟨f, hfA₀, rfl⟩, fun i ↦ ?_⟩
  have hx₁S : pick f ∈ S := (hpick f hfA₀).1
  have hcd_eq : centeredDiff P η xStar (pick f) (q i) = f ⟨q i, hq_mem i⟩ :=
    (hpick f hfA₀).2 ⟨q i, hq_mem i⟩
  have h1 := abs_centeredDiff_sub_le hA1 hA2 hxStar hx₁S (X i) (q i)
  have h2 := hfU i
  have h3 := abs_centeredDiff_sub_le hA1 hA2 hxStar hx₀ (q i) (X i)
  rw [dist_comm (q i) (X i)] at h3
  have hLr : L * dist (X i) (q i) ≤ ε / 3 := by
    have h1' : L * dist (X i) (q i) ≤ L * r := mul_le_mul_of_nonneg_left (hq_dist i).le hL_nn
    have h2' : L * r ≤ (L + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have h3' : (L + 1) * r = ε / 3 := by
      dsimp only [r]; field_simp [(by positivity : 0 < L + 1).ne']
    linarith
  have htri : |centeredDiff P η xStar (pick f) (X i) - centeredDiff P η xStar x₀ (X i)| ≤
      |centeredDiff P η xStar (pick f) (X i) - centeredDiff P η xStar (pick f) (q i)| +
      |centeredDiff P η xStar (pick f) (q i) - centeredDiff P η xStar x₀ (q i)| +
      |centeredDiff P η xStar x₀ (q i) - centeredDiff P η xStar x₀ (X i)| := by
    have hsub : centeredDiff P η xStar (pick f) (X i) - centeredDiff P η xStar x₀ (X i) =
        (centeredDiff P η xStar (pick f) (X i) - centeredDiff P η xStar (pick f) (q i)) +
        (centeredDiff P η xStar (pick f) (q i) - centeredDiff P η xStar x₀ (q i)) +
        (centeredDiff P η xStar x₀ (q i) - centeredDiff P η xStar x₀ (X i)) := by ring
    rw [hsub]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  dsimp only [Φ] at h2
  rw [← hcd_eq] at h2
  dsimp only [L] at hLr
  linarith

/-- On a separable pseudometric space, `empiricalSupExcess` over $\mathcal{F}_\eta(\delta)$ equals
`empiricalSupExcess` over the image of a countable subset $D \subseteq \mathcal{M}_\eta(\delta)$
containing $x^*$. -/
theorem exists_countable_frechetSublevel_eq_empiricalSupExcess
    {M : Type*} [PseudoMetricSpace M] [TopologicalSpace.SeparableSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hη_meas : ∀ x : M, Measurable (η x)) (hδ : 0 ≤ δ) :
    ∃ D : Set M, D.Countable ∧ xStar ∈ D ∧ D ⊆ frechetSublevel P η xStar δ ∧
      ∀ (n : ℕ) (X : Fin n → M),
        empiricalSupExcess P (frechetFunctionClass P η xStar δ) X =
          empiricalSupExcess P (centeredDiff P η xStar '' D) X := by
  obtain ⟨D, hD_count, hxD, hD_sub, happrox⟩ :=
    exists_countable_frechetSublevel_approx hA1 hA2 hxStar hδ
  refine ⟨D, hD_count, hxD, hD_sub, fun n X ↦ ?_⟩
  have hH_int : Integrable (frechetEnvelope P K β δ) P :=
    (memLp_frechetEnvelope P hP2 K β δ).integrable one_le_two
  have hm_S : ∀ f ∈ frechetFunctionClass P η xStar δ, Measurable f := by
    rintro f hf; rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, _, rfl⟩
    exact measurable_centeredDiff P η xStar x (hη_meas x) (hη_meas xStar)
  have henv_S : ∀ f ∈ frechetFunctionClass P η xStar δ, ∀ y,
      |f y| ≤ frechetEnvelope P K β δ y := fun f hf y ↦
    abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar hf y
  have hbdd_S := bddAbove_empiricalSupExcess_of_envelope P hm_S hH_int henv_S X
  have himg_sub : centeredDiff P η xStar '' D ⊆ frechetFunctionClass P η xStar δ := by
    rw [frechetFunctionClass_def]; exact Set.image_mono hD_sub
  have hbdd_D := bddAbove_empiricalSupExcess_of_envelope P
    (fun f hf ↦ hm_S f (himg_sub hf)) hH_int (fun f hf y ↦ henv_S f (himg_sub hf) y) X
  refine le_antisymm ?_ (empiricalSupExcess_mono (Set.Nonempty.image _ ⟨xStar, hxD⟩) himg_sub
    hbdd_S)
  rw [empiricalSupExcess_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_frechetFunctionClass P η xStar hδ⟩) ?_
  rintro _ ⟨_, hf, rfl⟩
  rw [mem_frechetFunctionClass] at hf
  rcases hf with ⟨x₀, hx₀, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x₁, hx₁, hpt⟩ := happrox n X x₀ hx₀ ε hε
  have hxStar' := isGeneralFrechetMean_iff.mp hxStar
  have hint0 : ∀ x : M, ∫ y, centeredDiff P η xStar x y ∂P = 0 := fun x ↦
    integral_centeredDiff_eq_zero (hxStar'.1 x) (hxStar'.1 xStar)
  have hle_D : empiricalExpectation X (centeredDiff P η xStar x₁) ≤
      empiricalSupExcess P (centeredDiff P η xStar '' D) X := by
    simpa only [hint0 x₁, sub_zero] using
      le_empiricalSupExcess hbdd_D (Set.mem_image_of_mem _ hx₁)
  have hdiff : empiricalExpectation X (centeredDiff P η xStar x₀) -
      empiricalExpectation X (centeredDiff P η xStar x₁) ≤ ε := by
    rw [← empiricalExpectation_sub, empiricalExpectation_def, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hε.le]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
            (centeredDiff P η xStar x₀ (X i) - centeredDiff P η xStar x₁ (X i))
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              |centeredDiff P η xStar x₁ (X i) - centeredDiff P η xStar x₀ (X i)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_sub_comm]; exact le_abs_self _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr hn_pos.le)
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  dsimp only
  rw [hint0 x₀, sub_zero]
  linarith

end CountableReduction

/-! ### Rademacher Chaining Constants and Entropy Bounds -/

section RademacherChaining

/-- Rademacher complexity rate coefficient under infinite-dimensional curvature entropy for
parameters $A, \zeta > 0$. -/
noncomputable def rademacherConstInf (A ζ : ℝ) : ℝ :=
  if ζ < 1 then 24 * √A / (1 - ζ)
  else if ζ = 1 then 2 + 24 * √(A + Real.log 2) + 12 * √A
  else 2 + 24 * √(A + Real.log 2) + 24 * √A / (ζ - 1)
/-- Definitional expansion of `rademacherConstInf`. -/
theorem rademacherConstInf_def (A ζ : ℝ) :
    rademacherConstInf A ζ =
      if ζ < 1 then 24 * √A / (1 - ζ)
      else if ζ = 1 then 2 + 24 * √(A + Real.log 2) + 12 * √A
      else 2 + 24 * √(A + Real.log 2) + 24 * √A / (ζ - 1) := by rfl
/-- Value of `rademacherConstInf` when $\zeta < 1$. -/
theorem rademacherConstInf_lt_one {A ζ : ℝ} (hζ : ζ < 1) :
    rademacherConstInf A ζ = 24 * √A / (1 - ζ) := by
  rw [rademacherConstInf_def, ite_eq_left_iff.mpr fun h ↦ absurd hζ h]
/-- Value of `rademacherConstInf` when $\zeta = 1$. -/
@[simp] theorem rademacherConstInf_one (A : ℝ) :
    rademacherConstInf A 1 = 2 + 24 * √(A + Real.log 2) + 12 * √A := by
  rw [rademacherConstInf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
/-- Value of `rademacherConstInf` when $1 < \zeta$. -/
theorem rademacherConstInf_gt_one {A ζ : ℝ} (hζ : 1 < ζ) :
    rademacherConstInf A ζ = 2 + 24 * √(A + Real.log 2) + 24 * √A / (ζ - 1) := by
  rw [rademacherConstInf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hζ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hζ.ne']
/-- Positivity of `rademacherConstInf` for $A > 0$ and $\zeta > 0$. -/
theorem rademacherConstInf_pos {A ζ : ℝ} (hA : 0 < A) (hζ : 0 < ζ) :
    0 < rademacherConstInf A ζ := by
  rcases lt_trichotomy ζ 1 with h | rfl | h
  · rw [rademacherConstInf_lt_one h]; exact div_pos (by positivity) (sub_pos.mpr h)
  · rw [rademacherConstInf_one]; positivity
  · rw [rademacherConstInf_gt_one h]
    have hdiv : 0 < 24 * √A / (ζ - 1) := div_pos (by positivity) (sub_pos.mpr h)
    linarith [Real.sqrt_nonneg (A + Real.log 2)]

/-- Universal constant $C_{A,\zeta}$ in the infinite-dimensional empirical concentration
inequalities. -/
noncomputable def infConvConst (A ζ : ℝ) : ℝ := 32 * (rademacherConstInf A ζ + 1)
/-- Definitional expansion of `infConvConst`. -/
theorem infConvConst_def (A ζ : ℝ) :
    infConvConst A ζ = 32 * (rademacherConstInf A ζ + 1) := by rfl
/-- Positivity of `infConvConst` for $A > 0$ and $\zeta > 0$. -/
theorem infConvConst_pos {A ζ : ℝ} (hA : 0 < A) (hζ : 0 < ζ) : 0 < infConvConst A ζ := by
  rw [infConvConst_def]; linarith [rademacherConstInf_pos hA hζ]

/-- Sample-size rate factor under curvature entropy of exponent $\zeta > 0$: $n^{-1/2}$ for
$0 < \zeta < 1$, $\max(1, \log n) / \sqrt{n}$ for $\zeta = 1$, and $n^{-1/(2\zeta)}$ for
$\zeta > 1$. -/
noncomputable def curvatureRate (ζ : ℝ) (n : ℕ) : ℝ :=
  if ζ < 1 then (√(n : ℝ))⁻¹
  else if ζ = 1 then max 1 (Real.log n) / √(n : ℝ)
  else (n : ℝ) ^ (-(1 / (2 * ζ)))
/-- Definitional expansion of `curvatureRate`. -/
theorem curvatureRate_def (ζ : ℝ) (n : ℕ) :
    curvatureRate ζ n =
      if ζ < 1 then (√(n : ℝ))⁻¹
      else if ζ = 1 then max 1 (Real.log n) / √(n : ℝ)
      else (n : ℝ) ^ (-(1 / (2 * ζ))) := by rfl
/-- Value of `curvatureRate` when $\zeta < 1$. -/
theorem curvatureRate_lt_one {ζ : ℝ} (hζ : ζ < 1) (n : ℕ) :
    curvatureRate ζ n = (√(n : ℝ))⁻¹ := by
  rw [curvatureRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hζ h]
/-- Value of `curvatureRate` when $\zeta = 1$. -/
@[simp] theorem curvatureRate_one (n : ℕ) :
    curvatureRate 1 n = max 1 (Real.log n) / √(n : ℝ) := by
  rw [curvatureRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
/-- Value of `curvatureRate` when $1 < \zeta$. -/
theorem curvatureRate_gt_one {ζ : ℝ} (hζ : 1 < ζ) (n : ℕ) :
    curvatureRate ζ n = (n : ℝ) ^ (-(1 / (2 * ζ))) := by
  rw [curvatureRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hζ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hζ.ne']
/-- Positivity of `curvatureRate` for $n \ge 1$ and $\zeta > 0$. -/
theorem curvatureRate_pos {ζ : ℝ} (hζ : 0 < ζ) (n : ℕ) [NeZero n] : 0 < curvatureRate ζ n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases lt_trichotomy ζ 1 with h | rfl | h
  · rw [curvatureRate_lt_one h]; positivity
  · rw [curvatureRate_one]
    exact div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.sqrt_pos.mpr hn)
  · rw [curvatureRate_gt_one h]; exact Real.rpow_pos_of_pos hn _
/-- For all $n \ge 1$ and $\zeta > 0$, $(\sqrt{n})^{-1} \le \mathrm{curvatureRate}\;\zeta\;n$. -/
theorem one_div_sqrt_le_curvatureRate {ζ : ℝ} (hζ : 0 < ζ) (n : ℕ) [NeZero n] :
    (√(n : ℝ))⁻¹ ≤ curvatureRate ζ n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  rcases lt_trichotomy ζ 1 with h | rfl | h
  · rw [curvatureRate_lt_one h]
  · rw [curvatureRate_one, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_max_left _ _)
  · rw [curvatureRate_gt_one h, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by
      rw [neg_le_neg_iff, one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith))

section SharedChainingHelpers

private lemma expect_sup'_eq_empiricalRademacherComplexity {M : Type*} {n : ℕ} (X : Fin n → M)
    {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ) :
    (𝔼 ε : Fin n → ℤˣ,
        ℱ.sup' (⟨0, h0⟩ : ℱ.Nonempty) (fun f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i))) =
      empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X := by
  rw [empiricalRademacherComplexity_def]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr (congr_arg (@Finset.univ (Fin n → ℤˣ)) (Subsingleton.elim _ _))
    fun ε _ ↦ Finset.sup'_eq_csSup_image ℱ (⟨0, h0⟩ : ℱ.Nonempty) _

private lemma empiricalL2Dist_diam_le_two_mul_envelope {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) {n : ℕ} (X : Fin n → M) {ℱ : Finset (M → ℝ)}
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ) :
    ∀ f ∈ ℱ, ∀ g ∈ ℱ, empiricalL2Dist X f g ≤
      2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0 := fun f hf g hg ↦ by
  let H := frechetEnvelope P K β δ
  have hf_env := abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (hℱ hf)
  have hg_env := abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (hℱ hg)
  rw [empiricalL2Dist_def, empiricalL2Dist_def,
    ← Real.sqrt_sq (mul_nonneg zero_le_two (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (by
      simpa only [empiricalExpectation_zero] using
        empiricalExpectation_mono (x := X) (f := (0 : M → ℝ)) fun _ ↦ sq_nonneg _),
    ← empiricalExpectation_const_mul]
  refine Real.sqrt_le_sqrt (empiricalExpectation_mono fun i ↦ ?_)
  have htri : |f (X i) - g (X i)| ≤ 2 * H (X i) :=
    (abs_sub _ _).trans (by linarith [hf_env (X i), hg_env (X i)])
  rw [← sq_abs (f (X i) - g (X i))]
  simpa only [Pi.zero_apply, sub_zero, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) htri 2

private lemma coveringNumber_le_externalCoveringNumber_sub {M : Type*} {n : ℕ} {X : Fin n → M}
    {S S_big : Set (EmpiricalL2 X)} (hsub : S ⊆ S_big) {u : ℝ} (hu : 0 ≤ u) :
    Metric.coveringNumber (Real.toNNReal u) S ≤
      Metric.externalCoveringNumber (Real.toNNReal (u / 2)) S_big := by
  have hu2 : Real.toNNReal u = 2 * Real.toNNReal (u / 2) := NNReal.coe_injective <| by
    push_cast; rw [Real.coe_toNNReal u hu, Real.coe_toNNReal (u / 2) (by positivity)]; ring
  rw [hu2]
  exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ S).trans
    (Metric.externalCoveringNumber_mono_set hsub)

private lemma coveringNumber_toNat_pos {X : Type*} [PseudoEMetricSpace X] {r : ℝ≥0}
    {S : Set X} (hS : S.Nonempty) (hne : Metric.coveringNumber r S ≠ ⊤) :
    (0 : ℝ) < ((Metric.coveringNumber r S).toNat : ℝ) :=
  Nat.cast_pos.mpr (ENat.toNat_pos ((Metric.coveringNumber_pos_iff (ε := r)).mpr hS).ne' hne)

private lemma externalCoveringNumber_toNat_pos {X : Type*} [PseudoEMetricSpace X] {r : ℝ≥0}
    {S : Set X} (hS : S.Nonempty) (hne : Metric.externalCoveringNumber r S ≠ ⊤) :
    (0 : ℝ) < ((Metric.externalCoveringNumber r S).toNat : ℝ) :=
  Nat.cast_pos.mpr
    (ENat.toNat_pos ((Metric.externalCoveringNumber_pos_iff (ε := r)).mpr hS).ne' hne)

private lemma coveringNumber_toNat_le_external_of_sub {M : Type*} {n : ℕ} {X : Fin n → M}
    {S S_big : Set (EmpiricalL2 X)} (hS_ne : S.Nonempty) (hsub : S ⊆ S_big)
    {u M_n : ℝ} (hu : 0 < u) (hM_pos : 0 < M_n)
    (hne_big : Metric.externalCoveringNumber (Real.toNNReal ((u / (2 * M_n)) * M_n)) S_big ≠ ⊤) :
    (0 : ℝ) < ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ∧
      ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤
        ((Metric.externalCoveringNumber (Real.toNNReal ((u / (2 * M_n)) * M_n)) S_big).toNat :
          ℝ) := by
  have hcov_le := coveringNumber_le_externalCoveringNumber_sub hsub hu.le
  rw [show u / 2 = (u / (2 * M_n)) * M_n by field_simp] at hcov_le
  obtain ⟨hne_S, hnat_le⟩ := enat_ne_top_and_toNat_le_of_le hcov_le hne_big
  exact ⟨coveringNumber_toNat_pos hS_ne hne_S, hnat_le⟩

private lemma empiricalRademacherComplexity_le_of_finset_bound {M : Type*}
    {n : ℕ} (X : Fin n → M) {𝒢 : Set (M → ℝ)} (h0 : (0 : M → ℝ) ∈ 𝒢)
    {H : M → ℝ} (henv : ∀ f ∈ 𝒢, ∀ y, |f y| ≤ H y) {B : ℝ}
    (hfin : ∀ ℱ : Finset (M → ℝ), (0 : M → ℝ) ∈ ℱ → (ℱ : Set (M → ℝ)) ⊆ 𝒢 →
      empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X ≤ B)
    (h𝒢_count : 𝒢.Countable) :
    empiricalRademacherComplexity 𝒢 X ≤ B := by
  classical
  obtain ⟨g, hg⟩ := h𝒢_count.exists_eq_range ⟨0, h0⟩
  let ℱ : ℕ → Finset (M → ℝ) := fun m ↦ insert 0 ((Finset.range m).image g)
  have hℱ0 : ∀ m, (0 : M → ℝ) ∈ ℱ m := fun m ↦ Finset.mem_insert_self 0 _
  have hℱ_sub : ∀ m, (ℱ m : Set (M → ℝ)) ⊆ 𝒢 := fun m f hf ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf_img
    · exact h0
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf_img; rw [hg]; exact mem_range_self k
  let φ : (Fin n → ℤˣ) → (M → ℝ) → ℝ :=
    fun ε f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i)
  have hbdd : ∀ ε : Fin n → ℤˣ, BddAbove (φ ε '' 𝒢) := fun ε ↦
    ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, H (X i), by
      rintro _ ⟨f, hf, rfl⟩
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hunit : |((ε i : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      calc
        ((ε i : ℤ) : ℝ) * f (X i) ≤ |((ε i : ℤ) : ℝ) * f (X i)| := le_abs_self _
        _ = |f (X i)| := by rw [abs_mul, hunit, one_mul]
        _ ≤ H (X i) := henv f hf (X i)⟩
  have htend_ε : ∀ ε : Fin n → ℤˣ,
      Tendsto (fun m ↦ (ℱ m).sup' (⟨0, hℱ0 m⟩ : (ℱ m).Nonempty) (φ ε)) atTop
        (𝓝 (sSup (φ ε '' 𝒢))) := fun ε ↦ by
    refine tendsto_atTop_isLUB (fun m₁ m₂ hm ↦
      Finset.sup'_le (⟨0, hℱ0 m₁⟩ : (ℱ m₁).Nonempty) _ fun f hf ↦ Finset.le_sup' (φ ε) (by
        rcases Finset.mem_insert.mp hf with rfl | hf_img
        · exact Finset.mem_insert_self 0 _
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf_img
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
            (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hm))))) ⟨?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact Finset.sup'_le (⟨0, hℱ0 m⟩ : (ℱ m).Nonempty) _ fun f hf ↦
        le_csSup (hbdd ε) (Set.mem_image_of_mem _ (hℱ_sub m hf))
    · intro b hb
      refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [hg] at hf
      obtain ⟨k, rfl⟩ := hf
      have hk : g k ∈ ℱ (k + 1) := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      exact (Finset.le_sup' (φ ε) hk).trans (hb ⟨k + 1, rfl⟩)
  have htend_sum : ∀ s : Finset (Fin n → ℤˣ), Tendsto
      (fun m ↦ ∑ ε ∈ s, (ℱ m).sup' (⟨0, hℱ0 m⟩ : (ℱ m).Nonempty) (φ ε)) atTop
      (𝓝 (∑ ε ∈ s, sSup (φ ε '' 𝒢))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (htend_ε a).add ih
  have htend : Tendsto
      (fun m ↦ 𝔼 ε : Fin n → ℤˣ, (ℱ m).sup' (⟨0, hℱ0 m⟩ : (ℱ m).Nonempty) (φ ε)) atTop
      (𝓝 (𝔼 ε : Fin n → ℤˣ, sSup (φ ε '' 𝒢))) := by
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (htend_sum Finset.univ).const_mul _
  have hlim_le : 𝔼 ε : Fin n → ℤˣ, sSup (φ ε '' 𝒢) ≤ B :=
    le_of_tendsto htend (Eventually.of_forall fun m ↦ by
      rw [expect_sup'_eq_empiricalRademacherComplexity X (hℱ0 m)]
      exact hfin (ℱ m) (hℱ0 m) (hℱ_sub m))
  have hbridge : empiricalRademacherComplexity 𝒢 X = 𝔼 ε : Fin n → ℤˣ, sSup (φ ε '' 𝒢) := by
    rw [empiricalRademacherComplexity_def]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr (congr_arg (@Finset.univ (Fin n → ℤˣ)) (Subsingleton.elim _ _))
      fun _ _ ↦ rfl
  exact hbridge.trans_le hlim_le

private lemma empiricalSupExcess_integral_le_of_rad_bound {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hδ : 0 ≤ δ) (n : ℕ) [NeZero n]
    {𝒢 : Set (M → ℝ)} (h𝒢_count : 𝒢.Countable) (h𝒢_meas : ∀ f ∈ 𝒢, Measurable f)
    (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) {c : ℝ} (hc_nn : 0 ≤ c)
    (hrad : ∀ X : Fin n → M,
      empiricalRademacherComplexity 𝒢 X ≤ c * empiricalL2Dist X (frechetEnvelope P K β δ) 0) :
    ∫ X : Fin n → M, empiricalSupExcess P 𝒢 X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * c * envelopeScale K (frechetStdDev P xStar) β δ := by
  let H := frechetEnvelope P K β δ
  have hH_int : Integrable H P := (memLp_frechetEnvelope P hP2 K β δ).integrable one_le_two
  have henv : ∀ f ∈ 𝒢, ∀ y, |f y| ≤ H y := fun f hf y ↦
    abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (h𝒢_sub hf) y
  have hsym := integral_empiricalSupExcess_le_two_mul_of_envelope (κ := Fin n) P h𝒢_count h𝒢_meas
    hH_int henv
  rw [populationRademacherComplexity_def] at hsym
  have hrad_int := integrable_empiricalRademacherComplexity_of_envelope (κ := Fin n)
    P h𝒢_count h𝒢_meas hH_int henv
  have hL2_int := (integrable_empiricalL2Dist_frechetEnvelope hP2 K β δ n).const_mul c
  have hint_rad : ∫ X : Fin n → M, empiricalRademacherComplexity 𝒢 X
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ c * envelopeScale K (frechetStdDev P xStar) β δ := by
    refine (integral_mono hrad_int hL2_int hrad).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_empiricalL2Dist_frechetEnvelope_le hP2 xStar hδ n) hc_nn
  exact hsym.trans ((mul_le_mul_of_nonneg_left hint_rad zero_le_two).trans_eq (by ring))

end SharedChainingHelpers

section WeakVCEntropy

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

omit [OpensMeasurableSpace M] in
/-- Under weak VC-type empirical entropy, the constant $A$ satisfies $1 \le A$. -/
theorem hasWeakVCEntropy_one_le_A {P : Measure M} {η : M → M → ℝ} {xStar : M}
    {K β A D : ℝ} (hB1 : HasWeakVCEntropy P η xStar K β A D) : 1 ≤ A := by
  rw [hasWeakVCEntropy_iff] at hB1
  rcases hB1 with ⟨hA, hD, hcov⟩
  let X : Fin 1 → M := fun _ ↦ xStar
  obtain ⟨hne, hle⟩ := hcov 1 zero_lt_one 1 X 1 zero_lt_one le_rfl
  have hS_ne : (toEmpiricalL2 X '' frechetFunctionClass P η xStar 1).Nonempty :=
    ⟨toEmpiricalL2 X 0, 0, zero_mem_frechetFunctionClass P η xStar zero_le_one, rfl⟩
  have hpos := externalCoveringNumber_toNat_pos hS_ne hne
  have h1 : (1 : ℝ) ≤ ((Metric.externalCoveringNumber
      (Real.toNNReal (1 * empiricalL2Dist X (frechetEnvelope P K β 1) 0))
      (toEmpiricalL2 X '' frechetFunctionClass P η xStar 1)).toNat : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < _)
  have hAD : 1 ≤ A ^ D := h1.trans (hle.trans_eq (by simp))
  by_contra hlt
  push Not at hlt
  linarith [Real.rpow_lt_one hA.le hlt hD]

private lemma integrableOn_sqrt_log_div {A : ℝ} (hA : 1 ≤ A) :
    IntegrableOn (fun τ : ℝ ↦ √(Real.log (A / τ))) (Set.Ioc 0 1) := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hmaj : IntegrableOn (fun τ : ℝ ↦ 1 + Real.log A - Real.log τ) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
  refine hmaj.mono' (Real.continuous_sqrt.measurable.comp
    (Real.measurable_log.comp (measurable_const.div measurable_id))).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun τ hτ ↦ ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hlog_nn : 0 ≤ Real.log (A / τ) :=
    Real.log_nonneg ((one_le_div hτ.1).mpr (hτ.2.trans hA))
  have h1 : √(Real.log (A / τ)) ≤ 1 + Real.log (A / τ) := by
    nlinarith [Real.sq_sqrt hlog_nn, sq_nonneg (√(Real.log (A / τ)) - 1 / 2)]
  rw [Real.log_div hA_pos.ne' hτ.1.ne'] at h1 ⊢; linarith

private lemma integral_sqrt_log_div_le {A : ℝ} (hA : 1 ≤ A) :
    ∫ τ in Set.Ioc (0 : ℝ) 1, √(Real.log (A / τ)) ≤ √A := by
  let f : ℝ → ℝ := fun τ ↦ √(Real.log (A / τ))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hf_int := integrableOn_sqrt_log_div hA
  have hf_sq_int : IntegrableOn (fun τ ↦ f τ ^ 2) (Set.Ioc 0 1) := by
    have hmaj : IntegrableOn (fun τ : ℝ ↦ 1 + Real.log A - Real.log τ) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
    refine hmaj.mono' ((Real.continuous_sqrt.measurable.comp
      (Real.measurable_log.comp (measurable_const.div measurable_id))).pow_const
        2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.sq_sqrt
      (Real.log_nonneg ((one_le_div hτ.1).mpr (hτ.2.trans hA))),
      Real.log_div hA_pos.ne' hτ.1.ne']
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hj := ConvexOn.map_integral_le (convexOn_pow 2) (continuousOn_id.pow 2) isClosed_Ici
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hf_int hf_sq_int
  have hf_sq_eval : ∫ τ, f τ ^ 2 ∂μ = Real.log A + 1 := by
    have hcongr : ∫ τ in Set.Ioc 0 1, f τ ^ 2 =
        ∫ τ in Set.Ioc 0 1, (Real.log A - Real.log τ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp only [f]
      rw [Real.sq_sqrt (Real.log_nonneg ((one_le_div hτ.1).mpr (hτ.2.trans hA))),
        Real.log_div hA_pos.ne' hτ.1.ne']
    rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, integral_log_from_zero]
    simp
  have hj' : (∫ τ in Set.Ioc 0 1, f τ) ^ 2 ≤ ∫ τ, f τ ^ 2 ∂μ := by
    simpa only [Function.comp_apply] using hj
  have hj'' : (∫ τ in Set.Ioc 0 1, f τ) ^ 2 ≤ A :=
    hj'.trans (hf_sq_eval.symm ▸ (by linarith [Real.log_le_sub_one_of_pos hA_pos]))
  exact Real.le_sqrt_of_sq_le hj''

private lemma empiricalRademacherComplexity_finset_le_of_weakVC {P : Measure M}
    [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β A D δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB1 : HasWeakVCEntropy P η xStar K β A D) (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M)
    {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ)
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ) :
    empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X ≤
      24 * √(A * D / n) * empiricalL2Dist X (frechetEnvelope P K β δ) 0 := by
  let M_n : ℝ := empiricalL2Dist X (frechetEnvelope P K β δ) 0
  have hM_nn : 0 ≤ M_n := empiricalL2Dist_nonneg X _ 0
  have hch := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral X ⟨0, h0⟩
    (mul_nonneg zero_le_two hM_nn)
    (empiricalL2Dist_diam_le_two_mul_envelope hP2 hA1 hA2 hxStar X hℱ)
  rw [Fintype.card_fin] at hch
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have h0_eq : empiricalL2Dist X (frechetEnvelope P K β δ) 0 = 0 := hM0.symm
    dsimp only [M_n] at hch
    rw [h0_eq, mul_zero, dudleyEntropyIntegral_of_nonpos le_rfl, mul_zero] at hch
    simpa [h0_eq] using hch
  obtain ⟨hA_pos, hD_pos, hcov⟩ := hasWeakVCEntropy_iff.mp hB1
  have hA_ge1 : 1 ≤ A := hasWeakVCEntropy_one_le_A hB1
  let S : Set (EmpiricalL2 X) := toEmpiricalL2 X '' (ℱ : Set (M → ℝ))
  have hS_ne : S.Nonempty := ⟨toEmpiricalL2 X 0, 0, h0, rfl⟩
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) (2 * M_n),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
        √D * √(Real.log (A / (u / (2 * M_n)))) := fun u hu ↦ by
    let τ : ℝ := u / (2 * M_n)
    have hτ_pos : 0 < τ := div_pos hu.1 (by positivity)
    obtain ⟨hne_big, hle_big⟩ := hcov δ hδ n X τ hτ_pos ((div_le_one (by positivity)).mpr hu.2)
    obtain ⟨hnat_pos, hnat_le⟩ :=
      coveringNumber_toNat_le_external_of_sub hS_ne (Set.image_mono hℱ) hu.1 hMpos hne_big
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤
        D * Real.log (A / τ) := by
      have h1 := Real.log_le_log hnat_pos (hnat_le.trans hle_big)
      rwa [Real.log_rpow (div_pos hA_pos hτ_pos)] at h1
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul hD_pos.le _)
  have hτ_int : IntervalIntegrable (fun τ ↦ √(Real.log (A / τ))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_sqrt_log_div hA_ge1)
  have hu_int : IntervalIntegrable (fun u ↦ √(Real.log (A / (u / (2 * M_n)))))
      volume 0 (2 * M_n) := by
    have htmp := hτ_int.comp_mul_left (c := (2 * M_n)⁻¹)
    rw [zero_div, div_inv_eq_mul, one_mul] at htmp
    simpa only [inv_mul_eq_div] using htmp
  have hrhs_int : IntegrableOn
      (fun u ↦ √D * √(Real.log (A / (u / (2 * M_n))))) (Set.Ioc 0 (2 * M_n)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hu_int).const_mul _
  have hchange : ∫ u in Set.Ioc (0 : ℝ) (2 * M_n), √D * √(Real.log (A / (u / (2 * M_n)))) =
      √D * ((2 * M_n) * ∫ τ in Set.Ioc (0 : ℝ) 1, √(Real.log (A / τ))) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_div (fun τ ↦ √(Real.log (A / τ))) (by positivity),
      zero_div, div_self (by positivity), smul_eq_mul]
  have hdud : dudleyEntropyIntegral (2 * M_n) S ≤ 2 * √(A * D) * M_n := by
    rw [dudleyEntropyIntegral_def]
    refine (setIntegral_mono_on
      (integrableOn_dudleyEntropyIntegrand_of_finite (ℱ.finite_toSet.image _) (2 * M_n))
      hrhs_int measurableSet_Ioc hpt).trans ?_
    rw [hchange]
    calc
      √D * ((2 * M_n) * ∫ τ in Set.Ioc (0 : ℝ) 1, √(Real.log (A / τ)))
        ≤ √D * ((2 * M_n) * √A) := by gcongr; exact integral_sqrt_log_div_le hA_ge1
      _ = 2 * (√A * √D) * M_n := by ring
      _ = 2 * √(A * D) * M_n := by rw [← Real.sqrt_mul hA_pos.le]
  calc
    empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X
      ≤ 12 / √(n : ℝ) * dudleyEntropyIntegral (2 * M_n) S := hch
    _ ≤ 12 / √(n : ℝ) * (2 * √(A * D) * M_n) := by gcongr
    _ = 24 * (√(A * D) / √(n : ℝ)) * M_n := by ring
    _ = 24 * √(A * D / n) * M_n := by rw [← Real.sqrt_div (mul_nonneg hA_pos.le hD_pos.le)]

/-- Finite-class empirical Rademacher chaining bound under weak VC-type entropy. -/
theorem rademacher_finset_le_of_weakVC {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A D δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M) {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ)
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ) :
    𝔼 ε : Fin n → ℤˣ,
        ℱ.sup' (⟨0, h0⟩ : ℱ.Nonempty) (fun f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i)) ≤
      24 * √(A * D / n) * empiricalL2Dist X (frechetEnvelope P K β δ) 0 := by
  rw [expect_sup'_eq_empiricalRademacherComplexity X h0]
  exact empiricalRademacherComplexity_finset_le_of_weakVC hP2 hA1 hA2 hxStar hB1 hδ n X h0 hℱ

/-- Countable-class empirical Rademacher complexity bound under weak VC-type entropy. -/
theorem empiricalRademacherComplexity_le_of_weakVC {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A D δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M) {𝒢 : Set (M → ℝ)}
    (h𝒢_count : 𝒢.Countable) (h0 : (0 : M → ℝ) ∈ 𝒢)
    (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    empiricalRademacherComplexity 𝒢 X ≤
      24 * √(A * D / n) * empiricalL2Dist X (frechetEnvelope P K β δ) 0 :=
  empiricalRademacherComplexity_le_of_finset_bound X h0
    (fun _ hf y ↦ abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (h𝒢_sub hf) y)
    (fun _ hℱ0 hℱ_sub ↦ empiricalRademacherComplexity_finset_le_of_weakVC
      hP2 hA1 hA2 hxStar hB1 hδ n X hℱ0 (hℱ_sub.trans h𝒢_sub))
    h𝒢_count

/-- Population expectation bound for `empiricalSupExcess` over a countable sublevel class under
weak VC-type entropy. -/
theorem empiricalSupExcess_integral_le_of_weakVC {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A D δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] {𝒢 : Set (M → ℝ)} (h𝒢_count : 𝒢.Countable)
    (h𝒢_meas : ∀ f ∈ 𝒢, Measurable f) (h0 : (0 : M → ℝ) ∈ 𝒢)
    (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    ∫ X : Fin n → M, empiricalSupExcess P 𝒢 X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      48 * √(A * D / n) * envelopeScale K (frechetStdDev P xStar) β δ :=
  (empiricalSupExcess_integral_le_of_rad_bound hP2 hA1 hA2 hxStar hδ.le n h𝒢_count h𝒢_meas h𝒢_sub
    (by positivity) fun X ↦ empiricalRademacherComplexity_le_of_weakVC hP2 hA1 hA2 hxStar hB1
      hδ n X h𝒢_count h0 h𝒢_sub).trans_eq (by ring)

end WeakVCEntropy

section CurvatureEntropy

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

omit [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] in
private lemma rademacher_diff_le_empiricalL2Dist {n : ℕ} [NeZero n] (X : Fin n → M)
    (ε : Fin n → ℤˣ) (f g : M → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i) -
        (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (X i)| ≤
      empiricalL2Dist X f g := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_sq : ∑ i : Fin n, ((ε i : ℤ) : ℝ) ^ 2 = n := by
    have h1 : ∀ i : Fin n, ((ε i : ℤ) : ℝ) ^ 2 = 1 := fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp [h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ ((ε i : ℤ) : ℝ)) (fun i ↦ f (X i) - g (X i))
  rw [hε_sq] at hcs
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  simp_rw [← mul_sub]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, inv_pow]
  calc
    ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (X i) - g (X i))) ^ 2
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, (f (X i) - g (X i)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (f (X i) - g (X i)) ^ 2 := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp

omit [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] in
private lemma exists_finset_cover_subset {n : ℕ} (X : Fin n → M) {ℱ : Finset (M → ℝ)}
    (h0 : (0 : M → ℝ) ∈ ℱ) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒢 : Finset (M → ℝ), (0 : M → ℝ) ∈ 𝒢 ∧ 𝒢 ⊆ ℱ ∧
      (𝒢.card : ℝ) ≤ 2 *
        ((Metric.coveringNumber (Real.toNNReal r)
          (toEmpiricalL2 X '' (ℱ : Set (M → ℝ)))).toNat : ℝ) ∧
      ∀ f ∈ ℱ, ∃ g ∈ 𝒢, empiricalL2Dist X f g ≤ r := by
  classical
  let S : Set (EmpiricalL2 X) := toEmpiricalL2 X '' (ℱ : Set (M → ℝ))
  let r₀ : ℝ≥0 := Real.toNNReal r
  have hne : Metric.coveringNumber r₀ S ≠ ⊤ :=
    ((Metric.coveringNumber_le_encard_self S).trans_lt
      (Set.encard_lt_top_iff.mpr (ℱ.finite_toSet.image _))).ne
  let C : Finset (EmpiricalL2 X) := (Metric.finite_minimalCover (ε := r₀) (A := S)).toFinset
  have hC_coe : (C : Set (EmpiricalL2 X)) = Metric.minimalCover r₀ S := Set.Finite.coe_toFinset _
  have hC_sub : (C : Set (EmpiricalL2 X)) ⊆ S := hC_coe ▸ Metric.minimalCover_subset
  have hcover : Metric.IsCover r₀ S (C : Set (EmpiricalL2 X)) :=
    hC_coe ▸ Metric.isCover_minimalCover hne
  choose pick hpick_mem hpick_eq using fun (c : EmpiricalL2 X) (hc : c ∈ C) ↦ hC_sub hc
  let 𝒢_cov : Finset (M → ℝ) := C.attach.image (fun c ↦ pick c.1 c.2)
  let 𝒢 : Finset (M → ℝ) := insert 0 𝒢_cov
  have hC_card : C.card = (Metric.coveringNumber r₀ S).toNat := by
    have henc := Metric.encard_minimalCover hne
    rw [← hC_coe, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)
  have hcov_pos : 1 ≤ (Metric.coveringNumber r₀ S).toNat := by
    have hS_ne : S.Nonempty := ⟨toEmpiricalL2 X 0, 0, h0, rfl⟩
    have hpos := coveringNumber_toNat_pos hS_ne hne
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < _)
  have hcard_le : 𝒢.card ≤ 2 * (Metric.coveringNumber r₀ S).toNat := by
    have h1 : 𝒢.card ≤ 𝒢_cov.card + 1 := Finset.card_insert_le _ _
    have h2 : 𝒢_cov.card ≤ C.attach.card := Finset.card_image_le
    rw [Finset.card_attach, hC_card] at h2; omega
  refine ⟨𝒢, Finset.mem_insert_self 0 _, Finset.insert_subset_iff.mpr
    ⟨h0, Finset.image_subset_iff.mpr fun c _ ↦ hpick_mem c.1 c.2⟩, ?_, fun f hf ↦ ?_⟩
  · have hcard_leR : (𝒢.card : ℝ) ≤ 2 * ((Metric.coveringNumber r₀ S).toNat : ℝ) := by
      exact_mod_cast hcard_le
    exact hcard_leR
  · obtain ⟨c, hc_mem, hfc⟩ :=
      Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall (Set.mem_image_of_mem _ hf))
    refine ⟨pick c hc_mem, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_attach C ⟨c, hc_mem⟩)), ?_⟩
    have hdist : dist (toEmpiricalL2 X f) c ≤ (r₀ : ℝ) := Metric.mem_closedBall.mp hfc
    rw [← hpick_eq c hc_mem, dist_toEmpiricalL2] at hdist
    exact hdist.trans_eq (Real.coe_toNNReal r hr.le)

private lemma sqrt_div_rpow_two_mul {A τ ζ : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) :
    √(A / τ ^ (2 * ζ)) = √A * τ ^ (-ζ) := by
  have hpow : τ ^ (2 * ζ) = (τ ^ ζ) ^ 2 := by
    rw [← Real.rpow_natCast (τ ^ ζ) 2, ← Real.rpow_mul hτ.le]; congr 1; ring
  rw [hpow, Real.sqrt_div hA, Real.sqrt_sq (Real.rpow_nonneg hτ.le _), div_eq_mul_inv,
    Real.rpow_neg hτ.le]

omit [OpensMeasurableSpace M] in
private lemma dudleyEntropyIntegral_split_of_curvature {P : Measure M}
    {η : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ} (hA : 0 < A)
    (hcov : ∀ (δ' : ℝ), 0 < δ' → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
      Metric.externalCoveringNumber
          (Real.toNNReal (τ * empiricalL2Dist X (frechetEnvelope P K β δ') 0))
          (toEmpiricalL2 X '' frechetFunctionClass P η xStar δ') ≠ ⊤ ∧
        Real.log ((Metric.externalCoveringNumber
            (Real.toNNReal (τ * empiricalL2Dist X (frechetEnvelope P K β δ') 0))
            (toEmpiricalL2 X '' frechetFunctionClass P η xStar δ')).toNat : ℝ) ≤ A / τ ^ (2 * ζ))
    (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M) {𝒢 : Finset (M → ℝ)} (h0 : 0 ∈ 𝒢)
    (h𝒢 : (𝒢 : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ)
    {M_n : ℝ} (hM_pos : 0 < M_n) (hM_eq : M_n = empiricalL2Dist X (frechetEnvelope P K β δ) 0)
    {τ₀ : ℝ} (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ 1)
    (hcard_le : (𝒢.card : ℝ) ≤ 2 *
      ((Metric.externalCoveringNumber (Real.toNNReal (τ₀ * M_n))
        (toEmpiricalL2 X '' frechetFunctionClass P η xStar δ)).toNat : ℝ)) :
    dudleyEntropyIntegral (2 * M_n) (toEmpiricalL2 X '' (𝒢 : Set (M → ℝ))) ≤
      (2 * M_n * τ₀) * √(Real.log 2 + A / τ₀ ^ (2 * ζ)) +
        √A * ∫ u in (2 * M_n * τ₀)..(2 * M_n), (u / (2 * M_n)) ^ (-ζ) := by
  let S : Set (EmpiricalL2 X) := toEmpiricalL2 X '' (𝒢 : Set (M → ℝ))
  let S_big : Set (EmpiricalL2 X) := toEmpiricalL2 X '' frechetFunctionClass P η xStar δ
  let r : ℝ := 2 * M_n * τ₀
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 2 * M_n := mul_le_of_le_one_right (by positivity) hτ₀_le
  have hS_ne : S.Nonempty := ⟨toEmpiricalL2 X 0, 0, h0, rfl⟩
  have hS_sub : S ⊆ S_big := Set.image_mono h𝒢
  have hint_all := integrableOn_dudleyEntropyIntegrand_of_finite
    (𝒢.finite_toSet.image (toEmpiricalL2 X)) (2 * M_n)
  have hsplit : dudleyEntropyIntegral (2 * M_n) S =
      (∫ u in Set.Ioc 0 r, √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ))) +
        ∫ u in Set.Ioc r (2 * M_n),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) := by
    rw [dudleyEntropyIntegral_def, ← Set.Ioc_union_Ioc_eq_Ioc hr_pos.le hr_le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set (Set.Ioc_subset_Ioc_right hr_le))
      (hint_all.mono_set (Set.Ioc_subset_Ioc_left hr_pos.le))
  rw [hsplit]
  obtain ⟨hne_0, hlog_0⟩ := hcov δ hδ n X τ₀ hτ₀_pos hτ₀_le
  rw [← hM_eq] at hne_0 hlog_0
  have hbig_nat_pos := externalCoveringNumber_toNat_pos (hS_ne.mono hS_sub) hne_0
  have hpiece1 : ∫ u in Set.Ioc 0 r,
      √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
      r * √(Real.log 2 + A / τ₀ ^ (2 * ζ)) := by
    refine (setIntegral_mono_on (hint_all.mono_set (Set.Ioc_subset_Ioc_right hr_le))
      (integrableOn_const (C := √(Real.log 2 + A / τ₀ ^ (2 * ζ))) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun u _ ↦ ?_).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hr_pos.le, sub_zero, smul_eq_mul])
    have hcov_card := Metric.coveringNumber_le_encard_self (ε := Real.toNNReal u) S
    have hS_encard : S.encard ≤ (𝒢.card : ℕ∞) :=
      (Set.encard_image_le _ _).trans_eq (Set.encard_coe_eq_coe_finsetCard 𝒢)
    have hcov_ne_top : Metric.coveringNumber (Real.toNNReal u) S ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 𝒢.card) (hcov_card.trans hS_encard)
    have hnat_card : ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤ 𝒢.card := by
      exact_mod_cast (ENat.toNat_le_toNat (hcov_card.trans hS_encard)
        (ENat.natCast_ne_top 𝒢.card)).trans_eq (ENat.toNat_natCast 𝒢.card)
    let N₀ := ((Metric.externalCoveringNumber (Real.toNNReal (τ₀ * M_n)) S_big).toNat : ℝ)
    exact Real.sqrt_le_sqrt <| calc
      Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)
        ≤ Real.log (2 * N₀) :=
          Real.log_le_log (coveringNumber_toNat_pos hS_ne hcov_ne_top) (hnat_card.trans hcard_le)
      _ = Real.log 2 + Real.log N₀ := Real.log_mul two_ne_zero hbig_nat_pos.ne'
      _ ≤ Real.log 2 + A / τ₀ ^ (2 * ζ) := by gcongr
  have hpiece2_int : IntervalIntegrable (fun u ↦ √A * (u / (2 * M_n)) ^ (-ζ)) volume r (2 * M_n) :=
    by
    have hτ_int : IntervalIntegrable (fun τ : ℝ ↦ √A * τ ^ (-ζ)) volume τ₀ 1 :=
      (intervalIntegral.intervalIntegrable_rpow
        (Or.inr (Set.notMem_uIcc_of_lt hτ₀_pos zero_lt_one))).const_mul _
    have htmp := hτ_int.comp_mul_left (c := (2 * M_n)⁻¹)
    rw [div_inv_eq_mul, div_inv_eq_mul, one_mul, mul_comm τ₀ (2 * M_n)] at htmp
    simpa only [inv_mul_eq_div] using htmp
  have hpiece2 : ∫ u in Set.Ioc r (2 * M_n),
      √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
      √A * ∫ u in r..(2 * M_n), (u / (2 * M_n)) ^ (-ζ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (setIntegral_mono_on (hint_all.mono_set (Set.Ioc_subset_Ioc_left hr_pos.le))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_le).mp hpiece2_int)
      measurableSet_Ioc fun u hu ↦ ?_).trans_eq (intervalIntegral.integral_of_le hr_le).symm
    let τ : ℝ := u / (2 * M_n)
    have hu_pos : 0 < u := lt_trans hr_pos hu.1
    have hτ_pos : 0 < τ := div_pos hu_pos (by positivity)
    obtain ⟨hne_big, hlog_big⟩ := hcov δ hδ n X τ hτ_pos ((div_le_one (by positivity)).mpr hu.2)
    rw [← hM_eq] at hne_big hlog_big
    obtain ⟨hnat_pos, hnat_le⟩ :=
      coveringNumber_toNat_le_external_of_sub hS_ne hS_sub hu_pos hM_pos hne_big
    exact (Real.sqrt_le_sqrt ((Real.log_le_log hnat_pos hnat_le).trans hlog_big)).trans_eq
      (sqrt_div_rpow_two_mul hA.le hτ_pos)
  exact add_le_add hpiece1 hpiece2

private lemma empiricalRademacherComplexity_split_le_of_curvature {P : Measure M}
    [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hδ : 0 < δ) (n : ℕ) [NeZero n]
    (X : Fin n → M) {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ)
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ)
    (hM_pos : 0 < empiricalL2Dist X (frechetEnvelope P K β δ) 0)
    {τ₀ : ℝ} (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ 1) :
    empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X ≤
      (12 / √(n : ℝ)) *
          ((2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0 * τ₀) *
              √(Real.log 2 + A / τ₀ ^ (2 * ζ)) +
            √A * ∫ u in (2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0 * τ₀)..
                (2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0),
              (u / (2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0)) ^ (-ζ)) +
        2 * empiricalL2Dist X (frechetEnvelope P K β δ) 0 * τ₀ := by
  obtain ⟨hA_pos, _, hcov⟩ := hasCurvatureEntropy_iff.mp hB2
  let M_n : ℝ := empiricalL2Dist X (frechetEnvelope P K β δ) 0
  let r : ℝ := 2 * M_n * τ₀
  have hr_pos : 0 < r := by positivity
  obtain ⟨𝒢, h0_𝒢, h𝒢_sub, h𝒢_card, h𝒢_cov⟩ := exists_finset_cover_subset X h0 hr_pos
  have h𝒢_class := (Finset.coe_subset.mpr h𝒢_sub).trans hℱ
  have hred : empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X ≤
      empiricalRademacherComplexity (𝒢 : Set (M → ℝ)) X + r := by
    rw [← expect_sup'_eq_empiricalRademacherComplexity X h0,
      ← expect_sup'_eq_empiricalRademacherComplexity X h0_𝒢]
    have hpt_ε : ∀ ε : Fin n → ℤˣ,
        ℱ.sup' (⟨0, h0⟩ : ℱ.Nonempty) (fun f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i)) ≤
          𝒢.sup' (⟨0, h0_𝒢⟩ : 𝒢.Nonempty)
            (fun f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i)) + r :=
      fun ε ↦ Finset.sup'_le (⟨0, h0⟩ : ℱ.Nonempty) _ fun f hf ↦ by
        obtain ⟨g, hg_mem, hfg⟩ := h𝒢_cov f hf
        have h1 := (le_abs_self _).trans (rademacher_diff_le_empiricalL2Dist X ε f g)
        have h2 := Finset.le_sup' (fun h ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * h (X i)) hg_mem
        linarith
    exact (Finset.expect_le_expect fun ε _ ↦ hpt_ε ε).trans_eq
      (by simp [Finset.expect_add_distrib])
  have hch_𝒢 := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral X ⟨0, h0_𝒢⟩
    (mul_nonneg zero_le_two hM_pos.le)
    (empiricalL2Dist_diam_le_two_mul_envelope hP2 hA1 hA2 hxStar X h𝒢_class)
  rw [Fintype.card_fin] at hch_𝒢
  have hcov_r : Metric.coveringNumber (Real.toNNReal r) (toEmpiricalL2 X '' (ℱ : Set (M → ℝ))) ≤
      Metric.externalCoveringNumber (Real.toNNReal (τ₀ * M_n))
        (toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) := by
    have h1 := coveringNumber_le_externalCoveringNumber_sub
      (Set.image_mono (f := toEmpiricalL2 X) hℱ) hr_pos.le
    rwa [show r / 2 = τ₀ * M_n by dsimp [r]; ring] at h1
  obtain ⟨hne_0, _⟩ := hcov δ hδ n X τ₀ hτ₀_pos hτ₀_le
  obtain ⟨_, hnat_r⟩ := enat_ne_top_and_toNat_le_of_le hcov_r hne_0
  have hdud_𝒢 := dudleyEntropyIntegral_split_of_curvature hA_pos hcov hδ n X h0_𝒢
    h𝒢_class hM_pos rfl hτ₀_pos hτ₀_le
    (h𝒢_card.trans (mul_le_mul_of_nonneg_left hnat_r zero_le_two))
  calc
    empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X
      ≤ empiricalRademacherComplexity (𝒢 : Set (M → ℝ)) X + r := hred
    _ ≤ 12 / √(n : ℝ) *
          dudleyEntropyIntegral (2 * M_n) (toEmpiricalL2 X '' (𝒢 : Set (M → ℝ))) + r := by gcongr
    _ ≤ _ := by gcongr

private lemma curvature_split_term1_le {A ζ M_n τ₀ : ℝ} {n : ℕ} [NeZero n]
    (_hA : 0 ≤ A) (hM : 0 ≤ M_n) (hτ₀ : 0 ≤ τ₀) (hpow : τ₀ ^ (2 * ζ) = (n : ℝ)⁻¹) :
    (12 / √(n : ℝ)) * (2 * M_n * τ₀ * √(Real.log 2 + A / τ₀ ^ (2 * ζ))) ≤
      24 * √(A + Real.log 2) * τ₀ * M_n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  have hsqrt_le : (√(n : ℝ))⁻¹ * √(Real.log 2 + A / τ₀ ^ (2 * ζ)) ≤ √(A + Real.log 2) := by
    rw [hpow, div_inv_eq_mul, ← Real.sqrt_inv (n : ℝ),
      ← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_add, mul_comm A (n : ℝ), inv_mul_cancel_left₀ hn_pos.ne']
    linarith [mul_le_of_le_one_left (Real.log_nonneg one_le_two) (inv_le_one_of_one_le₀ hn1)]
  calc
    (12 / √(n : ℝ)) * (2 * M_n * τ₀ * √(Real.log 2 + A / τ₀ ^ (2 * ζ)))
      = 24 * ((√(n : ℝ))⁻¹ * √(Real.log 2 + A / τ₀ ^ (2 * ζ))) * τ₀ * M_n := by ring
    _ ≤ 24 * √(A + Real.log 2) * τ₀ * M_n := by gcongr

private lemma empiricalRademacherComplexity_finset_le_of_curvature {P : Measure M}
    [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M)
    {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ)
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ) :
    empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X ≤
      rademacherConstInf A ζ * curvatureRate ζ n *
        empiricalL2Dist X (frechetEnvelope P K β δ) 0 := by
  let M_n : ℝ := empiricalL2Dist X (frechetEnvelope P K β δ) 0
  have hM_nn : 0 ≤ M_n := empiricalL2Dist_nonneg X _ 0
  obtain ⟨hA_pos, hζ_pos, hcov⟩ := hasCurvatureEntropy_iff.mp hB2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hch := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral X ⟨0, h0⟩
      (mul_nonneg zero_le_two hM_nn)
      (empiricalL2Dist_diam_le_two_mul_envelope hP2 hA1 hA2 hxStar X hℱ)
    have h0_eq : empiricalL2Dist X (frechetEnvelope P K β δ) 0 = 0 := hM0.symm
    dsimp only [M_n] at hch
    rw [h0_eq, mul_zero, dudleyEntropyIntegral_of_nonpos le_rfl, mul_zero] at hch
    simpa [h0_eq] using hch
  rcases lt_trichotomy ζ 1 with hζ_lt | rfl | hζ_gt
  · have hch := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral X ⟨0, h0⟩
      (mul_nonneg zero_le_two hM_nn)
      (empiricalL2Dist_diam_le_two_mul_envelope hP2 hA1 hA2 hxStar X hℱ)
    rw [Fintype.card_fin] at hch
    let S : Set (EmpiricalL2 X) := toEmpiricalL2 X '' (ℱ : Set (M → ℝ))
    have hS_ne : S.Nonempty := ⟨toEmpiricalL2 X 0, 0, h0, rfl⟩
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) (2 * M_n),
        √(Real.log ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
          √A * (u / (2 * M_n)) ^ (-ζ) := fun u hu ↦ by
      let τ : ℝ := u / (2 * M_n)
      have hτ_pos : 0 < τ := div_pos hu.1 (by positivity)
      obtain ⟨hne_big, hlog_big⟩ := hcov δ hδ n X τ hτ_pos ((div_le_one (by positivity)).mpr hu.2)
      obtain ⟨hnat_pos, hnat_le⟩ :=
        coveringNumber_toNat_le_external_of_sub hS_ne (Set.image_mono hℱ) hu.1 hMpos hne_big
      exact (Real.sqrt_le_sqrt ((Real.log_le_log hnat_pos hnat_le).trans hlog_big)).trans_eq
        (sqrt_div_rpow_two_mul hA_pos.le hτ_pos)
    have hτ_int : IntervalIntegrable (fun τ : ℝ ↦ √A * τ ^ (-ζ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hu_int : IntervalIntegrable (fun u ↦ √A * (u / (2 * M_n)) ^ (-ζ)) volume 0 (2 * M_n) := by
      have htmp := hτ_int.comp_mul_left (c := (2 * M_n)⁻¹)
      rw [zero_div, div_inv_eq_mul, one_mul] at htmp
      simpa only [inv_mul_eq_div] using htmp
    have hdud : dudleyEntropyIntegral (2 * M_n) S ≤ 2 * √A / (1 - ζ) * M_n := by
      rw [dudleyEntropyIntegral_def]
      refine (setIntegral_mono_on
        (integrableOn_dudleyEntropyIntegrand_of_finite (ℱ.finite_toSet.image _) (2 * M_n))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hu_int)
        measurableSet_Ioc hpt).trans_eq ?_
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_comp_div (fun τ : ℝ ↦ τ ^ (-ζ)) (by positivity), zero_div,
        div_self (by positivity), smul_eq_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, Real.one_rpow]
      ring
    calc
      empiricalRademacherComplexity (ℱ : Set (M → ℝ)) X
        ≤ 12 / √(n : ℝ) * dudleyEntropyIntegral (2 * M_n) S := hch
      _ ≤ 12 / √(n : ℝ) * (2 * √A / (1 - ζ) * M_n) := by gcongr
      _ = rademacherConstInf A ζ * curvatureRate ζ n * M_n := by
          rw [rademacherConstInf_lt_one hζ_lt, curvatureRate_lt_one hζ_lt]; ring
  · let τ₀ : ℝ := (√(n : ℝ))⁻¹
    have hτ₀_pos : 0 < τ₀ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hτ₀_le : τ₀ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn1)
    have hsplit := empiricalRademacherComplexity_split_le_of_curvature
      hP2 hA1 hA2 hxStar hB2 hδ n X h0 hℱ hMpos hτ₀_pos hτ₀_le
    have hτ₀_sq : τ₀ ^ (2 * (1 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [mul_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      dsimp only [τ₀]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
    have hint_log : ∫ u in (2 * M_n * τ₀)..(2 * M_n), (u / (2 * M_n)) ^ (-(1 : ℝ)) =
        M_n * Real.log n := by
      rw [intervalIntegral.integral_comp_div (fun τ : ℝ ↦ τ ^ (-(1 : ℝ))) (by positivity),
        mul_div_cancel_left₀ _ (by positivity), div_self (by positivity), smul_eq_mul]
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos hτ₀_pos zero_lt_one, one_div, inv_inv, Real.sqrt_eq_rpow,
        Real.log_rpow hn_pos]
      ring
    have h1_le : τ₀ ≤ max 1 (Real.log n) / √(n : ℝ) := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_max_left _ _)
    have hterm1 := (curvature_split_term1_le hA_pos.le hMpos.le hτ₀_pos.le hτ₀_sq).trans
      (by gcongr : 24 * √(A + Real.log 2) * τ₀ * M_n ≤
        24 * √(A + Real.log 2) * (max 1 (Real.log n) / √(n : ℝ)) * M_n)
    have hterm2 : (12 / √(n : ℝ)) * (√A * (M_n * Real.log n)) ≤
        12 * √A * (max 1 (Real.log n) / √(n : ℝ)) * M_n := by
      calc
        (12 / √(n : ℝ)) * (√A * (M_n * Real.log n))
          = 12 * √A * (Real.log n / √(n : ℝ)) * M_n := by ring
        _ ≤ 12 * √A * (max 1 (Real.log n) / √(n : ℝ)) * M_n := by gcongr; exact le_max_right _ _
    have hterm3 : 2 * M_n * τ₀ ≤ 2 * (max 1 (Real.log n) / √(n : ℝ)) * M_n := by nlinarith
    refine hsplit.trans ?_
    rw [hint_log, mul_add]
    calc
      12 / √(n : ℝ) * (2 * M_n * τ₀ * √(Real.log 2 + A / τ₀ ^ (2 * (1 : ℝ)))) +
          12 / √(n : ℝ) * (√A * (M_n * Real.log ↑n)) + 2 * M_n * τ₀
        ≤ 24 * √(A + Real.log 2) * (max 1 (Real.log n) / √(n : ℝ)) * M_n +
            12 * √A * (max 1 (Real.log n) / √(n : ℝ)) * M_n +
            2 * (max 1 (Real.log n) / √(n : ℝ)) * M_n := by linarith [hterm1, hterm2, hterm3]
      _ = rademacherConstInf A 1 * curvatureRate 1 n * M_n := by
          rw [rademacherConstInf_one, curvatureRate_one]; ring
  · let τ₀ : ℝ := (n : ℝ) ^ (-(1 / (2 * ζ)))
    have hτ₀_pos : 0 < τ₀ := Real.rpow_pos_of_pos hn_pos _
    have hτ₀_le : τ₀ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (by positivity))
    have hsplit := empiricalRademacherComplexity_split_le_of_curvature
      hP2 hA1 hA2 hxStar hB2 hδ n X h0 hℱ hMpos hτ₀_pos hτ₀_le
    have hτ₀_pow : τ₀ ^ (2 * ζ) = (n : ℝ)⁻¹ := by
      dsimp only [τ₀]
      rw [← Real.rpow_mul hn_pos.le,
        show -(1 / (2 * ζ)) * (2 * ζ) = -1 by field_simp [hζ_pos.ne'], Real.rpow_neg_one]
    have hint_rpow : ∫ u in (2 * M_n * τ₀)..(2 * M_n), (u / (2 * M_n)) ^ (-ζ) ≤
        2 * M_n * τ₀ ^ (1 - ζ) / (ζ - 1) := by
      rw [intervalIntegral.integral_comp_div (fun τ : ℝ ↦ τ ^ (-ζ)) (by positivity),
        mul_div_cancel_left₀ _ (by positivity), div_self (by positivity), smul_eq_mul,
        integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hτ₀_pos zero_lt_one⟩),
        Real.one_rpow]
      have hdiv_le : (1 - τ₀ ^ (-ζ + 1)) / (-ζ + 1) ≤ τ₀ ^ (1 - ζ) / (ζ - 1) := by
        rw [show -ζ + 1 = -(ζ - 1) by ring, div_neg, neg_div', neg_sub,
          show -(ζ - 1) = 1 - ζ by ring]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg hτ₀_pos.le (1 - ζ)]) (by linarith)
      exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring)
    have hτ₀_sqrt : (√(n : ℝ))⁻¹ * τ₀ ^ (1 - ζ) = τ₀ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
      dsimp only [τ₀]
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; have hζ_ne : ζ ≠ 0 := hζ_pos.ne'; field_simp; ring
    have hterm1 := curvature_split_term1_le hA_pos.le hMpos.le hτ₀_pos.le hτ₀_pow
    have hterm2 : (12 / √(n : ℝ)) * (√A * ∫ u in (2 * M_n * τ₀)..(2 * M_n),
        (u / (2 * M_n)) ^ (-ζ)) ≤ 24 * √A / (ζ - 1) * τ₀ * M_n :=
      calc
        (12 / √(n : ℝ)) * (√A * ∫ u in (2 * M_n * τ₀)..(2 * M_n), (u / (2 * M_n)) ^ (-ζ))
          ≤ (12 / √(n : ℝ)) * (√A * (2 * M_n * τ₀ ^ (1 - ζ) / (ζ - 1))) := by gcongr
        _ = 24 * √A / (ζ - 1) * ((√(n : ℝ))⁻¹ * τ₀ ^ (1 - ζ)) * M_n := by ring
        _ = 24 * √A / (ζ - 1) * τ₀ * M_n := by rw [hτ₀_sqrt]
    have hterm3 : 2 * M_n * τ₀ = 2 * τ₀ * M_n := by ring
    refine hsplit.trans ?_
    rw [mul_add]
    calc
      12 / √(n : ℝ) * (2 * M_n * τ₀ * √(Real.log 2 + A / τ₀ ^ (2 * ζ))) +
          12 / √(n : ℝ) * (√A * ∫ u in (2 * M_n * τ₀)..(2 * M_n), (u / (2 * M_n)) ^ (-ζ)) +
          2 * M_n * τ₀
        ≤ 24 * √(A + Real.log 2) * τ₀ * M_n + 24 * √A / (ζ - 1) * τ₀ * M_n +
            2 * τ₀ * M_n := by linarith [hterm1, hterm2, hterm3]
      _ = rademacherConstInf A ζ * curvatureRate ζ n * M_n := by
          rw [rademacherConstInf_gt_one hζ_gt, curvatureRate_gt_one hζ_gt]; dsimp [τ₀]; ring

/-- Finite-class empirical Rademacher chaining bound under curvature entropy. -/
theorem rademacher_finset_le_of_curvature {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A ζ)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M) {ℱ : Finset (M → ℝ)} (h0 : (0 : M → ℝ) ∈ ℱ)
    (hℱ : (ℱ : Set (M → ℝ)) ⊆ frechetFunctionClass P η xStar δ) :
    𝔼 ε : Fin n → ℤˣ,
        ℱ.sup' (⟨0, h0⟩ : ℱ.Nonempty) (fun f ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (X i)) ≤
      rademacherConstInf A ζ * curvatureRate ζ n *
        empiricalL2Dist X (frechetEnvelope P K β δ) 0 := by
  rw [expect_sup'_eq_empiricalRademacherComplexity X h0]
  exact empiricalRademacherComplexity_finset_le_of_curvature
    hP2 hA1 hA2 hxStar hB2 hδ n X h0 hℱ

/-- Countable-class empirical Rademacher complexity bound under curvature entropy. -/
theorem empiricalRademacherComplexity_le_of_curvature {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A ζ)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] (X : Fin n → M) {𝒢 : Set (M → ℝ)}
    (h𝒢_count : 𝒢.Countable) (h0 : (0 : M → ℝ) ∈ 𝒢)
    (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    empiricalRademacherComplexity 𝒢 X ≤
      rademacherConstInf A ζ * curvatureRate ζ n *
        empiricalL2Dist X (frechetEnvelope P K β δ) 0 :=
  empiricalRademacherComplexity_le_of_finset_bound X h0
    (fun _ hf y ↦ abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (h𝒢_sub hf) y)
    (fun _ hℱ0 hℱ_sub ↦ empiricalRademacherComplexity_finset_le_of_curvature
      hP2 hA1 hA2 hxStar hB2 hδ n X hℱ0 (hℱ_sub.trans h𝒢_sub))
    h𝒢_count

/-- Population expectation bound for `empiricalSupExcess` over a countable sublevel class under
curvature entropy. -/
theorem empiricalSupExcess_integral_le_of_curvature {P : Measure M} [IsProbabilityMeasure P]
    {η l : M → M → ℝ} {xStar : M} {K β A ζ δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A ζ)
    (hδ : 0 < δ) (n : ℕ) [NeZero n] {𝒢 : Set (M → ℝ)} (h𝒢_count : 𝒢.Countable)
    (h𝒢_meas : ∀ f ∈ 𝒢, Measurable f) (h0 : (0 : M → ℝ) ∈ 𝒢)
    (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    ∫ X : Fin n → M, empiricalSupExcess P 𝒢 X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * rademacherConstInf A ζ * curvatureRate ζ n *
        envelopeScale K (frechetStdDev P xStar) β δ := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  have hc_nn : 0 ≤ rademacherConstInf A ζ * curvatureRate ζ n :=
    mul_nonneg (rademacherConstInf_pos hB2'.1 hB2'.2.1).le (curvatureRate_pos hB2'.2.1 n).le
  refine (empiricalSupExcess_integral_le_of_rad_bound hP2 hA1 hA2 hxStar hδ.le n h𝒢_count h𝒢_meas
    h𝒢_sub hc_nn fun X ↦
      empiricalRademacherComplexity_le_of_curvature hP2 hA1 hA2 hxStar hB2 hδ n X h𝒢_count h0
        h𝒢_sub).trans_eq ?_
  ring

end CurvatureEntropy

end RademacherChaining

end Papers.arxiv_2211_17155
