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

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

/-!
# Core Definitions and Foundational Properties for Geometric-Median-of-Means

This module formalizes the core definitions, standing structural and metric-entropy assumptions,
and foundational API for Ho Yun and Byeong U. Park, *Exponential concentration for
geometric-median-of-means in non-positive curvature spaces* (`arXiv:2211.17155`), under standard
Lean axioms:

- Moments and population/empirical Fréchet means (`HasFiniteDistanceMoment`, `frechetVariance`,
  `frechetStdDev`, `frechetObjective`, `IsGeneralFrechetMean`, `empiricalFrechetObjective`,
  `IsEmpiricalFrechetMean`), plus equivalence with `TauCeti.IsFrechetBarycenter`.
- Quadruple and variance inequalities (`HasQuadrupleInequality`, `HasVarianceInequality`) and
  uniqueness of the population Fréchet mean (`eq_of_isGeneralFrechetMean_of_quadruple_variance`).
- Localized function classes, variance proxies, and envelopes (`centeredFunctional`,
  `centeredDiff`, `frechetSublevel`, `frechetFunctionClass`, `classVarianceProxySq`,
  `classVarianceProxy`, `frechetEnvelope`, `envelopeScale`, `abs_centeredDiff_le_frechetEnvelope`).
- Covering-number assumptions (`HasWeakVCEntropy`, `HasCurvatureEntropy`, `HasMetricBallEntropy`).
- Block partitions, defeat-by-fraction tournaments, geometric-median-of-means estimators,
  power-transform constants, Huber loss, and breakdown point (`BlockPartition`,
  `IsUniformBlockPartition`, `canonicalBlockPartition`, `blockObjective`, `DefeatsByFraction`,
  `Defeats`, `defeatingRegion`, `defeatingRadius`, `IsRhoGeometricMoM`, `IsGeometricMoM`,
  `powerGrowth`, `powerGeodesicGap`, `powerGeodesicInfGap`, `powerVarConst`, `powerMomSet`,
  `powerMomFactor`, `huberLoss`, `IsCorruptedAtMost`, `EstimatorBreaksAt`, `breakdownPoint`).
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal

/-! ### Moments and Population / Empirical Fréchet Means -/

section MomentsAndMeans

variable {M : Type*}

/-- A measure $P$ has finite $\alpha$-th distance moment if $y \mapsto d(x, y)^\alpha$ is
$P$-integrable for some $x \in M$. -/
def HasFiniteDistanceMoment [PseudoMetricSpace M] [MeasurableSpace M]
    (α : ℝ) (P : Measure M) : Prop :=
  ∃ x : M, Integrable (fun y ↦ dist x y ^ α) P
/-- Definitional expansion of `HasFiniteDistanceMoment`. -/
theorem hasFiniteDistanceMoment_def [PseudoMetricSpace M] [MeasurableSpace M]
    (α : ℝ) (P : Measure M) :
    HasFiniteDistanceMoment α P = ∃ x : M, Integrable (fun y ↦ dist x y ^ α) P := by rfl
/-- Characterization of `HasFiniteDistanceMoment`. -/
@[simp] theorem hasFiniteDistanceMoment_iff [PseudoMetricSpace M] [MeasurableSpace M]
    {α : ℝ} {P : Measure M} :
    HasFiniteDistanceMoment α P ↔ ∃ x : M, Integrable (fun y ↦ dist x y ^ α) P := by rfl
/-- Characterization of `HasFiniteDistanceMoment 2 P` using natural-number squares. -/
theorem hasFiniteDistanceMoment_two_iff [PseudoMetricSpace M] [MeasurableSpace M]
    {P : Measure M} :
    HasFiniteDistanceMoment 2 P ↔ ∃ x : M, Integrable (fun y ↦ dist x y ^ 2) P := by
  rw [hasFiniteDistanceMoment_iff]
  exact exists_congr fun x ↦ integrable_congr
    (Filter.Eventually.of_forall fun y ↦ Real.rpow_two (dist x y))

/-- For $\alpha > 0$ and a probability measure $P$, integrability of $y \mapsto d(x_0, y)^\alpha$
at one basepoint propagates to every $x \in M$. -/
theorem HasFiniteDistanceMoment.integrable_dist_rpow [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    (hP : HasFiniteDistanceMoment α P) (x : M) :
    Integrable (fun y ↦ dist x y ^ α) P := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hmeas : AEStronglyMeasurable (fun y ↦ dist x y ^ α) P :=
    ((continuous_const.dist continuous_id).measurable.pow_const α).aestronglyMeasurable
  have hdom : Integrable (fun y ↦ (2 : ℝ) ^ α * (dist x x₀ ^ α + dist x₀ y ^ α)) P :=
    ((integrable_const (dist x x₀ ^ α)).add hx₀).const_mul ((2 : ℝ) ^ α)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg α)]
  have htri : dist x y ≤ 2 * max (dist x x₀) (dist x₀ y) := by
    linarith [dist_triangle x x₀ y, le_max_left (dist x x₀) (dist x₀ y),
      le_max_right (dist x x₀) (dist x₀ y)]
  calc
    dist x y ^ α ≤ (2 * max (dist x x₀) (dist x₀ y)) ^ α :=
      Real.rpow_le_rpow dist_nonneg htri hα.le
    _ = (2 : ℝ) ^ α * max (dist x x₀) (dist x₀ y) ^ α :=
      Real.mul_rpow zero_le_two (le_trans dist_nonneg (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ α * (dist x x₀ ^ α + dist x₀ y ^ α) := by
      gcongr
      rcases max_choice (dist x x₀) (dist x₀ y) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg α)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg α)

/-- Finite second distance moment implies integrability of squared distance at every point. -/
theorem HasFiniteDistanceMoment.integrable_dist_sq [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 2 P) (x : M) : Integrable (fun y ↦ dist x y ^ 2) P :=
  (hP.integrable_dist_rpow zero_lt_two x).congr
    (Filter.Eventually.of_forall fun y ↦ Real.rpow_two (dist x y))

/-- Finite second distance moment implies integrability of distance at every point. -/
theorem HasFiniteDistanceMoment.integrable_dist [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 2 P) (x : M) : Integrable (fun y ↦ dist x y) P := by
  refine ((integrable_const (1 : ℝ)).add (hP.integrable_dist_sq x)).mono'
    (continuous_const.dist continuous_id).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg dist_nonneg]
  nlinarith [sq_nonneg (dist x y - 1)]

/-- Under `HasFiniteDistanceMoment 2 P` on a probability space, both $y \mapsto d(x, y)^2$ and
$y \mapsto d(x, y)$ are $P$-integrable for all $x \in M$. -/
theorem integrable_dist_sq_forall_of_hasFiniteDistanceMoment_two [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 2 P) :
    (∀ x : M, Integrable (fun y ↦ dist x y ^ 2) P) ∧
      ∀ x : M, Integrable (fun y ↦ dist x y) P :=
  ⟨hP.integrable_dist_sq, hP.integrable_dist⟩

/-- The Fréchet variance $\sigma_X^2 = \int_M d(x^*, y)^2 \, \mathrm{d}P(y)$ around $x^*$. -/
noncomputable def frechetVariance [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : ℝ := ∫ y, dist xStar y ^ 2 ∂P
/-- Definitional expansion of `frechetVariance`. -/
theorem frechetVariance_def [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : frechetVariance P xStar = ∫ y, dist xStar y ^ 2 ∂P := by rfl
/-- Nonnegativity of `frechetVariance`. -/
theorem frechetVariance_nonneg [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : 0 ≤ frechetVariance P xStar :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The Fréchet standard deviation $\sigma_X = \sqrt{\sigma_X^2}$ around $x^*$. -/
noncomputable def frechetStdDev [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : ℝ := √(frechetVariance P xStar)
/-- Definitional expansion of `frechetStdDev`. -/
theorem frechetStdDev_def [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : frechetStdDev P xStar = √(frechetVariance P xStar) := by rfl
/-- Nonnegativity of `frechetStdDev`. -/
theorem frechetStdDev_nonneg [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : 0 ≤ frechetStdDev P xStar := Real.sqrt_nonneg _
/-- Squaring `frechetStdDev` recovers `frechetVariance`. -/
@[simp] theorem frechetStdDev_sq [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (xStar : M) : frechetStdDev P xStar ^ 2 = frechetVariance P xStar :=
  Real.sq_sqrt (frechetVariance_nonneg P xStar)

/-- The population Fréchet objective $x \mapsto \int_M \eta(x, y) \, \mathrm{d}P(y)$. -/
noncomputable def frechetObjective [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (x : M) : ℝ := ∫ y, η x y ∂P
/-- Unapplied definitional expansion of `frechetObjective`. -/
theorem frechetObjective_def [MeasurableSpace M] (P : Measure M) (η : M → M → ℝ) :
    frechetObjective P η = fun x ↦ ∫ y, η x y ∂P := by rfl
/-- Pointwise evaluation of `frechetObjective`. -/
@[simp] theorem frechetObjective_apply [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (x : M) : frechetObjective P η x = ∫ y, η x y ∂P := by rfl

/-- A point $x^*$ is a general Fréchet mean of $P$ with respect to $\eta$ if every fiber
$\eta(x, \cdot)$ is $P$-integrable and $x^*$ minimizes `frechetObjective P η`. -/
def IsGeneralFrechetMean [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) : Prop :=
  (∀ x : M, Integrable (η x) P) ∧
    ∀ x : M, frechetObjective P η xStar ≤ frechetObjective P η x
/-- Characterization of `IsGeneralFrechetMean`. -/
@[simp] theorem isGeneralFrechetMean_iff [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar : M} :
    IsGeneralFrechetMean P η xStar ↔
      (∀ x : M, Integrable (η x) P) ∧
        ∀ x : M, frechetObjective P η xStar ≤ frechetObjective P η x := by rfl

/-- Equivalence between `IsGeneralFrechetMean` for $\eta(x, y) = d(x, y)^\alpha$ ($\alpha > 0$)
and `TauCeti.IsFrechetBarycenter (ENNReal.ofReal α)` for a probability measure $P$. -/
theorem isGeneralFrechetMean_dist_rpow_iff_isFrechetBarycenter [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) (xStar : M) :
    IsGeneralFrechetMean P (fun x y ↦ dist x y ^ α) xStar ↔
      TauCeti.IsFrechetBarycenter (ENNReal.ofReal α) P xStar := by
  have hp₀ : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hp_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) P := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow : ∀ z : M, TauCeti.frechetPower (ENNReal.ofReal α) P z =
      ∫⁻ y, ENNReal.ofReal (dist z y ^ α) ∂P := fun z ↦ by
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofReal hα.le]
    exact lintegral_congr fun y ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le]
  have hrad : ∀ z : M, TauCeti.frechetRadius (ENNReal.ofReal α) P z ≠ ⊤ ↔
      Integrable (fun y ↦ dist z y ^ α) P := fun z ↦ by
    have hmeas : AEStronglyMeasurable (fun y ↦ dist z y ^ α) P :=
      ((continuous_const.dist continuous_id).measurable.pow_const α).aestronglyMeasurable
    have hrpow := TauCeti.frechetRadius_rpow_eq_frechetPower hp₀ hp_top (hm z)
    rw [ENNReal.toReal_ofReal hα.le, hpow z] at hrpow
    have hnn : 0 ≤ᵐ[P] fun y : M ↦ dist z y ^ α :=
      Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg dist_nonneg α
    refine ⟨fun hfin ↦ ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩, fun hint htop ↦ ?_⟩
    · rw [← hrpow]; exact ENNReal.rpow_lt_top_of_nonneg hα.le hfin
    · have hlt : ∫⁻ y, ENNReal.ofReal (dist z y ^ α) ∂P < ⊤ :=
        (hasFiniteIntegral_iff_ofReal hnn).mp hint.2
      rw [← hrpow, htop, ENNReal.top_rpow_of_pos hα] at hlt
      exact absurd rfl hlt.ne
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le hp₀ hp_top hm,
    isGeneralFrechetMean_iff]
  constructor
  · rintro ⟨hint, hmin⟩
    refine ⟨(hrad xStar).mpr (hint xStar), fun z ↦ ?_⟩
    rw [hpow xStar, hpow z,
      ← ofReal_integral_eq_lintegral_ofReal (hint xStar)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg α),
      ← ofReal_integral_eq_lintegral_ofReal (hint z)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg α)]
    exact ENNReal.ofReal_le_ofReal (hmin z)
  · rintro ⟨hfin, hmin⟩
    have hall := HasFiniteDistanceMoment.integrable_dist_rpow hα ⟨xStar, (hrad xStar).mp hfin⟩
    refine ⟨hall, fun z ↦ ?_⟩
    have hle := hmin z
    rw [hpow xStar, hpow z,
      ← ofReal_integral_eq_lintegral_ofReal (hall xStar)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg α),
      ← ofReal_integral_eq_lintegral_ofReal (hall z)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg α)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg α)).mp hle

/-- Specialization of `isGeneralFrechetMean_dist_rpow_iff_isFrechetBarycenter` to $\alpha = 2$. -/
theorem isGeneralFrechetMean_dist_sq_iff_isFrechetBarycenter [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
    (xStar : M) :
    IsGeneralFrechetMean P (fun x y ↦ dist x y ^ 2) xStar ↔
      TauCeti.IsFrechetBarycenter 2 P xStar := by
  have heq : (fun x y : M ↦ dist x y ^ (2 : ℝ)) = fun x y ↦ dist x y ^ 2 := by
    ext x y; exact Real.rpow_two (dist x y)
  have hof : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [← heq, isGeneralFrechetMean_dist_rpow_iff_isFrechetBarycenter P zero_lt_two xStar, hof]

/-- The empirical Fréchet objective $|\kappa|^{-1} \sum_{i \in \kappa} \eta(x, X_i)$. -/
noncomputable def empiricalFrechetObjective {κ : Type*} [Fintype κ]
    (X : κ → M) (η : M → M → ℝ) (x : M) : ℝ :=
  ProbabilityTheory.empiricalExpectation X (η x)
/-- Unapplied definitional expansion of `empiricalFrechetObjective`. -/
theorem empiricalFrechetObjective_def {κ : Type*} [Fintype κ] (X : κ → M) (η : M → M → ℝ) :
    empiricalFrechetObjective X η =
      fun x ↦ ProbabilityTheory.empiricalExpectation X (η x) := by rfl
/-- Pointwise evaluation of `empiricalFrechetObjective`. -/
@[simp] theorem empiricalFrechetObjective_apply {κ : Type*} [Fintype κ]
    (X : κ → M) (η : M → M → ℝ) (x : M) :
    empiricalFrechetObjective X η x = ProbabilityTheory.empiricalExpectation X (η x) := by rfl

/-- Empirical Fréchet mean minimizing `empiricalFrechetObjective X η`. -/
def IsEmpiricalFrechetMean {κ : Type*} [Fintype κ]
    (X : κ → M) (η : M → M → ℝ) (x_n : M) : Prop :=
  ∀ x : M, empiricalFrechetObjective X η x_n ≤ empiricalFrechetObjective X η x
/-- Characterization of `IsEmpiricalFrechetMean`. -/
@[simp] theorem isEmpiricalFrechetMean_iff {κ : Type*} [Fintype κ]
    {X : κ → M} {η : M → M → ℝ} {x_n : M} :
    IsEmpiricalFrechetMean X η x_n ↔
      ∀ x : M, empiricalFrechetObjective X η x_n ≤ empiricalFrechetObjective X η x := by rfl

end MomentsAndMeans

/-! ### Quadruple and Variance Inequalities and Uniqueness of the Fréchet Mean -/

section QuadrupleAndVariance

variable {M : Type*}

/-- The quadruple inequality condition for $\eta : M \times M \to \mathbb{R}$ with nonnegative
point-separating growth function $l : M \times M \to [0, \infty)$. -/
def HasQuadrupleInequality [PseudoMetricSpace M] (η l : M → M → ℝ) : Prop :=
  (∀ y z : M, 0 ≤ l y z) ∧ (∀ y z : M, l y z = 0 ↔ y = z) ∧
    ∀ y z p q : M, η y p - η y q - η z p + η z q ≤ 2 * l y z * dist p q
/-- Characterization of `HasQuadrupleInequality`. -/
@[simp] theorem hasQuadrupleInequality_iff [PseudoMetricSpace M] {η l : M → M → ℝ} :
    HasQuadrupleInequality η l ↔
      (∀ y z : M, 0 ≤ l y z) ∧ (∀ y z : M, l y z = 0 ↔ y = z) ∧
        ∀ y z p q : M, η y p - η y q - η z p + η z q ≤ 2 * l y z * dist p q := by rfl

/-- Two-sided absolute-value bound obtained from `HasQuadrupleInequality` by swapping $p, q$. -/
theorem abs_quadruple_le [PseudoMetricSpace M] {η l : M → M → ℝ}
    (hA1 : HasQuadrupleInequality η l) (y z p q : M) :
    |η y p - η y q - η z p + η z q| ≤ 2 * l y z * dist p q := by
  rw [hasQuadrupleInequality_iff] at hA1
  refine abs_le.mpr ⟨?_, hA1.2.2 y z p q⟩
  have hswap := hA1.2.2 y z q p; rw [dist_comm q p] at hswap; linarith

/-- Under `HasQuadrupleInequality`, joint measurability of $\eta$, and finite second distance
moment of a probability measure $P$, integrability of $\eta(x^*, \cdot)$ propagates to all
$x \in M$. -/
theorem integrable_eta_of_integrable_at [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ}
    {xStar : M} (hA1 : HasQuadrupleInequality η l) (hη : Measurable (Function.uncurry η))
    (hP2 : HasFiniteDistanceMoment 2 P) (hInt : Integrable (η xStar) P) (x : M) :
    Integrable (η x) P := by
  have hmeas : AEStronglyMeasurable (η x) P :=
    (hη.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom : Integrable
      (fun y ↦ 2 * l x xStar * dist xStar y + ‖η xStar y‖ + |η x xStar - η xStar xStar|) P :=
    (((hP2.integrable_dist xStar).const_mul (2 * l x xStar)).add hInt.norm).add
      (integrable_const _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hquad := abs_quadruple_le hA1 x xStar y xStar
  rw [dist_comm y xStar] at hquad
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have heq : η x y = (η x y - η x xStar - η xStar y + η xStar xStar) + η xStar y +
      (η x xStar - η xStar xStar) := by ring
  have htri : |η x y| ≤ |η x y - η x xStar - η xStar y + η xStar xStar| + |η xStar y| +
      |η x xStar - η xStar xStar| := by
    calc
      |η x y| = |(η x y - η x xStar - η xStar y + η xStar xStar) + η xStar y +
          (η x xStar - η xStar xStar)| := congrArg abs heq
      _ ≤ |(η x y - η x xStar - η xStar y + η xStar xStar) + η xStar y| +
          |η x xStar - η xStar xStar| := abs_add_le _ _
      _ ≤ |η x y - η x xStar - η xStar y + η xStar xStar| + |η xStar y| +
          |η x xStar - η xStar xStar| := by gcongr; exact abs_add_le _ _
  linarith

/-- The variance inequality condition relating $l(x, x^*)^2$ to the $\beta$-th power of population
excess risk with $K > 0$ and $\beta \in (0, 2)$. -/
def HasVarianceInequality [MeasurableSpace M]
    (P : Measure M) (η l : M → M → ℝ) (xStar : M) (K β : ℝ) : Prop :=
  0 < K ∧ 0 < β ∧ β < 2 ∧ ∀ x : M, l x xStar ^ 2 ≤ K * (∫ y, (η x y - η xStar y) ∂P) ^ β
/-- Characterization of `HasVarianceInequality`. -/
@[simp] theorem hasVarianceInequality_iff [MeasurableSpace M]
    {P : Measure M} {η l : M → M → ℝ} {xStar : M} {K β : ℝ} :
    HasVarianceInequality P η l xStar K β ↔
      0 < K ∧ 0 < β ∧ β < 2 ∧
        ∀ x : M, l x xStar ^ 2 ≤ K * (∫ y, (η x y - η xStar y) ∂P) ^ β := by rfl

/-- Uniqueness of the population Fréchet mean under `HasQuadrupleInequality` and
`HasVarianceInequality`. -/
theorem eq_of_isGeneralFrechetMean_of_quadruple_variance [PseudoMetricSpace M]
    [MeasurableSpace M] {P : Measure M} {η l : M → M → ℝ} {xStar xStar' : M} {K β : ℝ}
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hx : IsGeneralFrechetMean P η xStar) (hx' : IsGeneralFrechetMean P η xStar') :
    xStar' = xStar := by
  rw [hasQuadrupleInequality_iff] at hA1; rw [hasVarianceInequality_iff] at hA2
  rw [isGeneralFrechetMean_iff] at hx hx'
  have hint_diff : ∫ y, (η xStar' y - η xStar y) ∂P = 0 := by
    rw [integral_sub (hx'.1 xStar') (hx.1 xStar)]
    have h1 := hx.2 xStar'; have h2 := hx'.2 xStar
    simp only [frechetObjective_apply] at h1 h2; linarith
  have hvar := hA2.2.2.2 xStar'
  rw [hint_diff, Real.zero_rpow hA2.2.1.ne', mul_zero] at hvar
  exact (hA1.2.1 xStar' xStar).mp (sq_eq_zero_iff.mp (le_antisymm hvar (sq_nonneg _)))

end QuadrupleAndVariance

/-! ### Centered Functionals, Sublevel Classes, Variance Proxy, and Envelope Bound -/

section LocalizedClasses

variable {M : Type*}

/-- The centered functional $\eta_c(x, y) = \eta(x, y) - \int_M \eta(x, z) \, \mathrm{d}P(z)$. -/
noncomputable def centeredFunctional [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (x y : M) : ℝ := η x y - ∫ z, η x z ∂P
/-- Unapplied definitional expansion of `centeredFunctional`. -/
theorem centeredFunctional_def [MeasurableSpace M] (P : Measure M) (η : M → M → ℝ) :
    centeredFunctional P η = fun x y ↦ η x y - ∫ z, η x z ∂P := by rfl
/-- Pointwise evaluation of `centeredFunctional`. -/
@[simp] theorem centeredFunctional_apply [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (x y : M) :
    centeredFunctional P η x y = η x y - ∫ z, η x z ∂P := by rfl

/-- The centered difference $f_\eta(x, y) = \eta_c(x, y) - \eta_c(x^*, y)$ relative to $x^*$. -/
noncomputable def centeredDiff [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar x y : M) : ℝ :=
  centeredFunctional P η x y - centeredFunctional P η xStar y
/-- Unapplied definitional expansion of `centeredDiff`. -/
theorem centeredDiff_def [MeasurableSpace M] (P : Measure M) (η : M → M → ℝ) (xStar : M) :
    centeredDiff P η xStar =
      fun x y ↦ centeredFunctional P η x y - centeredFunctional P η xStar y := by rfl
/-- Pointwise evaluation of `centeredDiff`. -/
@[simp] theorem centeredDiff_apply [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar x y : M) :
    centeredDiff P η xStar x y =
      centeredFunctional P η x y - centeredFunctional P η xStar y := by rfl
/-- At $x = x^*$, the centered difference function vanishes identically. -/
@[simp] theorem centeredDiff_self [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) :
    centeredDiff P η xStar xStar = 0 := by ext; simp

/-- Four-point integral representation of `centeredDiff` under a probability measure $P$. -/
theorem centeredDiff_eq_integral [MeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {η : M → M → ℝ} {xStar x : M} (hx : Integrable (η x) P) (hxStar : Integrable (η xStar) P)
    (y : M) :
    centeredDiff P η xStar x y = ∫ z, (η x y - η x z - η xStar y + η xStar z) ∂P := by
  have heq : (fun z ↦ η x y - η x z - η xStar y + η xStar z) =
      fun z ↦ (η x y - η xStar y) - (η x z - η xStar z) := by ext; ring
  have hsub_int : Integrable (fun z ↦ η x z - η xStar z) P := hx.sub hxStar
  rw [heq, integral_sub (integrable_const _) hsub_int, integral_const, integral_sub hx hxStar]
  simp only [probReal_univ, one_smul, centeredDiff_apply, centeredFunctional_apply]; ring

/-- Every centered difference function has $P$-integral zero under a probability measure $P$. -/
theorem integral_centeredDiff_eq_zero [MeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {η : M → M → ℝ} {xStar x : M}
    (hx : Integrable (η x) P) (hxStar : Integrable (η xStar) P) :
    ∫ y, centeredDiff P η xStar x y ∂P = 0 := by
  have hc1 : Integrable (centeredFunctional P η x) P := by
    rw [centeredFunctional_def]; exact hx.sub (integrable_const _)
  have hc2 : Integrable (centeredFunctional P η xStar) P := by
    rw [centeredFunctional_def]; exact hxStar.sub (integrable_const _)
  have heq : (fun y ↦ centeredDiff P η xStar x y) =
      fun y ↦ centeredFunctional P η x y - centeredFunctional P η xStar y := by ext; simp
  rw [heq, integral_sub hc1 hc2]
  simp only [centeredFunctional_apply]
  rw [integral_sub hx (integrable_const _), integral_sub hxStar (integrable_const _)]
  simp

/-- The excess-risk sublevel set
$\mathcal{M}_\eta(\delta) = \{x \in M : \int_M (\eta(x, y) - \eta(x^*, y)) \, \mathrm{d}P(y)
\le \delta\}$. -/
def frechetSublevel [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) : Set M :=
  {x : M | ∫ y, (η x y - η xStar y) ∂P ≤ δ}
/-- Definitional expansion of `frechetSublevel`. -/
theorem frechetSublevel_def [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    frechetSublevel P η xStar δ = {x : M | ∫ y, (η x y - η xStar y) ∂P ≤ δ} := by rfl
/-- Membership characterization for `frechetSublevel`. -/
@[simp] theorem mem_frechetSublevel [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar x : M} {δ : ℝ} :
    x ∈ frechetSublevel P η xStar δ ↔ ∫ y, (η x y - η xStar y) ∂P ≤ δ := by rfl
/-- For $\delta \ge 0$, $x^*$ lies in `frechetSublevel P η xStar δ`. -/
theorem mem_frechetSublevel_self [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) {δ : ℝ} (hδ : 0 ≤ δ) :
    xStar ∈ frechetSublevel P η xStar δ := by simp [hδ]
/-- Monotonicity of `frechetSublevel` in $\delta$. -/
theorem frechetSublevel_mono [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    frechetSublevel P η xStar δ₁ ⊆ frechetSublevel P η xStar δ₂ :=
  fun _ hx ↦ by rw [mem_frechetSublevel] at hx ⊢; exact le_trans hx hδ

/-- The localized centered-difference function class
$\mathcal{F}_\eta(\delta) = \{f_\eta(x, \cdot) : x \in \mathcal{M}_\eta(\delta)\}$. -/
noncomputable def frechetFunctionClass [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) : Set (M → ℝ) :=
  centeredDiff P η xStar '' frechetSublevel P η xStar δ
/-- Definitional expansion of `frechetFunctionClass`. -/
theorem frechetFunctionClass_def [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    frechetFunctionClass P η xStar δ =
      centeredDiff P η xStar '' frechetSublevel P η xStar δ := by rfl
/-- Membership characterization for `frechetFunctionClass`. -/
@[simp] theorem mem_frechetFunctionClass [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar : M} {δ : ℝ} {f : M → ℝ} :
    f ∈ frechetFunctionClass P η xStar δ ↔
      ∃ x ∈ frechetSublevel P η xStar δ, centeredDiff P η xStar x = f := by rfl
/-- For $\delta \ge 0$, the zero function belongs to `frechetFunctionClass P η xStar δ`. -/
theorem zero_mem_frechetFunctionClass [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : M → ℝ) ∈ frechetFunctionClass P η xStar δ := by
  rw [mem_frechetFunctionClass]
  exact ⟨xStar, mem_frechetSublevel_self P η xStar hδ, centeredDiff_self P η xStar⟩
/-- Monotonicity of `frechetFunctionClass` in $\delta$. -/
theorem frechetFunctionClass_mono [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    frechetFunctionClass P η xStar δ₁ ⊆ frechetFunctionClass P η xStar δ₂ := by
  rw [frechetFunctionClass_def, frechetFunctionClass_def]
  exact Set.image_mono (frechetSublevel_mono P η xStar hδ)

/-- The squared localized variance proxy
$\sigma_\eta^2(\delta) = \sup_{x \in \mathcal{M}_\eta(\delta)} \int_M f_\eta(x, y)^2 \,
\mathrm{d}P(y)$. -/
noncomputable def classVarianceProxySq [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) : ℝ :=
  sSup ((fun x ↦ ∫ y, centeredDiff P η xStar x y ^ 2 ∂P) '' frechetSublevel P η xStar δ)
/-- Definitional expansion of `classVarianceProxySq`. -/
theorem classVarianceProxySq_def [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    classVarianceProxySq P η xStar δ =
      sSup ((fun x ↦ ∫ y, centeredDiff P η xStar x y ^ 2 ∂P) '' frechetSublevel P η xStar δ) := by
  rfl
/-- Nonnegativity of `classVarianceProxySq`. -/
theorem classVarianceProxySq_nonneg [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    0 ≤ classVarianceProxySq P η xStar δ := by
  rw [classVarianceProxySq_def]
  apply Real.sSup_nonneg; rintro _ ⟨x, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The localized variance proxy $\sigma_\eta(\delta) = \sqrt{\sigma_\eta^2(\delta)}$. -/
noncomputable def classVarianceProxy [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) : ℝ :=
  √(classVarianceProxySq P η xStar δ)
/-- Definitional expansion of `classVarianceProxy`. -/
theorem classVarianceProxy_def [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    classVarianceProxy P η xStar δ = √(classVarianceProxySq P η xStar δ) := by rfl
/-- Nonnegativity of `classVarianceProxy`. -/
theorem classVarianceProxy_nonneg [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    0 ≤ classVarianceProxy P η xStar δ := Real.sqrt_nonneg _
/-- Squaring `classVarianceProxy` recovers `classVarianceProxySq`. -/
@[simp] theorem classVarianceProxy_sq [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (δ : ℝ) :
    classVarianceProxy P η xStar δ ^ 2 = classVarianceProxySq P η xStar δ :=
  Real.sq_sqrt (classVarianceProxySq_nonneg P η xStar δ)

/-- The envelope function
$H_{\delta, \eta}(y) = 2 \sqrt{K \delta^\beta} \int_M d(y, z) \, \mathrm{d}P(z)$. -/
noncomputable def frechetEnvelope [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (K β δ : ℝ) (y : M) : ℝ := 2 * √(K * δ ^ β) * ∫ z, dist y z ∂P
/-- Unapplied definitional expansion of `frechetEnvelope`. -/
theorem frechetEnvelope_def [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (K β δ : ℝ) :
    frechetEnvelope P K β δ = fun y ↦ 2 * √(K * δ ^ β) * ∫ z, dist y z ∂P := by rfl
/-- Pointwise evaluation of `frechetEnvelope`. -/
@[simp] theorem frechetEnvelope_apply [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (K β δ : ℝ) (y : M) :
    frechetEnvelope P K β δ y = 2 * √(K * δ ^ β) * ∫ z, dist y z ∂P := by rfl
/-- Nonnegativity of `frechetEnvelope`. -/
theorem frechetEnvelope_nonneg [PseudoMetricSpace M] [MeasurableSpace M]
    (P : Measure M) (K β δ : ℝ) (y : M) : 0 ≤ frechetEnvelope P K β δ y :=
  mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (integral_nonneg fun _ ↦ dist_nonneg)

/-- The envelope second-moment scale $\bar\sigma(\delta) = 4 \sqrt{K \sigma_X^2 \delta^\beta}$. -/
noncomputable def envelopeScale (K σ_X β δ : ℝ) : ℝ := 4 * √(K * σ_X ^ 2 * δ ^ β)
/-- Definitional expansion of `envelopeScale`. -/
theorem envelopeScale_def (K σ_X β δ : ℝ) :
    envelopeScale K σ_X β δ = 4 * √(K * σ_X ^ 2 * δ ^ β) := by rfl
/-- Nonnegativity of `envelopeScale`. -/
theorem envelopeScale_nonneg (K σ_X β δ : ℝ) : 0 ≤ envelopeScale K σ_X β δ :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
/-- Squared value of `envelopeScale` for $K \ge 0$ and $\delta \ge 0$. -/
theorem envelopeScale_sq {K σ_X β δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    envelopeScale K σ_X β δ ^ 2 = 16 * K * σ_X ^ 2 * δ ^ β := by
  rw [envelopeScale_def, mul_pow,
    Real.sq_sqrt (mul_nonneg (mul_nonneg hK (sq_nonneg σ_X)) (Real.rpow_nonneg hδ β))]
  ring

/-- Pointwise two-sided envelope bound $|f_\eta(x, y)| \le H_{\delta, \eta}(y)$ for every
$x \in \mathcal{M}_\eta(\delta)$ under `HasQuadrupleInequality` and `HasVarianceInequality`. -/
theorem abs_centeredDiff_le_frechetEnvelope [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ}
    {xStar x : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hx : x ∈ frechetSublevel P η xStar δ) (y : M) :
    |centeredDiff P η xStar x y| ≤ frechetEnvelope P K β δ y := by
  have hA1' := hasQuadrupleInequality_iff.mp hA1
  have hA2' := hasVarianceInequality_iff.mp hA2
  rw [isGeneralFrechetMean_iff] at hxStar; rw [mem_frechetSublevel] at hx
  have hexcess : 0 ≤ ∫ z, (η x z - η xStar z) ∂P := by
    rw [integral_sub (hxStar.1 x) (hxStar.1 xStar)]
    have hmin := hxStar.2 x; simp only [frechetObjective_apply] at hmin; linarith
  have hl_sq : l x xStar ^ 2 ≤ K * δ ^ β :=
    (hA2'.2.2.2 x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hexcess hx hA2'.2.1.le) hA2'.1.le)
  have hl_le : l x xStar ≤ √(K * δ ^ β) := by
    rw [← Real.sqrt_sq (hA1'.1 x xStar)]; exact Real.sqrt_le_sqrt hl_sq
  have hint_quad : Integrable (fun z ↦ η x y - η x z - η xStar y + η xStar z) P := by
    have heq : (fun z ↦ η x y - η x z - η xStar y + η xStar z) =
        fun z ↦ (η x y - η xStar y) - (η x z - η xStar z) := by ext; ring
    rw [heq]; exact (integrable_const _).sub ((hxStar.1 x).sub (hxStar.1 xStar))
  rw [centeredDiff_eq_integral (hxStar.1 x) (hxStar.1 xStar) y, frechetEnvelope_apply]
  have hint_nonneg : 0 ≤ ∫ z, dist y z ∂P := integral_nonneg fun _ ↦ dist_nonneg
  calc
    |∫ z, (η x y - η x z - η xStar y + η xStar z) ∂P|
      ≤ ∫ z, |η x y - η x z - η xStar y + η xStar z| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, (2 * l x xStar * dist y z) ∂P :=
      integral_mono hint_quad.abs ((hP2.integrable_dist y).const_mul _)
        fun z ↦ abs_quadruple_le hA1 x xStar y z
    _ = 2 * l x xStar * ∫ z, dist y z ∂P := integral_const_mul _ _
    _ ≤ 2 * √(K * δ ^ β) * ∫ z, dist y z ∂P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le zero_le_two) hint_nonneg

/-- One-sided envelope bound $f_\eta(x, y) \le H_{\delta, \eta}(y)$ on
$\mathcal{M}_\eta(\delta)$. -/
theorem centeredDiff_le_frechetEnvelope [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ}
    {xStar x : M} {K β δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hx : x ∈ frechetSublevel P η xStar δ) (y : M) :
    centeredDiff P η xStar x y ≤ frechetEnvelope P K β δ y :=
  le_of_abs_le (abs_centeredDiff_le_frechetEnvelope hP2 hA1 hA2 hxStar hx y)

/-- Pointwise absolute envelope bound $|f(y)| \le H_{\delta, \eta}(y)$ for every
$f \in \mathcal{F}_\eta(\delta)$. -/
theorem abs_apply_le_frechetEnvelope [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ}
    {xStar : M} {K β δ : ℝ} {f : M → ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hf : f ∈ frechetFunctionClass P η xStar δ)
    (y : M) : |f y| ≤ frechetEnvelope P K β δ y := by
  rw [mem_frechetFunctionClass] at hf
  rcases hf with ⟨x, hx, rfl⟩
  exact abs_centeredDiff_le_frechetEnvelope hP2 hA1 hA2 hxStar hx y

end LocalizedClasses

/-! ### Empirical and Metric Entropy Conditions -/

section EntropyConditions

variable {M : Type*} [PseudoMetricSpace M]

/-- Weak VC-type empirical covering-number condition: for $A, D > 0$, all $\delta > 0$, nonempty
samples $X : \mathrm{Fin}\,n \to M$, and $\tau \in (0, 1]$, the empirical $L^2(P_n)$ external
covering number of $\mathcal{F}_\eta(\delta)$ at scale $\tau \|H_{\delta, \eta}\|_{2, P_n}$ is
finite and at most $(A / \tau)^D$. -/
def HasWeakVCEntropy [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (K β A D : ℝ) : Prop :=
  0 < A ∧ 0 < D ∧
    ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
      Metric.externalCoveringNumber
          (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
          (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) ≠ ⊤ ∧
        ((Metric.externalCoveringNumber
            (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
            (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ)).toNat : ℝ) ≤
          (A / τ) ^ D
/-- Characterization of `HasWeakVCEntropy`. -/
@[simp] theorem hasWeakVCEntropy_iff [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar : M} {K β A D : ℝ} :
    HasWeakVCEntropy P η xStar K β A D ↔ 0 < A ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
        Metric.externalCoveringNumber
            (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
            (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) ≠ ⊤ ∧
          ((Metric.externalCoveringNumber
              (Real.toNNReal
                (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
              (ProbabilityTheory.toEmpiricalL2 X ''
                frechetFunctionClass P η xStar δ)).toNat : ℝ) ≤ (A / τ) ^ D := by rfl

/-- Natural-number witness characterization of `HasWeakVCEntropy`. -/
theorem hasWeakVCEntropy_iff_exists_nat [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar : M} {K β A D : ℝ} :
    HasWeakVCEntropy P η xStar K β A D ↔ 0 < A ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
        ∃ N : ℕ,
          Metric.externalCoveringNumber
              (Real.toNNReal
                (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
              (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) = (N : ℕ∞) ∧
          (N : ℝ) ≤ (A / τ) ^ D := by
  rw [hasWeakVCEntropy_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun δ ↦ imp_congr_right fun _ ↦ forall_congr' fun n ↦
      forall_congr' fun _ ↦ forall_congr' fun X ↦ forall_congr' fun τ ↦
        imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  generalize Metric.externalCoveringNumber
    (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
    (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) = c
  exact ⟨fun ⟨hne, hle⟩ ↦ ⟨c.toNat, (ENat.natCast_toNat hne).symm, hle⟩,
    fun ⟨N, hN, hle⟩ ↦ by rw [hN]; exact ⟨ENat.natCast_ne_top N, by simpa using hle⟩⟩

/-- Infinite-dimensional curvature-complexity empirical covering-number condition: for
$A, \zeta > 0$, all $\delta > 0$, nonempty samples $X : \mathrm{Fin}\,n \to M$, and
$\tau \in (0, 1]$, the empirical $L^2(P_n)$ external covering number is finite and its logarithm
is at most $A / \tau^{2 \zeta}$. -/
def HasCurvatureEntropy [MeasurableSpace M]
    (P : Measure M) (η : M → M → ℝ) (xStar : M) (K β A ζ : ℝ) : Prop :=
  0 < A ∧ 0 < ζ ∧
    ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
      Metric.externalCoveringNumber
          (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
          (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) ≠ ⊤ ∧
        Real.log ((Metric.externalCoveringNumber
            (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
            (ProbabilityTheory.toEmpiricalL2 X ''
              frechetFunctionClass P η xStar δ)).toNat : ℝ) ≤ A / τ ^ (2 * ζ)
/-- Characterization of `HasCurvatureEntropy`. -/
@[simp] theorem hasCurvatureEntropy_iff [MeasurableSpace M]
    {P : Measure M} {η : M → M → ℝ} {xStar : M} {K β A ζ : ℝ} :
    HasCurvatureEntropy P η xStar K β A ζ ↔ 0 < A ∧ 0 < ζ ∧
      ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) [NeZero n] (X : Fin n → M) (τ : ℝ), 0 < τ → τ ≤ 1 →
        Metric.externalCoveringNumber
            (Real.toNNReal (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
            (ProbabilityTheory.toEmpiricalL2 X '' frechetFunctionClass P η xStar δ) ≠ ⊤ ∧
          Real.log ((Metric.externalCoveringNumber
              (Real.toNNReal
                (τ * ProbabilityTheory.empiricalL2Dist X (frechetEnvelope P K β δ) 0))
              (ProbabilityTheory.toEmpiricalL2 X ''
                frechetFunctionClass P η xStar δ)).toNat : ℝ) ≤ A / τ ^ (2 * ζ) := by rfl

/-- Metric-ball covering-number condition around $x^*$: for $A_1, D_1 > 0$ and $0 < \tau \le r$,
the external $\tau$-covering number of $\bar B(x^*, r)$ is finite and at most
$(A_1 r / \tau)^{D_1}$. -/
def HasMetricBallEntropy (xStar : M) (A₁ D₁ : ℝ) : Prop :=
  0 < A₁ ∧ 0 < D₁ ∧ ∀ r τ : ℝ, 0 < τ → τ ≤ r →
    Metric.externalCoveringNumber (Real.toNNReal τ) (Metric.closedBall xStar r) ≠ ⊤ ∧
      ((Metric.externalCoveringNumber
          (Real.toNNReal τ) (Metric.closedBall xStar r)).toNat : ℝ) ≤ (A₁ * r / τ) ^ D₁
/-- Characterization of `HasMetricBallEntropy`. -/
@[simp] theorem hasMetricBallEntropy_iff {xStar : M} {A₁ D₁ : ℝ} :
    HasMetricBallEntropy xStar A₁ D₁ ↔ 0 < A₁ ∧ 0 < D₁ ∧ ∀ r τ : ℝ, 0 < τ → τ ≤ r →
      Metric.externalCoveringNumber (Real.toNNReal τ) (Metric.closedBall xStar r) ≠ ⊤ ∧
        ((Metric.externalCoveringNumber
            (Real.toNNReal τ) (Metric.closedBall xStar r)).toNat : ℝ) ≤
          (A₁ * r / τ) ^ D₁ := by rfl

/-- Monotonicity transfer for `ℕ∞` covering numbers: if $c_1 \le c_2$ and $c_2 \ne \top$, then
$c_1 \ne \top$ and $(c_1.\mathrm{toNat} : \mathbb{R}) \le (c_2.\mathrm{toNat} : \mathbb{R})$. -/
theorem enat_ne_top_and_toNat_le_of_le {c₁ c₂ : ℕ∞} (hle : c₁ ≤ c₂) (hc₂ : c₂ ≠ ⊤) :
    c₁ ≠ ⊤ ∧ (c₁.toNat : ℝ) ≤ (c₂.toNat : ℝ) :=
  ⟨ne_top_of_le_ne_top hc₂ hle, by exact_mod_cast ENat.toNat_le_toNat hle hc₂⟩

end EntropyConditions

/-! ### Block Partitions, Defeat Tournaments, and Geometric-Median-of-Means -/

/-- A family of $k$ nonempty pairwise-disjoint sample blocks inside $\mathrm{Fin}\,n$. -/
structure BlockPartition (n k : ℕ) where
  /-- The family of $k$ blocks of sample indices. -/
  blocks : Fin k → Finset (Fin n)
  /-- Every block is nonempty. -/
  nonempty : ∀ j : Fin k, (blocks j).Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwise_disjoint : Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (blocks j₁) (blocks j₂)

/-- Extensionality for `BlockPartition`. -/
@[ext] theorem BlockPartition.ext {n k : ℕ} {B₁ B₂ : BlockPartition n k}
    (h : ∀ j : Fin k, B₁.blocks j = B₂.blocks j) : B₁ = B₂ := by
  cases B₁; cases B₂; simp only [mk.injEq]; exact funext h
/-- Every block in a `BlockPartition` has positive cardinality. -/
theorem BlockPartition.card_pos {n k : ℕ} (B : BlockPartition n k) (j : Fin k) :
    0 < (B.blocks j).card := (B.nonempty j).card_pos
/-- The sum of block cardinalities in `BlockPartition n k` is at most $n$. -/
theorem BlockPartition.sum_card_le {n k : ℕ} (B : BlockPartition n k) :
    ∑ j : Fin k, (B.blocks j).card ≤ n := by
  rw [← Finset.card_biUnion (s := Finset.univ) (fun j₁ _ j₂ _ hne ↦ B.pairwise_disjoint hne)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
/-- The number of blocks $k$ in a `BlockPartition n k` is at most $n$. -/
theorem BlockPartition.le_n {n k : ℕ} (B : BlockPartition n k) : k ≤ n := by
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ j : Fin k, (B.blocks j).card := Finset.sum_le_sum fun j _ ↦ B.card_pos j
    _ ≤ n := B.sum_card_le

/-- A `BlockPartition n k` is uniform of block size $m$ if every block has size $m$ and the
blocks exhaust all $n$ indices. -/
def IsUniformBlockPartition {n k : ℕ} (B : BlockPartition n k) (m : ℕ) : Prop :=
  (∀ j : Fin k, (B.blocks j).card = m) ∧ ∑ j : Fin k, (B.blocks j).card = n
/-- Characterization of `IsUniformBlockPartition`. -/
@[simp] theorem isUniformBlockPartition_iff {n k : ℕ} {B : BlockPartition n k} {m : ℕ} :
    IsUniformBlockPartition B m ↔
      (∀ j : Fin k, (B.blocks j).card = m) ∧ ∑ j : Fin k, (B.blocks j).card = n := by rfl
/-- In a uniform block partition of `Fin n` into $k$ blocks of size $m$, $k \cdot m = n$. -/
theorem IsUniformBlockPartition.mul_eq {n k m : ℕ} {B : BlockPartition n k}
    (h : IsUniformBlockPartition B m) : k * m = n := by
  rw [isUniformBlockPartition_iff] at h
  have hsum := h.2
  simp only [h.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

private def canonicalBlockEmb (k m : ℕ) (j : Fin k) : Fin m ↪ Fin (k * m) where
  toFun r := ⟨j.1 * m + r.1, by
    calc
      j.1 * m + r.1 < j.1 * m + m := Nat.add_lt_add_left r.isLt _
      _ = (j.1 + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt j.isLt)⟩
  inj' r₁ r₂ heq := Fin.ext (Nat.add_left_cancel (Fin.mk.inj heq))

/-- Canonical contiguous partition of `Fin (k * m)` into $k$ blocks of size $m > 0$. -/
def canonicalBlockPartition (k m : ℕ) [NeZero m] : BlockPartition (k * m) k where
  blocks j := Finset.univ.map (canonicalBlockEmb k m j)
  nonempty j := ⟨canonicalBlockEmb k m j ⟨0, NeZero.pos m⟩,
    Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
  pairwise_disjoint := fun j₁ j₂ hne ↦ by
    change Disjoint (Finset.univ.map (canonicalBlockEmb k m j₁))
      (Finset.univ.map (canonicalBlockEmb k m j₂))
    rw [Finset.disjoint_left]
    intro _ h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨r₂, _, heq⟩
    have hm : 0 < m := NeZero.pos m
    have hval : j₂.1 * m + r₂.1 = j₁.1 * m + r₁.1 := Fin.mk.inj heq
    have hd₁ : (j₁.1 * m + r₁.1) / m = j₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r₁.isLt, add_zero]
    have hd₂ : (j₂.1 * m + r₂.1) / m = j₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r₂.isLt, add_zero]
    exact hne (Fin.ext (by rw [← hd₁, ← hval, hd₂]))
/-- `canonicalBlockPartition k m` is a uniform block partition of block size $m$. -/
theorem isUniformBlockPartition_canonicalBlockPartition (k m : ℕ) [NeZero m] :
    IsUniformBlockPartition (canonicalBlockPartition k m) m := by
  rw [isUniformBlockPartition_iff]; simp [canonicalBlockPartition]

section Tournament

variable {M : Type*} {n k : ℕ}

/-- Within-block empirical Fréchet objective
$F_{n, j}(x) = |\mathcal{B}_j|^{-1} \sum_{i \in \mathcal{B}_j} \eta(x, X_i)$. -/
noncomputable def blockObjective
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (j : Fin k) (x : M) : ℝ :=
  ((B.blocks j).card : ℝ)⁻¹ * ∑ i ∈ B.blocks j, η x (X i)
/-- Unapplied definitional expansion of `blockObjective`. -/
theorem blockObjective_def
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (j : Fin k) :
    blockObjective B X η j =
      fun x ↦ ((B.blocks j).card : ℝ)⁻¹ * ∑ i ∈ B.blocks j, η x (X i) := by rfl
/-- Pointwise evaluation of `blockObjective`. -/
@[simp] theorem blockObjective_apply
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (j : Fin k) (x : M) :
    blockObjective B X η j x = ((B.blocks j).card : ℝ)⁻¹ * ∑ i ∈ B.blocks j, η x (X i) := by rfl

/-- Identification of `blockObjective` with `empiricalFrechetObjective` on `B.blocks j`. -/
theorem blockObjective_eq_empiricalFrechetObjective
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (j : Fin k) (x : M) :
    blockObjective B X η j x =
      empiricalFrechetObjective (fun i : B.blocks j ↦ X i.1) η x := by
  rw [blockObjective_apply, empiricalFrechetObjective_apply,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_coe, ← Finset.sum_attach]
  rfl

/-- Point $a$ defeats $b$ by fraction $\rho$ if $F_{n, j}(a) \le \rho F_{n, j}(b)$ on strictly
more than $k / 2$ blocks. -/
def DefeatsByFraction
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (a b : M) : Prop :=
  (k : ℝ) / 2 < ((Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j a ≤ ρ * blockObjective B X η j b).card : ℝ)
/-- Characterization of `DefeatsByFraction`. -/
@[simp] theorem defeatsByFraction_iff
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {ρ : ℝ} {a b : M} :
    DefeatsByFraction B X η ρ a b ↔ (k : ℝ) / 2 < ((Finset.univ.filter fun j : Fin k ↦
      blockObjective B X η j a ≤ ρ * blockObjective B X η j b).card : ℝ) := by rfl
/-- Natural-number cardinality characterization of `DefeatsByFraction`. -/
theorem defeatsByFraction_iff_nat
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {ρ : ℝ} {a b : M} :
    DefeatsByFraction B X η ρ a b ↔
      k < 2 * (Finset.univ.filter fun j : Fin k ↦
        blockObjective B X η j a ≤ ρ * blockObjective B X η j b).card := by
  rw [defeatsByFraction_iff, div_lt_iff₀ zero_lt_two]; norm_cast; rw [mul_comm]

/-- Point $a$ defeats $b$ if $F_{n, j}(a) \le F_{n, j}(b)$ on strictly more than $k / 2$
blocks. -/
def Defeats (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (a b : M) : Prop :=
  DefeatsByFraction B X η 1 a b
/-- Definitional expansion of `Defeats`. -/
theorem defeats_def (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (a b : M) :
    Defeats B X η a b = DefeatsByFraction B X η 1 a b := by rfl
/-- Characterization of `Defeats`. -/
@[simp] theorem defeats_iff {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {a b : M} :
    Defeats B X η a b ↔ (k : ℝ) / 2 < ((Finset.univ.filter fun j : Fin k ↦
      blockObjective B X η j a ≤ blockObjective B X η j b).card : ℝ) := by simp [defeats_def]
/-- Natural-number cardinality characterization of `Defeats`. -/
theorem defeats_iff_nat {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {a b : M} :
    Defeats B X η a b ↔ k < 2 * (Finset.univ.filter fun j : Fin k ↦
      blockObjective B X η j a ≤ blockObjective B X η j b).card := by
  simpa [one_mul, defeats_def] using
    defeatsByFraction_iff_nat (B := B) (X := X) (η := η) (ρ := 1) (a := a) (b := b)

/-- The $x$-defeating-by-$\rho$ region $S_{\rho, x} = \{a \in M : \text{`DefeatsByFraction` } \rho
\, a \, x\}$. -/
def defeatingRegion (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) :
    Set M := {a : M | DefeatsByFraction B X η ρ a x}
/-- Definitional expansion of `defeatingRegion`. -/
theorem defeatingRegion_def
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) :
    defeatingRegion B X η ρ x = {a : M | DefeatsByFraction B X η ρ a x} := by rfl
/-- Membership characterization for `defeatingRegion`. -/
@[simp] theorem mem_defeatingRegion
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {ρ : ℝ} {x a : M} :
    a ∈ defeatingRegion B X η ρ x ↔ DefeatsByFraction B X η ρ a x := by rfl

/-- The $x$-defeating-by-$\rho$ radius $r_{\rho, x} = \sup_{a \in S_{\rho, x}} d(x, a)$. -/
noncomputable def defeatingRadius [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) : ℝ :=
  Metric.circumradius (defeatingRegion B X η ρ x) x
/-- Definitional expansion of `defeatingRadius`. -/
theorem defeatingRadius_def [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) :
    defeatingRadius B X η ρ x = Metric.circumradius (defeatingRegion B X η ρ x) x := by rfl
/-- Nonnegativity of `defeatingRadius`. -/
theorem defeatingRadius_nonneg [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) :
    0 ≤ defeatingRadius B X η ρ x := by
  rw [defeatingRadius_def]; exact Metric.circumradius_nonneg _ _

/-- A point $x_{\rho, MM}$ is a $\rho$-geometric-median-of-means estimator if its defeating
region is bounded and minimizes `defeatingRadius` among all points with bounded defeating
region. -/
def IsRhoGeometricMoM [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (xMM : M) : Prop :=
  Bornology.IsBounded (defeatingRegion B X η ρ xMM) ∧
    ∀ x : M, Bornology.IsBounded (defeatingRegion B X η ρ x) →
      defeatingRadius B X η ρ xMM ≤ defeatingRadius B X η ρ x
/-- Characterization of `IsRhoGeometricMoM`. -/
@[simp] theorem isRhoGeometricMoM_iff [PseudoMetricSpace M]
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {ρ : ℝ} {xMM : M} :
    IsRhoGeometricMoM B X η ρ xMM ↔ Bornology.IsBounded (defeatingRegion B X η ρ xMM) ∧
      ∀ x : M, Bornology.IsBounded (defeatingRegion B X η ρ x) →
        defeatingRadius B X η ρ xMM ≤ defeatingRadius B X η ρ x := by rfl
/-- Unconditional global-minimization form of `IsRhoGeometricMoM` when all defeating regions are
bounded. -/
theorem isRhoGeometricMoM_iff_forall_le_of_isBounded [PseudoMetricSpace M]
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {ρ : ℝ} {xMM : M}
    (hbdd : ∀ x : M, Bornology.IsBounded (defeatingRegion B X η ρ x)) :
    IsRhoGeometricMoM B X η ρ xMM ↔
      ∀ x : M, defeatingRadius B X η ρ xMM ≤ defeatingRadius B X η ρ x := by
  rw [isRhoGeometricMoM_iff]
  exact ⟨fun h x ↦ h.2 x (hbdd x), fun h ↦ ⟨hbdd xMM, fun x _ ↦ h x⟩⟩

/-- Geometric-median-of-means estimator (`IsRhoGeometricMoM` at $\rho = 1$). -/
def IsGeometricMoM [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (xMM : M) : Prop :=
  IsRhoGeometricMoM B X η 1 xMM
/-- Definitional expansion of `IsGeometricMoM`. -/
theorem isGeometricMoM_def [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (xMM : M) :
    IsGeometricMoM B X η xMM = IsRhoGeometricMoM B X η 1 xMM := by rfl
/-- Characterization of `IsGeometricMoM`. -/
@[simp] theorem isGeometricMoM_iff [PseudoMetricSpace M]
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {xMM : M} :
    IsGeometricMoM B X η xMM ↔ Bornology.IsBounded (defeatingRegion B X η 1 xMM) ∧
      ∀ x : M, Bornology.IsBounded (defeatingRegion B X η 1 x) →
        defeatingRadius B X η 1 xMM ≤ defeatingRadius B X η 1 x := by simp [isGeometricMoM_def]
/-- Unconditional global-minimization form of `IsGeometricMoM` when all $1$-defeating regions are
bounded. -/
theorem isGeometricMoM_iff_forall_le_of_isBounded [PseudoMetricSpace M]
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {xMM : M}
    (hbdd : ∀ x : M, Bornology.IsBounded (defeatingRegion B X η 1 x)) :
    IsGeometricMoM B X η xMM ↔
      ∀ x : M, defeatingRadius B X η 1 xMM ≤ defeatingRadius B X η 1 x := by
  rw [isGeometricMoM_def]; exact isRhoGeometricMoM_iff_forall_le_of_isBounded hbdd

/-- For $\eta(u, v) = d(u, v)^\alpha$ ($\alpha > 0$) and $k > 0$, every $\rho$-defeating region
is metrically bounded. -/
theorem isBounded_defeatingRegion_dist_rpow [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) {α : ℝ} (hα : 0 < α) (hk : 0 < k) (ρ : ℝ) (x : M) :
    Bornology.IsBounded (defeatingRegion B X (fun u v ↦ dist u v ^ α) ρ x) := by
  let g : Fin k → ℝ := fun j ↦
    (((B.blocks j).card : ℝ) * max ρ 0 *
      blockObjective B X (fun u v ↦ dist u v ^ α) j x) ^ (1 / α) +
      (B.blocks j).sup' (B.nonempty j) fun i ↦ dist x (X i)
  let U : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) g
  refine Metric.isBounded_iff_subset_closedBall x |>.mpr ⟨U, fun a ha ↦ ?_⟩
  rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at ha
  have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦
      blockObjective B X (fun u v ↦ dist u v ^ α) j a ≤
        ρ * blockObjective B X (fun u v ↦ dist u v ^ α) j x).card :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha; exact Nat.not_lt_zero k ha
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hj_le : blockObjective B X (fun u v ↦ dist u v ^ α) j a ≤
      ρ * blockObjective B X (fun u v ↦ dist u v ^ α) j x := (Finset.mem_filter.mp hj).2
  obtain ⟨i₀, hi₀⟩ := B.nonempty j
  have hcard_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
  have hobj_nn : 0 ≤ blockObjective B X (fun u v ↦ dist u v ^ α) j x :=
    mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg α)
  have hterm : dist a (X i₀) ^ α ≤ (B.blocks j).card * max ρ 0 *
      blockObjective B X (fun u v ↦ dist u v ^ α) j x := by
    have hsingle : dist a (X i₀) ^ α ≤ ∑ i ∈ B.blocks j, dist a (X i) ^ α :=
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg dist_nonneg α) hi₀
    have hsum_eq : ∑ i ∈ B.blocks j, dist a (X i) ^ α =
        (B.blocks j).card * blockObjective B X (fun u v ↦ dist u v ^ α) j a := by
      rw [blockObjective_apply, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    calc
      dist a (X i₀) ^ α ≤ (B.blocks j).card * blockObjective B X (fun u v ↦ dist u v ^ α) j a :=
        hsingle.trans_eq hsum_eq
      _ ≤ (B.blocks j).card * (ρ * blockObjective B X (fun u v ↦ dist u v ^ α) j x) :=
        mul_le_mul_of_nonneg_left hj_le hcard_pos.le
      _ ≤ (B.blocks j).card * (max ρ 0 * blockObjective B X (fun u v ↦ dist u v ^ α) j x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left ρ 0) hobj_nn) hcard_pos.le
      _ = (B.blocks j).card * max ρ 0 * blockObjective B X (fun u v ↦ dist u v ^ α) j x :=
        (mul_assoc _ _ _).symm
  have hdist_i₀ : dist a (X i₀) ≤ ((B.blocks j).card * max ρ 0 *
      blockObjective B X (fun u v ↦ dist u v ^ α) j x) ^ (1 / α) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg α) hterm
      (one_div_nonneg.mpr hα.le)
    rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
  rw [Metric.mem_closedBall, dist_comm]
  calc
    dist x a ≤ dist x (X i₀) + dist (X i₀) a := dist_triangle x (X i₀) a
    _ = dist a (X i₀) + dist x (X i₀) := by rw [dist_comm (X i₀) a, add_comm]
    _ ≤ g j := add_le_add hdist_i₀ (Finset.le_sup' (fun i ↦ dist x (X i)) hi₀)
    _ ≤ U := Finset.le_sup' g (Finset.mem_univ j)

/-- Specialization of `isBounded_defeatingRegion_dist_rpow` to $\eta(u, v) = d(u, v)^2$. -/
theorem isBounded_defeatingRegion_dist_sq [PseudoMetricSpace M]
    (B : BlockPartition n k) (X : Fin n → M) (hk : 0 < k) (ρ : ℝ) (x : M) :
    Bornology.IsBounded (defeatingRegion B X (fun u v ↦ dist u v ^ 2) ρ x) := by
  have heq : (fun u v : M ↦ dist u v ^ (2 : ℝ)) = fun u v ↦ dist u v ^ 2 := by
    ext u v; exact Real.rpow_two (dist u v)
  rw [← heq]; exact isBounded_defeatingRegion_dist_rpow B X zero_lt_two hk ρ x

/-- When $k > 0$, every point defeats itself. -/
theorem defeats_self (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (hk : 0 < k)
    (x : M) : Defeats B X η x x := by
  rw [defeats_iff_nat]
  have hcard : (Finset.univ.filter fun j : Fin k ↦
      blockObjective B X η j x ≤ blockObjective B X η j x).card = k := by simp
  rw [hcard]; omega

/-- If $a$ defeats $b$ by fraction $\rho > 0$ and $b$ defeats $a$ by fraction $1 / \rho$, then
$F_{n, j}(a) = \rho F_{n, j}(b)$ on at least one block $j$. -/
theorem exists_block_eq_of_defeatsByFraction_both {B : BlockPartition n k} {X : Fin n → M}
    {η : M → M → ℝ} {ρ : ℝ} {a b : M} (hρ : 0 < ρ)
    (hab : DefeatsByFraction B X η ρ a b) (hba : DefeatsByFraction B X η (1 / ρ) b a) :
    ∃ j : Fin k, blockObjective B X η j a = ρ * blockObjective B X η j b := by
  rw [defeatsByFraction_iff_nat] at hab hba
  let S₁ := Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j a ≤ ρ * blockObjective B X η j b
  let S₂ := Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j b ≤ (1 / ρ) * blockObjective B X η j a
  have hunion : (S₁ ∪ S₂).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hsum : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card :=
    Finset.card_union_add_card_inter S₁ S₂
  have hinter : 0 < (S₁ ∩ S₂).card := by
    have h1 : k < 2 * S₁.card := hab
    have h2 : k < 2 * S₂.card := hba
    change 0 < (S₁ ∩ S₂).card
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hinter
  have hj₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
  have hj₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
  refine ⟨j, le_antisymm hj₁ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hj₂ hρ.le
  rwa [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul] at hmul

/-- If $a$ and $b$ defeat each other, then $F_{n, j}(a) = F_{n, j}(b)$ on at least one block. -/
theorem exists_block_eq_of_defeats_both {B : BlockPartition n k} {X : Fin n → M}
    {η : M → M → ℝ} {a b : M} (hab : Defeats B X η a b) (hba : Defeats B X η b a) :
    ∃ j : Fin k, blockObjective B X η j a = blockObjective B X η j b := by
  rw [defeats_def] at hab
  have hba' : DefeatsByFraction B X η (1 / 1) b a := by simpa [defeats_def] using hba
  obtain ⟨j, hj⟩ := exists_block_eq_of_defeatsByFraction_both zero_lt_one hab hba'
  exact ⟨j, by simpa using hj⟩

/-- Monotonicity of `DefeatsByFraction` in $\rho$ when block objectives at $b$ are nonnegative. -/
theorem defeatsByFraction_mono {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ}
    {ρ₁ ρ₂ : ℝ} {a b : M} (hρ : ρ₁ ≤ ρ₂) (hb : ∀ j : Fin k, 0 ≤ blockObjective B X η j b)
    (h : DefeatsByFraction B X η ρ₁ a b) : DefeatsByFraction B X η ρ₂ a b := by
  rw [defeatsByFraction_iff_nat] at h ⊢
  refine lt_of_lt_of_le h (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj ↦ ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans (mul_le_mul_of_nonneg_right hρ (hb j))

/-- When $k$ is odd and $\rho > 0$, either $a$ defeats $b$ by fraction $\rho$ or $b$ defeats $a$
by fraction $1 / \rho$. -/
theorem defeatsByFraction_or_inv (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ)
    {ρ : ℝ} (hk : Odd k) (hρ : 0 < ρ) (a b : M) :
    DefeatsByFraction B X η ρ a b ∨ DefeatsByFraction B X η (1 / ρ) b a := by
  simp only [defeatsByFraction_iff_nat]
  let S₁ := Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j a ≤ ρ * blockObjective B X η j b
  let S₂ := Finset.univ.filter fun j : Fin k ↦
    blockObjective B X η j b ≤ (1 / ρ) * blockObjective B X η j a
  have hcov : S₁ ∪ S₂ = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
    rcases le_total (blockObjective B X η j a) (ρ * blockObjective B X η j b) with h | h
    · exact Or.inl h
    · right
      have hmul := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hρ.le)
      rwa [← mul_assoc, one_div_mul_cancel hρ.ne', one_mul] at hmul
  have hsum : k ≤ S₁.card + S₂.card := by
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
      _ = (S₁ ∪ S₂).card := by rw [hcov]
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  rcases hk with ⟨m, rfl⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  change 2 * S₁.card ≤ 2 * m + 1 at h1
  change 2 * S₂.card ≤ 2 * m + 1 at h2
  omega

end Tournament

/-! ### Power-Transform Metric Constants, Huber Loss, and Breakdown Point -/

/-- Growth function $l_\alpha(y, z) = \alpha 2^{-\alpha + 1} d(y, z)^{\alpha - 1}$ for
$\eta = d^\alpha$. -/
noncomputable def powerGrowth {M : Type*} [PseudoMetricSpace M] (α : ℝ) (y z : M) : ℝ :=
  α * (2 : ℝ) ^ (-α + 1) * dist y z ^ (α - 1)
/-- Unapplied definitional expansion of `powerGrowth`. -/
theorem powerGrowth_def {M : Type*} [PseudoMetricSpace M] (α : ℝ) :
    powerGrowth (M := M) α = fun y z ↦ α * (2 : ℝ) ^ (-α + 1) * dist y z ^ (α - 1) := by rfl
/-- Pointwise evaluation of `powerGrowth`. -/
@[simp] theorem powerGrowth_apply {M : Type*} [PseudoMetricSpace M] (α : ℝ) (y z : M) :
    powerGrowth α y z = α * (2 : ℝ) ^ (-α + 1) * dist y z ^ (α - 1) := by rfl
/-- At $\alpha = 2$, `powerGrowth 2` coincides with `dist`. -/
theorem powerGrowth_two {M : Type*} [PseudoMetricSpace M] (y z : M) :
    powerGrowth 2 y z = dist y z := by
  rw [powerGrowth_apply]
  have h1 : (-2 + 1 : ℝ) = -1 := by norm_num
  have h2 : (2 - 1 : ℝ) = 1 := by norm_num
  rw [h1, h2, Real.rpow_neg_one, Real.rpow_one]; ring

/-- Pointwise geodesic separation ratio $b_\alpha(x)$ along the canonical $\mathrm{CAT}(0)$
geodesic from $x^*$ to $x$. -/
noncomputable def powerGeodesicGap {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] (P : Measure M) (α : ℝ) (xStar x : M) : ℝ :=
  sSup ((fun t : ℝ ↦
    (frechetObjective P (fun u y ↦ dist u y ^ α) (TauCeti.catZeroGeodesic xStar x t) -
        (t ^ (α / 2) + (1 - t) ^ (α / 2)) *
          frechetObjective P (fun u y ↦ dist u y ^ α) xStar) /
      (t ^ (α / 2) * dist x xStar ^ α)) '' Set.Ioc 0 1)
/-- Definitional expansion of `powerGeodesicGap`. -/
theorem powerGeodesicGap_def {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] (P : Measure M) (α : ℝ) (xStar x : M) :
    powerGeodesicGap P α xStar x = sSup ((fun t : ℝ ↦
      (frechetObjective P (fun u y ↦ dist u y ^ α) (TauCeti.catZeroGeodesic xStar x t) -
          (t ^ (α / 2) + (1 - t) ^ (α / 2)) *
            frechetObjective P (fun u y ↦ dist u y ^ α) xStar) /
        (t ^ (α / 2) * dist x xStar ^ α)) '' Set.Ioc 0 1) := by rfl

/-- Uniform geodesic separation constant
$B_\alpha = \inf_{x \in M \setminus \{x^*\}} b_\alpha(x)$. -/
noncomputable def powerGeodesicInfGap {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] (P : Measure M) (α : ℝ) (xStar : M) : ℝ :=
  sInf (powerGeodesicGap P α xStar '' {x : M | x ≠ xStar})
/-- Definitional expansion of `powerGeodesicInfGap`. -/
theorem powerGeodesicInfGap_def {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] (P : Measure M) (α : ℝ) (xStar : M) :
    powerGeodesicInfGap P α xStar =
      sInf (powerGeodesicGap P α xStar '' {x : M | x ≠ xStar}) := by rfl

/-- Power-transform variance-inequality constant
$K_\alpha = \alpha^2 2^{-2\alpha + 2} B_\alpha^{-2 + 2/\alpha}$. -/
noncomputable def powerVarConst (α B_α : ℝ) : ℝ :=
  α ^ 2 * (2 : ℝ) ^ (-2 * α + 2) * B_α ^ (-2 + 2 / α)
/-- Definitional expansion of `powerVarConst`. -/
theorem powerVarConst_def (α B_α : ℝ) :
    powerVarConst α B_α = α ^ 2 * (2 : ℝ) ^ (-2 * α + 2) * B_α ^ (-2 + 2 / α) := by rfl
/-- At $\alpha = 2$ and $B_2 = 1$, $K_2 = 1$. -/
@[simp] theorem powerVarConst_two_one : powerVarConst 2 1 = 1 := by
  rw [powerVarConst_def]; norm_num

/-- Feasible value set defining the $\rho$-median-of-means power constant $M_{\alpha, \rho}$. -/
def powerMomSet (α ρ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > (0 : ℝ),
    ρ ≤ (1 - (1 + δ) ^ (1 - α / 2) * (1 - t) ^ (α / 2)) /
        ((1 + δ) ^ (1 - α / 2) * t ^ (α / 2)) ∧
    v = δ ^ (1 - α / 2) * t ^ (α / 2) * (1 - t) ^ (α / 2)}
/-- Definitional expansion of `powerMomSet`. -/
theorem powerMomSet_def (α ρ : ℝ) :
    powerMomSet α ρ = {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > (0 : ℝ),
      ρ ≤ (1 - (1 + δ) ^ (1 - α / 2) * (1 - t) ^ (α / 2)) /
          ((1 + δ) ^ (1 - α / 2) * t ^ (α / 2)) ∧
      v = δ ^ (1 - α / 2) * t ^ (α / 2) * (1 - t) ^ (α / 2)} := by rfl
/-- Membership characterization for `powerMomSet`. -/
@[simp] theorem mem_powerMomSet {α ρ v : ℝ} :
    v ∈ powerMomSet α ρ ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > (0 : ℝ),
      ρ ≤ (1 - (1 + δ) ^ (1 - α / 2) * (1 - t) ^ (α / 2)) /
          ((1 + δ) ^ (1 - α / 2) * t ^ (α / 2)) ∧
      v = δ ^ (1 - α / 2) * t ^ (α / 2) * (1 - t) ^ (α / 2) := by rfl

/-- The $\rho$-median-of-means power constant
$M_{\alpha, \rho} = \sup(\text{`powerMomSet` } \alpha \, \rho)$. -/
noncomputable def powerMomFactor (α ρ : ℝ) : ℝ := sSup (powerMomSet α ρ)
/-- Definitional expansion of `powerMomFactor`. -/
theorem powerMomFactor_def (α ρ : ℝ) : powerMomFactor α ρ = sSup (powerMomSet α ρ) := by rfl
/-- At $\alpha = 2$ and $\rho \le 1$, $M_{2, \rho} = 1 / 4$. -/
theorem powerMomFactor_two {ρ : ℝ} (hρ : ρ ≤ 1) : powerMomFactor 2 ρ = 1 / 4 := by
  rw [powerMomFactor_def]
  have hmem : (1 / 4 : ℝ) ∈ powerMomSet 2 ρ := by
    rw [mem_powerMomSet]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, by norm_num; exact hρ, by norm_num⟩
  have hub : ∀ v ∈ powerMomSet 2 ρ, v ≤ 1 / 4 := by
    intro v hv; rw [mem_powerMomSet] at hv
    rcases hv with ⟨t, _, δ, _, _, rfl⟩
    have h1 : (1 - (2 : ℝ) / 2) = 0 := by norm_num
    have h2 : ((2 : ℝ) / 2) = 1 := by norm_num
    rw [h1, h2, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
    nlinarith [sq_nonneg (t - 1 / 2)]
  exact le_antisymm (csSup_le ⟨1 / 4, hmem⟩ hub) (le_csSup ⟨1 / 4, hub⟩ hmem)

/-- The Huber loss $L_\delta(x) = x^2 / 2$ for $x \le \delta$ and $\delta(x - \delta / 2)$ for
$x > \delta$. -/
noncomputable def huberLoss (δ x : ℝ) : ℝ :=
  if x ≤ δ then x ^ 2 / 2 else δ * (x - δ / 2)
/-- Unapplied definitional expansion of `huberLoss`. -/
theorem huberLoss_def (δ : ℝ) :
    huberLoss δ = fun x ↦ if x ≤ δ then x ^ 2 / 2 else δ * (x - δ / 2) := by rfl
/-- Pointwise evaluation of `huberLoss`. -/
@[simp] theorem huberLoss_apply (δ x : ℝ) :
    huberLoss δ x = if x ≤ δ then x ^ 2 / 2 else δ * (x - δ / 2) := by rfl
/-- Nonnegativity of `huberLoss` for $\delta \ge 0$. -/
theorem huberLoss_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ huberLoss δ x := by
  rw [huberLoss_apply]
  split_ifs with h
  · positivity
  · have hx : δ < x := not_le.mp h
    exact mul_nonneg hδ (by linarith)

section BreakdownDefs

/-- Sample $X'$ differs from $X$ on at most $\ell$ coordinates. -/
noncomputable def IsCorruptedAtMost {M : Type*} {n : ℕ} (ℓ : ℕ) (X X' : Fin n → M) : Prop :=
  (@Finset.filter (Fin n) (fun i : Fin n ↦ X i ≠ X' i) (Classical.decPred _) Finset.univ).card ≤ ℓ
/-- Characterization of `IsCorruptedAtMost`. -/
theorem isCorruptedAtMost_iff' {M : Type*} {n : ℕ} {ℓ : ℕ} {X X' : Fin n → M} :
    IsCorruptedAtMost ℓ X X' ↔
      (@Finset.filter (Fin n) (fun i : Fin n ↦ X i ≠ X' i)
        (Classical.decPred _) Finset.univ).card ≤ ℓ := by rfl
/-- Characterization of `IsCorruptedAtMost` under any `[DecidableEq M]` instance. -/
@[simp] theorem isCorruptedAtMost_iff {M : Type*} [DecidableEq M] {n : ℕ} {ℓ : ℕ}
    {X X' : Fin n → M} :
    IsCorruptedAtMost ℓ X X' ↔
      (Finset.univ.filter fun i : Fin n ↦ X i ≠ X' i).card ≤ ℓ := by
  rw [isCorruptedAtMost_iff', Finset.filter_congr_decidable]

/-- The geometric-median-of-means estimator associated with `(B, η)` breaks down at $\ell$ sample
corruptions if some dataset $X$ admits arbitrarily distant geometric-median-of-means values after
modifying at most $\ell$ entries. -/
def EstimatorBreaksAt {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (η : M → M → ℝ) (ℓ : ℕ) : Prop :=
  ∃ X : Fin n → M, ∀ R : ℝ, ∃ X' : Fin n → M, ∃ xMM xMM' : M,
    IsCorruptedAtMost ℓ X X' ∧ IsGeometricMoM B X η xMM ∧
      IsGeometricMoM B X' η xMM' ∧ R < dist xMM xMM'
/-- Characterization of `EstimatorBreaksAt`. -/
@[simp] theorem estimatorBreaksAt_iff {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    {B : BlockPartition n k} {η : M → M → ℝ} {ℓ : ℕ} :
    EstimatorBreaksAt B η ℓ ↔ ∃ X : Fin n → M, ∀ R : ℝ, ∃ X' : Fin n → M, ∃ xMM xMM' : M,
      IsCorruptedAtMost ℓ X X' ∧ IsGeometricMoM B X η xMM ∧
        IsGeometricMoM B X' η xMM' ∧ R < dist xMM xMM' := by rfl
/-- Monotonicity of `EstimatorBreaksAt` in the corruption budget $\ell$. -/
theorem estimatorBreaksAt_mono {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    {B : BlockPartition n k} {η : M → M → ℝ} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : EstimatorBreaksAt B η ℓ₁) : EstimatorBreaksAt B η ℓ₂ := by
  rw [estimatorBreaksAt_iff] at h ⊢
  rcases h with ⟨X, hX⟩; refine ⟨X, fun R ↦ ?_⟩
  rcases hX R with ⟨X', xMM, xMM', hcorr, hx, hx', hR⟩
  exact ⟨X', xMM, xMM', (isCorruptedAtMost_iff'.mp hcorr).trans hℓ, hx, hx', hR⟩

end BreakdownDefs

/-- The finite-sample breakdown point
$\varepsilon_n^* = n^{-1} \inf\{\ell \in \mathbb{N} : \text{`EstimatorBreaksAt` } B \, \eta \,
\ell\}$. -/
noncomputable def breakdownPoint {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (η : M → M → ℝ) : ℝ :=
  ((sInf {ℓ : ℕ | EstimatorBreaksAt B η ℓ} : ℕ) : ℝ) / (n : ℝ)
/-- Definitional expansion of `breakdownPoint`. -/
theorem breakdownPoint_def {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (η : M → M → ℝ) :
    breakdownPoint B η = ((sInf {ℓ : ℕ | EstimatorBreaksAt B η ℓ} : ℕ) : ℝ) / (n : ℝ) := by rfl
/-- Evaluation of `breakdownPoint` when $L$ is the least corruption count at which the estimator
breaks down. -/
theorem breakdownPoint_eq_of_isLeast {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (η : M → M → ℝ) {L : ℕ}
    (hL : EstimatorBreaksAt B η L) (hmin : ∀ ℓ : ℕ, ℓ < L → ¬ EstimatorBreaksAt B η ℓ) :
    breakdownPoint B η = (L : ℝ) / (n : ℝ) := by
  rw [breakdownPoint_def]
  have hsInf : sInf {ℓ : ℕ | EstimatorBreaksAt B η ℓ} = L :=
    le_antisymm (Nat.sInf_le hL)
      (le_csInf ⟨L, hL⟩ fun ℓ hℓ ↦ not_lt.mp fun hlt ↦ hmin ℓ hlt hℓ)
  rw [hsInf]

end Papers.arxiv_2211_17155
