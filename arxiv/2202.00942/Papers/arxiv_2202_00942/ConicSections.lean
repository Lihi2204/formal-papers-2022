module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong and Hojoo Lee,
"Length-minimizing level curves via calibrations", arXiv:2202.00942 (v1),
https://arxiv.org/abs/2202.00942. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_00942.CalibrationCriterion

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Conic Sections as Geodesics in Deformed Hyperbolic Metrics

This module formalizes the conic-section length density `√(ε² + 1 / y²)` and its four eccentricity
regimes (`ε = 0`, `ε ∈ (0, 1)`, `ε = 1`, and `ε ∈ (1, ∞)`) from Kwong and Lee
(`arXiv:2202.00942v1`, `\label{eccentricity}`, `\label{eccentricity c}`, `\label{eccentricity e}`,
`\label{eccentricity p}`, and `\label{eccentricity h}`, lines 263–366 of `main.tex`):

1. **Eccentricity loci (`\label{eccentricity}`)**: the focus-centered curve
   `conicFocusSet ε = {1 - ε x = √(x² + y²)}` and horizontally centered curve
   `conicCenteredSet ε = {1 - ε (x - ε / (1 - ε²)) = √((x - ε / (1 - ε²))² + y²)}`. For `ε = 1`,
   `conicFocusSet 1` is the parabola `2 x + y² = 1`. For `ε ∈ [0, 1)`, `conicCenteredSet ε`
   coincides with the full ellipse `(1 - ε²)² x² + (1 - ε²) y² = 1`, whereas for `ε > 1` it
   coincides with the left branch `x < 0` of the hyperbola `(1 - ε²)² x² + (1 - ε²) y² = 1`.
2. **Hyperbolic metric `ε = 0` (`\label{eccentricity c}`)**: on `hyperbolicStrip ρ = ℝ × (0, ρ)`,
   quarter circles `x - x₀ = √(ρ² - y²)` minimize `(1 / y)`-weighted arc length.
3. **Ellipse regime `ε ∈ (0, 1)` (`\label{eccentricity e}`)**: on the open strip
   `ellipseStrip ε = ℝ × (0, 1 / √(1 - ε²))`, ellipse arcs
   `(1 - ε²)(x - x₀) = √(1 - (1 - ε²) y²)` minimize `√(ε² + 1 / y²)`-weighted arc length.
4. **Parabola regime `ε = 1` (`\label{eccentricity p}`)**: on `upperHalfPlane = ℝ × (0, ∞)`,
   parabola arcs `x - x₀ + (1 / 2) y² = 0` minimize `√(1 + 1 / y²)`-weighted arc length.
5. **Hyperbola regime `ε ∈ (1, ∞)` (`\label{eccentricity h}`)**: on `upperHalfPlane = ℝ × (0, ∞)`,
   hyperbola branch arcs `(1 - ε²)(x - x₀) = √(1 - (1 - ε²) y²)` minimize `√(ε² + 1 / y²)`-weighted
   arc length, calibrated via `u - (1 / 2) ln((1 + 1 / u) / (1 - 1 / u))`
   (`u = √(1 - (1 - ε²) y²) > 1`).

## Main declarations

* `conicFocusSet`, `conicFocusSet_one_eq`, `conicCenteredSet`,
  `mem_conicCenteredSet_iff_of_lt_one`, `mem_conicCenteredSet_iff_of_gt_one`,
  `not_mem_conicCenteredSet_right_branch_of_gt_one`:
  eccentricity-parameterized conic-section loci and hyperbola-branch characterization.
* `conicDensity`, `conicDensity_zero_eq_inv`, `hyperbolicStrip`, `circleLevelFn`,
  `circleCalibFn`, `weightedLength_circleLevel_le`, `quarterCircleArc`,
  `weightedLength_quarterCircleArc_le`:
  hyperbolic (`ε = 0`) quarter-circle calibration.
* `ellipseStrip`, `exists_mem_uncorrected_ellipseStrip_radicand_neg`, `ellipseLevelFn`,
  `ellipseCalibFn`, `weightedLength_ellipseLevel_le`, `ellipseArc`, `weightedLength_ellipseArc_le`:
  ellipse (`ε ∈ (0, 1)`) calibration on `ℝ × (0, 1 / √(1 - ε²))`.
* `upperHalfPlane`, `parabolaLevelFn`, `parabolaCalibFn`, `weightedLength_parabolaLevel_le`,
  `parabolaArc`, `weightedLength_parabolaArc_le`:
  parabola (`ε = 1`) calibration on `ℝ × (0, ∞)`.
* `hyperbolaLevelFn`, `hyperbolaCalibFn`, `weightedLength_hyperbolaLevel_le`, `hyperbolaArc`,
  `weightedLength_hyperbolaArc_le`:
  hyperbola (`ε ∈ (1, ∞)`) calibration on `ℝ × (0, ∞)`.

## Source correspondence

* `arXiv:2202.00942v1`, `\label{eccentricity}` (lines 266–276 of `main.tex`):
  `conicFocusSet`, `conicFocusSet_one_eq`, `conicCenteredSet`,
  `mem_conicCenteredSet_iff_of_lt_one`, `mem_conicCenteredSet_iff_of_gt_one`,
  `not_mem_conicCenteredSet_right_branch_of_gt_one`.
* `arXiv:2202.00942v1`, `\label{eccentricity c}` (lines 279–298 of `main.tex`):
  `hyperbolicStrip`, `circleLevelFn`, `circleCalibFn`, `weightedLength_circleLevel_le`,
  `weightedLength_quarterCircleArc_le`.
* `arXiv:2202.00942v1`, `\label{eccentricity e}` (lines 301–323 of `main.tex`):
  `ellipseStrip`, `ellipseLevelFn`, `ellipseCalibFn`, `weightedLength_ellipseLevel_le`,
  `weightedLength_ellipseArc_le`.
* `arXiv:2202.00942v1`, `\label{eccentricity p}` (lines 327–349 of `main.tex`):
  `upperHalfPlane`, `parabolaLevelFn`, `parabolaCalibFn`, `weightedLength_parabolaLevel_le`,
  `weightedLength_parabolaArc_le`.
* `arXiv:2202.00942v1`, `\label{eccentricity h}` (lines 352–366 of `main.tex`):
  `hyperbolaLevelFn`, `hyperbolaCalibFn`, `weightedLength_hyperbolaLevel_le`,
  `weightedLength_hyperbolaArc_le`.

-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_00942

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem hasDerivAt_congr_deriv' {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x)
    (hab : a = b) : HasDerivAt f b x :=
  hab ▸ h

private theorem weightedLength_congr_on {Ω : Set E2} {w₁ w₂ : E2 → ℝ}
    (hw : ∀ p ∈ Ω, w₁ p = w₂ p) {X : ℝ → E2} {a b : ℝ} (hab : a ≤ b)
    (hmaps : MapsTo X (Icc a b) Ω) :
    weightedLength w₁ X a b = weightedLength w₂ X a b := by
  rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  rw [hw (X t) (hmaps ht)]

private theorem weightedLength_le_of_calib {Ω : Set E2} (hΩ : IsOpen Ω)
    {w f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hnorm : ∀ p ∈ Ω, ‖gradient f p‖ = w p)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength w Xstar a b ≤ weightedLength w X c d := by
  have hXstar_c1 := isRegularC1CurveOn_iff.mp hXstar
  have hX_c1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_congr_on (fun p hp ↦ (hnorm p hp).symm) hXstar_c1.1.le hXstar_c1.2.2.1,
    weightedLength_congr_on (fun p hp ↦ (hnorm p hp).symm) hX_c1.1 hX_c1.2.2]
  exact weightedLength_le_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar hlevel
    hX hXc hXd

/-! ### Part 1: Eccentricity-Parameterized Conic Sections -/

section EccentricityLoci

/-- Focus-centered conic section `D_ε = {(x, y) ∈ ℝ² | 1 - ε x = √(x² + y²)}` with eccentricity
`ε` and focus `(0, 0)`. -/
def conicFocusSet (ε : ℝ) : Set E2 :=
  {p | 1 - ε * p 0 = Real.sqrt (p 0 ^ 2 + p 1 ^ 2)}

/-- Unfolding identity for `conicFocusSet`. -/
theorem conicFocusSet_def (ε : ℝ) :
    conicFocusSet ε = {p : E2 | 1 - ε * p 0 = Real.sqrt (p 0 ^ 2 + p 1 ^ 2)} := rfl

@[simp, grind =] theorem mem_conicFocusSet {ε : ℝ} {p : E2} :
    p ∈ conicFocusSet ε ↔ 1 - ε * p 0 = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := Iff.rfl

/-- For `ε = 1`, `conicFocusSet 1` is the parabola `2 x + y² = 1`. -/
theorem conicFocusSet_one_eq : conicFocusSet 1 = {p : E2 | 2 * p 0 + p 1 ^ 2 = 1} := by
  ext p
  rw [mem_conicFocusSet, one_mul, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  · intro h
    have hnonneg : 0 ≤ 1 - p 0 := by nlinarith [sq_nonneg (p 1)]
    have hsum : p 0 ^ 2 + p 1 ^ 2 = (1 - p 0) ^ 2 := by linarith
    rw [hsum, Real.sqrt_sq hnonneg]

/-- Horizontally centered conic section
`C_ε = {(x, y) ∈ ℝ² | 1 - ε (x - ε / (1 - ε²)) = √((x - ε / (1 - ε²))² + y²)}` for `ε² ≠ 1`. -/
def conicCenteredSet (ε : ℝ) : Set E2 :=
  {p | 1 - ε * (p 0 - ε / (1 - ε ^ 2)) =
    Real.sqrt ((p 0 - ε / (1 - ε ^ 2)) ^ 2 + p 1 ^ 2)}

/-- Unfolding identity for `conicCenteredSet`. -/
theorem conicCenteredSet_def (ε : ℝ) :
    conicCenteredSet ε = {p : E2 | 1 - ε * (p 0 - ε / (1 - ε ^ 2)) =
      Real.sqrt ((p 0 - ε / (1 - ε ^ 2)) ^ 2 + p 1 ^ 2)} := rfl

@[simp, grind =] theorem mem_conicCenteredSet {ε : ℝ} {p : E2} :
    p ∈ conicCenteredSet ε ↔
      1 - ε * (p 0 - ε / (1 - ε ^ 2)) =
        Real.sqrt ((p 0 - ε / (1 - ε ^ 2)) ^ 2 + p 1 ^ 2) := Iff.rfl

private theorem centered_conic_sq_diff {ε x y : ℝ} (hε : 1 - ε ^ 2 ≠ 0) :
    (1 - ε * (x - ε / (1 - ε ^ 2))) ^ 2 - ((x - ε / (1 - ε ^ 2)) ^ 2 + y ^ 2) =
      (1 - ((1 - ε ^ 2) ^ 2 * x ^ 2 + (1 - ε ^ 2) * y ^ 2)) / (1 - ε ^ 2) := by
  field_simp [hε]; ring

private theorem centered_conic_lhs_eq {ε x : ℝ} (hε : 1 - ε ^ 2 ≠ 0) :
    1 - ε * (x - ε / (1 - ε ^ 2)) = (1 - ε * (1 - ε ^ 2) * x) / (1 - ε ^ 2) := by
  field_simp [hε]; ring

/-- For `ε ∈ [0, 1)`, `conicCenteredSet ε` coincides with the full ellipse
`{(x, y) ∈ ℝ² | (1 - ε²)² x² + (1 - ε²) y² = 1}`. -/
theorem mem_conicCenteredSet_iff_of_lt_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (p : E2) :
    p ∈ conicCenteredSet ε ↔ (1 - ε ^ 2) ^ 2 * p 0 ^ 2 + (1 - ε ^ 2) * p 1 ^ 2 = 1 := by
  have hs_pos : 0 < 1 - ε ^ 2 := by nlinarith
  rw [mem_conicCenteredSet]
  constructor
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff := centered_conic_sq_diff (x := p 0) (y := p 1) hs_pos.ne'
    rw [hsq, sub_self] at hdiff
    have hnum := (div_eq_zero_iff.mp hdiff.symm).resolve_right hs_pos.ne'
    linarith
  · intro heq
    have hbound : ((1 - ε ^ 2) * p 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
    have hle1 : (1 - ε ^ 2) * p 0 ≤ 1 := by nlinarith
    have hnum_pos : 0 < 1 - ε * (1 - ε ^ 2) * p 0 := by nlinarith
    have hlhs_nonneg : 0 ≤ 1 - ε * (p 0 - ε / (1 - ε ^ 2)) := by
      rw [centered_conic_lhs_eq hs_pos.ne']
      exact (div_pos hnum_pos hs_pos).le
    have hdiff := centered_conic_sq_diff (x := p 0) (y := p 1) hs_pos.ne'
    rw [heq, sub_self, zero_div, sub_eq_zero] at hdiff
    rw [← hdiff, Real.sqrt_sq hlhs_nonneg]

/-- For `ε > 1`, `conicCenteredSet ε` coincides with the left branch `x < 0` of the hyperbola
`{(x, y) ∈ ℝ² | (1 - ε²)² x² + (1 - ε²) y² = 1}`. -/
theorem mem_conicCenteredSet_iff_of_gt_one {ε : ℝ} (hε : 1 < ε) (p : E2) :
    p ∈ conicCenteredSet ε ↔
      (1 - ε ^ 2) ^ 2 * p 0 ^ 2 + (1 - ε ^ 2) * p 1 ^ 2 = 1 ∧ p 0 < 0 := by
  have hs_neg : 1 - ε ^ 2 < 0 := by nlinarith
  rw [mem_conicCenteredSet]
  constructor
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff := centered_conic_sq_diff (x := p 0) (y := p 1) hs_neg.ne
    rw [hsq, sub_self] at hdiff
    have hnum := (div_eq_zero_iff.mp hdiff.symm).resolve_right hs_neg.ne
    have heq : (1 - ε ^ 2) ^ 2 * p 0 ^ 2 + (1 - ε ^ 2) * p 1 ^ 2 = 1 := by linarith
    have hlhs_nonneg : 0 ≤ 1 - ε * (p 0 - ε / (1 - ε ^ 2)) := h ▸ Real.sqrt_nonneg _
    rw [centered_conic_lhs_eq hs_neg.ne] at hlhs_nonneg
    have hnum_nonpos : 1 - ε * (1 - ε ^ 2) * p 0 ≤ 0 := by
      by_contra! hpos
      exact not_lt_of_ge hlhs_nonneg (div_neg_of_pos_of_neg hpos hs_neg)
    have hx_neg : p 0 < 0 := by nlinarith
    exact ⟨heq, hx_neg⟩
  · rintro ⟨heq, hx_neg⟩
    have hge1 : 1 ≤ ((ε ^ 2 - 1) * p 0) ^ 2 := by nlinarith [sq_nonneg (p 1)]
    have hprod_neg : (ε ^ 2 - 1) * p 0 < 0 := mul_neg_of_pos_of_neg (by nlinarith) hx_neg
    have hprod_le : (ε ^ 2 - 1) * p 0 ≤ -1 := by nlinarith
    have hnum_neg : 1 - ε * (1 - ε ^ 2) * p 0 < 0 := by nlinarith
    have hlhs_nonneg : 0 ≤ 1 - ε * (p 0 - ε / (1 - ε ^ 2)) := by
      rw [centered_conic_lhs_eq hs_neg.ne]
      exact (div_pos_of_neg_of_neg hnum_neg hs_neg).le
    have hdiff := centered_conic_sq_diff (x := p 0) (y := p 1) hs_neg.ne
    rw [heq, sub_self, zero_div, sub_eq_zero] at hdiff
    rw [← hdiff, Real.sqrt_sq hlhs_nonneg]

/-- Sharpness witness for `ε > 1`: the right-branch vertex `(1 / (ε² - 1), 0)` satisfies
`(1 - ε²)² x² + (1 - ε²) y² = 1` but does not lie in `conicCenteredSet ε`. -/
theorem not_mem_conicCenteredSet_right_branch_of_gt_one {ε : ℝ} (hε : 1 < ε) :
    ∃ p : E2, (1 - ε ^ 2) ^ 2 * p 0 ^ 2 + (1 - ε ^ 2) * p 1 ^ 2 = 1 ∧
      p ∉ conicCenteredSet ε := by
  have hs : ε ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨euclid2 (1 / (ε ^ 2 - 1)) 0, ?_, ?_⟩
  · simp only [euclid2_zero, euclid2_one]
    field_simp [hs]; ring
  · rw [mem_conicCenteredSet_iff_of_gt_one hε]
    rintro ⟨_, hx⟩
    simp only [euclid2_zero] at hx
    exact not_lt_of_ge (div_nonneg zero_le_one (by nlinarith)) hx

end EccentricityLoci

/-! ### Part 2: Conic Length Density and Hyperbolic Circle Case (`ε = 0`) -/

section HyperbolicCircle

/-- Conic-section length density `√(ε² + 1 / y²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def conicDensity (ε : ℝ) (p : E2) : ℝ :=
  Real.sqrt (ε ^ 2 + 1 / p 1 ^ 2)

/-- Unfolding identity for `conicDensity`. -/
theorem conicDensity_def (ε : ℝ) (p : E2) :
    conicDensity ε p = Real.sqrt (ε ^ 2 + 1 / p 1 ^ 2) := rfl

@[simp, grind =] theorem conicDensity_apply (ε : ℝ) (p : E2) :
    conicDensity ε p = Real.sqrt (ε ^ 2 + 1 / p 1 ^ 2) := rfl

/-- Positivity of `conicDensity ε p` whenever `p 1 ≠ 0`. -/
theorem conicDensity_pos (ε : ℝ) {p : E2} (hy : p 1 ≠ 0) : 0 < conicDensity ε p := by
  rw [conicDensity_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))

/-- For `ε = 0` and `0 < y`, `conicDensity 0 (x, y) = 1 / y`. -/
theorem conicDensity_zero_eq_inv {p : E2} (hy : 0 < p 1) :
    conicDensity 0 p = 1 / p 1 := by
  rw [conicDensity_def, zero_pow two_ne_zero, zero_add, one_div, Real.sqrt_inv, Real.sqrt_sq hy.le,
    one_div]

/-- The open horizontal strip `ℝ × (0, ρ)` (`0 < ρ`). -/
def hyperbolicStrip (ρ : ℝ) : Set E2 := {p | 0 < p 1 ∧ p 1 < ρ}

/-- Unfolding identity for `hyperbolicStrip`. -/
theorem hyperbolicStrip_def (ρ : ℝ) : hyperbolicStrip ρ = {p : E2 | 0 < p 1 ∧ p 1 < ρ} := rfl

@[simp, grind =] theorem mem_hyperbolicStrip {ρ : ℝ} {p : E2} :
    p ∈ hyperbolicStrip ρ ↔ 0 < p 1 ∧ p 1 < ρ := Iff.rfl

/-- Openness of `hyperbolicStrip ρ`. -/
theorem isOpen_hyperbolicStrip (ρ : ℝ) : IsOpen (hyperbolicStrip ρ) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

/-- Quarter-circle level function `g(x, y) = x - x₀ - √(ρ² - y²)` on `ℝ × (0, ρ)`. -/
def circleLevelFn (x₀ ρ : ℝ) (p : E2) : ℝ :=
  p 0 - x₀ - Real.sqrt (ρ ^ 2 - p 1 ^ 2)

/-- Unfolding identity for `circleLevelFn`. -/
theorem circleLevelFn_def (x₀ ρ : ℝ) (p : E2) :
    circleLevelFn x₀ ρ p = p 0 - x₀ - Real.sqrt (ρ ^ 2 - p 1 ^ 2) := rfl

@[simp, grind =] theorem circleLevelFn_apply (x₀ ρ : ℝ) (p : E2) :
    circleLevelFn x₀ ρ p = p 0 - x₀ - Real.sqrt (ρ ^ 2 - p 1 ^ 2) := rfl

/-- Hyperbolic circle calibration function
`f(x, y) = -x / ρ + √(1 - (y / ρ)²) - (1 / 2) ln((1 + √(1 - (y / ρ)²)) / (1 - √(1 - (y / ρ)²)))`
on `ℝ × (0, ρ)`. -/
def circleCalibFn (ρ : ℝ) (p : E2) : ℝ :=
  -p 0 / ρ + Real.sqrt (1 - (p 1 / ρ) ^ 2) -
    (1 / 2 : ℝ) * Real.log
      ((1 + Real.sqrt (1 - (p 1 / ρ) ^ 2)) / (1 - Real.sqrt (1 - (p 1 / ρ) ^ 2)))

/-- Unfolding identity for `circleCalibFn`. -/
theorem circleCalibFn_def (ρ : ℝ) (p : E2) :
    circleCalibFn ρ p =
      -p 0 / ρ + Real.sqrt (1 - (p 1 / ρ) ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + Real.sqrt (1 - (p 1 / ρ) ^ 2)) / (1 - Real.sqrt (1 - (p 1 / ρ) ^ 2))) := rfl

@[simp, grind =] theorem circleCalibFn_apply (ρ : ℝ) (p : E2) :
    circleCalibFn ρ p =
      -p 0 / ρ + Real.sqrt (1 - (p 1 / ρ) ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + Real.sqrt (1 - (p 1 / ρ) ^ 2)) / (1 - Real.sqrt (1 - (p 1 / ρ) ^ 2))) := rfl

private theorem hyperbolicStrip_rad_bounds {ρ y : ℝ} (hρ : 0 < ρ) (hy1 : 0 < y) (hy2 : y < ρ) :
    0 < ρ ^ 2 - y ^ 2 ∧ 0 < 1 - (y / ρ) ^ 2 ∧
      0 < Real.sqrt (1 - (y / ρ) ^ 2) ∧ Real.sqrt (1 - (y / ρ) ^ 2) < 1 := by
  have h1 : 0 < ρ ^ 2 - y ^ 2 := by nlinarith
  have hid : 1 - (y / ρ) ^ 2 = (ρ ^ 2 - y ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
  have h2 : 0 < 1 - (y / ρ) ^ 2 := by rw [hid]; exact div_pos h1 (pow_pos hρ 2)
  have hlt1 : 1 - (y / ρ) ^ 2 < 1 := by
    have : 0 < (y / ρ) ^ 2 := pow_pos (div_pos hy1 hρ) 2
    linarith
  have hlt : Real.sqrt (1 - (y / ρ) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h2.le hlt1
  rw [Real.sqrt_one] at hlt
  exact ⟨h1, h2, Real.sqrt_pos.mpr h2, hlt⟩

private theorem contDiffOn_half_log_artanh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {s : Set E} {u : E → ℝ} (hu : ContDiffOn ℝ n u s)
    (hb : ∀ x ∈ s, -1 < u x ∧ u x < 1) :
    ContDiffOn ℝ n (fun x ↦ (1 / 2 : ℝ) * Real.log ((1 + u x) / (1 - u x))) s := by
  refine contDiffOn_const.mul (Real.contDiffOn_log.comp
    ((contDiffOn_const.add hu).div (contDiffOn_const.sub hu) fun x hx ↦ ?_) fun x hx ↦ ?_)
  · linarith [(hb x hx).2]
  · simp only [mem_compl_iff, mem_singleton_iff]
    exact (div_pos (by linarith [(hb x hx).1]) (by linarith [(hb x hx).2])).ne'

private theorem hasDerivAt_half_log_artanh {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) ((1 - u ^ 2)⁻¹) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have hdiv : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
    have hd := ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h1m.ne'
    refine hasDerivAt_congr_deriv' hd ?_
    dsimp only [id]
    field_simp [h1m.ne']; ring
  have hlog := (Real.hasDerivAt_log (div_pos h1p h1m).ne').comp u hdiv
  refine hasDerivAt_congr_deriv' (hlog.const_mul (1 / 2 : ℝ)) ?_
  have h1u2 : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
  rw [h1u2]
  field_simp [h1p.ne', h1m.ne']

private theorem hasDerivAt_sub_artanh_sqrt {g : ℝ → ℝ} {g' y : ℝ} (hg : HasDerivAt g g' y)
    (hg_pos : 0 < g y) (hg_lt : g y < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (g s) -
      (1 / 2 : ℝ) * Real.log ((1 + Real.sqrt (g s)) / (1 - Real.sqrt (g s))))
      ((-g y / (1 - g y)) * (g' / (2 * Real.sqrt (g y)))) y := by
  have hs_pos : 0 < Real.sqrt (g y) := Real.sqrt_pos.mpr hg_pos
  have hs_ne : Real.sqrt (g y) ≠ 0 := hs_pos.ne'
  have hs_lt : Real.sqrt (g y) < 1 := by
    have hlt : Real.sqrt (g y) < Real.sqrt 1 := Real.sqrt_lt_sqrt hg_pos.le hg_lt
    rwa [Real.sqrt_one] at hlt
  have h1s_ne : 1 - Real.sqrt (g y) ^ 2 ≠ 0 := by rw [Real.sq_sqrt hg_pos.le]; linarith
  have hrad : HasDerivAt (fun s : ℝ ↦ Real.sqrt (g s)) (g' / (2 * Real.sqrt (g y))) y :=
    hg.sqrt hg_pos.ne'
  have hart := (hasDerivAt_half_log_artanh (by linarith) hs_lt).comp y hrad
  refine hasDerivAt_congr_deriv' (hrad.sub hart) ?_
  rw [Real.sq_sqrt hg_pos.le]
  field_simp [h1s_ne, hs_ne]; ring

/-- Smoothness (`C^n` for every `n`) of `circleLevelFn x₀ ρ` on `hyperbolicStrip ρ` (`0 < ρ`). -/
theorem contDiffOn_circleLevelFn (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (circleLevelFn x₀ ρ) (hyperbolicStrip ρ) := by
  have hrad : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (ρ ^ 2 - p 1 ^ 2)) (hyperbolicStrip ρ) :=
    ((contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn)
      |>.sqrt fun _ hp ↦ (hyperbolicStrip_rad_bounds hρ hp.1 hp.2).1.ne'
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub contDiffOn_const).sub
    hrad

/-- Smoothness (`C^n` for every `n`) of `circleCalibFn ρ` on `hyperbolicStrip ρ` (`0 < ρ`). -/
theorem contDiffOn_circleCalibFn {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (circleCalibFn ρ) (hyperbolicStrip ρ) := by
  have hu : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (p 1 / ρ) ^ 2)) (hyperbolicStrip ρ) :=
    ((contDiff_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const ρ).pow 2)).contDiffOn)
      |>.sqrt fun _ hp ↦ (hyperbolicStrip_rad_bounds hρ hp.1 hp.2).2.1.ne'
  have hart := contDiffOn_half_log_artanh hu fun _ hp ↦ by
    obtain ⟨_, _, h3, h4⟩ := hyperbolicStrip_rad_bounds hρ hp.1 hp.2
    exact ⟨by linarith, h4⟩
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.div_const ρ).contDiffOn.add
    hu).sub hart

/-- Exact Euclidean gradient of `circleLevelFn x₀ ρ` on `hyperbolicStrip ρ`. -/
theorem gradient_circleLevelFn (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ hyperbolicStrip ρ) :
    gradient (circleLevelFn x₀ ρ) p =
      euclid2 1 (p 1 / Real.sqrt (ρ ^ 2 - p 1 ^ 2)) := by
  obtain ⟨hpos, _, _, _⟩ := hyperbolicStrip_rad_bounds hρ hp.1 hp.2
  have hs_ne : Real.sqrt (ρ ^ 2 - p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : circleLevelFn x₀ ρ = fun q : E2 ↦ (q 0 - x₀) + (-Real.sqrt (ρ ^ 2 - q 1 ^ 2)) := by
    ext q; simp [sub_eq_add_neg]
  have hd_in : HasDerivAt (fun y : ℝ ↦ ρ ^ 2 - y ^ 2) (-2 * p 1) (p 1) :=
    hasDerivAt_congr_deriv' ((hasDerivAt_pow 2 (p 1)).const_sub (ρ ^ 2)) (by ring)
  have hy : HasDerivAt (fun y : ℝ ↦ -Real.sqrt (ρ ^ 2 - y ^ 2))
      (p 1 / Real.sqrt (ρ ^ 2 - p 1 ^ 2)) (p 1) :=
    hasDerivAt_congr_deriv' (hd_in.sqrt hpos.ne').neg (by field_simp [hs_ne])
  rw [heq]
  exact gradient_add_sep ((hasDerivAt_id (p 0)).sub_const x₀) hy

/-- Exact Euclidean gradient of `circleCalibFn ρ` on `hyperbolicStrip ρ`. -/
theorem gradient_circleCalibFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ hyperbolicStrip ρ) :
    gradient (circleCalibFn ρ) p =
      euclid2 (-1 / ρ) (Real.sqrt (ρ ^ 2 - p 1 ^ 2) / (ρ * p 1)) := by
  obtain ⟨hpos, h2, _, _⟩ := hyperbolicStrip_rad_bounds hρ hp.1 hp.2
  have hlt1 : 1 - (p 1 / ρ) ^ 2 < 1 := by
    have : 0 < (p 1 / ρ) ^ 2 := pow_pos (div_pos hp.1 hρ) 2
    linarith
  have hd_g : HasDerivAt (fun y : ℝ ↦ 1 - (y / ρ) ^ 2) (-2 * p 1 / ρ ^ 2) (p 1) := by
    refine hasDerivAt_congr_deriv' ((((hasDerivAt_id (p 1)).div_const ρ).pow 2).const_sub 1) ?_
    dsimp only [id]; norm_num; field_simp [hρ.ne']
  have hy := hasDerivAt_sub_artanh_sqrt hd_g h2 hlt1
  have hsqrt_eq : Real.sqrt (1 - (p 1 / ρ) ^ 2) = Real.sqrt (ρ ^ 2 - p 1 ^ 2) / ρ := by
    have hid : 1 - (p 1 / ρ) ^ 2 = (ρ ^ 2 - p 1 ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
    rw [hid, Real.sqrt_div hpos.le, Real.sqrt_sq hρ.le]
  have hs_ne : Real.sqrt (ρ ^ 2 - p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_rad : Real.sqrt (ρ ^ 2 - p 1 ^ 2) ^ 2 = ρ ^ 2 - p 1 ^ 2 := Real.sq_sqrt hpos.le
  have hy_eq : (-(1 - (p 1 / ρ) ^ 2) / (1 - (1 - (p 1 / ρ) ^ 2))) *
      ((-2 * p 1 / ρ ^ 2) / (2 * Real.sqrt (1 - (p 1 / ρ) ^ 2))) =
      Real.sqrt (ρ ^ 2 - p 1 ^ 2) / (ρ * p 1) := by
    rw [hsqrt_eq]
    field_simp [hρ.ne', hp.1.ne', hs_ne]
    rw [hsq_rad]; ring
  have heq : circleCalibFn ρ = fun q : E2 ↦
      (-q 0 / ρ) +
        (Real.sqrt (1 - (q 1 / ρ) ^ 2) -
          (1 / 2 : ℝ) * Real.log
            ((1 + Real.sqrt (1 - (q 1 / ρ) ^ 2)) / (1 - Real.sqrt (1 - (q 1 / ρ) ^ 2)))) := by
    ext q; simp only [circleCalibFn_apply]; ring
  have hx : HasDerivAt (fun x : ℝ ↦ -x / ρ) (-1 / ρ) (p 0) := by
    simpa using (hasDerivAt_id (p 0)).neg.div_const ρ
  rw [heq]
  exact gradient_add_sep hx (hasDerivAt_congr_deriv' hy hy_eq)

/-- Orthogonality `⟪∇(circleCalibFn ρ), ∇(circleLevelFn x₀ ρ)⟫ = 0` on `hyperbolicStrip ρ`. -/
theorem inner_gradient_circleCalibFn_levelFn (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ hyperbolicStrip ρ) :
    inner ℝ (gradient (circleCalibFn ρ) p) (gradient (circleLevelFn x₀ ρ) p) = 0 := by
  have hs_ne : Real.sqrt (ρ ^ 2 - p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (hyperbolicStrip_rad_bounds hρ hp.1 hp.2).1).ne'
  rw [gradient_circleCalibFn hρ hp, gradient_circleLevelFn x₀ hρ hp, inner_euclid2]
  field_simp [hρ.ne', hp.1.ne', hs_ne]; ring

/-- Norm identity `‖∇(circleCalibFn ρ) p‖ = conicDensity 0 p` (`= 1 / y`) on `hyperbolicStrip ρ`. -/
theorem norm_gradient_circleCalibFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ hyperbolicStrip ρ) :
    ‖gradient (circleCalibFn ρ) p‖ = conicDensity 0 p := by
  have hpos := (hyperbolicStrip_rad_bounds hρ hp.1 hp.2).1
  have hsq_rad : Real.sqrt (ρ ^ 2 - p 1 ^ 2) ^ 2 = ρ ^ 2 - p 1 ^ 2 := Real.sq_sqrt hpos.le
  rw [gradient_circleCalibFn hρ hp, norm_euclid2, conicDensity_zero_eq_inv hp.1]
  have hsq : (-1 / ρ) ^ 2 + (Real.sqrt (ρ ^ 2 - p 1 ^ 2) / (ρ * p 1)) ^ 2 = (1 / p 1) ^ 2 := by
    field_simp [hρ.ne', hp.1.ne']
    linarith
  rw [hsq, Real.sqrt_sq (one_div_pos.mpr hp.1).le]

/-- **Quarter-circle hyperbolic length minimization (`ε = 0`)**: on `ℝ × (0, ρ)`, any regular `C¹`
curve in `{circleLevelFn x₀ ρ = 0}` minimizes `conicDensity 0`-weighted (`1 / y`) arc length among
all fixed-endpoint `C¹` competitors in `hyperbolicStrip ρ`. -/
theorem weightedLength_circleLevel_le (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn (hyperbolicStrip ρ) Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, circleLevelFn x₀ ρ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (hyperbolicStrip ρ) X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (conicDensity 0) Xstar a b ≤ weightedLength (conicDensity 0) X c d :=
  weightedLength_le_of_calib (isOpen_hyperbolicStrip ρ) (contDiffOn_circleCalibFn hρ)
    (contDiffOn_circleLevelFn x₀ hρ) (fun _ hp ↦ inner_gradient_circleCalibFn_levelFn x₀ hρ hp)
    (fun _ hp ↦ norm_gradient_circleCalibFn hρ hp)
    (fun _ hp ↦ by rw [norm_gradient_circleCalibFn hρ hp]; exact conicDensity_pos 0 hp.1.ne')
    (fun _ hp ↦ by
      rw [gradient_circleLevelFn x₀ hρ hp, norm_euclid2]
      exact Real.sqrt_pos.mpr (by positivity))
    hXstar (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- Parameterized quarter circle `t ↦ (x₀ + ρ cos t, ρ sin t)` for `t ∈ (0, π / 2)`. -/
def quarterCircleArc (x₀ ρ t : ℝ) : E2 :=
  euclid2 (x₀ + ρ * Real.cos t) (ρ * Real.sin t)

/-- Unfolding identity for `quarterCircleArc`. -/
theorem quarterCircleArc_def (x₀ ρ t : ℝ) :
    quarterCircleArc x₀ ρ t = euclid2 (x₀ + ρ * Real.cos t) (ρ * Real.sin t) := rfl

@[simp, grind =] theorem quarterCircleArc_zero (x₀ ρ t : ℝ) :
    quarterCircleArc x₀ ρ t 0 = x₀ + ρ * Real.cos t := rfl

@[simp, grind =] theorem quarterCircleArc_one (x₀ ρ t : ℝ) :
    quarterCircleArc x₀ ρ t 1 = ρ * Real.sin t := rfl

private theorem sin_lt_one_of_mem_Ioo {t : ℝ} (ht1 : 0 < t) (ht2 : t < Real.pi / 2) :
    Real.sin t < 1 := by
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2⟩
  have hsq := Real.sin_sq_add_cos_sq t
  nlinarith [sq_nonneg (Real.sin t)]

/-- **Parameterized quarter-circle minimality**: for `0 < ρ` and `0 < a < b < π / 2`,
`quarterCircleArc x₀ ρ` on `[a, b]` minimizes `conicDensity 0`-weighted arc length among all `C¹`
competitors in `hyperbolicStrip ρ` sharing its endpoints. -/
theorem weightedLength_quarterCircleArc_le (x₀ : ℝ) {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (hyperbolicStrip ρ) X c d)
    (hXc : X c = quarterCircleArc x₀ ρ a) (hXd : X d = quarterCircleArc x₀ ρ b) :
    weightedLength (conicDensity 0) (quarterCircleArc x₀ ρ) a b ≤
      weightedLength (conicDensity 0) X c d := by
  have hmaps : MapsTo (quarterCircleArc x₀ ρ) (Icc a b) (hyperbolicStrip ρ) := fun t ht ↦ by
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2])
    have hsin_lt : Real.sin t < 1 := sin_lt_one_of_mem_Ioo (ha.trans_le ht.1) (ht.2.trans_lt hb)
    rw [mem_hyperbolicStrip, quarterCircleArc_one]
    exact ⟨mul_pos hρ hsin_pos, by nlinarith⟩
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (quarterCircleArc x₀ ρ) (euclid2 (-ρ * Real.sin t) (ρ * Real.cos t)) t :=
    fun t _ ↦ hasDerivAt_euclid2
      (hasDerivAt_congr_deriv' (((Real.hasDerivAt_cos t).const_mul ρ).const_add x₀) (by ring))
      ((Real.hasDerivAt_sin t).const_mul ρ)
  have hcont : ContinuousOn (fun t : ℝ ↦ euclid2 (-ρ * Real.sin t) (ρ * Real.cos t)) (Icc a b) :=
    (contDiff_euclid2 (n := 1) (contDiff_const.mul Real.contDiff_sin)
      (contDiff_const.mul Real.contDiff_cos)).continuous.continuousOn
  have hreg : IsRegularC1CurveOn (hyperbolicStrip ρ) (quarterCircleArc x₀ ρ) a b := by
    refine isRegularC1CurveOn_of_hasDerivAt hab hderiv hcont hmaps fun t ht h0 ↦ ?_
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.trans_le ht.1], ht.2.trans_lt hb⟩
    have hy0 : ρ * Real.cos t = 0 := by
      simpa using congrArg (fun p : E2 ↦ p 1) h0
    exact (mul_pos hρ hcos_pos).ne' hy0
  have hlevel : ∀ t ∈ Icc a b, circleLevelFn x₀ ρ (quarterCircleArc x₀ ρ t) = 0 := fun t ht ↦ by
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.trans_le ht.1], ht.2.trans_lt hb⟩
    have hcos_sq : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := Real.cos_sq' t
    have hrad : ρ ^ 2 - (ρ * Real.sin t) ^ 2 = (ρ * Real.cos t) ^ 2 := by
      rw [mul_pow, mul_pow, hcos_sq]; ring
    rw [circleLevelFn_def, quarterCircleArc_zero, quarterCircleArc_one, hrad,
      Real.sqrt_sq (mul_pos hρ hcos_pos).le]
    ring
  exact weightedLength_circleLevel_le x₀ hρ hreg hlevel hX hXc hXd

end HyperbolicCircle

/-! ### Part 3: Ellipse Regime (`ε ∈ (0, 1)`) -/

section EllipseRegime

/-- Maximal open horizontal strip `ℝ × (0, 1 / √(1 - ε²))` on which `1 - (1 - ε²) y² > 0` for
`ε ∈ (0, 1)`. -/
def ellipseStrip (ε : ℝ) : Set E2 :=
  {p | 0 < p 1 ∧ p 1 < 1 / Real.sqrt (1 - ε ^ 2)}

/-- Unfolding identity for `ellipseStrip`. -/
theorem ellipseStrip_def (ε : ℝ) :
    ellipseStrip ε = {p : E2 | 0 < p 1 ∧ p 1 < 1 / Real.sqrt (1 - ε ^ 2)} := rfl

@[simp, grind =] theorem mem_ellipseStrip {ε : ℝ} {p : E2} :
    p ∈ ellipseStrip ε ↔ 0 < p 1 ∧ p 1 < 1 / Real.sqrt (1 - ε ^ 2) := Iff.rfl

/-- Openness of `ellipseStrip ε`. -/
theorem isOpen_ellipseStrip (ε : ℝ) : IsOpen (ellipseStrip ε) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

/-- Counterexample showing why `ℝ × (0, 1 / (1 - ε²))` is too wide for `ε ∈ (0, 1)`: at
`ε = √3 / 2`, the point `(0, 3)` satisfies `0 < y < 1 / (1 - ε²) = 4` yet
`1 - (1 - ε²) y² = -5 / 4 < 0`. -/
theorem exists_mem_uncorrected_ellipseStrip_radicand_neg :
    ∃ (ε : ℝ) (p : E2), 0 < ε ∧ ε < 1 ∧ 0 < p 1 ∧ p 1 < 1 / (1 - ε ^ 2) ∧
      1 - (1 - ε ^ 2) * p 1 ^ 2 < 0 := by
  refine ⟨Real.sqrt 3 / 2, euclid2 0 3, by positivity, ?_, by norm_num, ?_, ?_⟩
  · have h3 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [euclid2_one, hsq]; norm_num
  · have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [euclid2_one, hsq]; norm_num

/-- Ellipse level-set function `g(x, y) = (1 - ε²)(x - x₀) - √(1 - (1 - ε²) y²)` for
`ε ∈ (0, 1)`. -/
def ellipseLevelFn (ε x₀ : ℝ) (p : E2) : ℝ :=
  (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)

/-- Unfolding identity for `ellipseLevelFn`. -/
theorem ellipseLevelFn_def (ε x₀ : ℝ) (p : E2) :
    ellipseLevelFn ε x₀ p =
      (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) := rfl

@[simp, grind =] theorem ellipseLevelFn_apply (ε x₀ : ℝ) (p : E2) :
    ellipseLevelFn ε x₀ p =
      (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) := rfl

/-- Ellipse calibration function
`f(x, y) = -x + √(1 - (1 - ε²) y²) - (1 / 2) ln((1 + √(1 - (1 - ε²) y²)) /`
`(1 - √(1 - (1 - ε²) y²)))` for `ε ∈ (0, 1)`. -/
def ellipseCalibFn (ε : ℝ) (p : E2) : ℝ :=
  -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
    (1 / 2 : ℝ) * Real.log
      ((1 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
        (1 - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)))

/-- Unfolding identity for `ellipseCalibFn`. -/
theorem ellipseCalibFn_def (ε : ℝ) (p : E2) :
    ellipseCalibFn ε p =
      -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
            (1 - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))) := rfl

@[simp, grind =] theorem ellipseCalibFn_apply (ε : ℝ) (p : E2) :
    ellipseCalibFn ε p =
      -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
            (1 - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))) := rfl

private theorem ellipseStrip_rad_bounds {ε y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hy1 : 0 < y) (hy2 : y < 1 / Real.sqrt (1 - ε ^ 2)) :
    0 < 1 - ε ^ 2 ∧ 0 < 1 - (1 - ε ^ 2) * y ^ 2 ∧ 1 - (1 - ε ^ 2) * y ^ 2 < 1 ∧
      0 < Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) ∧ Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) < 1 := by
  have hs : 0 < 1 - ε ^ 2 := by nlinarith
  have hy_lt : y * Real.sqrt (1 - ε ^ 2) < 1 :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr hs)).mp hy2
  have hsq_lt : (1 - ε ^ 2) * y ^ 2 < 1 := by
    have h1 : (y * Real.sqrt (1 - ε ^ 2)) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hy_lt (mul_nonneg hy1.le (Real.sqrt_nonneg _)) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hs.le, one_pow] at h1
    linarith
  have hpos : 0 < 1 - (1 - ε ^ 2) * y ^ 2 := by linarith
  have hlt1 : 1 - (1 - ε ^ 2) * y ^ 2 < 1 := by nlinarith [pow_pos hy1 2]
  have hlt : Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpos.le hlt1
  rw [Real.sqrt_one] at hlt
  exact ⟨hs, hpos, hlt1, Real.sqrt_pos.mpr hpos, hlt⟩

/-- Smoothness (`C^n` for every `n`) of `ellipseLevelFn ε x₀` on `ellipseStrip ε`. -/
theorem contDiffOn_ellipseLevelFn {ε : ℝ} (x₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ∞ω} :
    ContDiffOn ℝ n (ellipseLevelFn ε x₀) (ellipseStrip ε) := by
  have hrad : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))
      (ellipseStrip ε) :=
    ((contDiff_const.sub (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).contDiffOn)
      |>.sqrt fun _ hp ↦ (ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2).2.1.ne'
  exact (contDiffOn_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub contDiffOn_const)).sub hrad

/-- Smoothness (`C^n` for every `n`) of `ellipseCalibFn ε` on `ellipseStrip ε`. -/
theorem contDiffOn_ellipseCalibFn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ∞ω} :
    ContDiffOn ℝ n (ellipseCalibFn ε) (ellipseStrip ε) := by
  have hu : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))
      (ellipseStrip ε) :=
    ((contDiff_const.sub (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).contDiffOn)
      |>.sqrt fun _ hp ↦ (ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2).2.1.ne'
  have hart := contDiffOn_half_log_artanh hu fun _ hp ↦ by
    obtain ⟨_, _, _, h4, h5⟩ := ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2
    exact ⟨by linarith, h5⟩
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.contDiffOn.add hu).sub hart

/-- Exact Euclidean gradient of `ellipseLevelFn ε x₀` on `ellipseStrip ε`. -/
theorem gradient_ellipseLevelFn {ε : ℝ} (x₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) {p : E2}
    (hp : p ∈ ellipseStrip ε) :
    gradient (ellipseLevelFn ε x₀) p =
      euclid2 (1 - ε ^ 2) ((1 - ε ^ 2) * p 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) := by
  obtain ⟨_, hpos, _, _, _⟩ := ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : ellipseLevelFn ε x₀ = fun q : E2 ↦
      (1 - ε ^ 2) * (q 0 - x₀) + (-Real.sqrt (1 - (1 - ε ^ 2) * q 1 ^ 2)) := by
    ext q; simp [sub_eq_add_neg]
  have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - (1 - ε ^ 2) * y ^ 2)
      (-2 * (1 - ε ^ 2) * p 1) (p 1) :=
    hasDerivAt_congr_deriv' (((hasDerivAt_pow 2 (p 1)).const_mul (1 - ε ^ 2)).const_sub 1) (by ring)
  have hy : HasDerivAt (fun y : ℝ ↦ -Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2))
      ((1 - ε ^ 2) * p 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) (p 1) :=
    hasDerivAt_congr_deriv' (hd_in.sqrt hpos.ne').neg (by field_simp [hs_ne])
  rw [heq]
  exact gradient_add_sep
    (hasDerivAt_congr_deriv' (((hasDerivAt_id (p 0)).sub_const x₀).const_mul (1 - ε ^ 2)) (by ring))
    hy

/-- Exact Euclidean gradient of `ellipseCalibFn ε` on `ellipseStrip ε`. -/
theorem gradient_ellipseCalibFn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : E2}
    (hp : p ∈ ellipseStrip ε) :
    gradient (ellipseCalibFn ε) p =
      euclid2 (-1) (Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) / p 1) := by
  obtain ⟨hs, hpos, hlt1, _, _⟩ := ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - (1 - ε ^ 2) * y ^ 2)
      (-2 * (1 - ε ^ 2) * p 1) (p 1) :=
    hasDerivAt_congr_deriv' (((hasDerivAt_pow 2 (p 1)).const_mul (1 - ε ^ 2)).const_sub 1) (by ring)
  have hy := hasDerivAt_sub_artanh_sqrt hd_in hpos hlt1
  have hsq_rad : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ^ 2 = 1 - (1 - ε ^ 2) * p 1 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hy_eq : (-(1 - (1 - ε ^ 2) * p 1 ^ 2) / (1 - (1 - (1 - ε ^ 2) * p 1 ^ 2))) *
      ((-2 * (1 - ε ^ 2) * p 1) / (2 * Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))) =
      Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) / p 1 := by
    field_simp [hs.ne', hp.1.ne', hs_ne]
    rw [hsq_rad]; ring
  have heq : ellipseCalibFn ε = fun q : E2 ↦
      (-q 0) + (Real.sqrt (1 - (1 - ε ^ 2) * q 1 ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + Real.sqrt (1 - (1 - ε ^ 2) * q 1 ^ 2)) /
            (1 - Real.sqrt (1 - (1 - ε ^ 2) * q 1 ^ 2)))) := by
    ext q; simp only [ellipseCalibFn_apply]; ring
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0)).neg (hasDerivAt_congr_deriv' hy hy_eq)

/-- Orthogonality `⟪∇(ellipseCalibFn ε), ∇(ellipseLevelFn ε x₀)⟫ = 0` on `ellipseStrip ε`. -/
theorem inner_gradient_ellipseCalibFn_levelFn {ε : ℝ} (x₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : E2} (hp : p ∈ ellipseStrip ε) :
    inner ℝ (gradient (ellipseCalibFn ε) p) (gradient (ellipseLevelFn ε x₀) p) = 0 := by
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2).2.1).ne'
  rw [gradient_ellipseCalibFn hε0 hε1 hp, gradient_ellipseLevelFn x₀ hε0 hε1 hp, inner_euclid2]
  field_simp [hp.1.ne', hs_ne]; ring

/-- Norm identity `‖∇(ellipseCalibFn ε) p‖ = conicDensity ε p` on `ellipseStrip ε`. -/
theorem norm_gradient_ellipseCalibFn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : E2}
    (hp : p ∈ ellipseStrip ε) :
    ‖gradient (ellipseCalibFn ε) p‖ = conicDensity ε p := by
  have hpos := (ellipseStrip_rad_bounds hε0 hε1 hp.1 hp.2).2.1
  rw [gradient_ellipseCalibFn hε0 hε1 hp, norm_euclid2, conicDensity_def]
  congr 1
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp [hp.1.ne']; ring

/-- **Ellipse length minimization (`ε ∈ (0, 1)`)**: on `ellipseStrip ε`, any regular `C¹` curve in
`{ellipseLevelFn ε x₀ = 0}` minimizes `conicDensity ε`-weighted arc length among all
fixed-endpoint `C¹` competitors in `ellipseStrip ε`. -/
theorem weightedLength_ellipseLevel_le {ε : ℝ} (x₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn (ellipseStrip ε) Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, ellipseLevelFn ε x₀ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (ellipseStrip ε) X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (conicDensity ε) Xstar a b ≤ weightedLength (conicDensity ε) X c d :=
  weightedLength_le_of_calib (isOpen_ellipseStrip ε) (contDiffOn_ellipseCalibFn hε0 hε1)
    (contDiffOn_ellipseLevelFn x₀ hε0 hε1)
    (fun _ hp ↦ inner_gradient_ellipseCalibFn_levelFn x₀ hε0 hε1 hp)
    (fun _ hp ↦ norm_gradient_ellipseCalibFn hε0 hε1 hp)
    (fun _ hp ↦ by rw [norm_gradient_ellipseCalibFn hε0 hε1 hp]; exact conicDensity_pos ε hp.1.ne')
    (fun _ hp ↦ by
      rw [gradient_ellipseLevelFn x₀ hε0 hε1 hp, norm_euclid2]
      exact Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (pow_pos (by nlinarith) 2) (sq_nonneg _)))
    hXstar (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- Parameterized ellipse arc `t ↦ (x₀ + cos t / (1 - ε²), sin t / √(1 - ε²))` for
`ε ∈ (0, 1)` and `t ∈ (0, π / 2)`. -/
def ellipseArc (ε x₀ t : ℝ) : E2 :=
  euclid2 (x₀ + Real.cos t / (1 - ε ^ 2)) (Real.sin t / Real.sqrt (1 - ε ^ 2))

/-- Unfolding identity for `ellipseArc`. -/
theorem ellipseArc_def (ε x₀ t : ℝ) :
    ellipseArc ε x₀ t =
      euclid2 (x₀ + Real.cos t / (1 - ε ^ 2)) (Real.sin t / Real.sqrt (1 - ε ^ 2)) := rfl

@[simp, grind =] theorem ellipseArc_zero (ε x₀ t : ℝ) :
    ellipseArc ε x₀ t 0 = x₀ + Real.cos t / (1 - ε ^ 2) := rfl

@[simp, grind =] theorem ellipseArc_one (ε x₀ t : ℝ) :
    ellipseArc ε x₀ t 1 = Real.sin t / Real.sqrt (1 - ε ^ 2) := rfl

/-- **Parameterized ellipse arc minimality**: for `ε ∈ (0, 1)` and `0 < a < b < π / 2`,
`ellipseArc ε x₀` on `[a, b]` minimizes `conicDensity ε`-weighted arc length among all `C¹`
competitors in `ellipseStrip ε` sharing its endpoints. -/
theorem weightedLength_ellipseArc_le {ε : ℝ} (x₀ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (ellipseStrip ε) X c d)
    (hXc : X c = ellipseArc ε x₀ a) (hXd : X d = ellipseArc ε x₀ b) :
    weightedLength (conicDensity ε) (ellipseArc ε x₀) a b ≤
      weightedLength (conicDensity ε) X c d := by
  have hs : 0 < 1 - ε ^ 2 := by nlinarith
  have hmaps : MapsTo (ellipseArc ε x₀) (Icc a b) (ellipseStrip ε) := fun t ht ↦ by
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2])
    have hsin_lt : Real.sin t < 1 := sin_lt_one_of_mem_Ioo (ha.trans_le ht.1) (ht.2.trans_lt hb)
    rw [mem_ellipseStrip, ellipseArc_one]
    exact ⟨div_pos hsin_pos (Real.sqrt_pos.mpr hs),
      div_lt_div_of_pos_right hsin_lt (Real.sqrt_pos.mpr hs)⟩
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (ellipseArc ε x₀)
        (euclid2 (-Real.sin t / (1 - ε ^ 2)) (Real.cos t / Real.sqrt (1 - ε ^ 2))) t :=
    fun t _ ↦ hasDerivAt_euclid2
      (hasDerivAt_congr_deriv' (((Real.hasDerivAt_cos t).div_const (1 - ε ^ 2)).const_add x₀)
        (by ring))
      ((Real.hasDerivAt_sin t).div_const (Real.sqrt (1 - ε ^ 2)))
  have hcont : ContinuousOn
      (fun t : ℝ ↦ euclid2 (-Real.sin t / (1 - ε ^ 2)) (Real.cos t / Real.sqrt (1 - ε ^ 2)))
      (Icc a b) :=
    (contDiff_euclid2 (n := 1) (Real.contDiff_sin.neg.div_const _)
      (Real.contDiff_cos.div_const _)).continuous.continuousOn
  have hreg : IsRegularC1CurveOn (ellipseStrip ε) (ellipseArc ε x₀) a b := by
    refine isRegularC1CurveOn_of_hasDerivAt hab hderiv hcont hmaps fun t ht h0 ↦ ?_
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.trans_le ht.1], ht.2.trans_lt hb⟩
    have hy0 : Real.cos t / Real.sqrt (1 - ε ^ 2) = 0 := by
      simpa using congrArg (fun p : E2 ↦ p 1) h0
    exact (div_pos hcos_pos (Real.sqrt_pos.mpr hs)).ne' hy0
  have hlevel : ∀ t ∈ Icc a b, ellipseLevelFn ε x₀ (ellipseArc ε x₀ t) = 0 := fun t ht ↦ by
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.trans_le ht.1], ht.2.trans_lt hb⟩
    have hcos_sq : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := Real.cos_sq' t
    have hrad : 1 - (1 - ε ^ 2) * (Real.sin t / Real.sqrt (1 - ε ^ 2)) ^ 2 = Real.cos t ^ 2 := by
      rw [div_pow, Real.sq_sqrt hs.le, hcos_sq]
      field_simp [hs.ne']
    rw [ellipseLevelFn_def, ellipseArc_zero, ellipseArc_one, hrad, Real.sqrt_sq hcos_pos.le]
    field_simp [hs.ne']; ring
  exact weightedLength_ellipseLevel_le x₀ hε0 hε1 hreg hlevel hX hXc hXd

end EllipseRegime

/-! ### Part 4: Parabola Regime (`ε = 1`) -/

section ParabolaRegime

/-- The open upper half-plane `ℝ × (0, ∞)` in `EuclideanSpace ℝ (Fin 2)`. -/
def upperHalfPlane : Set E2 := {p | 0 < p 1}

/-- Unfolding identity for `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {p : E2 | 0 < p 1} := rfl

@[simp, grind =] theorem mem_upperHalfPlane {p : E2} : p ∈ upperHalfPlane ↔ 0 < p 1 := Iff.rfl

/-- Openness of `upperHalfPlane`. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- Parabola level-set function `g(x, y) = x - x₀ + (1 / 2) y²` on `upperHalfPlane`. -/
def parabolaLevelFn (x₀ : ℝ) (p : E2) : ℝ := p 0 - x₀ + (1 / 2 : ℝ) * p 1 ^ 2

/-- Unfolding identity for `parabolaLevelFn`. -/
theorem parabolaLevelFn_def (x₀ : ℝ) (p : E2) :
    parabolaLevelFn x₀ p = p 0 - x₀ + (1 / 2 : ℝ) * p 1 ^ 2 := rfl

@[simp, grind =] theorem parabolaLevelFn_apply (x₀ : ℝ) (p : E2) :
    parabolaLevelFn x₀ p = p 0 - x₀ + (1 / 2 : ℝ) * p 1 ^ 2 := rfl

/-- Parabola calibration function `f(x, y) = -x + ln y` on `upperHalfPlane`. -/
def parabolaCalibFn (p : E2) : ℝ := -p 0 + Real.log (p 1)

/-- Unfolding identity for `parabolaCalibFn`. -/
theorem parabolaCalibFn_def (p : E2) : parabolaCalibFn p = -p 0 + Real.log (p 1) := rfl

@[simp, grind =] theorem parabolaCalibFn_apply (p : E2) :
    parabolaCalibFn p = -p 0 + Real.log (p 1) := rfl

/-- Smoothness (`C^n` for every `n`) of `parabolaLevelFn x₀` on `upperHalfPlane`. -/
theorem contDiffOn_parabolaLevelFn (x₀ : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (parabolaLevelFn x₀) upperHalfPlane :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).add
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)) |>.contDiffOn

/-- Smoothness (`C^n` for every `n`) of `parabolaCalibFn` on `upperHalfPlane`. -/
theorem contDiffOn_parabolaCalibFn {n : ℕ∞ω} :
    ContDiffOn ℝ n parabolaCalibFn upperHalfPlane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.contDiffOn.add
    (Real.contDiffOn_log.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
      fun _ hp ↦ hp.ne')

/-- Exact Euclidean gradient of `parabolaLevelFn x₀` on `upperHalfPlane`. -/
theorem gradient_parabolaLevelFn (x₀ : ℝ) (p : E2) :
    gradient (parabolaLevelFn x₀) p = euclid2 1 (p 1) := by
  have heq : parabolaLevelFn x₀ = fun q : E2 ↦ (q 0 - x₀) + (1 / 2 : ℝ) * q 1 ^ 2 := by
    ext q; simp
  rw [heq]
  exact gradient_add_sep ((hasDerivAt_id (p 0)).sub_const x₀)
    (hasDerivAt_congr_deriv' ((hasDerivAt_pow 2 (p 1)).const_mul (1 / 2 : ℝ)) (by ring))

/-- Exact Euclidean gradient of `parabolaCalibFn` on `upperHalfPlane`. -/
theorem gradient_parabolaCalibFn {p : E2} (hp : p ∈ upperHalfPlane) :
    gradient parabolaCalibFn p = euclid2 (-1) (1 / p 1) := by
  have heq : parabolaCalibFn = fun q : E2 ↦ (-q 0) + Real.log (q 1) := by
    ext q; simp
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0)).neg
    ((Real.hasDerivAt_log hp.ne').congr_deriv (one_div (p 1)).symm)

/-- Orthogonality `⟪∇ parabolaCalibFn, ∇(parabolaLevelFn x₀)⟫ = 0` on `upperHalfPlane`. -/
theorem inner_gradient_parabolaCalibFn_levelFn (x₀ : ℝ) {p : E2} (hp : p ∈ upperHalfPlane) :
    inner ℝ (gradient parabolaCalibFn p) (gradient (parabolaLevelFn x₀) p) = 0 := by
  have hy : 0 < p 1 := hp
  rw [gradient_parabolaCalibFn hp, gradient_parabolaLevelFn x₀ p, inner_euclid2]
  field_simp [hy.ne']; ring

/-- Norm identity `‖∇ parabolaCalibFn p‖ = conicDensity 1 p` on `upperHalfPlane`. -/
theorem norm_gradient_parabolaCalibFn {p : E2} (hp : p ∈ upperHalfPlane) :
    ‖gradient parabolaCalibFn p‖ = conicDensity 1 p := by
  rw [gradient_parabolaCalibFn hp, norm_euclid2, conicDensity_def]
  congr 1; ring

/-- **Parabola length minimization (`ε = 1`)**: on `upperHalfPlane`, any regular `C¹` curve in
`{parabolaLevelFn x₀ = 0}` minimizes `conicDensity 1`-weighted arc length among all
fixed-endpoint `C¹` competitors in `upperHalfPlane`. -/
theorem weightedLength_parabolaLevel_le (x₀ : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn upperHalfPlane Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, parabolaLevelFn x₀ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn upperHalfPlane X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (conicDensity 1) Xstar a b ≤ weightedLength (conicDensity 1) X c d :=
  weightedLength_le_of_calib isOpen_upperHalfPlane contDiffOn_parabolaCalibFn
    (contDiffOn_parabolaLevelFn x₀)
    (fun _ hp ↦ inner_gradient_parabolaCalibFn_levelFn x₀ hp)
    (fun _ hp ↦ norm_gradient_parabolaCalibFn hp)
    (fun _ hp ↦ by rw [norm_gradient_parabolaCalibFn hp]; exact conicDensity_pos 1 hp.ne')
    (fun _ _ ↦ by
      rw [gradient_parabolaLevelFn x₀ _, norm_euclid2]
      exact Real.sqrt_pos.mpr (by positivity))
    hXstar (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- Parameterized parabola arc `t ↦ (x₀ - (1 / 2) t², t)` for `t > 0`. -/
def parabolaArc (x₀ t : ℝ) : E2 := euclid2 (x₀ - (1 / 2 : ℝ) * t ^ 2) t

/-- Unfolding identity for `parabolaArc`. -/
theorem parabolaArc_def (x₀ t : ℝ) :
    parabolaArc x₀ t = euclid2 (x₀ - (1 / 2 : ℝ) * t ^ 2) t := rfl

@[simp, grind =] theorem parabolaArc_zero (x₀ t : ℝ) :
    parabolaArc x₀ t 0 = x₀ - (1 / 2 : ℝ) * t ^ 2 := rfl

@[simp, grind =] theorem parabolaArc_one (x₀ t : ℝ) : parabolaArc x₀ t 1 = t := rfl

/-- **Parameterized parabola arc minimality**: for `0 < a < b`, `parabolaArc x₀` on `[a, b]`
minimizes `conicDensity 1`-weighted arc length among all `C¹` competitors in `upperHalfPlane`
sharing its endpoints. -/
theorem weightedLength_parabolaArc_le (x₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn upperHalfPlane X c d)
    (hXc : X c = parabolaArc x₀ a) (hXd : X d = parabolaArc x₀ b) :
    weightedLength (conicDensity 1) (parabolaArc x₀) a b ≤
      weightedLength (conicDensity 1) X c d := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (parabolaArc x₀) (euclid2 (-t) 1) t := fun t _ ↦
    hasDerivAt_euclid2
      (hasDerivAt_congr_deriv'
        (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).const_sub x₀) (by ring))
      (hasDerivAt_id t)
  have hcont : ContinuousOn (fun t : ℝ ↦ euclid2 (-t) 1) (Icc a b) :=
    (contDiff_euclid2 (n := 1) contDiff_id.neg contDiff_const).continuous.continuousOn
  have hreg : IsRegularC1CurveOn upperHalfPlane (parabolaArc x₀) a b := by
    refine isRegularC1CurveOn_of_hasDerivAt hab hderiv hcont
      (fun t ht ↦ ha.trans_le ht.1) fun _ _ h0 ↦ ?_
    have h := congrArg (fun p : E2 ↦ p 1) h0; norm_num at h
  exact weightedLength_parabolaLevel_le x₀ hreg (fun _ _ ↦ by simp) hX hXc hXd

end ParabolaRegime

/-! ### Part 5: Hyperbola Regime (`ε ∈ (1, ∞)`) -/

section HyperbolaRegime

/-- Hyperbola branch level-set function `g(x, y) = (1 - ε²)(x - x₀) - √(1 - (1 - ε²) y²)` on
`upperHalfPlane` for `ε ∈ (1, ∞)`. -/
def hyperbolaLevelFn (ε x₀ : ℝ) (p : E2) : ℝ :=
  (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)

/-- Unfolding identity for `hyperbolaLevelFn`. -/
theorem hyperbolaLevelFn_def (ε x₀ : ℝ) (p : E2) :
    hyperbolaLevelFn ε x₀ p =
      (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) := rfl

@[simp, grind =] theorem hyperbolaLevelFn_apply (ε x₀ : ℝ) (p : E2) :
    hyperbolaLevelFn ε x₀ p =
      (1 - ε ^ 2) * (p 0 - x₀) - Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) := rfl

/-- Hyperbola calibration function
`f(x, y) = -x + √(1 - (1 - ε²) y²) - (1 / 2) ln((1 + 1 / u) / (1 - 1 / u))` where
`u = √(1 - (1 - ε²) y²) > 1` on `upperHalfPlane` for `ε ∈ (1, ∞)`. -/
def hyperbolaCalibFn (ε : ℝ) (p : E2) : ℝ :=
  -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
    (1 / 2 : ℝ) * Real.log
      ((1 + 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
        (1 - 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)))

/-- Unfolding identity for `hyperbolaCalibFn`. -/
theorem hyperbolaCalibFn_def (ε : ℝ) (p : E2) :
    hyperbolaCalibFn ε p =
      -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
            (1 - 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))) := rfl

@[simp, grind =] theorem hyperbolaCalibFn_apply (ε : ℝ) (p : E2) :
    hyperbolaCalibFn ε p =
      -p 0 + Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) -
        (1 / 2 : ℝ) * Real.log
          ((1 + 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) /
            (1 - 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))) := rfl

private theorem hyperbola_rad_bounds {ε y : ℝ} (hε : 1 < ε) (hy : 0 < y) :
    0 < ε ^ 2 - 1 ∧ 1 < 1 - (1 - ε ^ 2) * y ^ 2 ∧
      1 < Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) ∧
      0 < 1 / Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) ∧
      1 / Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) < 1 := by
  have hs : 0 < ε ^ 2 - 1 := by nlinarith
  have hgt1 : 1 < 1 - (1 - ε ^ 2) * y ^ 2 := by nlinarith [pow_pos hy 2]
  have hu_gt1 : 1 < Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) := by
    have hlt : Real.sqrt 1 < Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2) :=
      Real.sqrt_lt_sqrt zero_le_one hgt1
    rwa [Real.sqrt_one] at hlt
  refine ⟨hs, hgt1, hu_gt1, one_div_pos.mpr (zero_lt_one.trans hu_gt1),
    (div_lt_one (zero_lt_one.trans hu_gt1)).mpr hu_gt1⟩

/-- Smoothness (`C^n` for every `n`) of `hyperbolaLevelFn ε x₀` on `upperHalfPlane` (`1 < ε`). -/
theorem contDiffOn_hyperbolaLevelFn {ε : ℝ} (x₀ : ℝ) (hε : 1 < ε) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperbolaLevelFn ε x₀) upperHalfPlane := by
  have hrad : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))
      upperHalfPlane :=
    ((contDiff_const.sub (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).contDiffOn)
      |>.sqrt fun _ hp ↦ (zero_lt_one.trans (hyperbola_rad_bounds hε hp).2.1).ne'
  exact (contDiffOn_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub contDiffOn_const)).sub hrad

/-- Smoothness (`C^n` for every `n`) of `hyperbolaCalibFn ε` on `upperHalfPlane` (`1 < ε`). -/
theorem contDiffOn_hyperbolaCalibFn {ε : ℝ} (hε : 1 < ε) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperbolaCalibFn ε) upperHalfPlane := by
  have hu : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))
      upperHalfPlane :=
    ((contDiff_const.sub (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).contDiffOn)
      |>.sqrt fun _ hp ↦ (zero_lt_one.trans (hyperbola_rad_bounds hε hp).2.1).ne'
  have hinv : ContDiffOn ℝ n (fun p : E2 ↦ 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2))
      upperHalfPlane :=
    contDiffOn_const.div hu fun _ hp ↦ (zero_lt_one.trans (hyperbola_rad_bounds hε hp).2.2.1).ne'
  have hart := contDiffOn_half_log_artanh hinv fun _ hp ↦ by
    obtain ⟨_, _, _, h4, h5⟩ := hyperbola_rad_bounds hε hp
    exact ⟨by linarith, h5⟩
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.contDiffOn.add hu).sub hart

/-- Exact Euclidean gradient of `hyperbolaLevelFn ε x₀` on `upperHalfPlane` (`1 < ε`). -/
theorem gradient_hyperbolaLevelFn {ε : ℝ} (x₀ : ℝ) (hε : 1 < ε) {p : E2}
    (hp : p ∈ upperHalfPlane) :
    gradient (hyperbolaLevelFn ε x₀) p =
      euclid2 (1 - ε ^ 2) ((1 - ε ^ 2) * p 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) := by
  obtain ⟨_, hgt1, _, _, _⟩ := hyperbola_rad_bounds hε hp
  have hpos : 0 < 1 - (1 - ε ^ 2) * p 1 ^ 2 := zero_lt_one.trans hgt1
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : hyperbolaLevelFn ε x₀ = fun q : E2 ↦
      (1 - ε ^ 2) * (q 0 - x₀) + (-Real.sqrt (1 - (1 - ε ^ 2) * q 1 ^ 2)) := by
    ext q; simp [sub_eq_add_neg]
  have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - (1 - ε ^ 2) * y ^ 2)
      (-2 * (1 - ε ^ 2) * p 1) (p 1) :=
    hasDerivAt_congr_deriv' (((hasDerivAt_pow 2 (p 1)).const_mul (1 - ε ^ 2)).const_sub 1) (by ring)
  have hy : HasDerivAt (fun y : ℝ ↦ -Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2))
      ((1 - ε ^ 2) * p 1 / Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2)) (p 1) :=
    hasDerivAt_congr_deriv' (hd_in.sqrt hpos.ne').neg (by field_simp [hs_ne])
  rw [heq]
  exact gradient_add_sep
    (hasDerivAt_congr_deriv' (((hasDerivAt_id (p 0)).sub_const x₀).const_mul (1 - ε ^ 2)) (by ring))
    hy

/-- Exact Euclidean gradient of `hyperbolaCalibFn ε` on `upperHalfPlane` (`1 < ε`). -/
theorem gradient_hyperbolaCalibFn {ε : ℝ} (hε : 1 < ε) {p : E2} (hp : p ∈ upperHalfPlane) :
    gradient (hyperbolaCalibFn ε) p =
      euclid2 (-1) (Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) / p 1) := by
  have hy_pos : 0 < p 1 := hp
  obtain ⟨hs, hgt1, hu_gt1, hinv_pos, hinv_lt1⟩ := hyperbola_rad_bounds hε hy_pos
  have hpos : 0 < 1 - (1 - ε ^ 2) * p 1 ^ 2 := zero_lt_one.trans hgt1
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let u := fun y : ℝ ↦ Real.sqrt (1 - (1 - ε ^ 2) * y ^ 2)
  have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - (1 - ε ^ 2) * y ^ 2)
      (-2 * (1 - ε ^ 2) * p 1) (p 1) :=
    hasDerivAt_congr_deriv' (((hasDerivAt_pow 2 (p 1)).const_mul (1 - ε ^ 2)).const_sub 1) (by ring)
  have hu_d : HasDerivAt u ((-2 * (1 - ε ^ 2) * p 1) / (2 * u (p 1))) (p 1) :=
    hd_in.sqrt hpos.ne'
  have hinv_d : HasDerivAt (fun y : ℝ ↦ 1 / u y)
      (-((-2 * (1 - ε ^ 2) * p 1) / (2 * u (p 1))) / u (p 1) ^ 2) (p 1) := by
    have hi : HasDerivAt (fun y : ℝ ↦ (u y)⁻¹)
        (-((-2 * (1 - ε ^ 2) * p 1) / (2 * u (p 1))) / u (p 1) ^ 2) (p 1) :=
      hu_d.inv hs_ne
    simpa only [one_div] using hi
  have hart := (hasDerivAt_half_log_artanh (by linarith) hinv_lt1).comp (p 1) hinv_d
  have hu_sq : u (p 1) ^ 2 = 1 - (1 - ε ^ 2) * p 1 ^ 2 := Real.sq_sqrt hpos.le
  have hu_ne : u (p 1) ≠ 0 := hs_ne
  have hs'_ne : 1 - ε ^ 2 ≠ 0 := by linarith
  have h1s_ne : u (p 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have hfrac : 1 - (1 / u (p 1)) ^ 2 = (u (p 1) ^ 2 - 1) / u (p 1) ^ 2 := by
    field_simp [hu_ne]
  have hy_eq : (-2 * (1 - ε ^ 2) * p 1) / (2 * u (p 1)) -
      (1 - (1 / u (p 1)) ^ 2)⁻¹ *
        (-((-2 * (1 - ε ^ 2) * p 1) / (2 * u (p 1))) / u (p 1) ^ 2) =
      u (p 1) / p 1 := by
    rw [hfrac]
    field_simp [hs'_ne, hy_pos.ne', hu_ne, h1s_ne]
    rw [hu_sq]; ring
  have heq : hyperbolaCalibFn ε = fun q : E2 ↦
      (-q 0) + (u (q 1) - (1 / 2 : ℝ) * Real.log ((1 + 1 / u (q 1)) / (1 - 1 / u (q 1)))) := by
    ext q; simp only [hyperbolaCalibFn_apply, u]; ring
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0)).neg (hasDerivAt_congr_deriv' (hu_d.sub hart) hy_eq)

/-- Orthogonality `⟪∇(hyperbolaCalibFn ε), ∇(hyperbolaLevelFn ε x₀)⟫ = 0` on `upperHalfPlane`. -/
theorem inner_gradient_hyperbolaCalibFn_levelFn {ε : ℝ} (x₀ : ℝ) (hε : 1 < ε) {p : E2}
    (hp : p ∈ upperHalfPlane) :
    inner ℝ (gradient (hyperbolaCalibFn ε) p) (gradient (hyperbolaLevelFn ε x₀) p) = 0 := by
  have hy : 0 < p 1 := hp
  have hs_ne : Real.sqrt (1 - (1 - ε ^ 2) * p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (zero_lt_one.trans (hyperbola_rad_bounds hε hy).2.1)).ne'
  rw [gradient_hyperbolaCalibFn hε hp, gradient_hyperbolaLevelFn x₀ hε hp, inner_euclid2]
  field_simp [hy.ne', hs_ne]; ring

/-- Norm identity `‖∇(hyperbolaCalibFn ε) p‖ = conicDensity ε p` on `upperHalfPlane` (`1 < ε`). -/
theorem norm_gradient_hyperbolaCalibFn {ε : ℝ} (hε : 1 < ε) {p : E2}
    (hp : p ∈ upperHalfPlane) :
    ‖gradient (hyperbolaCalibFn ε) p‖ = conicDensity ε p := by
  have hy : 0 < p 1 := hp
  have hpos := zero_lt_one.trans (hyperbola_rad_bounds hε hy).2.1
  rw [gradient_hyperbolaCalibFn hε hp, norm_euclid2, conicDensity_def]
  congr 1
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp [hy.ne']; ring

/-- **Hyperbola branch length minimization (`ε ∈ (1, ∞)`)**: on `upperHalfPlane`, any regular `C¹`
curve in `{hyperbolaLevelFn ε x₀ = 0}` minimizes `conicDensity ε`-weighted arc length among all
fixed-endpoint `C¹` competitors in `upperHalfPlane`. -/
theorem weightedLength_hyperbolaLevel_le {ε : ℝ} (x₀ : ℝ) (hε : 1 < ε)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn upperHalfPlane Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, hyperbolaLevelFn ε x₀ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn upperHalfPlane X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (conicDensity ε) Xstar a b ≤ weightedLength (conicDensity ε) X c d :=
  weightedLength_le_of_calib isOpen_upperHalfPlane (contDiffOn_hyperbolaCalibFn hε)
    (contDiffOn_hyperbolaLevelFn x₀ hε)
    (fun _ hp ↦ inner_gradient_hyperbolaCalibFn_levelFn x₀ hε hp)
    (fun _ hp ↦ norm_gradient_hyperbolaCalibFn hε hp)
    (fun _ hp ↦ by rw [norm_gradient_hyperbolaCalibFn hε hp]; exact conicDensity_pos ε hp.ne')
    (fun _ hp ↦ by
      rw [gradient_hyperbolaLevelFn x₀ hε hp, norm_euclid2]
      have hs_ne : 1 - ε ^ 2 ≠ 0 := by nlinarith
      exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs_ne) (sq_nonneg _)))
    hXstar (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- Parameterized hyperbola branch `t ↦ (x₀ - √(1 + (ε² - 1) t²) / (ε² - 1), t)` for `ε > 1`
and `t > 0`. -/
def hyperbolaArc (ε x₀ t : ℝ) : E2 :=
  euclid2 (x₀ - Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2) / (ε ^ 2 - 1)) t

/-- Unfolding identity for `hyperbolaArc`. -/
theorem hyperbolaArc_def (ε x₀ t : ℝ) :
    hyperbolaArc ε x₀ t =
      euclid2 (x₀ - Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2) / (ε ^ 2 - 1)) t := rfl

@[simp, grind =] theorem hyperbolaArc_zero (ε x₀ t : ℝ) :
    hyperbolaArc ε x₀ t 0 = x₀ - Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2) / (ε ^ 2 - 1) := rfl

@[simp, grind =] theorem hyperbolaArc_one (ε x₀ t : ℝ) : hyperbolaArc ε x₀ t 1 = t := rfl

/-- **Parameterized hyperbola branch minimality**: for `1 < ε` and `0 < a < b`,
`hyperbolaArc ε x₀` on `[a, b]` minimizes `conicDensity ε`-weighted arc length among all `C¹`
competitors in `upperHalfPlane` sharing its endpoints. -/
theorem weightedLength_hyperbolaArc_le {ε : ℝ} (x₀ : ℝ) (hε : 1 < ε) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn upperHalfPlane X c d)
    (hXc : X c = hyperbolaArc ε x₀ a) (hXd : X d = hyperbolaArc ε x₀ b) :
    weightedLength (conicDensity ε) (hyperbolaArc ε x₀) a b ≤
      weightedLength (conicDensity ε) X c d := by
  have hs : 0 < ε ^ 2 - 1 := by nlinarith
  have hpos_rad : ∀ t : ℝ, 0 < 1 + (ε ^ 2 - 1) * t ^ 2 := fun t ↦ by
    nlinarith [sq_nonneg t]
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (hyperbolaArc ε x₀)
        (euclid2 (-t / Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2)) 1) t := fun t _ ↦ by
    have hs_ne : Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos_rad t)).ne'
    have hd_in : HasDerivAt (fun s : ℝ ↦ 1 + (ε ^ 2 - 1) * s ^ 2)
        (2 * (ε ^ 2 - 1) * t) t :=
      hasDerivAt_congr_deriv' (((hasDerivAt_pow 2 t).const_mul (ε ^ 2 - 1)).const_add 1) (by ring)
    have hx : HasDerivAt (fun s : ℝ ↦ x₀ - Real.sqrt (1 + (ε ^ 2 - 1) * s ^ 2) / (ε ^ 2 - 1))
        (-t / Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2)) t :=
      hasDerivAt_congr_deriv' (((hd_in.sqrt (hpos_rad t).ne').div_const (ε ^ 2 - 1)).const_sub x₀)
        (by field_simp [hs.ne', hs_ne])
    exact hasDerivAt_euclid2 hx (hasDerivAt_id t)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ euclid2 (-t / Real.sqrt (1 + (ε ^ 2 - 1) * t ^ 2)) 1) (Icc a b) := fun t _ ↦
    (contDiffAt_euclid2 (n := 1)
      (contDiffAt_id.neg.div
        (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt).sqrt
          (hpos_rad t).ne')
        (Real.sqrt_pos.mpr (hpos_rad t)).ne')
      contDiffAt_const).continuousAt.continuousWithinAt
  have hreg : IsRegularC1CurveOn upperHalfPlane (hyperbolaArc ε x₀) a b := by
    refine isRegularC1CurveOn_of_hasDerivAt hab hderiv hcont
      (fun t ht ↦ ha.trans_le ht.1) fun _ _ h0 ↦ ?_
    have h := congrArg (fun p : E2 ↦ p 1) h0; norm_num at h
  have hlevel : ∀ t ∈ Icc a b, hyperbolaLevelFn ε x₀ (hyperbolaArc ε x₀ t) = 0 := fun t _ ↦ by
    have h1 : 1 - (1 - ε ^ 2) * t ^ 2 = 1 + (ε ^ 2 - 1) * t ^ 2 := by ring
    rw [hyperbolaLevelFn_def, hyperbolaArc_zero, hyperbolaArc_one, h1]
    field_simp [hs.ne']; ring
  exact weightedLength_hyperbolaLevel_le x₀ hε hreg hlevel hX hXc hXd

end HyperbolaRegime

end Papers.arxiv_2202_00942

end
