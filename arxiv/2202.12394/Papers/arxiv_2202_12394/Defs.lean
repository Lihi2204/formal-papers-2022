module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.TaylorBounds
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Definitions and Canonical Carrier Bridges for the Evaluation of the Gauss Integral

This module defines the mathematical objects of Dmitri Martila and Stefan Groote,
*Evaluation of the Gauss integral* (`arXiv:2202.12394v2`, *Stats* 2022, 5(2), 538–545), on top of
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `stdNormalDensity`: the standard normal probability density $\rho(x) = \frac{1}{\sqrt{2\pi}}
  e^{-x^2/2}$ (`gauss.tex` Eq. (1)), defined directly via `ProbabilityTheory.gaussianPDFReal 0 1`.
- `gaussProb`: the symmetric bounded Gauss probability integral $P(t) = \int_{-t}^t \rho(x)\,dx$
  (`gauss.tex` Eq. (2) and Eq. (10)), bridged to `ProbabilityTheory.gaussianReal 0 1`,
  `ProbabilityTheory.gaussianQ`, and `TauCeti.Real.erf`.
- `gaussDensity2D`, `integrationSquare`, `integrationDisk`, `diskIntegralSq`, `diskIntegral`:
  the planar Gaussian density on $\mathbb{R} \times \mathbb{R}$, the square $[-t, t]^2$, the closed
  disk of radius $R$, and the analytic disk integral $I^2(R) = 1 - e^{-R^2/2}$ (`gauss.tex`
  Eq. (4) and Eq. (5), lines 112–114).
- `effectiveWidth`, `lowerBoundPm`, `upperBoundPM`, `shentonLower`, `shentonUpper`:
  the effective width function $k(t)$ (`gauss.tex` Eq. (6)), the leading-order constraints
  $P_m(t) = \sqrt{1 - e^{-t^2/2}}$ and $P_M(t) = \sqrt{1 - e^{-(2/\pi)t^2}}$ (`gauss.tex`
  Eq. (7)), and Shenton's (1954) bounds (`gauss.tex` Eqs. (8)–(9), lines 135–138).
- `gaussApproxSq`, `gaussApprox`, `gaussApprox1`, `gaussApprox2`, `gaussApprox3`,
  `gaussApproxHalfStep`, `nodeResidualQ`: the $N$-exponential approximation family and the
  special cases studied in Sections 3–5 and Appendix A.
- `planarRotate`, `rotatedSquare`, `innerOctagon`, `outerOctagon`, `innerOctagonProb`,
  `outerOctagonProb`, `ternaryInner12Gon`, `ternaryMid12Gon`, `ternaryOuter12Gon`,
  `ternaryInner12GonProb`, `ternaryMid12GonProb`, `ternaryOuter12GonProb`: the geometric rotation
  and intersection/union regions in $\mathbb{R}^2$ from Sections 4–6 (Figures 1 and 2).
- `partitionKMin`, `partitionKMax`, `binaryUpperK`, `ternaryUpperK`, `extremalLowerSq`,
  `extremalUpperSq`, `extremalLower`, `extremalUpper`, `extremalDiffH`, `secantMoment`,
  `secantMomentSum`, `seriesApproxSq`: the uniform partition interval bounds, extremal
  approximations, telescoping difference $H(t) = e^{-t^2/2} - e^{-t^2}$, and continuum-limit series
  coefficients $c_n = \int_0^{\pi/4} \cos^{-2n}\phi\,d\phi$ from Appendix A.

## Main declarations

- `Papers.«arxiv-2202.12394».stdNormalDensity`
- `Papers.«arxiv-2202.12394».gaussProb`
- `Papers.«arxiv-2202.12394».diskIntegralSq`
- `Papers.«arxiv-2202.12394».diskIntegral`
- `Papers.«arxiv-2202.12394».effectiveWidth`
- `Papers.«arxiv-2202.12394».lowerBoundPm`
- `Papers.«arxiv-2202.12394».upperBoundPM`
- `Papers.«arxiv-2202.12394».shentonLower`
- `Papers.«arxiv-2202.12394».shentonUpper`
- `Papers.«arxiv-2202.12394».gaussApproxSq`
- `Papers.«arxiv-2202.12394».gaussApprox`
- `Papers.«arxiv-2202.12394».innerOctagonProb`
- `Papers.«arxiv-2202.12394».outerOctagonProb`
- `Papers.«arxiv-2202.12394».partitionKMin`
- `Papers.«arxiv-2202.12394».partitionKMax`
- `Papers.«arxiv-2202.12394».secantMoment`
- `Papers.«arxiv-2202.12394».seriesApproxSq`
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### Section 2: Standard normal density and bounded Gauss integral -/

/-- The standard normal density distribution $\rho(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$
(`gauss.tex` Eq. (1), line 87), defined directly via the canonical Mathlib carrier
`ProbabilityTheory.gaussianPDFReal 0 1`. -/
noncomputable def stdNormalDensity (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

theorem stdNormalDensity_def (x : ℝ) :
    stdNormalDensity x = gaussianPDFReal 0 1 x := by rfl

theorem stdNormalDensity_eq_gaussianPDFReal (x : ℝ) :
    stdNormalDensity x = gaussianPDFReal 0 1 x := by rfl

/-- Explicit exponential formula $\rho(x) = (\sqrt{2\pi})^{-1} e^{-x^2/2}$ (`gauss.tex` Eq. (1)). -/
theorem stdNormalDensity_apply (x : ℝ) :
    stdNormalDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalDensity_def, gaussianPDFReal_def]
  simp [sub_zero]

@[simp]
theorem stdNormalDensity_neg (x : ℝ) :
    stdNormalDensity (-x) = stdNormalDensity x := by
  simp only [stdNormalDensity_apply, neg_sq]

@[simp]
theorem stdNormalDensity_zero :
    stdNormalDensity 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdNormalDensity_apply]
  simp

theorem stdNormalDensity_pos (x : ℝ) : 0 < stdNormalDensity x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

theorem stdNormalDensity_nonneg (x : ℝ) : 0 ≤ stdNormalDensity x :=
  gaussianPDFReal_nonneg 0 1 x

theorem continuous_stdNormalDensity : Continuous stdNormalDensity := by
  have h : stdNormalDensity = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x
    exact stdNormalDensity_apply x
  rw [h]
  fun_prop

theorem integrable_stdNormalDensity : Integrable stdNormalDensity :=
  integrable_gaussianPDFReal 0 1

theorem integral_stdNormalDensity_eq_one : ∫ x : ℝ, stdNormalDensity x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The bounded Gauss probability integral $P(t) = \int_{-t}^t \rho(x)\,dx$ (`gauss.tex` Eq. (2),
line 94, and Eq. (10), line 151). -/
noncomputable def gaussProb (t : ℝ) : ℝ :=
  ∫ x in -t..t, stdNormalDensity x

theorem gaussProb_def (t : ℝ) :
    gaussProb t = ∫ x in -t..t, stdNormalDensity x := by rfl

/-- Explicit formula $P(t) = \frac{1}{\sqrt{2\pi}} \int_{-t}^t e^{-x^2/2}\,dx$
(`gauss.tex` Eq. (10), `\label{pppte}`, line 151). -/
theorem gaussProb_eq_inv_sqrt_two_pi_mul_integral (t : ℝ) :
    gaussProb t = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in -t..t, Real.exp (-x ^ 2 / 2) := by
  rw [gaussProb_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact stdNormalDensity_apply x

@[simp]
theorem gaussProb_zero : gaussProb 0 = 0 := by
  rw [gaussProb_def]
  simp

@[simp]
theorem gaussProb_neg (t : ℝ) : gaussProb (-t) = -gaussProb t := by
  rw [gaussProb_def, gaussProb_def, intervalIntegral.integral_symm, neg_neg]

/-- By evenness of $\rho(x)$, $P(t) = 2 \int_0^t \rho(x)\,dx = \sqrt{\frac{2}{\pi}} \int_0^t
e^{-x^2/2}\,dx$. -/
theorem gaussProb_eq_two_mul_integral_zero (t : ℝ) :
    gaussProb t = 2 * ∫ x in (0 : ℝ)..t, stdNormalDensity x := by
  rw [gaussProb_def]
  have hsplit :
      (∫ x in -t..t, stdNormalDensity x) =
        (∫ x in -t..(0 : ℝ), stdNormalDensity x) + ∫ x in (0 : ℝ)..t, stdNormalDensity x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_stdNormalDensity.intervalIntegrable _ _)
      (continuous_stdNormalDensity.intervalIntegrable _ _)).symm
  have hneg :
      (∫ x in -t..(0 : ℝ), stdNormalDensity x) = ∫ x in (0 : ℝ)..t, stdNormalDensity x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -t) (b := (0 : ℝ)) stdNormalDensity
    simp only [stdNormalDensity_neg, neg_zero, neg_neg] at hcomp
    exact hcomp
  rw [hsplit, hneg, two_mul]

/-- Canonical bridge connecting $P(t)$ to `ProbabilityTheory.gaussianQ`:
$P(t) = 1 - 2\,Q(t)$. -/
theorem gaussProb_eq_one_sub_two_mul_gaussianQ (t : ℝ) :
    gaussProb t = 1 - 2 * gaussianQ t := by
  rw [gaussianQ_eq_half_sub_intervalIntegral, gaussProb_eq_two_mul_integral_zero]
  have hcongr :
      (∫ x in (0 : ℝ)..t, stdNormalDensity x) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..t, Real.exp (-x ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  rw [hcongr]
  ring

/-- Canonical bridge connecting $P(t)$ to `TauCeti.Real.erf`:
$P(t) = \mathrm{erf}(t / \sqrt{2})$. -/
theorem gaussProb_eq_erf (t : ℝ) :
    gaussProb t = TauCeti.Real.erf (t / Real.sqrt 2) := by
  rw [gaussProb_eq_one_sub_two_mul_gaussianQ, gaussianQ_eq_erfc_div_two,
    TauCeti.Real.erfc_def]
  ring

/-- Canonical bridge connecting $P(t)$ for $t \ge 0$ to the standard Gaussian probability measure
`ProbabilityTheory.gaussianReal 0 1` of the symmetric interval $[-t, t]$. -/
theorem gaussProb_eq_gaussianReal_Icc {t : ℝ} (ht : 0 ≤ t) :
    gaussProb t = (gaussianReal 0 1).real (Set.Icc (-t) t) := by
  have h1 : (gaussianReal 0 1).real (Set.Icc (-t) t) =
      ∫ x in Set.Icc (-t) t, gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
  rw [h1, gaussProb_def, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  rfl

theorem gaussProb_pos {t : ℝ} (ht : 0 < t) : 0 < gaussProb t := by
  rw [gaussProb_eq_erf]
  exact TauCeti.Real.erf_pos (div_pos ht (Real.sqrt_pos.mpr zero_lt_two))

theorem gaussProb_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gaussProb t := by
  rw [gaussProb_eq_erf]
  exact TauCeti.Real.erf_nonneg (div_nonneg ht (Real.sqrt_nonneg 2))

theorem gaussProb_lt_one (t : ℝ) : gaussProb t < 1 := by
  rw [gaussProb_eq_erf]
  exact TauCeti.Real.erf_lt_one _

theorem abs_gaussProb_lt_one (t : ℝ) : |gaussProb t| < 1 := by
  rw [gaussProb_eq_erf]
  exact TauCeti.Real.abs_erf_lt_one _

theorem strictMono_gaussProb : StrictMono gaussProb := by
  intro a b hab
  rw [gaussProb_eq_erf, gaussProb_eq_erf]
  exact TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr zero_lt_two))

theorem hasDerivAt_gaussProb (t : ℝ) :
    HasDerivAt gaussProb (2 * stdNormalDensity t) t := by
  have hq : HasDerivAt (fun x ↦ 1 - 2 * gaussianQ x) (2 * stdNormalDensity t) t := by
    have h1 := (hasDerivAt_gaussianQ t).const_mul 2
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h2 using 1
    rw [stdNormalDensity_def]
    ring
  exact hq.congr_of_eventuallyEq
    (Filter.Eventually.of_forall gaussProb_eq_one_sub_two_mul_gaussianQ)

theorem continuous_gaussProb : Continuous gaussProb :=
  (Differentiable.continuous fun t ↦ (hasDerivAt_gaussProb t).differentiableAt)

/-! ### Planar Gaussian density, squares, disks, and leading bounds -/

/-- The planar standard normal density $\rho_2(x, y) = \frac{1}{2\pi} e^{-(x^2+y^2)/2}$ on
$\mathbb{R} \times \mathbb{R}$ (`gauss.tex` lines 100–106). -/
noncomputable def gaussDensity2D (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)

theorem gaussDensity2D_def (p : ℝ × ℝ) :
    gaussDensity2D p = (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by rfl

@[simp]
theorem gaussDensity2D_mk (x y : ℝ) :
    gaussDensity2D (x, y) = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by rfl

/-- The planar density factors as the product of the 1D standard normal densities:
$\rho_2(x, y) = \rho(x)\,\rho(y)$. -/
theorem gaussDensity2D_eq_mul_stdNormalDensity (p : ℝ × ℝ) :
    gaussDensity2D p = stdNormalDensity p.1 * stdNormalDensity p.2 := by
  rw [gaussDensity2D_def, stdNormalDensity_apply, stdNormalDensity_apply]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
        rw [hsqrt, ← Real.exp_add]
        congr 2
        ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) := by ring

theorem gaussDensity2D_pos (p : ℝ × ℝ) : 0 < gaussDensity2D p := by
  rw [gaussDensity2D_eq_mul_stdNormalDensity]
  exact mul_pos (stdNormalDensity_pos p.1) (stdNormalDensity_pos p.2)

theorem gaussDensity2D_nonneg (p : ℝ × ℝ) : 0 ≤ gaussDensity2D p :=
  (gaussDensity2D_pos p).le

/-- The integration square $[-t, t] \times [-t, t]$ (`gauss.tex` Fig. 1(A), lines 100–102). -/
def integrationSquare (t : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-t) t ×ˢ Set.Icc (-t) t

theorem integrationSquare_def (t : ℝ) :
    integrationSquare t = Set.Icc (-t) t ×ˢ Set.Icc (-t) t := by rfl

@[simp]
theorem mem_integrationSquare_iff {t : ℝ} {p : ℝ × ℝ} :
    p ∈ integrationSquare t ↔ (-t ≤ p.1 ∧ p.1 ≤ t) ∧ (-t ≤ p.2 ∧ p.2 ≤ t) := by
  rw [integrationSquare_def]
  exact Set.mem_prod

/-- The closed disk of radius $R$ centered at the origin,
$\{(x, y) \in \mathbb{R}^2 \mid x^2 + y^2 \le R^2\}$ (`gauss.tex` Fig. 1(A), lines 109–114). -/
def integrationDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}

theorem integrationDisk_def (R : ℝ) :
    integrationDisk R = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by rfl

@[simp]
theorem mem_integrationDisk_iff {R : ℝ} {p : ℝ × ℝ} :
    p ∈ integrationDisk R ↔ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
  rw [integrationDisk_def]
  rfl

/-- The analytic squared disk integral $I^2(R) = 1 - e^{-R^2/2}$ (`gauss.tex` line 113). -/
noncomputable def diskIntegralSq (R : ℝ) : ℝ :=
  1 - Real.exp (-R ^ 2 / 2)

theorem diskIntegralSq_def (R : ℝ) :
    diskIntegralSq R = 1 - Real.exp (-R ^ 2 / 2) := by rfl

@[simp]
theorem diskIntegralSq_zero : diskIntegralSq 0 = 0 := by
  simp [diskIntegralSq_def]

@[simp]
theorem diskIntegralSq_neg (R : ℝ) : diskIntegralSq (-R) = diskIntegralSq R := by
  simp [diskIntegralSq_def]

theorem diskIntegralSq_nonneg (R : ℝ) : 0 ≤ diskIntegralSq R := by
  rw [diskIntegralSq_def, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])

/-- The disk integral radius function $I(R) = \sqrt{1 - e^{-R^2/2}}$ (`gauss.tex` lines 113–117). -/
noncomputable def diskIntegral (R : ℝ) : ℝ :=
  Real.sqrt (diskIntegralSq R)

theorem diskIntegral_def (R : ℝ) :
    diskIntegral R = Real.sqrt (1 - Real.exp (-R ^ 2 / 2)) := by rfl

@[simp]
theorem diskIntegral_zero : diskIntegral 0 = 0 := by
  simp [diskIntegral_def]

@[simp]
theorem diskIntegral_neg (R : ℝ) : diskIntegral (-R) = diskIntegral R := by
  simp [diskIntegral_def]

@[simp]
theorem sq_diskIntegral (R : ℝ) : (diskIntegral R) ^ 2 = diskIntegralSq R := by
  rw [diskIntegral_def, ← diskIntegralSq_def]
  exact Real.sq_sqrt (diskIntegralSq_nonneg R)

/-- The effective width function $k(t) = \frac{1}{|t|}\sqrt{-2\ln(1 - P(t)^2)}$ satisfying
$P(t) = \sqrt{1 - e^{-k(t)^2 t^2 / 2}}$ for $t > 0$ (`gauss.tex` Eq. (6), line 120). -/
noncomputable def effectiveWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - gaussProb t ^ 2)) / |t|

theorem effectiveWidth_def (t : ℝ) :
    effectiveWidth t = Real.sqrt (-2 * Real.log (1 - gaussProb t ^ 2)) / |t| := by rfl

/-- The leading-order lower bound $P_m(t) = \sqrt{1 - e^{-t^2/2}}$ (`gauss.tex` Eq. (7) /
`\label{Eq44}`, line 127). -/
noncomputable def lowerBoundPm (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-t ^ 2 / 2))

theorem lowerBoundPm_def (t : ℝ) :
    lowerBoundPm t = Real.sqrt (1 - Real.exp (-t ^ 2 / 2)) := by rfl

@[simp]
theorem lowerBoundPm_eq_diskIntegral (t : ℝ) :
    lowerBoundPm t = diskIntegral t := by rfl

/-- The leading-order upper bound $P_M(t) = \sqrt{1 - e^{-(2/\pi)t^2}}$ corresponding to
$k = \sqrt{4/\pi}$ (`gauss.tex` lines 124–129, Eq. (7) / `\label{Eq44}`). -/
noncomputable def upperBoundPM (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-(2 / Real.pi) * t ^ 2))

theorem upperBoundPM_def (t : ℝ) :
    upperBoundPM t = Real.sqrt (1 - Real.exp (-(2 / Real.pi) * t ^ 2)) := by rfl

/-- Shenton's (1954) lower bound transformed into the paper's formalism
(`gauss.tex` Eq. (8), line 135):
$P_m^{\mathrm{Shenton}}(t) = 1 - 4\sqrt{\frac{2}{\pi}} \frac{\exp(-t^2/2)}{3t + \sqrt{t^2 + 8}}$. -/
noncomputable def shentonLower (t : ℝ) : ℝ :=
  1 - 4 * Real.sqrt (2 / Real.pi) * (Real.exp (-t ^ 2 / 2) / (3 * t + Real.sqrt (t ^ 2 + 8)))

theorem shentonLower_def (t : ℝ) :
    shentonLower t =
      1 - 4 * Real.sqrt (2 / Real.pi) *
        (Real.exp (-t ^ 2 / 2) / (3 * t + Real.sqrt (t ^ 2 + 8))) := by rfl

/-- Shenton's (1954) upper bound transformed into the paper's formalism
(`gauss.tex` Eq. (9), line 138):
$P_M^{\mathrm{Shenton}}(t) = 1 - \frac{1}{\sqrt{2\pi}} (\sqrt{t^2 + 4} - t) \exp(-t^2/2)$. -/
noncomputable def shentonUpper (t : ℝ) : ℝ :=
  1 - (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (t ^ 2 + 4) - t) * Real.exp (-t ^ 2 / 2)

theorem shentonUpper_def (t : ℝ) :
    shentonUpper t =
      1 - (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (t ^ 2 + 4) - t) * Real.exp (-t ^ 2 / 2) := by
  rfl

/-- The benchmark evaluation point $t_0 = 1.0668$ used in Section 2 (line 130) and Appendix A
(Tables 1 and 2, lines 392, 409). -/
noncomputable def benchmarkT0 : ℝ := 1.0668

theorem benchmarkT0_def : benchmarkT0 = (1.0668 : ℝ) := by rfl

/-! ### Sections 3–5 & Appendix A: Exponential approximations -/

/-- The general $N$-exponential approximation to $P^2(t)$ (`gauss.tex` Appendix A, Eq. (29) /
`\label{Eqf2}`, line 372):
$P^2(k_1, \dots, k_N, t) = 1 - \frac{1}{N} \sum_{n=1}^N e^{-k_n^2 t^2 / 2}$. -/
noncomputable def gaussApproxSq (N : ℕ) (k : ℕ → ℝ) (t : ℝ) : ℝ :=
  1 - (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Real.exp (-(k n) ^ 2 * t ^ 2 / 2)

theorem gaussApproxSq_def (N : ℕ) (k : ℕ → ℝ) (t : ℝ) :
    gaussApproxSq N k t =
      1 - (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Real.exp (-(k n) ^ 2 * t ^ 2 / 2) := by rfl

/-- The general $N$-exponential approximation to $P(t)$:
$P(k_1, \dots, k_N, t) = \sqrt{1 - \frac{1}{N} \sum_{n=1}^N e^{-k_n^2 t^2 / 2}}$. -/
noncomputable def gaussApprox (N : ℕ) (k : ℕ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (gaussApproxSq N k t)

theorem gaussApprox_def (N : ℕ) (k : ℕ → ℝ) (t : ℝ) :
    gaussApprox N k t = Real.sqrt (gaussApproxSq N k t) := by rfl

/-- The 1-exponential approximation $\sqrt{1 - e^{-k_1^2 t^2 / 2}}$ (`gauss.tex` Eq. (11) /
`\label{rteq}`, line 156). -/
noncomputable def gaussApprox1 (k₁ t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2))

theorem gaussApprox1_def (k₁ t : ℝ) :
    gaussApprox1 k₁ t = Real.sqrt (1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2)) := by rfl

/-- The 2-exponential approximation
$\sqrt{1 - \frac{1}{2}(e^{-k_1^2 t^2 / 2} + e^{-k_2^2 t^2 / 2})}$
(`gauss.tex` Eq. (12) / `\label{rteq2}`, line 162, and Eq. (17), line 220). -/
noncomputable def gaussApprox2 (k₁ k₂ t : ℝ) : ℝ :=
  Real.sqrt (1 - (1 / 2 : ℝ) * (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2)))

theorem gaussApprox2_def (k₁ k₂ t : ℝ) :
    gaussApprox2 k₁ k₂ t =
      Real.sqrt
        (1 - (1 / 2 : ℝ) * (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2))) := by
  rfl

/-- The 3-exponential uniform approximation
$\sqrt{1 - \frac{1}{3}(e^{-k_1^2 t^2 / 2} + e^{-k_2^2 t^2 / 2} + e^{-k_3^2 t^2 / 2})}$
(`gauss.tex` Eq. (13) / `\label{rteq3}`, line 167). -/
noncomputable def gaussApprox3 (k₁ k₂ k₃ t : ℝ) : ℝ :=
  Real.sqrt (1 - (1 / 3 : ℝ) *
    (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2) +
      Real.exp (-k₃ ^ 2 * t ^ 2 / 2)))

theorem gaussApprox3_def (k₁ k₂ k₃ t : ℝ) :
    gaussApprox3 k₁ k₂ k₃ t =
      Real.sqrt (1 - (1 / 3 : ℝ) *
        (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2) +
          Real.exp (-k₃ ^ 2 * t ^ 2 / 2))) := by rfl

/-- The squared half-step 3-parameter approximation
$P_{\mathrm{half}}^2(k_2, k_3, k_4, t) = 1 - \frac{1}{2}e^{-k_2^2 t^2/2} -
\frac{1}{4}e^{-k_3^2 t^2/2} - \frac{1}{4}e^{-k_4^2 t^2/2}$ (`gauss.tex` Eq. (23) / `\label{k1k2}`,
lines 268–270). -/
noncomputable def gaussApproxHalfStepSq (k₂ k₃ k₄ t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.exp (-k₂ ^ 2 * t ^ 2 / 2) -
    (1 / 4 : ℝ) * Real.exp (-k₃ ^ 2 * t ^ 2 / 2) -
    (1 / 4 : ℝ) * Real.exp (-k₄ ^ 2 * t ^ 2 / 2)

theorem gaussApproxHalfStepSq_def (k₂ k₃ k₄ t : ℝ) :
    gaussApproxHalfStepSq k₂ k₃ k₄ t =
      1 - (1 / 2 : ℝ) * Real.exp (-k₂ ^ 2 * t ^ 2 / 2) -
        (1 / 4 : ℝ) * Real.exp (-k₃ ^ 2 * t ^ 2 / 2) -
        (1 / 4 : ℝ) * Real.exp (-k₄ ^ 2 * t ^ 2 / 2) := by rfl

/-- The half-step 3-parameter approximation
$P(k_2, k_3, k_4, t) = \sqrt{1 - \frac{1}{2}e^{-k_2^2 t^2/2} - \frac{1}{4}e^{-k_3^2 t^2/2} -
\frac{1}{4}e^{-k_4^2 t^2/2}}$ (`gauss.tex` Eq. (23) / `\label{k1k2}`, lines 268–270). -/
noncomputable def gaussApproxHalfStep (k₂ k₃ k₄ t : ℝ) : ℝ :=
  Real.sqrt (gaussApproxHalfStepSq k₂ k₃ k₄ t)

theorem gaussApproxHalfStep_def (k₂ k₃ k₄ t : ℝ) :
    gaussApproxHalfStep k₂ k₃ k₄ t = Real.sqrt (gaussApproxHalfStepSq k₂ k₃ k₄ t) := by rfl

/-- The 4-exponential uniform approximation
$\sqrt{1 - \frac{1}{4}(e^{-k_1^2 t^2/2} + e^{-k_2^2 t^2/2} + e^{-k_3^2 t^2/2} + e^{-k_4^2 t^2/2})}$
(`gauss.tex` Section 5, Eq. (24), lines 281–322). -/
noncomputable def gaussApprox4 (k₁ k₂ k₃ k₄ t : ℝ) : ℝ :=
  Real.sqrt (1 - (1 / 4 : ℝ) *
    (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2) +
      Real.exp (-k₃ ^ 2 * t ^ 2 / 2) + Real.exp (-k₄ ^ 2 * t ^ 2 / 2)))

theorem gaussApprox4_def (k₁ k₂ k₃ k₄ t : ℝ) :
    gaussApprox4 k₁ k₂ k₃ k₄ t =
      Real.sqrt (1 - (1 / 4 : ℝ) *
        (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2) +
          Real.exp (-k₃ ^ 2 * t ^ 2 / 2) + Real.exp (-k₄ ^ 2 * t ^ 2 / 2))) := by rfl

/-- The node residual function $Q(t) = P^2(k_2, k_3, k_4, t) - P^2(t)$ (`gauss.tex` Eq. (27),
line 304). -/
noncomputable def nodeResidualQ (k₂ k₃ k₄ t : ℝ) : ℝ :=
  gaussApproxHalfStepSq k₂ k₃ k₄ t - gaussProb t ^ 2

theorem nodeResidualQ_def (k₂ k₃ k₄ t : ℝ) :
    nodeResidualQ k₂ k₃ k₄ t = gaussApproxHalfStepSq k₂ k₃ k₄ t - gaussProb t ^ 2 := by rfl

/-! ### Sections 4–6: Geometric rotations, octagons, and ternary 12-gons in $\mathbb{R}^2$ -/

/-- Counterclockwise planar rotation by angle $\theta$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarRotate (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

theorem planarRotate_def (θ : ℝ) (p : ℝ × ℝ) :
    planarRotate θ p =
      (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := by rfl

@[simp]
theorem planarRotate_zero (p : ℝ × ℝ) : planarRotate 0 p = p := by
  ext <;> simp [planarRotate_def]

theorem planarRotate_sq_add_sq (θ : ℝ) (p : ℝ × ℝ) :
    (planarRotate θ p).1 ^ 2 + (planarRotate θ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [planarRotate_def]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.cos_sq_add_sin_sq θ

@[simp]
theorem gaussDensity2D_planarRotate (θ : ℝ) (p : ℝ × ℝ) :
    gaussDensity2D (planarRotate θ p) = gaussDensity2D p := by
  simp only [gaussDensity2D_def, planarRotate_sq_add_sq]

/-- The square $[-t, t]^2$ rotated by angle $\theta$, modeled via its inverse rotation preimage
$\{p \in \mathbb{R}^2 \mid R_{-\theta}(p) \in [-t, t]^2\}$. -/
noncomputable def rotatedSquare (θ t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | planarRotate (-θ) p ∈ integrationSquare t}

theorem rotatedSquare_def (θ t : ℝ) :
    rotatedSquare θ t = {p : ℝ × ℝ | planarRotate (-θ) p ∈ integrationSquare t} := by rfl

@[simp]
theorem rotatedSquare_zero (t : ℝ) : rotatedSquare 0 t = integrationSquare t := by
  ext p
  simp [rotatedSquare_def]

/-- The inner 8-angle figure (octagon) formed by the intersection of the square $[-t, t]^2$ and
its copy rotated by $\pi/4$ (`gauss.tex` Fig. 1(B), lines 186–205). -/
noncomputable def innerOctagon (t : ℝ) : Set (ℝ × ℝ) :=
  integrationSquare t ∩ rotatedSquare (Real.pi / 4) t

theorem innerOctagon_def (t : ℝ) :
    innerOctagon t = integrationSquare t ∩ rotatedSquare (Real.pi / 4) t := by rfl

/-- The outer 8-angle figure formed by the union of the square $[-t, t]^2$ and its copy rotated
by $\pi/4$ (`gauss.tex` Fig. 1(B), lines 196–205). -/
noncomputable def outerOctagon (t : ℝ) : Set (ℝ × ℝ) :=
  integrationSquare t ∪ rotatedSquare (Real.pi / 4) t

theorem outerOctagon_def (t : ℝ) :
    outerOctagon t = integrationSquare t ∪ rotatedSquare (Real.pi / 4) t := by rfl

/-- The probability integral $\omega(t)$ over the inner 8-angle region `innerOctagon t`
(`gauss.tex` Fig. 1(B) and Eq. (14) / `\label{2P2}`, lines 188–208). -/
noncomputable def innerOctagonProb (t : ℝ) : ℝ :=
  ∫ p in innerOctagon t, gaussDensity2D p

theorem innerOctagonProb_def (t : ℝ) :
    innerOctagonProb t = ∫ p in innerOctagon t, gaussDensity2D p := by rfl

/-- The probability integral $\Omega(t)$ over the outer 8-angle region `outerOctagon t`
(`gauss.tex` Eq. (14) / `\label{2P2}`, lines 200–208). -/
noncomputable def outerOctagonProb (t : ℝ) : ℝ :=
  ∫ p in outerOctagon t, gaussDensity2D p

theorem outerOctagonProb_def (t : ℝ) :
    outerOctagonProb t = ∫ p in outerOctagon t, gaussDensity2D p := by rfl

/-- The inner 12-angle figure formed by the intersection of $[-t, t]^2$ and its copies rotated
by $\pi/6$ and $\pi/3$ (`gauss.tex` Section 6, Fig. 2, lines 337–344). -/
noncomputable def ternaryInner12Gon (t : ℝ) : Set (ℝ × ℝ) :=
  integrationSquare t ∩ rotatedSquare (Real.pi / 6) t ∩ rotatedSquare (Real.pi / 3) t

theorem ternaryInner12Gon_def (t : ℝ) :
    ternaryInner12Gon t =
      integrationSquare t ∩ rotatedSquare (Real.pi / 6) t ∩ rotatedSquare (Real.pi / 3) t := by
  rfl

/-- The middle 12-angle figure consisting of points covered by at least two of $[-t, t]^2$ and
its copies rotated by $\pi/6$ and $\pi/3$ (`gauss.tex` Section 6, Fig. 2, lines 337–344). -/
noncomputable def ternaryMid12Gon (t : ℝ) : Set (ℝ × ℝ) :=
  (integrationSquare t ∩ rotatedSquare (Real.pi / 6) t) ∪
    (rotatedSquare (Real.pi / 6) t ∩ rotatedSquare (Real.pi / 3) t) ∪
    (rotatedSquare (Real.pi / 3) t ∩ integrationSquare t)

theorem ternaryMid12Gon_def (t : ℝ) :
    ternaryMid12Gon t =
      (integrationSquare t ∩ rotatedSquare (Real.pi / 6) t) ∪
        (rotatedSquare (Real.pi / 6) t ∩ rotatedSquare (Real.pi / 3) t) ∪
        (rotatedSquare (Real.pi / 3) t ∩ integrationSquare t) := by
  rfl

/-- The outer 12-angle figure formed by the union of $[-t, t]^2$ and its copies rotated by
$\pi/6$ and $\pi/3$ (`gauss.tex` Section 6, Fig. 2, lines 337–344). -/
noncomputable def ternaryOuter12Gon (t : ℝ) : Set (ℝ × ℝ) :=
  integrationSquare t ∪ rotatedSquare (Real.pi / 6) t ∪ rotatedSquare (Real.pi / 3) t

theorem ternaryOuter12Gon_def (t : ℝ) :
    ternaryOuter12Gon t =
      integrationSquare t ∪ rotatedSquare (Real.pi / 6) t ∪ rotatedSquare (Real.pi / 3) t := by
  rfl

/-- The Gaussian probability integral over `ternaryInner12Gon t` (`gauss.tex` Section 6, Fig. 2). -/
noncomputable def ternaryInner12GonProb (t : ℝ) : ℝ :=
  ∫ p in ternaryInner12Gon t, gaussDensity2D p

theorem ternaryInner12GonProb_def (t : ℝ) :
    ternaryInner12GonProb t = ∫ p in ternaryInner12Gon t, gaussDensity2D p := by rfl

/-- The Gaussian probability integral over `ternaryMid12Gon t` (`gauss.tex` Section 6, Fig. 2). -/
noncomputable def ternaryMid12GonProb (t : ℝ) : ℝ :=
  ∫ p in ternaryMid12Gon t, gaussDensity2D p

theorem ternaryMid12GonProb_def (t : ℝ) :
    ternaryMid12GonProb t = ∫ p in ternaryMid12Gon t, gaussDensity2D p := by rfl

/-- The Gaussian probability integral over `ternaryOuter12Gon t` (`gauss.tex` Section 6, Fig. 2). -/
noncomputable def ternaryOuter12GonProb (t : ℝ) : ℝ :=
  ∫ p in ternaryOuter12Gon t, gaussDensity2D p

theorem ternaryOuter12GonProb_def (t : ℝ) :
    ternaryOuter12GonProb t = ∫ p in ternaryOuter12Gon t, gaussDensity2D p := by rfl

/-! ### Sections 5–6 & Appendix A: Uniform partitions and continuum-limit series -/

/-- Lower constraint $k_n^{\min}(N) = \frac{1}{\cos(\pi (n - 1) / (4N))}$ for the $n$-th width
parameter (`gauss.tex` Eq. (25) / `\label{qnQ}`, lines 291–294, and Eq. (31), line 430). -/
noncomputable def partitionKMin (N n : ℕ) : ℝ :=
  (Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ))))⁻¹

theorem partitionKMin_def (N n : ℕ) :
    partitionKMin N n = (Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (4 * (N : ℝ))))⁻¹ := by rfl

/-- Upper constraint $k_n^{\max}(N) = \frac{1}{\cos(\pi n / (4N))}$ for the $n$-th width parameter
(`gauss.tex` Eq. (25) / `\label{qnQ}`, lines 291–294, and lines 387, 408, 430). -/
noncomputable def partitionKMax (N n : ℕ) : ℝ :=
  (Real.cos (Real.pi * (n : ℝ) / (4 * (N : ℝ))))⁻¹

theorem partitionKMax_def (N n : ℕ) :
    partitionKMax N n = (Real.cos (Real.pi * (n : ℝ) / (4 * (N : ℝ))))⁻¹ := by rfl

/-- Consecutive partition intervals share endpoints: $k_n^{\min}(N) = k_{n-1}^{\max}(N)$ for
$n \ge 1$ (`gauss.tex` lines 294 and 434). -/
@[simp]
theorem partitionKMin_succ (N n : ℕ) :
    partitionKMin N (n + 1) = partitionKMax N n := by
  simp [partitionKMin_def, partitionKMax_def]

@[simp]
theorem partitionKMax_zero (N : ℕ) : partitionKMax N 0 = 1 := by
  simp [partitionKMax_def]

theorem partitionKMin_one (N : ℕ) : partitionKMin N 1 = 1 := by
  simp

/-- Binary upper-boundary parameters $k_n = \frac{1}{\cos(\pi n / (4 \cdot 2^p))}$ (`gauss.tex`
Appendix A, line 387). -/
noncomputable def binaryUpperK (p n : ℕ) : ℝ :=
  partitionKMax (2 ^ p) n

theorem binaryUpperK_def (p n : ℕ) :
    binaryUpperK p n = partitionKMax (2 ^ p) n := by rfl

/-- Ternary step rotation angle $\alpha_p = \frac{\pi}{2 \cdot 3^p}$ (`gauss.tex` Section 6,
line 348). -/
noncomputable def ternaryRotationAngle (p : ℕ) : ℝ :=
  Real.pi / (2 * (3 : ℝ) ^ p)

theorem ternaryRotationAngle_def (p : ℕ) :
    ternaryRotationAngle p = Real.pi / (2 * (3 : ℝ) ^ p) := by rfl

/-- Ternary upper-boundary parameters $k_n = \frac{1}{\cos(\pi n / (4 \cdot 3^p))}$ (`gauss.tex`
Appendix A, line 408). -/
noncomputable def ternaryUpperK (p n : ℕ) : ℝ :=
  partitionKMax (3 ^ p) n

theorem ternaryUpperK_def (p n : ℕ) :
    ternaryUpperK p n = partitionKMax (3 ^ p) n := by rfl

/-- The squared lower extremal approximation $P_m^2(N, t)$ obtained by setting $k_n = k_n^{\min}(N)$
(`gauss.tex` Appendix A, Eq. (31), lines 425–433). -/
noncomputable def extremalLowerSq (N : ℕ) (t : ℝ) : ℝ :=
  gaussApproxSq N (partitionKMin N) t

theorem extremalLowerSq_def (N : ℕ) (t : ℝ) :
    extremalLowerSq N t = gaussApproxSq N (partitionKMin N) t := by rfl

/-- The squared upper extremal approximation $P_M^2(N, t)$ obtained by setting $k_n = k_n^{\max}(N)$
(`gauss.tex` Appendix A, Eq. (31), lines 387, 425–433). -/
noncomputable def extremalUpperSq (N : ℕ) (t : ℝ) : ℝ :=
  gaussApproxSq N (partitionKMax N) t

theorem extremalUpperSq_def (N : ℕ) (t : ℝ) :
    extremalUpperSq N t = gaussApproxSq N (partitionKMax N) t := by rfl

/-- The lower extremal approximation $P_m(N, t) = \sqrt{P_m^2(N, t)}$ (`gauss.tex` Appendix A,
Eqs. (31)–(33), lines 425–445). -/
noncomputable def extremalLower (N : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (extremalLowerSq N t)

theorem extremalLower_def (N : ℕ) (t : ℝ) :
    extremalLower N t = Real.sqrt (extremalLowerSq N t) := by rfl

/-- The upper extremal approximation $P_M(N, t) = \sqrt{P_M^2(N, t)}$ (`gauss.tex` Appendix A,
Eqs. (30)–(33), lines 387–445). -/
noncomputable def extremalUpper (N : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (extremalUpperSq N t)

theorem extremalUpper_def (N : ℕ) (t : ℝ) :
    extremalUpper N t = Real.sqrt (extremalUpperSq N t) := by rfl

/-- The upper-boundary deviation $\Delta_N(N, t) = P_M(N, t) - P(t)$ (`gauss.tex` Appendix A,
Eq. (30), line 390). -/
noncomputable def upperBoundaryDelta (N : ℕ) (t : ℝ) : ℝ :=
  extremalUpper N t - gaussProb t

theorem upperBoundaryDelta_def (N : ℕ) (t : ℝ) :
    upperBoundaryDelta N t = extremalUpper N t - gaussProb t := by rfl

/-- The telescoping numerator function $H(t) = e^{-t^2/2} - e^{-t^2}$ (`gauss.tex` Appendix A,
Eq. (31), line 433). -/
noncomputable def extremalDiffH (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 2) - Real.exp (-t ^ 2)

theorem extremalDiffH_def (t : ℝ) :
    extremalDiffH t = Real.exp (-t ^ 2 / 2) - Real.exp (-t ^ 2) := by rfl

/-- The secant moment integral $c_n = \int_0^{\pi/4} \frac{d\phi}{\cos^{2n}\phi}$
(`gauss.tex` Appendix A, Eq. (36), line 460). -/
noncomputable def secantMoment (n : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 4), ((Real.cos φ) ^ (2 * n))⁻¹

theorem secantMoment_def (n : ℕ) :
    secantMoment n = ∫ φ in (0 : ℝ)..(Real.pi / 4), ((Real.cos φ) ^ (2 * n))⁻¹ := by rfl

/-- The binomial sum representation $\sum_{k=0}^{n-1} \frac{1}{2k+1} \binom{n-1}{k}$ of $c_n$
(`gauss.tex` Appendix A, Eq. (36), line 460). -/
noncomputable def secantMomentSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((Nat.choose (n - 1) k : ℕ) : ℝ)

theorem secantMomentSum_def (n : ℕ) :
    secantMomentSum n =
      ∑ k ∈ Finset.range n, (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((Nat.choose (n - 1) k : ℕ) : ℝ) := by
  rfl

/-- The degree-$N$ continuum-limit Taylor series approximation
$\frac{4}{\pi} \sum_{n=1}^N \frac{(-1)^{n-1}}{n!} \left(\frac{t^2}{2}\right)^n c_n$ to $P^2(t)$
(`gauss.tex` Appendix A, Eq. (35), line 455). -/
noncomputable def seriesApproxSq (N : ℕ) (t : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ n ∈ Finset.Icc 1 N,
    ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (t ^ 2 / 2) ^ n * secantMoment n

theorem seriesApproxSq_def (N : ℕ) (t : ℝ) :
    seriesApproxSq N t =
      (4 / Real.pi) * ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (t ^ 2 / 2) ^ n * secantMoment n := by rfl

/-! ### Unconditional geometric effective widths and $N$-square iterated order-statistic regions -/

/-- The canonical inner 8-angle effective width
$k_1(t) = \frac{1}{|t|}\sqrt{-2\ln(1 - \omega(t))}$ satisfying
$\omega(t) = 1 - e^{-k_1(t)^2 t^2 / 2}$ for $t > 0$ (`gauss.tex` Eq. (15) / `\label{lay25}`). -/
noncomputable def innerOctagonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - innerOctagonProb t)) / |t|

theorem innerOctagonWidth_def (t : ℝ) :
    innerOctagonWidth t = Real.sqrt (-2 * Real.log (1 - innerOctagonProb t)) / |t| := by rfl

/-- The canonical outer 8-angle effective width
$k_2(t) = \frac{1}{|t|}\sqrt{-2\ln(1 - \Omega(t))}$ satisfying
$\Omega(t) = 1 - e^{-k_2(t)^2 t^2 / 2}$ for $t > 0$ (`gauss.tex` Eq. (15) / `\label{lay25}`). -/
noncomputable def outerOctagonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - outerOctagonProb t)) / |t|

theorem outerOctagonWidth_def (t : ℝ) :
    outerOctagonWidth t = Real.sqrt (-2 * Real.log (1 - outerOctagonProb t)) / |t| := by rfl

/-- The canonical inner 12-angle effective width $k_1(t)$ for the ternary procedure (`gauss.tex`
Section 6, Fig. 2 and Eq. (28)). -/
noncomputable def ternaryInner12GonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - ternaryInner12GonProb t)) / |t|

theorem ternaryInner12GonWidth_def (t : ℝ) :
    ternaryInner12GonWidth t =
      Real.sqrt (-2 * Real.log (1 - ternaryInner12GonProb t)) / |t| := by rfl

/-- The canonical middle 12-angle effective width $k_2(t)$ for the ternary procedure (`gauss.tex`
Section 6, Fig. 2 and Eq. (28)). -/
noncomputable def ternaryMid12GonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - ternaryMid12GonProb t)) / |t|

theorem ternaryMid12GonWidth_def (t : ℝ) :
    ternaryMid12GonWidth t =
      Real.sqrt (-2 * Real.log (1 - ternaryMid12GonProb t)) / |t| := by rfl

/-- The canonical outer 12-angle effective width $k_3(t)$ for the ternary procedure (`gauss.tex`
Section 6, Fig. 2 and Eq. (28)). -/
noncomputable def ternaryOuter12GonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - ternaryOuter12GonProb t)) / |t|

theorem ternaryOuter12GonWidth_def (t : ℝ) :
    ternaryOuter12GonWidth t =
      Real.sqrt (-2 * Real.log (1 - ternaryOuter12GonProb t)) / |t| := by rfl

/-- The $n$-th order-statistic region ($1 \le n \le N$) of the $N$ uniformly rotated squares
$R_{m \pi / (2N)}([-t, t]^2)$ ($0 \le m < N$), consisting of points in $\mathbb{R}^2$ covered by
at least $N - n + 1$ of the rotated squares (`gauss.tex` Sections 5–6, Eq. (25) / `\label{qnQ}`). -/
noncomputable def iteratedSquareRegion (N n : ℕ) (t : ℝ) : Set (ℝ × ℝ) :=
  let _ := Classical.propDecidable
  {p : ℝ × ℝ |
    N - n + 1 ≤
      ((Finset.range N).filter fun (m : ℕ) ↦
        p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).card}

theorem iteratedSquareRegion_def (N n : ℕ) (t : ℝ) :
    iteratedSquareRegion N n t =
      let _ := Classical.propDecidable
      {p : ℝ × ℝ |
        N - n + 1 ≤
          ((Finset.range N).filter fun (m : ℕ) ↦
            p ∈ rotatedSquare ((m : ℝ) * Real.pi / (2 * (N : ℝ))) t).card} := by rfl

/-- The planar Gaussian probability integral over `iteratedSquareRegion N n t`. -/
noncomputable def iteratedSquareProb (N n : ℕ) (t : ℝ) : ℝ :=
  ∫ p in iteratedSquareRegion N n t, gaussDensity2D p

theorem iteratedSquareProb_def (N n : ℕ) (t : ℝ) :
    iteratedSquareProb N n t = ∫ p in iteratedSquareRegion N n t, gaussDensity2D p := by rfl

/-- The canonical effective width $k_{N,n}(t)$ of the $n$-th order-statistic region
`iteratedSquareRegion N n t` (`gauss.tex` Sections 5–6, Eq. (25) / `\label{qnQ}`). -/
noncomputable def iteratedSquareWidth (N n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - iteratedSquareProb N n t)) / |t|

theorem iteratedSquareWidth_def (N n : ℕ) (t : ℝ) :
    iteratedSquareWidth N n t =
      Real.sqrt (-2 * Real.log (1 - iteratedSquareProb N n t)) / |t| := by rfl

end Papers.arxiv_2202_12394

