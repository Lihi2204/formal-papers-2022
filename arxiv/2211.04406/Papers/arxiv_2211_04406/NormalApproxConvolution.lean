module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.LargeDeviations.ChiSquaredTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2211_04406.Preliminaries
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Convolution Measures and One-Step Normal Approximation Kernels

This module defines the `L`-fold sum laws `ballSumMeasure`, `sphereSumMeasure`, and
`gaussSumMeasure`, the recursive real ball-sum density `ballSumPDFReal`, and proves the
dimension-uniform one-step Gaussian-to-ball and Gaussian-to-sphere convolution density ratio bounds
underlying Section 12.1 (`\label{sec:spherical-normal-apx}`) of `arXiv:2211.04406` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».ballSumMeasure`, `sphereSumMeasure`, `gaussSumMeasure`: laws of sums
  of `L` i.i.d. uniform ball, uniform spherical, and isotropic Gaussian vectors in `ℝⁿ`.
- `Papers.«arxiv-2211.04406».ballSumPDFReal`: explicit real density of `ballSumMeasure n P L`.
- `Papers.«arxiv-2211.04406».gaussSumMeasure_eq_convolutionPower`,
  `Papers.«arxiv-2211.04406».convolutionPower_eq_map_sum`: convolution-power and product-sum
  identities.
- `Papers.«arxiv-2211.04406».isotropic_gaussian_pdf_formula`,
  `Papers.«arxiv-2211.04406».stirling_ball_ratio_le`: isotropic Gaussian density and Stirling
  unit-ball volume ratio bound.
- `Papers.«arxiv-2211.04406».oneStep_ball_density_ratio_le`,
  `Papers.«arxiv-2211.04406».oneStep_ball_measure_le`,
  `Papers.«arxiv-2211.04406».oneStep_sphere_density_ratio_le`,
  `Papers.«arxiv-2211.04406».oneStep_sphere_measure_le`: dimension-uniform one-step ball and sphere
  convolution ratio bounds.

## Source correspondence

Supports Section 12.1 (`\label{sec:spherical-normal-apx}`, `\label{lem:apx-spherical}`,
`\label{ineq:apx-spherical}`) of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

/-! ### Helper Inequalities and Elementary Bounds -/

/-- Explicit formula for the isotropic multivariate Gaussian density `N(m, v I_n)` (`v > 0`). -/
public theorem isotropic_gaussian_pdf_formula (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) {v : ℝ}
    (hv : 0 < v) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * v)) := by
  rw [multivariateGaussianPDFReal_def]
  have hinv : (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hv.ne', one_smul, mul_one]
  have hdet : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).det = v ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (x - m) = x - m := by
    ext i; change ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec (x - m).ofLp) i = (x - m) i
    simp
  simp only [Fintype.card_fin, hdet, hinv, map_smul, LinearMap.smul_apply, hone,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (v ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast v n, ← Real.rpow_mul hv.le]
    congr 2; ring
  rw [hpow, show -(v⁻¹ * ‖x - m‖ ^ 2) / 2 = -‖x - m‖ ^ 2 / (2 * v) by field_simp [hv.ne']]


private lemma gaussian_complete_square_norm_sq {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖y - x‖ ^ 2 / (2 * a) + ‖x‖ ^ 2 / 2 =
      ‖y‖ ^ 2 / (2 * (a + 1)) + ‖x - ((a + 1)⁻¹) • y‖ ^ 2 / (2 * (a / (a + 1))) := by
  have ha1 : 0 < a + 1 := by linarith
  have h1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have h2 : ‖x - ((a + 1)⁻¹) • y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (a + 1)⁻¹ * ⟪y, x⟫ + ((a + 1)⁻¹) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x y, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha1), mul_pow]
    ring
  rw [h1, h2]
  field_simp [ha.ne', ha1.ne']
  ring

private lemma gaussian_bayes_identity (n : ℕ) {a P : ℝ} (ha : 0 < a) (hP : 0 < P)
    (x y : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) *
        multivariateGaussianPDFReal 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      multivariateGaussianPDFReal 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
        multivariateGaussianPDFReal (((a + 1)⁻¹) • y)
          ((a / (a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) x := by
  have ha1 : 0 < a + 1 := by linarith
  have hsig : 0 < a / (a + 1) * P := by positivity
  rw [isotropic_gaussian_pdf_formula n 0 (mul_pos ha hP),
    isotropic_gaussian_pdf_formula n 0 hP,
    isotropic_gaussian_pdf_formula n 0 (mul_pos ha1 hP),
    isotropic_gaussian_pdf_formula n (((a + 1)⁻¹) • y) hsig]
  simp only [sub_zero]
  have hconst : (2 * Real.pi * (a * P)) ^ (-(n : ℝ) / 2) * (2 * Real.pi * P) ^ (-(n : ℝ) / 2) =
      (2 * Real.pi * ((a + 1) * P)) ^ (-(n : ℝ) / 2) *
        (2 * Real.pi * (a / (a + 1) * P)) ^ (-(n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [ha1.ne']
  have hexp : -‖y - x‖ ^ 2 / (2 * (a * P)) + -‖x‖ ^ 2 / (2 * P) =
      -‖y‖ ^ 2 / (2 * ((a + 1) * P)) +
        -‖x - ((a + 1)⁻¹) • y‖ ^ 2 / (2 * (a / (a + 1) * P)) := by
    have hsq := gaussian_complete_square_norm_sq ha x y
    have hdiv := congrArg (fun t ↦ -(t / P)) hsq
    simp only [add_div, neg_add] at hdiv
    convert hdiv using 1 <;> [congr 1; congr 1] <;> field_simp [ha.ne', ha1.ne', hP.ne']
  calc (2 * Real.pi * (a * P)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * (a * P))) *
        ((2 * Real.pi * P) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * P)))
      = ((2 * Real.pi * (a * P)) ^ (-(n : ℝ) / 2) * (2 * Real.pi * P) ^ (-(n : ℝ) / 2)) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * (a * P)) + -‖x‖ ^ 2 / (2 * P)) := by
        rw [Real.exp_add]; ring
    _ = ((2 * Real.pi * ((a + 1) * P)) ^ (-(n : ℝ) / 2) *
          (2 * Real.pi * (a / (a + 1) * P)) ^ (-(n : ℝ) / 2)) *
          Real.exp (-‖y‖ ^ 2 / (2 * ((a + 1) * P)) +
            -‖x - ((a + 1)⁻¹) • y‖ ^ 2 / (2 * (a / (a + 1) * P))) := by
        rw [hconst, hexp]
    _ = _ := by rw [Real.exp_add]; ring


/-- Uniform Stirling upper bound on `(2πe)^{n/2} / (V_n n^{n/2})` for all `n ≥ 1`. -/
public theorem stirling_ball_ratio_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
        (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2)) ≤
      Real.exp 4 * Real.sqrt (Real.pi * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hst := (abs_le.1 (abs_log_gamma_add_one_div_stirling_le hx_pos)).2
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * ((n : ℝ) / 2)) *
      (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) := by positivity
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG_le : Real.Gamma ((n : ℝ) / 2 + 1) ≤
      Real.exp (2 / ((n : ℝ) / 2)) *
        (Real.sqrt (Real.pi * (n : ℝ)) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2)) := by
    have h1 := Real.exp_le_exp.2 hst
    rw [Real.exp_log (div_pos hG_pos hden_pos)] at h1
    have hsq : Real.sqrt (2 * Real.pi * ((n : ℝ) / 2)) = Real.sqrt (Real.pi * (n : ℝ)) := by
      congr 1; ring
    rw [hsq] at h1
    rwa [div_le_iff₀ (by positivity)] at h1
  have h4 : 2 / ((n : ℝ) / 2) ≤ 4 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show 2 / ((n : ℝ) / 2) = 4 / (n : ℝ) by ring, div_le_iff₀ hn_pos]
    linarith
  have hexp4 : Real.exp (2 / ((n : ℝ) / 2)) ≤ Real.exp 4 := Real.exp_le_exp.2 h4
  have hlhs : (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
      (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2)) =
      Real.Gamma ((n : ℝ) / 2 + 1) / (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) := by
    rw [Metric.unitBallVolume_def]
    have h1 : (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
        (Real.pi ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) =
        ((((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2))⁻¹ := by
      rw [← Real.mul_rpow Real.pi_pos.le hn_pos.le,
        ← Real.div_rpow (by positivity) (by positivity),
        ← Real.inv_rpow (by positivity)]
      congr 1
      field_simp [Real.pi_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hn_ne : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
          (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) * (n : ℝ) ^ ((n : ℝ) / 2))
        = Real.Gamma ((n : ℝ) / 2 + 1) *
            ((2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
              (Real.pi ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2))) := by
          field_simp [hG_pos.ne', hpi_ne, hn_ne]
      _ = Real.Gamma ((n : ℝ) / 2 + 1) * ((((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2))⁻¹ := by
          rw [h1]
      _ = _ := by rw [← div_eq_mul_inv]
  rw [hlhs, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  calc Real.Gamma ((n : ℝ) / 2 + 1)
      ≤ Real.exp (2 / ((n : ℝ) / 2)) *
          (Real.sqrt (Real.pi * (n : ℝ)) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2)) := hG_le
    _ ≤ Real.exp 4 *
          (Real.sqrt (Real.pi * (n : ℝ)) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hexp4 (by positivity)
    _ = _ := by ring


private lemma chiSquaredPDFReal_le_uniform {k : ℝ} (hk : 2 ≤ k) (x : ℝ) :
    chiSquaredPDFReal k x ≤
      Real.exp 3 / (2 * Real.sqrt (Real.pi * k)) * Real.sqrt (2 * Real.pi) := by
  have hsq_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hle : chiSquaredPDFReal 2 x ≤ 1 / 2 := by
      by_cases hx : 0 ≤ x
      · rw [chiSquaredPDFReal_of_nonneg hx]
        norm_num [Real.Gamma_one]
        have : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      · rw [chiSquaredPDFReal_of_neg (not_le.1 hx)]; norm_num
    have hrhs : (1 / 2 : ℝ) ≤ Real.exp 3 / (2 * Real.sqrt (Real.pi * 2)) *
        Real.sqrt (2 * Real.pi) := by
      rw [show Real.pi * 2 = 2 * Real.pi by ring]
      have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      rw [show Real.exp 3 / (2 * Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) =
          Real.exp 3 / 2 by field_simp [hsq]]
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
    exact hle.trans hrhs
  · have h := ProbabilityTheory.chiSquaredPDFReal_le_of_two_lt hk2 x
    have h6k : 6 / k ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hexp : Real.exp (6 / k) ≤ Real.exp 3 := Real.exp_le_exp.2 h6k
    calc chiSquaredPDFReal k x
        ≤ Real.exp (6 / k) / (2 * Real.sqrt (Real.pi * k)) := h
      _ ≤ Real.exp 3 / (2 * Real.sqrt (Real.pi * k)) :=
          div_le_div_of_nonneg_right hexp (by positivity)
      _ = Real.exp 3 / (2 * Real.sqrt (Real.pi * k)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)


/-! ### Measure Definitions and Basic Properties -/

public section

/-- Law of the sum `∑ i : Fin L, X_i` of `L` i.i.d. uniform vectors on `ball 0 √(n * P)` in `ℝⁿ`. -/
noncomputable def ballSumMeasure (n : ℕ) (P : ℝ) (L : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))).convolutionPower L

theorem ballSumMeasure_def (n : ℕ) (P : ℝ) (L : ℕ) :
    ballSumMeasure n P L =
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n))
        (Real.sqrt ((n : ℝ) * P))).convolutionPower L := by rfl

/-- Law of the sum `∑ i : Fin L, √(n * P) • (U_i : ℝⁿ)` of `L` i.i.d. uniform vectors on the
sphere of radius `√(n * P)` in `ℝⁿ`. -/
noncomputable def sphereSumMeasure (n : ℕ) (P : ℝ) (L : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))).convolutionPower L

theorem sphereSumMeasure_def (n : ℕ) (P : ℝ) (L : ℕ) :
    sphereSumMeasure n P L =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))).convolutionPower L := by rfl

/-- Law of the sum of `L` i.i.d. `N(0, P I_n)` vectors, namely `N(0, (L * P) I_n)`. -/
noncomputable def gaussSumMeasure (n : ℕ) (P : ℝ) (L : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (((L : ℝ) * P) • 1)

theorem gaussSumMeasure_def (n : ℕ) (P : ℝ) (L : ℕ) :
    gaussSumMeasure n P L =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (((L : ℝ) * P) • 1) := by rfl

/-- Explicit pointwise real density of `ballSumMeasure n P L` for `L ≥ 2`, constructed recursively
from the `L = 2` lens-volume density by convolution against `uniformBallMeasure 0 √(n * P)`. -/
noncomputable def ballSumPDFReal (n : ℕ) (P : ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _ => 0
  | 1, y =>
      (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))).indicator
        (fun _ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))))⁻¹) y
  | L + 2, y =>
      ∫ x, ballSumPDFReal n P (L + 1) (y - x)
        ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))

theorem ballSumPDFReal_one (n : ℕ) (P : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ballSumPDFReal n P 1 y =
      (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))).indicator
        (fun _ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n))
          (Real.sqrt ((n : ℝ) * P))))⁻¹) y := by rfl

theorem ballSumPDFReal_add_two (n : ℕ) (P : ℝ) (L : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ballSumPDFReal n P (L + 2) y =
      ∫ x, ballSumPDFReal n P (L + 1) (y - x)
        ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) := by rfl

/-- `gaussSumMeasure n P L` is the `L`-fold convolution power of `N(0, P I_n)` (`P ≥ 0`). -/
theorem gaussSumMeasure_eq_convolutionPower (n : ℕ) {P : ℝ} (hP : 0 ≤ P) (L : ℕ) :
    gaussSumMeasure n P L =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1)).convolutionPower L := by
  induction L with
  | zero =>
    rw [gaussSumMeasure_def, Measure.convolutionPower_zero]
    simp
  | succ L ih =>
    rw [Measure.convolutionPower_succ, ← ih, gaussSumMeasure_def, gaussSumMeasure_def,
      multivariateGaussian_conv_multivariateGaussian 0 0
        (Matrix.PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg L) hP))
        (Matrix.PosSemidef.one.smul hP),
      zero_add, ← add_smul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The `L`-fold convolution power of a probability measure equals the pushforward of its
`L`-fold product measure under the finite sum map `x ↦ ∑ i : Fin L, x i`. -/
theorem convolutionPower_eq_map_sum {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (μ : Measure E) [IsProbabilityMeasure μ] (L : ℕ) :
    μ.convolutionPower L = (Measure.pi fun _ : Fin L ↦ μ).map (fun x : Fin L → E ↦ ∑ i, x i) := by
  induction L with
  | zero =>
    rw [Measure.convolutionPower_zero]
    have hconst : (fun x : Fin 0 → E ↦ ∑ i, x i) = fun _ ↦ (0 : E) := by funext x; simp
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  | succ L ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.conv]
    let e : (Fin (L + 1) → E) ≃ᵐ (Fin L → E) × E :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ E) (Fin.last L)).trans
        (MeasurableEquiv.prodComm)
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (L + 1) ↦ μ)
        ((Measure.pi fun _ : Fin L ↦ μ).prod μ) := by
      have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ μ) (Fin.last L)
      exact Measure.measurePreserving_swap.comp h1
    have hsum_meas : Measurable (fun x : Fin L → E ↦ ∑ i, x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hprod_map :
        ((Measure.pi fun _ : Fin L ↦ μ).map (fun x : Fin L → E ↦ ∑ i, x i)).prod μ =
          ((Measure.pi fun _ : Fin L ↦ μ).prod μ).map
            (Prod.map (fun x : Fin L → E ↦ ∑ i, x i) id) := by
      rw [← Measure.map_prod_map _ _ hsum_meas measurable_id, Measure.map_id]
    rw [hprod_map, Measure.map_map measurable_add (hsum_meas.prodMap measurable_id),
      ← hmp.map_eq, Measure.map_map (measurable_add.comp (hsum_meas.prodMap measurable_id))
        e.measurable]
    congr 1; funext x
    change (∑ i : Fin L, (e x).1 i) + (e x).2 = ∑ i : Fin (L + 1), x i
    have he1 : (e x).1 = fun i : Fin L ↦ x i.castSucc := by
      funext i
      change (Fin.last L).removeNth x i = x i.castSucc
      simp [Fin.removeNth_apply, Fin.succAbove_last]
    have he2 : (e x).2 = x (Fin.last L) := rfl
    rw [he1, he2]
    exact (Fin.sum_univ_castSucc x).symm

end

/-! ### One-Step Ball-to-Gaussian and Sphere-to-Gaussian Ratio Bounds -/

/-- Monotonicity of measure convolution in the left argument. -/
public theorem measure_conv_mono {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {μ₁ μ₂ ν : Measure E} [SFinite ν]
    (h : μ₁ ≤ μ₂) : μ₁ ∗ ν ≤ μ₂ ∗ ν := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.conv, Measure.conv, Measure.map_apply measurable_add hs,
    Measure.map_apply measurable_add hs]
  exact Measure.prod_mono h le_rfl _

/-- Scalar homogeneity of measure convolution in the left argument. -/
public theorem measure_conv_smul_left {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (c : ℝ≥0∞) (μ ν : Measure E) [SFinite ν] :
    (c • μ) ∗ ν = c • (μ ∗ ν) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_conv hf, lintegral_smul_measure, lintegral_smul_measure,
    Measure.lintegral_conv hf]

/-- Scalar homogeneity of measure convolution in the right argument. -/
public theorem measure_conv_smul_right {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (μ ν : Measure E) [SFinite ν] (c : ℝ≥0∞) :
    μ ∗ (c • ν) = c • (μ ∗ ν) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_conv hf, lintegral_smul_measure, Measure.lintegral_conv hf]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  exact lintegral_const_mul c ((hf.comp measurable_add).lintegral_prod_right')

private lemma gaussian_conv_measure_eq_withDensity (n : ℕ) {v : ℝ} (hv : 0 < v)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν] :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (v • 1)) ∗ ν =
      volume.withDensity fun y ↦
        ∫⁻ x, multivariateGaussianPDF 0 (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) ∂ν := by
  have hS : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  rw [multivariateGaussian_eq_withDensity hS 0]
  have hF : Measurable (multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin n)) (v • 1)) :=
    measurable_multivariateGaussianPDF _ _
  have hG : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ x, multivariateGaussianPDF 0 (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) ∂ν :=
    (hF.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hinner : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦ ∫⁻ x, φ (z + x) ∂ν :=
    (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [Measure.lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul volume hF hinner,
    lintegral_withDensity_eq_lintegral_mul volume hG hφ]
  dsimp only [Pi.mul_apply]
  have hpull1 (z : EuclideanSpace ℝ (Fin n)) :
      multivariateGaussianPDF 0 (v • 1) z * ∫⁻ x, φ (z + x) ∂ν =
        ∫⁻ x, multivariateGaussianPDF 0 (v • 1) z * φ (z + x) ∂ν :=
    (lintegral_const_mul _ (hφ.comp (measurable_const.add measurable_id))).symm
  simp_rw [hpull1]
  rw [lintegral_lintegral_swap ((hF.comp measurable_fst).mul
    (hφ.comp (measurable_fst.add measurable_snd))).aemeasurable]
  have hshift (x : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ z : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF 0 (v • 1) z * φ (z + x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF 0 (v • 1) (y - x) * φ y := by
    have h := lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ multivariateGaussianPDF 0 (v • 1) (y - x) * φ y) x
    simpa only [add_sub_cancel_right] using h
  simp_rw [hshift]
  rw [lintegral_lintegral_swap ((hF.comp (measurable_snd.sub measurable_fst)).mul
    (hφ.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  exact lintegral_mul_const (φ y) (by fun_prop)

/-- Core non-central Gaussian squared-norm radial bound: for `n ≥ 3`, any mean `m ∈ ℝⁿ`, any
variance `v > 0`, and any measurable `h : ℝ → ℝ≥0∞`,
`∫⁻ w, h ‖w‖² ∂N(m, v I_n) ≤ (M_{n-1} / v) * ∫⁻ u in Ioi 0, h u`,
where `M_{n-1} = exp 3 / (2 √(π (n - 1))) * √(2 π)`. -/
private lemma lintegral_noncentral_gaussian_norm_sq_le {n : ℕ} (hn : 3 ≤ n)
    (m : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w, h (‖w‖ ^ 2) ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      ENNReal.ofReal
        (Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) *
          Real.sqrt (2 * Real.pi) / v) *
        ∫⁻ u in Ioi (0 : ℝ), h u := by
  have hn1 : 1 ≤ n := by omega
  let vnn : NNReal := ⟨v, hv.le⟩
  let i0 : Fin n := ⟨0, hn1⟩
  let m' : EuclideanSpace ℝ (Fin n) := ‖m‖ • EuclideanSpace.single i0 1
  have hnorm_eq : ‖m‖ = ‖m'‖ := by
    simp [m', norm_smul, PiLp.norm_single]
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (m - m'))ᗮ
  have hRm : R m = m' := Submodule.reflection_sub hnorm_eq
  have hR_map :
      (multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ))).map R =
        multivariateGaussian m' (v • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hS : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hv
    rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussian_eq_withDensity hS m']
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).map
        R.toHomeomorph.toMeasurableEquiv = volume :=
      R.measurePreserving.map_eq
    have htr := R.toHomeomorph.toMeasurableEquiv.map_withDensity
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (multivariateGaussianPDF m (v • (1 : Matrix (Fin n) (Fin n) ℝ)))
    rw [hvol] at htr
    change ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (multivariateGaussianPDF m (v • 1))).map R.toHomeomorph.toMeasurableEquiv = _
    rw [htr]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    simp only [multivariateGaussianPDF_def, isotropic_gaussian_pdf_formula n _ hv]
    congr 1; congr 1; congr 1
    have hdist : ‖R.symm y - m‖ = ‖y - m'‖ := by
      calc ‖R.symm y - m‖ = ‖R (R.symm y - m)‖ := (R.norm_map _).symm
        _ = ‖R (R.symm y) - R m‖ := by rw [map_sub]
        _ = ‖y - m'‖ := by rw [R.apply_symm_apply, hRm]
    have hsymm : R.toHomeomorph.toMeasurableEquiv.symm y = R.symm y := rfl
    rw [hsymm, hdist]
  have hlhs : ∫⁻ w, h (‖w‖ ^ 2) ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∫⁻ w, h (‖w‖ ^ 2) ∂multivariateGaussian m' (v • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [← hR_map, lintegral_map (f := fun w : EuclideanSpace ℝ (Fin n) ↦ h (‖w‖ ^ 2))
      (by fun_prop) R.continuous.measurable]
    exact lintegral_congr fun w ↦ by rw [R.norm_map]
  rw [hlhs]
  have hmap_pi' :
      multivariateGaussian m' (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (Measure.pi fun i : Fin n ↦ gaussianReal (m' i) vnn).map (WithLp.toLp 2) := by
    have h1 : multivariateGaussian m' (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).map
          (fun z ↦ m' + Real.sqrt v • z) := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one m' (Real.sqrt v)
      simpa [Real.sq_sqrt hv.le] using h.symm
    have h2 : (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1).map
          (fun x i ↦ m' i + Real.sqrt v * x i) =
        Measure.pi fun i : Fin n ↦ gaussianReal (m' i) vnn := by
      have hfac (i : Fin n) : (gaussianReal (0 : ℝ) 1).map (fun t ↦ m' i + Real.sqrt v * t) =
          gaussianReal (m' i) vnn := by
        rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
        congr 1; exact NNReal.coe_injective (Real.sq_sqrt hv.le)
      have : ∀ i : Fin n, SigmaFinite ((gaussianReal (0 : ℝ) 1).map
          (fun t ↦ m' i + Real.sqrt v * t)) := fun i ↦ by rw [hfac i]; infer_instance
      have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
        (f := fun (i : Fin n) (t : ℝ) ↦ m' i + Real.sqrt v * t) fun i ↦ by fun_prop
      simpa only [hfac] using hpi
    rw [h1, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop), ← h2,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hmap_pi', lintegral_map (f := fun w : EuclideanSpace ℝ (Fin n) ↦ h (‖w‖ ^ 2))
    (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hmp_e : MeasurePreserving e
      (Measure.pi fun i : Fin (k + 1) ↦ gaussianReal (m' i) vnn)
      ((gaussianReal (m' 0) vnn).prod
        (Measure.pi fun j : Fin k ↦ gaussianReal 0 vnn)) := by
    have h1 := measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ gaussianReal (m' i) vnn) 0
    have hzero : (fun j : Fin k ↦ gaussianReal (m' (Fin.succAbove 0 j)) vnn) =
        fun _ : Fin k ↦ gaussianReal 0 vnn := by
      funext j
      have hne : Fin.succAbove (0 : Fin (k + 1)) j ≠ i0 := by
        intro heq
        have hpos : 0 < (Fin.succAbove (0 : Fin (k + 1)) j).1 := by simp [Fin.succAbove]
        have h0 : i0.1 = 0 := rfl
        omega
      have hm'0 : m' (Fin.succAbove 0 j) = 0 := by
        simp [m', PiLp.smul_apply, show j.succ ≠ i0 from hne]
      rw [hm'0]
    rwa [hzero] at h1
  have hnorm_split : ∀ x : Fin (k + 1) → ℝ,
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 =
        (e x).1 ^ 2 + ∑ j : Fin k, (e x).2 j ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    rfl
  simp_rw [hnorm_split]
  have hmeas_p : Measurable fun p : ℝ × (Fin k → ℝ) ↦ h (p.1 ^ 2 + ∑ j : Fin k, p.2 j ^ 2) := by
    fun_prop
  rw [hmp_e.lintegral_comp_emb e.measurableEmbedding
    (fun p : ℝ × (Fin k → ℝ) ↦ h (p.1 ^ 2 + ∑ j : Fin k, p.2 j ^ 2)),
    lintegral_prod _ hmeas_p.aemeasurable]
  set M : ℝ := Real.exp 3 / (2 * Real.sqrt (Real.pi * (k : ℝ))) * Real.sqrt (2 * Real.pi)
  have hM_nn : 0 ≤ M := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hinner_le (x₀ : ℝ) :
      ∫⁻ y : Fin k → ℝ, h (x₀ ^ 2 + ∑ j : Fin k, y j ^ 2)
          ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 vnn) ≤
        ENNReal.ofReal (M / v) * ∫⁻ u in Ioi (0 : ℝ), h u := by
    have hlaw_sum := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin k) vnn
    rw [Fintype.card_fin] at hlaw_sum
    have hvnn : (vnn : ℝ) = v := rfl
    rw [hvnn] at hlaw_sum
    have hmeas_add : Measurable fun s : ℝ ↦ h (x₀ ^ 2 + s) :=
      hh.comp (measurable_const.add measurable_id)
    have h1 : ∫⁻ y : Fin k → ℝ, h (x₀ ^ 2 + ∑ j : Fin k, y j ^ 2)
          ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 vnn) =
        ∫⁻ s, h (x₀ ^ 2 + s) ∂((chiSquaredMeasure (k : ℝ)).map (v * ·)) := by
      rw [← hlaw_sum, lintegral_map hmeas_add (by fun_prop)]
    rw [h1, lintegral_map hmeas_add (measurable_const_mul v),
      chiSquaredMeasure_eq_withDensity hk_pos,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_chiSquaredPDF (k : ℝ))
        (by fun_prop : Measurable fun a : ℝ ↦ h (x₀ ^ 2 + v * a))]
    dsimp only [Pi.mul_apply]
    have hbound : ∫⁻ t, chiSquaredPDF (k : ℝ) t * h (x₀ ^ 2 + v * t) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal M * h (x₀ ^ 2 + v * t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono_ae ?_
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
      filter_upwards [hne0] with t ht0
      by_cases ht : 0 < t
      · have ht1 : t ∈ Ioi (0 : ℝ) := ht
        rw [Set.indicator_of_mem ht1, chiSquaredPDF_eq_ofReal]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (chiSquaredPDFReal_le_uniform hk2 t)) _
      · have ht1 : t ∉ Ioi (0 : ℝ) := ht
        rw [Set.indicator_of_notMem ht1]
        have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.1 ht) ht0
        rw [chiSquaredPDF_of_neg ht_neg, zero_mul]
    have hcov : ∫⁻ t in Ioi (0 : ℝ), h (x₀ ^ 2 + v * t) ≤
        ENNReal.ofReal v⁻¹ * ∫⁻ u in Ioi (0 : ℝ), h u := by
      have hshift1 : ∫⁻ t in Ioi (0 : ℝ), h (x₀ ^ 2 + v * t) =
          ENNReal.ofReal v⁻¹ * ∫⁻ s in Ioi (0 : ℝ), h (x₀ ^ 2 + s) := by
        have hmap : (volume : Measure ℝ).map (fun t : ℝ ↦ v * t) =
            ENNReal.ofReal |v⁻¹| • (volume : Measure ℝ) := by
          simpa using (Real.map_volume_mul_left hv.ne')
        have hlint := lintegral_map (μ := (volume : Measure ℝ))
          (f := (Ioi (0 : ℝ)).indicator (fun y ↦ h (x₀ ^ 2 + y)))
          (hmeas_add.indicator measurableSet_Ioi) (measurable_const_mul v)
        rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 hv),
          lintegral_indicator measurableSet_Ioi] at hlint
        have hlhs_eq : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ h (x₀ ^ 2 + y)) (v * t)) =
            (Ioi (0 : ℝ)).indicator (fun t ↦ h (x₀ ^ 2 + v * t)) := by
          funext t
          by_cases ht : 0 < t
          · have ht1 : t ∈ Ioi (0 : ℝ) := ht
            have hvt : v * t ∈ Ioi (0 : ℝ) := mul_pos hv ht
            rw [Set.indicator_of_mem ht1, Set.indicator_of_mem hvt]
          · have ht1 : t ∉ Ioi (0 : ℝ) := ht
            have hvt : v * t ∉ Ioi (0 : ℝ) := fun hpos ↦ ht (pos_of_mul_pos_right hpos hv.le)
            rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem hvt]
        rw [hlhs_eq, lintegral_indicator measurableSet_Ioi] at hlint
        exact hlint.symm
      have hshift2 : ∫⁻ s in Ioi (0 : ℝ), h (x₀ ^ 2 + s) = ∫⁻ u in Ioi (x₀ ^ 2), h u := by
        have hadd := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
          (fun u : ℝ ↦ (Ioi (x₀ ^ 2)).indicator h u) (x₀ ^ 2)
        rw [lintegral_indicator measurableSet_Ioi] at hadd
        have hlhs_eq : (fun s : ℝ ↦ (Ioi (x₀ ^ 2)).indicator h (x₀ ^ 2 + s)) =
            (Ioi (0 : ℝ)).indicator (fun s ↦ h (x₀ ^ 2 + s)) := by
          funext s
          by_cases hs : 0 < s
          · have hs1 : s ∈ Ioi (0 : ℝ) := hs
            have hs2 : x₀ ^ 2 + s ∈ Ioi (x₀ ^ 2) := by simp [hs]
            rw [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2]
          · have hs1 : s ∉ Ioi (0 : ℝ) := hs
            have hs2 : x₀ ^ 2 + s ∉ Ioi (x₀ ^ 2) := by simp [hs]
            rw [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
        rw [hlhs_eq, lintegral_indicator measurableSet_Ioi] at hadd
        exact hadd
      rw [hshift1, hshift2]
      have hsub : Ioi (x₀ ^ 2) ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_of_le_of_lt (sq_nonneg x₀) hu
      exact mul_le_mul_right (lintegral_mono_set hsub) _
    calc ∫⁻ t, chiSquaredPDF (k : ℝ) t * h (x₀ ^ 2 + v * t)
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal M * h (x₀ ^ 2 + v * t) := hbound
      _ = ENNReal.ofReal M * ∫⁻ t in Ioi (0 : ℝ), h (x₀ ^ 2 + v * t) :=
          lintegral_const_mul _ (hmeas_add.comp (measurable_const_mul v))
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal v⁻¹ * ∫⁻ u in Ioi (0 : ℝ), h u) :=
          mul_le_mul_right hcov _
      _ = ENNReal.ofReal (M / v) * ∫⁻ u in Ioi (0 : ℝ), h u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM_nn, div_eq_mul_inv]
  have hle_outer :
      ∫⁻ x₀ : ℝ, ∫⁻ y : Fin k → ℝ, h (x₀ ^ 2 + ∑ j : Fin k, y j ^ 2)
          ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 vnn) ∂gaussianReal (m' 0) vnn ≤
      ∫⁻ _x₀ : ℝ, (ENNReal.ofReal (M / v) * ∫⁻ u in Ioi (0 : ℝ), h u) ∂gaussianReal (m' 0) vnn :=
    lintegral_mono (μ := gaussianReal (m' 0) vnn) hinner_le
  rw [lintegral_const, measure_univ, mul_one] at hle_outer
  simpa [M] using hle_outer


/-- Dimension-uniform one-step ball-to-Gaussian convolution density ratio bound
(`n ≥ 1`, `a > 0`, `P > 0`). -/
public theorem oneStep_ball_density_ratio_le {n : ℕ} (hn : 1 ≤ n) {a P : ℝ}
    (ha : 0 < a) (hP : 0 < P) (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x)
        ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) ≤
      ENNReal.ofReal (Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a)) *
        multivariateGaussianPDF 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : 0 < Real.sqrt ((n : ℝ) * P) := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_sq : R ^ 2 = (n : ℝ) * P := Real.sq_sqrt (mul_pos hn_pos hP).le
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rw [Metric.volume_real_ball_euclideanSpace_of_pos n hR_pos]
    exact mul_pos (Metric.unitBallVolume_pos n) (pow_pos hR_pos n)
  have hvol_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal (Metric.unitBallVolume n * R ^ n) := by
    rw [← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
      Metric.volume_real_ball_euclideanSpace_of_pos n hR_pos]
  have ha1 : 0 < a + 1 := by linarith
  have hsig : 0 < a / (a + 1) * P := by positivity
  set m : EuclideanSpace ℝ (Fin n) := ((a + 1)⁻¹) • y
  set v : ℝ := a / (a + 1) * P
  set c0 : ℝ := (2 * Real.pi * P) ^ ((n : ℝ) / 2) / (Metric.unitBallVolume n * R ^ n)
  have hc0_pos : 0 < c0 := by
    refine div_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
    exact mul_pos (Metric.unitBallVolume_pos n) (pow_pos hR_pos n)
  have hball_eq :
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R =
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
            (fun _ ↦ ENNReal.ofReal (Metric.unitBallVolume n * R ^ n)⁻¹) x) := by
    rw [uniformBallMeasure_of_ne_zero hR_pos.ne', ProbabilityTheory.cond, hvol_eq,
      withDensity_indicator measurableSet_ball, withDensity_const]
    have hinv : (ENNReal.ofReal (Metric.unitBallVolume n * R ^ n))⁻¹ =
        ENNReal.ofReal (Metric.unitBallVolume n * R ^ n)⁻¹ :=
      (ENNReal.ofReal_inv_of_pos (mul_pos (Metric.unitBallVolume_pos n) (pow_pos hR_pos n))).symm
    rw [hinv]
  have hlhs_rewrite :
      ∫⁻ x, multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x)
          ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R =
        multivariateGaussianPDF 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
          ∫⁻ x, (Iio (R ^ 2)).indicator
              (fun t ↦ ENNReal.ofReal (c0 * Real.exp (t / (2 * P)))) (‖x‖ ^ 2)
            ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hmf1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) :=
      (measurable_multivariateGaussianPDF _ _).comp (measurable_const.sub measurable_id)
    have hmf2 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        (Iio (R ^ 2)).indicator
          (fun t ↦ ENNReal.ofReal (c0 * Real.exp (t / (2 * P)))) (‖x‖ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.div_const (2 * P)).exp)).indicator
        measurableSet_Iio).comp (by fun_prop)
    rw [hball_eq, lintegral_withDensity_eq_lintegral_mul volume
        (measurable_const.indicator measurableSet_ball) hmf1,
      multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hsig) m,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF _ _) hmf2,
      ← lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).mul hmf2)]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hnorm_lt : ‖x‖ ^ 2 < R ^ 2 := by
        rw [mem_ball_zero_iff] at hx
        exact sq_lt_sq' (by linarith [norm_nonneg x, hR_pos]) hx
      have hmem : ‖x‖ ^ 2 ∈ Iio (R ^ 2) := hnorm_lt
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
      simp only [multivariateGaussianPDF_def]
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos (Metric.unitBallVolume_pos n)
          (pow_pos hR_pos n)).le),
        ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
      congr 1
      have hbayes := gaussian_bayes_identity n ha hP x y
      have hpx : multivariateGaussianPDFReal 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
          (2 * Real.pi * P) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * P)) := by
        simpa using isotropic_gaussian_pdf_formula n 0 hP x
      have hpx_inv : (multivariateGaussianPDFReal 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x)⁻¹ =
          (2 * Real.pi * P) ^ ((n : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (2 * P)) := by
        rw [hpx, mul_inv, ← Real.rpow_neg (by positivity), neg_div, neg_neg, ← Real.exp_neg,
          neg_div, neg_neg]
      have hpx_pos : 0 < multivariateGaussianPDFReal 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x := by
        rw [hpx]; positivity
      calc (Metric.unitBallVolume n * R ^ n)⁻¹ *
            multivariateGaussianPDFReal 0 ((a * P) • 1) (y - x)
          = (Metric.unitBallVolume n * R ^ n)⁻¹ *
              (multivariateGaussianPDFReal 0 ((a * P) • 1) (y - x) *
                multivariateGaussianPDFReal 0 (P • 1) x) *
              (multivariateGaussianPDFReal 0 (P • 1) x)⁻¹ := by
            field_simp [hpx_pos.ne']
        _ = (Metric.unitBallVolume n * R ^ n)⁻¹ *
              (multivariateGaussianPDFReal 0 (((a + 1) * P) • 1) y *
                multivariateGaussianPDFReal m (v • 1) x) *
              ((2 * Real.pi * P) ^ ((n : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (2 * P))) := by
            rw [hbayes, hpx_inv]
        _ = multivariateGaussianPDFReal 0 (((a + 1) * P) • 1) y *
              (multivariateGaussianPDFReal m (v • 1) x * (c0 * Real.exp (‖x‖ ^ 2 / (2 * P)))) := by
            dsimp only [c0]; ring
    · have hnorm_nlt : ¬ ‖x‖ ^ 2 < R ^ 2 := by
        intro hlt
        apply hx
        rw [mem_ball_zero_iff]
        nlinarith [norm_nonneg x, hR_pos]
      have hnotmem : ‖x‖ ^ 2 ∉ Iio (R ^ 2) := hnorm_nlt
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnotmem, zero_mul, mul_zero, mul_zero]
  rw [hlhs_rewrite, mul_comm (ENNReal.ofReal _)]
  refine mul_le_mul_right ?_ _
  have hc0_exp : c0 * Real.exp ((n : ℝ) / 2) =
      (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
        (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2)) := by
    have hRn : R ^ n = ((n : ℝ) * P) ^ ((n : ℝ) / 2) := by
      dsimp only [R]
      rw [← Real.rpow_natCast _ n, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hn_pos hP).le]
      congr 1; ring
    have hexp_n : Real.exp ((n : ℝ) / 2) = (Real.exp 1) ^ ((n : ℝ) / 2) := by
      rw [← Real.exp_mul, one_mul]
    dsimp only [c0]
    rw [hRn, hexp_n, Real.mul_rpow hn_pos.le hP.le, Real.mul_rpow (by positivity) hP.le,
      Real.mul_rpow (by positivity) (Real.exp_pos 1).le]
    have hPn : P ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
    have hVn : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
    have hnn : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hPn, hVn, hnn]
  have hst := stirling_ball_ratio_le hn
  have ha_ge : (1 : ℝ) ≤ (a + 1) / a := by
    rw [le_div_iff₀ ha]; linarith
  by_cases hn3 : 3 ≤ n
  · set hfun : ℝ → ℝ≥0∞ :=
      (Iio (R ^ 2)).indicator fun t ↦ ENNReal.ofReal (c0 * Real.exp (t / (2 * P)))
    have hh_meas : Measurable hfun :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.div_const (2 * P)).exp)).indicator measurableSet_Iio
    have hrad := lintegral_noncentral_gaussian_norm_sq_le hn3 m hsig hh_meas
    have hint_h : ∫⁻ u in Ioi (0 : ℝ), hfun u ≤
        ENNReal.ofReal (2 * P * (c0 * Real.exp ((n : ℝ) / 2))) := by
      have heq_Ioo : ∫⁻ u in Ioi (0 : ℝ), hfun u =
          ∫⁻ u in Ioo (0 : ℝ) (R ^ 2), ENNReal.ofReal (c0 * Real.exp (u / (2 * P))) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases h1 : 0 < u <;> by_cases h2 : u < R ^ 2
        · have hu1 : u ∈ Ioi (0 : ℝ) := h1
          have hu2 : u ∈ Iio (R ^ 2) := h2
          have hu3 : u ∈ Ioo (0 : ℝ) (R ^ 2) := ⟨h1, h2⟩
          simp [hfun, Set.indicator_of_mem hu1, Set.indicator_of_mem hu2, Set.indicator_of_mem hu3]
        · have hu1 : u ∈ Ioi (0 : ℝ) := h1
          have hu2 : u ∉ Iio (R ^ 2) := h2
          have hu3 : u ∉ Ioo (0 : ℝ) (R ^ 2) := fun h ↦ h2 h.2
          simp [hfun, Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2,
            Set.indicator_of_notMem hu3]
        · have hu1 : u ∉ Ioi (0 : ℝ) := h1
          have hu3 : u ∉ Ioo (0 : ℝ) (R ^ 2) := fun h ↦ h1 h.1
          simp [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu3]
        · have hu1 : u ∉ Ioi (0 : ℝ) := h1
          have hu3 : u ∉ Ioo (0 : ℝ) (R ^ 2) := fun h ↦ h1 h.1
          simp [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu3]
      have hcont_exp : Continuous fun u : ℝ ↦ c0 * Real.exp (u / (2 * P)) := by fun_prop
      rw [heq_Ioo, ← ofReal_integral_eq_lintegral_ofReal
        (hcont_exp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (.of_forall fun _ ↦ mul_nonneg hc0_pos.le (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le (sq_nonneg R)]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (R ^ 2),
          HasDerivAt (fun u ↦ 2 * P * c0 * Real.exp (u / (2 * P)))
            (c0 * Real.exp (t / (2 * P))) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ u / (2 * P)) (1 / (2 * P)) t :=
          (hasDerivAt_id t).div_const (2 * P)
        have h2 := (Real.hasDerivAt_exp (t / (2 * P))).comp t h1
        have h3 := h2.const_mul (2 * P * c0)
        exact h3.congr_deriv (by field_simp [hP.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable _ _)]
      have hexp0 : 0 ≤ 2 * P * c0 * Real.exp (0 / (2 * P)) := by positivity
      have hR2_div : R ^ 2 / (2 * P) = (n : ℝ) / 2 := by rw [hR_sq]; field_simp [hP.ne']
      rw [hR2_div]
      linarith
    refine hrad.trans ?_
    refine (mul_le_mul_right hint_h _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_rat : Real.sqrt (Real.pi * (n : ℝ)) /
        Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - 1)
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_div_mul_left _ _ Real.pi_pos.ne', div_le_iff₀ hn1_pos]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hprod_bound : Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) *
        Real.sqrt (2 * Real.pi) / v * (2 * P * (c0 * Real.exp ((n : ℝ) / 2))) ≤
        Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) := by
      have hcancel : Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) *
          Real.sqrt (2 * Real.pi) / v * (2 * P * (c0 * Real.exp ((n : ℝ) / 2))) =
          Real.exp 3 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) *
            ((c0 * Real.exp ((n : ℝ) / 2)) / Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) := by
        dsimp only [v]
        field_simp [ha.ne', ha1.ne', hP.ne']
      rw [hcancel, hc0_exp]
      have hstep1 : (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
            (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2)) /
            Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) ≤
          Real.exp 4 * Real.sqrt 2 := by
        calc _ ≤ (Real.exp 4 * Real.sqrt (Real.pi * (n : ℝ))) /
                Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hst (Real.sqrt_nonneg _)
          _ = Real.exp 4 * (Real.sqrt (Real.pi * (n : ℝ)) /
                Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) := by ring
          _ ≤ Real.exp 4 * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hsqrt_rat (Real.exp_pos 4).le
      have hsq2_le : Real.sqrt 2 ≤ Real.exp 1 := by
        have h1 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp 3 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) *
              ((2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
                (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2)) /
                Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)))
          ≤ Real.exp 3 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) * (Real.exp 4 * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ ≤ Real.exp 3 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) * (Real.exp 4 * Real.exp 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq2_le (Real.exp_pos 4).le) (by positivity)
        _ = Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) := by
            have h341 : Real.exp 3 * (Real.exp 4 * Real.exp 1) = Real.exp 8 := by
              rw [← Real.exp_add, ← Real.exp_add]; norm_num
            calc Real.exp 3 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) *
                  (Real.exp 4 * Real.exp 1)
                = (Real.exp 3 * (Real.exp 4 * Real.exp 1)) * Real.sqrt (2 * Real.pi) *
                    ((a + 1) / a) := by ring
              _ = Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) := by rw [h341]
    exact hprod_bound
  · have hn_le2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        (Iio (R ^ 2)).indicator
            (fun t ↦ ENNReal.ofReal (c0 * Real.exp (t / (2 * P)))) (‖x‖ ^ 2) ≤
          ENNReal.ofReal (c0 * Real.exp ((n : ℝ) / 2)) := by
      by_cases hmem : ‖x‖ ^ 2 ∈ Iio (R ^ 2)
      · rw [Set.indicator_of_mem hmem]
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0_pos.le)
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have hlt : ‖x‖ ^ 2 < (n : ℝ) * P := hR_sq ▸ hmem
        nlinarith
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
    calc ∫⁻ x, (Iio (R ^ 2)).indicator
            (fun t ↦ ENNReal.ofReal (c0 * Real.exp (t / (2 * P)))) (‖x‖ ^ 2)
            ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ))
        ≤ ∫⁻ _x, ENNReal.ofReal (c0 * Real.exp ((n : ℝ) / 2))
            ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (c0 * Real.exp ((n : ℝ) / 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hc0_exp]
          have hsqn : Real.sqrt (Real.pi * (n : ℝ)) ≤ Real.sqrt (2 * Real.pi) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
          have he48 : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.2 (by norm_num)
          calc _ ≤ Real.exp 4 * Real.sqrt (Real.pi * (n : ℝ)) := hst
            _ ≤ Real.exp 8 * Real.sqrt (2 * Real.pi) :=
                mul_le_mul he48 hsqn (Real.sqrt_nonneg _) (Real.exp_pos 8).le
            _ = Real.exp 8 * Real.sqrt (2 * Real.pi) * 1 := (mul_one _).symm
            _ ≤ Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) :=
                mul_le_mul_of_nonneg_left ha_ge (by positivity)


/-- Dimension-uniform one-step ball-to-Gaussian convolution measure bound
(`n ≥ 1`, `a > 0`, `P > 0`). -/
public theorem oneStep_ball_measure_le {n : ℕ} (hn : 1 ≤ n) {a P : ℝ} (ha : 0 < a) (hP : 0 < P) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((a * P) • 1)) ∗
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) ≤
      ENNReal.ofReal (Real.exp 8 * Real.sqrt (2 * Real.pi) * ((a + 1) / a)) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (((a + 1) * P) • 1) := by
  have ha1 : 0 < a + 1 := by linarith
  rw [gaussian_conv_measure_eq_withDensity n (mul_pos ha hP),
    multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul (mul_pos ha1 hP)) 0]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _)]
  exact setLIntegral_mono' hs fun y _ ↦ oneStep_ball_density_ratio_le hn ha hP y


/-- Dimension-uniform one-step sphere-to-Gaussian convolution density ratio bound
(`n ≥ 3`, `a > 0`, `P > 0`). -/
public theorem oneStep_sphere_density_ratio_le {n : ℕ} (hn : 3 ≤ n) {a P : ℝ}
    (ha : 0 < a) (hP : 0 < P) (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (y - Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ENNReal.ofReal (Real.exp 6 * Real.sqrt (2 * Real.pi) * ((a + 1) / a)) *
        multivariateGaussianPDF 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have ha1 : 0 < a + 1 := by linarith
  have hsig : 0 < a / (a + 1) * P := by positivity
  set m : EuclideanSpace ℝ (Fin n) := ((a + 1)⁻¹) • y
  set v : ℝ := a / (a + 1) * P
  set M : ℝ := Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) * Real.sqrt (2 * Real.pi)
  let Φ : ℝ → ℝ := fun r ↦
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (y - r • (u : EuclideanSpace ℝ (Fin n)))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hΦ_nonneg (r : ℝ) : 0 ≤ Φ r :=
    integral_nonneg fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _
  have hΦ_contOn : ContinuousOn Φ (Icc 0 (Real.sqrt ((n : ℝ) * P) + 1)) := by
    have hf_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) := by
      have h := fun x : EuclideanSpace ℝ (Fin n) ↦
        isotropic_gaussian_pdf_formula n 0 (mul_pos ha hP) (y - x)
      simp_rw [h, sub_zero]
      fun_prop
    have hcontOn := (hf_cont.continuousOn
      (s := closedBall 0 (Real.sqrt ((n : ℝ) * P) + 1))).integral_toSphere_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    have hΦ_eq : Φ = fun s ↦
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal⁻¹ *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (y - s • (u : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      funext s
      simp only [Φ, uniformSphereMeasure_def, integral_smul_measure,
        ENNReal.toReal_inv, smul_eq_mul]
    rw [hΦ_eq]
    exact continuousOn_const.mul hcontOn
  have hΦ_lint (r : ℝ) :
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
            (y - r • (u : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        ENNReal.ofReal (Φ r) := by
    have hcont_u : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (y - r • (u : EuclideanSpace ℝ (Fin n))) := by
      have h := fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        isotropic_gaussian_pdf_formula n 0 (mul_pos ha hP) (y - r • (u : EuclideanSpace ℝ (Fin n)))
      simp_rw [h, sub_zero]
      fun_prop
    have hint : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
          (y - r • (u : EuclideanSpace ℝ (Fin n))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
      refine Integrable.of_bound hcont_u.aestronglyMeasurable
        ((2 * Real.pi * (a * P)) ^ (-(n : ℝ) / 2)) (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
        isotropic_gaussian_pdf_formula n 0 (mul_pos ha hP)]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
          (by positivity)))
    simpa only [Φ, multivariateGaussianPDF_def] using
      (ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)).symm
  set pY : ℝ := multivariateGaussianPDFReal 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y
  have hpY_pos : 0 < pY := by
    dsimp only [pY]
    rw [isotropic_gaussian_pdf_formula n 0 (mul_pos ha1 hP)]
    positivity
  -- Main identity: for any Borel set `A ⊆ (0, ∞)`,
  -- `∫⁻ t in A, ofReal (Φ (√(P * t)) * chiSquaredPDFReal n t)` is bounded by
  -- `ofReal (pY * M / (a / (a + 1))) * vol A`.
  have hset_le : ∀ ε : ℝ, 0 < ε → ε < (n : ℝ) / 2 → P * ε ≤ 1 →
      ∫ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε), Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t ≤
        pY * (M / (a / (a + 1))) * (2 * ε) := by
    intro ε hε hε_half hPε
    have hlo_pos : 0 < (n : ℝ) - ε := by linarith
    have hhi_le : Real.sqrt (P * ((n : ℝ) + ε)) ≤ Real.sqrt ((n : ℝ) * P) + 1 := by
      have hsq : P * ((n : ℝ) + ε) ≤ (Real.sqrt ((n : ℝ) * P) + 1) ^ 2 := by
        have h1 : (Real.sqrt ((n : ℝ) * P) + 1) ^ 2 =
            (n : ℝ) * P + 2 * Real.sqrt ((n : ℝ) * P) + 1 := by
          rw [add_sq, Real.sq_sqrt (mul_pos hn_pos hP).le]; ring
        have hnn : 0 ≤ Real.sqrt ((n : ℝ) * P) := Real.sqrt_nonneg _
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq (by positivity)).le
    set A : Set ℝ := Icc (P * ((n : ℝ) - ε)) (P * ((n : ℝ) + ε))
    have hA_meas : MeasurableSet A := measurableSet_Icc
    have hrad := lintegral_noncentral_gaussian_norm_sq_le hn m hsig
      (measurable_const.indicator hA_meas : Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞))))
    have hlhs_polar :
        multivariateGaussianPDF 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
          ∫⁻ w, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖w‖ ^ 2)
            ∂multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        ∫⁻ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε),
          ENNReal.ofReal (Φ (Real.sqrt (P * t))) * chiSquaredPDF (n : ℝ) t := by
      have hmeas_ind : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2) :=
        (measurable_const.indicator hA_meas).comp (by fun_prop)
      rw [multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hsig) m,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF _ _)
          hmeas_ind]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦
          multivariateGaussianPDF m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) x *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2)) _
        ((measurable_multivariateGaussianPDF _ _).mul hmeas_ind)]
      have hlhs_pt :
          (∫⁻ x : EuclideanSpace ℝ (Fin n),
              multivariateGaussianPDF 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
                (multivariateGaussianPDF m (v • (1 : Matrix (Fin n) (Fin n) ℝ)) x *
                  A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2))) =
          ∫⁻ x : EuclideanSpace ℝ (Fin n),
              multivariateGaussianPDF 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x *
                (multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) *
                  A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2)) := by
        refine lintegral_congr fun x ↦ ?_
        have hb := gaussian_bayes_identity n ha hP x y
        by_cases hx : ‖x‖ ^ 2 ∈ A
        · simp only [multivariateGaussianPDF_def, Set.indicator_of_mem hx, mul_one]
          rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
            ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
            mul_comm (multivariateGaussianPDFReal 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x),
            hb]
        · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, mul_zero, mul_zero]
      have hmf_y : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2) :=
        ((measurable_multivariateGaussianPDF _ _).comp (measurable_const.sub measurable_id)).mul
          hmeas_ind
      have hrhs_wd :
          (∫⁻ x : EuclideanSpace ℝ (Fin n),
              multivariateGaussianPDF 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)) x *
                (multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) *
                  A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2))) =
          ∫⁻ x : EuclideanSpace ℝ (Fin n),
              multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) *
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ ^ 2)
            ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1) := by
        rw [multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hP) 0,
          lintegral_withDensity_eq_lintegral_mul volume
            (measurable_multivariateGaussianPDF 0 (P • 1)) hmf_y]
        rfl
      rw [hlhs_pt, hrhs_wd]
      -- Factor `N(0, P I_n)` as `(√P • ·)_* N(0, I_n)` into independent direction and radius.
      have hscale : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1) =
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
            (fun z ↦ Real.sqrt P • z) := by
        have h := TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (Real.sqrt P)
        simpa [Real.sq_sqrt hP.le] using h.symm
      rw [hscale, lintegral_map hmf_y (measurable_const_smul _)]
      have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
        have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
        infer_instance
      let e0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨EuclideanSpace.single ⟨0, hn1⟩ 1, by simp [PiLp.norm_single]⟩
      have hpol := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm
        (E := EuclideanSpace ℝ (Fin n)) e0
      have hrecon : ∀ z : EuclideanSpace ℝ (Fin n),
          Real.sqrt P • z =
            (Real.sqrt P * ‖z‖) • ((TauCeti.sphereDirection e0 z : EuclideanSpace ℝ (Fin n))) :=
        fun z ↦ by rw [mul_smul, TauCeti.norm_smul_sphereDirection]
      have hnorm_smul : ∀ z : EuclideanSpace ℝ (Fin n),
          ‖Real.sqrt P • z‖ ^ 2 = P * ‖z‖ ^ 2 := fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg P), mul_pow, Real.sq_sqrt hP.le]
      have hmeas_g : Measurable fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (y - (Real.sqrt P * p.2) • (p.1 : EuclideanSpace ℝ (Fin n))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * p.2 ^ 2) := by
        refine ((measurable_multivariateGaussianPDF _ _).comp
          (measurable_const.sub ((measurable_const.mul measurable_snd).smul
            (measurable_subtype_coe.comp measurable_fst)))).mul ?_
        exact (measurable_const.indicator hA_meas).comp (by fun_prop)
      have _ : IsProbabilityMeasure (chiMeasure (n : ℝ) 1) :=
        TauCeti.Probability.isProbabilityMeasure_chiMeasure hn_pos.le one_pos
      have h1 :
          (∫⁻ z, multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (y - Real.sqrt P • z) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖Real.sqrt P • z‖ ^ 2)
              ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) =
          ∫⁻ p, multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (y - (Real.sqrt P * p.2) • (p.1 : EuclideanSpace ℝ (Fin n))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * p.2 ^ 2)
            ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (chiMeasure (n : ℝ) 1)) := by
        have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = (n : ℝ) := by
          simp
        rw [multivariateGaussian_zero_one, ← hfin, ← hpol, lintegral_map hmeas_g
          ((TauCeti.measurable_sphereDirection e0).prodMk measurable_norm)]
        refine lintegral_congr fun z ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← hrecon z, hnorm_smul]
      rw [h1, lintegral_prod_symm _ hmeas_g.aemeasurable]
      have hinner (r : ℝ) :
          (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
                (y - (Real.sqrt P * r) • (u : EuclideanSpace ℝ (Fin n))) *
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * r ^ 2)
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
          ENNReal.ofReal (Φ (Real.sqrt P * r)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * r ^ 2) := by
        have hmu : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (y - (Real.sqrt P * r) • (u : EuclideanSpace ℝ (Fin n))) :=
          (measurable_multivariateGaussianPDF _ _).comp (by fun_prop)
        rw [lintegral_mul_const _ hmu, hΦ_lint]
      simp_rw [hinner]
      have hchi_sq :
          (chiMeasure (n : ℝ) 1).map (fun r : ℝ ↦ r ^ 2) = chiSquaredMeasure (n : ℝ) := by
        have h2 := TauCeti.Probability.stdGaussian_map_norm (E := EuclideanSpace ℝ (Fin n))
        have h3 := TauCeti.Probability.stdGaussian_map_norm_sq (E := EuclideanSpace ℝ (Fin n))
        simp only [finrank_euclideanSpace_fin] at h2 h3
        rw [← h2, Measure.map_map (by fun_prop) measurable_norm]
        exact h3
      have hchi_nonneg : ∀ᵐ r ∂chiMeasure (n : ℝ) 1, 0 ≤ r := by
        have h2 := TauCeti.Probability.stdGaussian_map_norm (E := EuclideanSpace ℝ (Fin n))
        simp only [finrank_euclideanSpace_fin] at h2
        rw [← h2]
        exact (ae_map_iff measurable_norm.aemeasurable measurableSet_Ici).2
          (.of_forall fun _ ↦ norm_nonneg _)
      have hmeas_t : Measurable fun t : ℝ ↦
          ENNReal.ofReal (Φ (Real.sqrt (P * t))) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * t) := by
        have hΦ_meas : Measurable Φ := by
          have hf_m : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              multivariateGaussianPDFReal 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ))
                (y - p.1 • (p.2 : EuclideanSpace ℝ (Fin n))) := by
            have h := fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              isotropic_gaussian_pdf_formula n 0 (mul_pos ha hP)
                (y - p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))
            simp_rw [h, sub_zero]
            fun_prop
          exact hf_m.stronglyMeasurable.integral_prod_right.measurable
        exact (ENNReal.measurable_ofReal.comp (hΦ_meas.comp
          (Real.continuous_sqrt.measurable.comp (measurable_const_mul P)))).mul
          ((measurable_const.indicator hA_meas).comp (measurable_const_mul P))
      have hsq_step :
          (∫⁻ r, ENNReal.ofReal (Φ (Real.sqrt P * r)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * r ^ 2)
              ∂chiMeasure (n : ℝ) 1) =
          ∫⁻ t, ENNReal.ofReal (Φ (Real.sqrt (P * t))) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P * t)
              ∂chiSquaredMeasure (n : ℝ) := by
        rw [← hchi_sq, lintegral_map hmeas_t (by fun_prop)]
        refine lintegral_congr_ae ?_
        filter_upwards [hchi_nonneg] with r hr
        rw [Real.sqrt_mul hP.le, Real.sqrt_sq hr]
      rw [hsq_step, chiSquaredMeasure_eq_withDensity hn_pos,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_chiSquaredPDF (n : ℝ)) hmeas_t,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t ↦ ?_
      dsimp only [Pi.mul_apply]
      by_cases ht : t ∈ Icc ((n : ℝ) - ε) ((n : ℝ) + ε)
      · have hPt : P * t ∈ A :=
          ⟨mul_le_mul_of_nonneg_left ht.1 hP.le, mul_le_mul_of_nonneg_left ht.2 hP.le⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hPt, mul_one, mul_comm]
      · have hPt : P * t ∉ A := fun h ↦ ht
          ⟨le_of_mul_le_mul_left h.1 hP, le_of_mul_le_mul_left h.2 hP⟩
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hPt, mul_zero, mul_zero]
    have hvol_A : ∫⁻ u in Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ≤
        ENNReal.ofReal (P * (2 * ε)) := by
      have hle_A : ∫⁻ u in Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ≤ volume A := by
        rw [lintegral_indicator hA_meas, lintegral_one, Measure.restrict_apply_univ]
        exact Measure.restrict_apply_le _ _
      refine hle_A.trans_eq ?_
      rw [Real.volume_Icc]
      congr 1; ring
    have hcombined :
        ∫⁻ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε),
            ENNReal.ofReal (Φ (Real.sqrt (P * t))) * chiSquaredPDF (n : ℝ) t ≤
          ENNReal.ofReal (pY * (M / (a / (a + 1))) * (2 * ε)) := by
      rw [← hlhs_polar]
      refine (mul_le_mul_right hrad _).trans ?_
      refine (mul_le_mul_right (mul_le_mul_right hvol_A _) _).trans ?_
      simp only [multivariateGaussianPDF_def]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hpY_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [pY, M, v]
      have halg : multivariateGaussianPDFReal 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
            (Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) *
              Real.sqrt (2 * Real.pi) / (a / (a + 1) * P)) * (P * (2 * ε)) =
          multivariateGaussianPDFReal 0 (((a + 1) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
            (Real.exp 3 / (2 * Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) *
              Real.sqrt (2 * Real.pi) / (a / (a + 1))) * (2 * ε) := by
        field_simp [hP.ne', ha.ne', ha1.ne']
      exact halg.le
    have hcont_prod : ContinuousOn (fun t : ℝ ↦ Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t)
        (Icc ((n : ℝ) - ε) ((n : ℝ) + ε)) := by
      have hsqrt_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (P * t))
          (Icc ((n : ℝ) - ε) ((n : ℝ) + ε)) := by fun_prop
      have hmaps : MapsTo (fun t : ℝ ↦ Real.sqrt (P * t)) (Icc ((n : ℝ) - ε) ((n : ℝ) + ε))
          (Icc 0 (Real.sqrt ((n : ℝ) * P) + 1)) := fun t ht ↦
        ⟨Real.sqrt_nonneg _,
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 hP.le)).trans hhi_le⟩
      refine (hΦ_contOn.comp hsqrt_cont hmaps).mul ?_
      refine ContinuousOn.congr (f := fun t : ℝ ↦
          t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t / 2) /
            (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)))
        ?_ fun t ht ↦ chiSquaredPDFReal_of_nonneg (by linarith [ht.1])
      refine ((ContinuousOn.rpow_const (continuousOn_id) fun t ht ↦
        Or.inl (by linarith [ht.1] : t ≠ 0)).mul ?_).div_const _
      fun_prop
    have hint_prod : IntegrableOn (fun t : ℝ ↦ Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t)
        (Icc ((n : ℝ) - ε) ((n : ℝ) + ε)) volume :=
      hcont_prod.integrableOn_Icc
    have hlhs_ofReal :
        ENNReal.ofReal (∫ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε),
            Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t) =
          ∫⁻ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε),
            ENNReal.ofReal (Φ (Real.sqrt (P * t))) * chiSquaredPDF (n : ℝ) t := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (.of_forall fun t ↦ mul_nonneg (hΦ_nonneg _) (chiSquaredPDFReal_nonneg hn_pos.le t))]
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [chiSquaredPDF_eq_ofReal, ENNReal.ofReal_mul (hΦ_nonneg _)]
    rw [← hlhs_ofReal] at hcombined
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcombined
  -- Take `ε → 0⁺` to deduce `Φ (√(n P)) * chiSquaredPDFReal n n ≤ pY * (M / (a / (a + 1)))`.
  have hpoint : Φ (Real.sqrt ((n : ℝ) * P)) * chiSquaredPDFReal n n ≤
      pY * (M / (a / (a + 1))) := by
    by_contra hgt
    push Not at hgt
    set δ : ℝ := (Φ (Real.sqrt ((n : ℝ) * P)) * chiSquaredPDFReal n n -
        pY * (M / (a / (a + 1)))) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.2 hgt)
    have hcont_at : ContinuousAt (fun t : ℝ ↦ Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t)
        (n : ℝ) := by
      have hmem_Icc : Icc (0 : ℝ) (Real.sqrt ((n : ℝ) * P) + 1) ∈
          𝓝 (Real.sqrt (P * (n : ℝ))) := by
        rw [mul_comm P (n : ℝ)]
        exact Icc_mem_nhds (Real.sqrt_pos.2 (mul_pos hn_pos hP)) (by linarith)
      have h1 : ContinuousAt (fun t : ℝ ↦ Φ (Real.sqrt (P * t))) (n : ℝ) :=
        ContinuousAt.comp (g := Φ) (f := fun t : ℝ ↦ Real.sqrt (P * t))
          (hΦ_contOn.continuousAt hmem_Icc) (by fun_prop)
      have h2 : ContinuousAt (chiSquaredPDFReal (n : ℝ)) (n : ℝ) := by
        have hEq : chiSquaredPDFReal (n : ℝ) =ᶠ[𝓝 (n : ℝ)]
            fun t : ℝ ↦ t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t / 2) /
              (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
          filter_upwards [Ioi_mem_nhds hn_pos] with t ht
          exact chiSquaredPDFReal_of_nonneg (mem_Ioi.1 ht).le
        refine ContinuousAt.congr ?_ hEq.symm
        have hexp_cont : Continuous fun t : ℝ ↦ Real.exp (-t / 2) := by fun_prop
        exact (((continuousAt_id.rpow_const (Or.inl hn_pos.ne')).mul
          hexp_cont.continuousAt).div_const _)
      exact h1.mul h2
    obtain ⟨η, hη_pos, hη_close⟩ := Metric.continuousAt_iff.1 hcont_at δ hδ_pos
    set ε : ℝ := min (min (η / 2) ((n : ℝ) / 4)) (1 / (2 * P))
    have hε_pos : 0 < ε := lt_min (lt_min (half_pos hη_pos) (by positivity)) (by positivity)
    have hε_half : ε < (n : ℝ) / 2 := lt_of_le_of_lt
      (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    have hε_η : ε < η := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      (half_lt_self hη_pos)
    have hPε : P * ε ≤ 1 := by
      have : ε ≤ 1 / (2 * P) := min_le_right _ _
      have h1 := mul_le_mul_of_nonneg_left this hP.le
      have h2 : P * (1 / (2 * P)) = 1 / 2 := by field_simp [hP.ne']
      linarith
    have hbound := hset_le ε hε_pos hε_half hPε
    have hlow : (pY * (M / (a / (a + 1))) + δ) * (2 * ε) ≤
        ∫ t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε), Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t := by
      have hconst_int : ∫ _t in Icc ((n : ℝ) - ε) ((n : ℝ) + ε),
            (pY * (M / (a / (a + 1))) + δ) =
          (pY * (M / (a / (a + 1))) + δ) * (2 * ε) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      rw [← hconst_int]
      have hcont_on : ContinuousOn (fun t : ℝ ↦ Φ (Real.sqrt (P * t)) * chiSquaredPDFReal n t)
          (Icc ((n : ℝ) - ε) ((n : ℝ) + ε)) := by
        have hhi_ε : Real.sqrt (P * ((n : ℝ) + ε)) ≤ Real.sqrt ((n : ℝ) * P) + 1 := by
          have hsq : P * ((n : ℝ) + ε) ≤ (Real.sqrt ((n : ℝ) * P) + 1) ^ 2 := by
            have : (Real.sqrt ((n : ℝ) * P) + 1) ^ 2 =
                (n : ℝ) * P + 2 * Real.sqrt ((n : ℝ) * P) + 1 := by
              rw [add_sq, Real.sq_sqrt (mul_pos hn_pos hP).le]; ring
            have hnn : 0 ≤ Real.sqrt ((n : ℝ) * P) := Real.sqrt_nonneg _
            nlinarith
          exact (Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq (by positivity)).le
        have hsqrt_on : ContinuousOn (fun t : ℝ ↦ Real.sqrt (P * t))
            (Icc ((n : ℝ) - ε) ((n : ℝ) + ε)) := by fun_prop
        have hmaps : MapsTo (fun t : ℝ ↦ Real.sqrt (P * t)) (Icc ((n : ℝ) - ε) ((n : ℝ) + ε))
            (Icc 0 (Real.sqrt ((n : ℝ) * P) + 1)) := fun t ht ↦
          ⟨Real.sqrt_nonneg _,
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 hP.le)).trans hhi_ε⟩
        refine (hΦ_contOn.comp hsqrt_on hmaps).mul ?_
        refine ContinuousOn.congr (f := fun t : ℝ ↦
            t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t / 2) /
              (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)))
          (((ContinuousOn.rpow_const continuousOn_id fun t ht ↦
            Or.inl (by linarith [ht.1] : t ≠ 0)).mul (by fun_prop)).div_const _)
          fun t ht ↦ chiSquaredPDFReal_of_nonneg (by linarith [ht.1])
      refine setIntegral_mono_on (integrableOn_const (by simp)) hcont_on.integrableOn_Icc
        measurableSet_Icc fun t ht ↦ ?_
      have hdist : dist t (n : ℝ) < η := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have hcl := hη_close hdist
      rw [Real.dist_eq, abs_lt, mul_comm P (n : ℝ)] at hcl
      dsimp only [δ] at hcl ⊢
      linarith
    nlinarith
  -- Divide by `chiSquaredPDFReal n n` and use `abs_log_chiSquaredPDFReal_self_mul_le`.
  have hpdf_pos : 0 < chiSquaredPDFReal n n := by
    rw [chiSquaredPDFReal_of_nonneg hn_pos.le]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.exp_pos _))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity)))
  have hpdf_low : Real.exp (-4 / (n : ℝ)) / (2 * Real.sqrt (Real.pi * (n : ℝ))) ≤
      chiSquaredPDFReal n n := by
    have hlow := (abs_le.1 (ProbabilityTheory.abs_log_chiSquaredPDFReal_self_mul_le hn_pos)).1
    have h1 := Real.exp_le_exp.2 hlow
    rw [Real.exp_log (mul_pos hpdf_pos (by positivity)), ← neg_div] at h1
    exact (div_le_iff₀ (by positivity)).2 h1
  have hratio_le : M / chiSquaredPDFReal n n ≤ Real.exp 6 * Real.sqrt (2 * Real.pi) := by
    have hM_nn : 0 ≤ M := by positivity
    have hsqrt_rat : Real.sqrt (Real.pi * (n : ℝ)) /
        Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - 1)
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_div_mul_left _ _ Real.pi_pos.ne', div_le_iff₀ hn1_pos]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h4n : 4 / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]
      have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq2_le : Real.sqrt 2 ≤ Real.exp 1 := by
      have h1 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hstep1 : M / chiSquaredPDFReal n n ≤
        M / (Real.exp (-4 / (n : ℝ)) / (2 * Real.sqrt (Real.pi * (n : ℝ)))) :=
      div_le_div_of_nonneg_left hM_nn (by positivity) hpdf_low
    refine hstep1.trans ?_
    have hsimp : M / (Real.exp (-4 / (n : ℝ)) / (2 * Real.sqrt (Real.pi * (n : ℝ)))) =
        Real.exp 3 * Real.exp (4 / (n : ℝ)) * Real.sqrt (2 * Real.pi) *
          (Real.sqrt (Real.pi * (n : ℝ)) / Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ))) := by
      dsimp only [M]
      rw [neg_div, Real.exp_neg]
      have hsq_ne : Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n - 1)))).ne'
      field_simp [hsq_ne, (Real.exp_pos _).ne']
    rw [hsimp]
    calc Real.exp 3 * Real.exp (4 / (n : ℝ)) * Real.sqrt (2 * Real.pi) *
            (Real.sqrt (Real.pi * (n : ℝ)) / Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)))
        ≤ Real.exp 3 * Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.sqrt 2 := by
          refine mul_le_mul ?_ hsqrt_rat (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4n) (Real.exp_pos 3).le)
            (Real.sqrt_nonneg _)
      _ ≤ Real.exp 3 * Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hsq2_le (by positivity)
      _ = Real.exp 6 * Real.sqrt (2 * Real.pi) := by
          have h321 : Real.exp 3 * Real.exp 2 * Real.exp 1 = Real.exp 6 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
          calc Real.exp 3 * Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1
              = (Real.exp 3 * Real.exp 2 * Real.exp 1) * Real.sqrt (2 * Real.pi) := by ring
            _ = Real.exp 6 * Real.sqrt (2 * Real.pi) := by rw [h321]
  rw [hΦ_lint, multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hΦ_le : Φ (Real.sqrt ((n : ℝ) * P)) ≤
      pY * (M / chiSquaredPDFReal n n) * ((a + 1) / a) := by
    have hdiv := (le_div_iff₀ hpdf_pos).2 hpoint
    have halg : pY * (M / (a / (a + 1))) / chiSquaredPDFReal n n =
        pY * (M / chiSquaredPDFReal n n) * ((a + 1) / a) := by
      field_simp [ha.ne', ha1.ne', hpdf_pos.ne']
    linarith
  calc Φ (Real.sqrt ((n : ℝ) * P))
      ≤ pY * (M / chiSquaredPDFReal n n) * ((a + 1) / a) := hΦ_le
    _ ≤ pY * (Real.exp 6 * Real.sqrt (2 * Real.pi)) * ((a + 1) / a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_le hpY_pos.le) (by positivity)
    _ = Real.exp 6 * Real.sqrt (2 * Real.pi) * ((a + 1) / a) * pY := by ring


/-- Dimension-uniform one-step sphere-to-Gaussian convolution measure bound
(`n ≥ 3`, `a > 0`, `P > 0`). -/
public theorem oneStep_sphere_measure_le {n : ℕ} (hn : 3 ≤ n) {a P : ℝ}
    (ha : 0 < a) (hP : 0 < P) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((a * P) • 1)) ∗
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (Real.exp 6 * Real.sqrt (2 * Real.pi) * ((a + 1) / a)) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (((a + 1) * P) • 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have hmeas_smul : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)) := by fun_prop
  rw [gaussian_conv_measure_eq_withDensity n (mul_pos ha hP),
    multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul (mul_pos ha1 hP)) 0]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _)]
  refine setLIntegral_mono' hs fun y _ ↦ ?_
  rw [lintegral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦
    multivariateGaussianPDF 0 ((a * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x))
    ((measurable_multivariateGaussianPDF _ _).comp (measurable_const.sub measurable_id))
    hmeas_smul]
  exact oneStep_sphere_density_ratio_le hn ha hP y


end Papers.arxiv_2211_04406
