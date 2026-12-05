module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronaldas Paulius Lencevičius, "An Empirical
   Analysis of the Laplace and Neural Tangent Kernels", arXiv:2208.03761 (v1),
   https://arxiv.org/abs/2208.03761. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Matérn, Gaussian, Laplace, and Neural Tangent Kernels, Bias Gradients, and Asymptotics

This module formalizes the kernel families, recursive Neural Tangent Kernel (NTK) architecture,
bias-parameter gradient, large-bias asymptotics, and Laplace–NTK length-scale matching from
Ronaldas Paulius Lencevičius, *An Empirical Analysis of the Laplace and Neural Tangent Kernels*
(arXiv:2208.03761v1), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.03761».maternKernel`, `Papers.«arxiv-2208.03761».gaussianKernel`,
  `Papers.«arxiv-2208.03761».laplaceKernel`, `Papers.«arxiv-2208.03761».laplaceKernelSqScale`:
  Matérn, Gaussian, and Laplace kernels on seminormed and normed spaces, the explicit modified
  Bessel-$K_\nu$ formula for $x \neq z$, the $\nu \to \infty$ Gaussian limit
  `tendsto_maternKernel_atTop_gaussianKernel`, and the exact $\nu = 1/2$ Laplace reduction
  `maternKernel_one_half_eq_laplaceKernel`.
* `Papers.«arxiv-2208.03761».unitSphere`, `Papers.«arxiv-2208.03761».finiteNTK`,
  `Papers.«arxiv-2208.03761».finiteNTKMatrix`, `Papers.«arxiv-2208.03761».arcCosine0`,
  `Papers.«arxiv-2208.03761».arcCosine1`, `Papers.«arxiv-2208.03761».ntkSigma`,
  `Papers.«arxiv-2208.03761».ntkCosNorm`, `Papers.«arxiv-2208.03761».ntkDotSigma`,
  `Papers.«arxiv-2208.03761».ntkTheta`, `Papers.«arxiv-2208.03761».infiniteNTK`,
  `Papers.«arxiv-2208.03761».normalizedNTK`:
  finite and infinite-width recursive ReLU Neural Tangent Kernels, Cho–Saul arc-cosine kernels of
  degrees $0$ and $1$, exact diagonal norm invariance `ntkSigma_self`, Cauchy–Schwarz cosine bound
  `abs_ntkCosNorm_le_one`, and unit-sphere diagonal normalization `normalizedNTK_self_eq_one_iff`.
* `Papers.«arxiv-2208.03761».ntkDotSigmaCoeff`,
  `Papers.«arxiv-2208.03761».ntkTheta_eq_add_mul_ntkDotSigmaCoeff`,
  `Papers.«arxiv-2208.03761».hasDerivAt_ntkTheta_beta`,
  `Papers.«arxiv-2208.03761».hasDerivAt_ntkTheta_beta_factored`,
  `Papers.«arxiv-2208.03761».hasDerivAt_normalizedNTK_beta`:
  exact quadratic dependence of $\Theta^{(L)}$ on $\beta$ and analytical derivative of the
  unnormalized and normalized NTK with respect to the bias $\beta$.
* `Papers.«arxiv-2208.03761».tendsto_ntkTheta_div_sq_add_one_atTop`,
  `Papers.«arxiv-2208.03761».tendsto_normalizedNTK_atTop`,
  `Papers.«arxiv-2208.03761».tendsto_ntkTheta_one_div_sq_add_one_atTop`,
  `Papers.«arxiv-2208.03761».tendsto_normalizedNTK_one_hidden_atTop`,
  `Papers.«arxiv-2208.03761».tendsto_normalizedNTK_zero_hidden_atTop`:
  asymptotics of the unnormalized and normalized NTK as $\beta \to \infty$.
* `Papers.«arxiv-2208.03761».matchedLengthScale`, `Papers.«arxiv-2208.03761».kernelAbsDiff`,
  `Papers.«arxiv-2208.03761».matchedLengthScaleSampleMean`,
  `Papers.«arxiv-2208.03761».matchedLengthScaleSampleVar`:
  pointwise Laplace–NTK length-scale matching formula, non-existence of a single universal matching
  length-scale across $\mathbb{S}^1$, and sample mean/variance of matched length-scales.

## Source correspondence

* Chapter 4, Section 4.1 (lines 633–652): `maternKernel`, `maternKernel_of_ne`, `gaussianKernel`,
  `tendsto_maternKernel_atTop_gaussianKernel`, `laplaceKernel`, `laplaceKernelSqScale`,
  `maternKernel_one_half_eq_laplaceKernel`.
* Chapter 4, Section 4.2 (lines 653–723): `unitSphere`, `finiteNTK`, `finiteNTKMatrix`,
  `posSemidef_finiteNTK`, `arcCosine0`, `arcCosine1`, `ntkSigma`, `ntkCosNorm`, `ntkDotSigma`,
  `ntkTheta`, `infiniteNTK`, `normalizedNTK`, `ntkSigma_self`, `abs_ntkCosNorm_le_one`,
  `normalizedNTK_self_of_ne_zero`, `normalizedNTK_self_of_mem_unitSphere`,
  `normalizedNTK_self_eq_one_iff`.
* Chapter 4, Section 4.4 (lines 743–836): `matchedLengthScale`, `kernelAbsDiff`,
  `laplaceKernel_eq_normalizedNTK_iff`, `kernelAbsDiff_eq_zero_iff`,
  `not_exists_single_laplace_lengthScale_eq_normalizedNTK_zero`,
  `matchedLengthScaleSampleMean`, `matchedLengthScaleSampleVar`,
  `matchedLengthScaleSampleVar_nonneg`, `matchedLengthScaleSampleVar_eq_zero_iff`.
* Appendix A (lines 1428–1519): `ntkDotSigmaCoeff`, `ntkTheta_eq_add_mul_ntkDotSigmaCoeff`,
  `hasDerivAt_ntkTheta_beta`, `ntkDotSigmaCoeff_eq_prod_mul_one_add_sum_inv`,
  `hasDerivAt_ntkTheta_beta_factored`, `hasDerivAt_normalizedNTK_beta`,
  `deriv_normalizedNTK_beta`.
* Appendix B (lines 1520–1555): `tendsto_ntkTheta_div_sq_add_one_atTop`,
  `tendsto_normalizedNTK_atTop`, `tendsto_ntkTheta_one_div_sq_add_one_atTop`,
  `tendsto_normalizedNTK_one_hidden_atTop`, `tendsto_normalizedNTK_zero_hidden_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace Matrix

namespace Papers.arxiv_2208_03761

/-! ### Section 4.1: Matérn, Gaussian, and Laplace Kernels -/

/-- The Matérn kernel `k_Mat(x, z; ν, ℓ) = M_ν(‖x - z‖ / ℓ)` with smoothness parameter `ν` and
length-scale parameter `ℓ`, defined via the unit-scale Matérn profile `Real.maternProfile`. -/
def maternKernel {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x z : E) : ℝ :=
  Real.maternProfile ν (‖x - z‖ / ℓ)

/-- Unfolds `maternKernel` to `Real.maternProfile`. -/
theorem maternKernel_def {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x z : E) :
    maternKernel ν ℓ x z = Real.maternProfile ν (‖x - z‖ / ℓ) := by rfl

/-- Explicit modified Bessel-$K_\nu$ formula for the Matérn kernel when `x ≠ z` and `0 < ℓ`. -/
theorem maternKernel_of_ne {E : Type*} [NormedAddCommGroup E] (ν : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {x z : E} (hxz : x ≠ z) :
    maternKernel ν ℓ x z =
      2 ^ (1 - ν) / Real.Gamma ν * (Real.sqrt (2 * ν) / ℓ * ‖x - z‖) ^ ν *
        Real.besselK ν (Real.sqrt (2 * ν) / ℓ * ‖x - z‖) := by
  have hnorm : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
  have hdiv : 0 < ‖x - z‖ / ℓ := div_pos hnorm hℓ
  rw [maternKernel_def, Real.maternProfile_of_ne_zero ν hdiv.ne', abs_of_pos hdiv,
    show Real.sqrt (2 * ν) * (‖x - z‖ / ℓ) = Real.sqrt (2 * ν) / ℓ * ‖x - z‖ by ring]

/-- Diagonal evaluation `k_Mat(x, x; ν, ℓ) = 1`. -/
@[simp, grind =]
theorem maternKernel_self {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x : E) :
    maternKernel ν ℓ x x = 1 := by
  simp [maternKernel_def]

/-- Symmetry `k_Mat(x, z; ν, ℓ) = k_Mat(z, x; ν, ℓ)`. -/
theorem maternKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x z : E) :
    maternKernel ν ℓ x z = maternKernel ν ℓ z x := by
  simp only [maternKernel_def, norm_sub_rev]

/-- Strict positivity of the Matérn kernel for `0 < ν`. -/
theorem maternKernel_pos {E : Type*} [SeminormedAddCommGroup E] {ν : ℝ} (hν : 0 < ν) (ℓ : ℝ)
    (x z : E) : 0 < maternKernel ν ℓ x z :=
  Real.maternProfile_pos hν (‖x - z‖ / ℓ)

/-- Nonnegativity of the Matérn kernel for `0 < ν`. -/
theorem maternKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] {ν : ℝ} (hν : 0 < ν) (ℓ : ℝ)
    (x z : E) : 0 ≤ maternKernel ν ℓ x z :=
  (maternKernel_pos hν ℓ x z).le

/-- Unit upper bound `k_Mat(x, z; ν, ℓ) ≤ 1` for `0 < ν`. -/
theorem maternKernel_le_one {E : Type*} [SeminormedAddCommGroup E] {ν : ℝ} (hν : 0 < ν) (ℓ : ℝ)
    (x z : E) : maternKernel ν ℓ x z ≤ 1 :=
  Real.maternProfile_le_one hν (‖x - z‖ / ℓ)

/-- The Gaussian (squared exponential / radial basis function) kernel
`k_Gaus(x, z; ℓ) = exp(-‖x - z‖^2 / (2 * ℓ^2))`. -/
def gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) : ℝ :=
  Real.exp (-‖x - z‖ ^ 2 / (2 * ℓ ^ 2))

/-- Unfolds `gaussianKernel` to its exponential formula. -/
theorem gaussianKernel_def {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    gaussianKernel ℓ x z = Real.exp (-‖x - z‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Diagonal evaluation `k_Gaus(x, x; ℓ) = 1`. -/
@[simp, grind =]
theorem gaussianKernel_self {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x : E) :
    gaussianKernel ℓ x x = 1 := by
  simp [gaussianKernel_def]

/-- Symmetry `k_Gaus(x, z; ℓ) = k_Gaus(z, x; ℓ)`. -/
theorem gaussianKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    gaussianKernel ℓ x z = gaussianKernel ℓ z x := by
  simp only [gaussianKernel_def, norm_sub_rev]

/-- Strict positivity of the Gaussian kernel. -/
theorem gaussianKernel_pos {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    0 < gaussianKernel ℓ x z :=
  Real.exp_pos _

/-- Nonnegativity of the Gaussian kernel. -/
theorem gaussianKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    0 ≤ gaussianKernel ℓ x z :=
  (gaussianKernel_pos ℓ x z).le

/-- Unit upper bound `k_Gaus(x, z; ℓ) ≤ 1`. -/
theorem gaussianKernel_le_one {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    gaussianKernel ℓ x z ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff, div_nonpos_iff]
  right
  exact ⟨by linarith [sq_nonneg ‖x - z‖], by positivity⟩

private lemma abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have haux : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb0
    have hdiff : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by
      linarith [Real.add_one_le_exp (a - b)]
    have h2 : 0 ≤ 1 - Real.exp (a - b) := by
      have hexp : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb0
    rw [hdiff]
    calc Real.exp b * (1 - Real.exp (a - b))
        ≤ 1 * (b - a) := mul_le_mul h3 h1 h2 zero_le_one
      _ = b - a := one_mul _
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (Real.exp u), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact haux u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact haux v u hvu hu

private lemma integral_sq_sub_half_mul_maternMixingDensity_Ioi {ν : ℝ} (hν : 2 < ν) :
    ∫ a in Ioi (0 : ℝ), (a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a =
      (ν + 2) / (4 * (ν - 1) * (ν - 2)) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 < ν := by linarith
  have hν2 : 0 < ν - 2 := by linarith
  have hν1' : 0 < ν - 1 := by linarith
  have hint2 := Real.integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν
  have hint1 := Real.integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν1
  have hint_sub : Integrable
      (fun a : ℝ ↦ a ^ (2 : ℝ) * Real.maternMixingDensity ν a -
        a ^ (1 : ℝ) * Real.maternMixingDensity ν a)
      (volume.restrict (Ioi 0)) :=
    hint2.sub hint1
  have hint0 : Integrable
      (fun a : ℝ ↦ (1 / 4 : ℝ) * Real.maternMixingDensity ν a)
      (volume.restrict (Ioi 0)) :=
    (Real.integrableOn_maternMixingDensity_Ioi ν).const_mul (1 / 4 : ℝ)
  have hcongr : ∫ a in Ioi (0 : ℝ), (a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a =
      ∫ a in Ioi (0 : ℝ), ((a ^ (2 : ℝ) * Real.maternMixingDensity ν a -
        a ^ (1 : ℝ) * Real.maternMixingDensity ν a) +
        (1 / 4 : ℝ) * Real.maternMixingDensity ν a) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
    rw [Real.rpow_two, Real.rpow_one]
    ring
  rw [hcongr, integral_add hint_sub hint0,
    integral_sub hint2 hint1, integral_const_mul,
    Real.integral_rpow_mul_maternMixingDensity_Ioi hν0 hν,
    Real.integral_rpow_mul_maternMixingDensity_Ioi hν0 hν1,
    Real.integral_maternMixingDensity_Ioi hν0]
  have hg1 : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Real.Gamma_add_one hν1'.ne']
  have hg2 : Real.Gamma (ν - 1) = (ν - 2) * Real.Gamma (ν - 2) := by
    conv_lhs => rw [show ν - 1 = (ν - 2) + 1 by ring, Real.Gamma_add_one hν2.ne']
  have hg2_ne : Real.Gamma (ν - 2) ≠ 0 := (Real.Gamma_pos_of_pos hν2).ne'
  rw [Real.rpow_two, Real.rpow_one, hg1, hg2]
  field_simp [hν1'.ne', hν2.ne', hg2_ne]
  ring

/-- As the smoothness parameter `ν → ∞`, the unit-scale Matérn profile `Real.maternProfile ν r`
converges to the Gaussian profile `exp(-r^2 / 2)`. -/
theorem tendsto_maternProfile_atTop (r : ℝ) :
    Tendsto (fun ν : ℝ ↦ Real.maternProfile ν r) atTop (𝓝 (Real.exp (-r ^ 2 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := δ / (r ^ 2 + 1)
  have hr1 : 0 < r ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hr1
  refine ⟨max 4 (1 / ε ^ 2 + 2), fun ν hν ↦ ?_⟩
  have hν4 : 4 ≤ ν := (le_max_left 4 _).trans hν
  have hνε : 1 / ε ^ 2 + 2 ≤ ν := (le_max_right 4 _).trans hν
  have hν2 : 2 < ν := by linarith
  have hν0 : 0 < ν := by linarith
  rw [Real.dist_eq, Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν0 r]
  have hconst : Real.exp (-r ^ 2 / 2) =
      ∫ a in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * Real.maternMixingDensity ν a := by
    rw [integral_const_mul, Real.integral_maternMixingDensity_Ioi hν0, mul_one]
  rw [hconst, ← integral_sub (Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν r)
    ((Real.integrableOn_maternMixingDensity_Ioi ν).const_mul (Real.exp (-r ^ 2 / 2)))]
  have hint_sq : IntegrableOn
      (fun a : ℝ ↦ (a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a) (Ioi 0) := by
    have h1 := Real.integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν2
    have h2 := Real.integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 (by linarith : 1 < ν)
    have h3 := (Real.integrableOn_maternMixingDensity_Ioi ν).const_mul (1 / 4 : ℝ)
    refine ((h1.sub h2).add h3).congr_fun (fun a (ha : 0 < a) ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [Real.rpow_two, Real.rpow_one]
    ring
  have hint_bound : IntegrableOn
      (fun a : ℝ ↦ r ^ 2 * ((1 / (2 * ε)) * ((a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a) +
        (ε / 2) * Real.maternMixingDensity ν a)) (Ioi 0) :=
    ((hint_sq.const_mul (1 / (2 * ε))).add
      ((Real.integrableOn_maternMixingDensity_Ioi ν).const_mul (ε / 2))).const_mul (r ^ 2)
  have hle_int : |∫ a in Ioi (0 : ℝ),
      (Real.exp (-a * r ^ 2) * Real.maternMixingDensity ν a -
        Real.exp (-r ^ 2 / 2) * Real.maternMixingDensity ν a)| ≤
      ∫ a in Ioi (0 : ℝ),
        r ^ 2 * ((1 / (2 * ε)) * ((a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a) +
          (ε / 2) * Real.maternMixingDensity ν a) := by
    refine (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on
        (((Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν r).sub
          ((Real.integrableOn_maternMixingDensity_Ioi ν).const_mul (Real.exp (-r ^ 2 / 2)))).abs)
        hint_bound measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (Real.maternMixingDensity_nonneg ν a)]
    have hexp_le : |Real.exp (-a * r ^ 2) - Real.exp (-r ^ 2 / 2)| ≤ r ^ 2 * |a - 1 / 2| := by
      have h1 := abs_exp_sub_exp_le_of_nonpos (u := -a * r ^ 2) (v := -r ^ 2 / 2)
        (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r])
      have h2 : |-a * r ^ 2 - (-r ^ 2 / 2)| = r ^ 2 * |a - 1 / 2| := by
        rw [show -a * r ^ 2 - (-r ^ 2 / 2) = -(r ^ 2 * (a - 1 / 2)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact h1.trans_eq h2
    have hamgm : |a - 1 / 2| ≤ (a - 1 / 2) ^ 2 / (2 * ε) + ε / 2 := by
      have hsq : 0 ≤ (|a - 1 / 2| - ε) ^ 2 := sq_nonneg _
      have hexp : (|a - 1 / 2| - ε) ^ 2 = (a - 1 / 2) ^ 2 - 2 * ε * |a - 1 / 2| + ε ^ 2 := by
        calc (|a - 1 / 2| - ε) ^ 2
            = |a - 1 / 2| ^ 2 - 2 * ε * |a - 1 / 2| + ε ^ 2 := by ring
          _ = (a - 1 / 2) ^ 2 - 2 * ε * |a - 1 / 2| + ε ^ 2 := by rw [sq_abs]
      have h2 : |a - 1 / 2| ≤ ((a - 1 / 2) ^ 2 + ε ^ 2) / (2 * ε) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : ((a - 1 / 2) ^ 2 + ε ^ 2) / (2 * ε) = (a - 1 / 2) ^ 2 / (2 * ε) + ε / 2 := by
        field_simp [hε.ne']
      linarith
    have hcomb : |Real.exp (-a * r ^ 2) - Real.exp (-r ^ 2 / 2)| ≤
        r ^ 2 * ((a - 1 / 2) ^ 2 / (2 * ε) + ε / 2) :=
      hexp_le.trans (mul_le_mul_of_nonneg_left hamgm (sq_nonneg r))
    calc |Real.exp (-a * r ^ 2) - Real.exp (-r ^ 2 / 2)| * Real.maternMixingDensity ν a
        ≤ (r ^ 2 * ((a - 1 / 2) ^ 2 / (2 * ε) + ε / 2)) * Real.maternMixingDensity ν a :=
          mul_le_mul_of_nonneg_right hcomb (Real.maternMixingDensity_nonneg ν a)
      _ = r ^ 2 * ((1 / (2 * ε)) * ((a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a) +
            (ε / 2) * Real.maternMixingDensity ν a) := by ring
  have hint_eval : (∫ a in Ioi (0 : ℝ),
      r ^ 2 * ((1 / (2 * ε)) * ((a - 1 / 2) ^ 2 * Real.maternMixingDensity ν a) +
        (ε / 2) * Real.maternMixingDensity ν a)) =
      r ^ 2 * ((1 / (2 * ε)) * ((ν + 2) / (4 * (ν - 1) * (ν - 2))) + ε / 2) := by
    rw [integral_const_mul, integral_add (hint_sq.const_mul _)
      ((Real.integrableOn_maternMixingDensity_Ioi ν).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sq_sub_half_mul_maternMixingDensity_Ioi hν2,
      Real.integral_maternMixingDensity_Ioi hν0, mul_one]
  rw [hint_eval] at hle_int
  have hfrac1 : (ν + 2) / (4 * (ν - 1) * (ν - 2)) ≤ 1 / (2 * (ν - 2)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  have hfrac2 : 1 / (2 * (ν - 2)) ≤ ε ^ 2 / 2 := by
    have h1 : 1 / ε ^ 2 ≤ ν - 2 := by linarith
    have h2 : 1 ≤ (ν - 2) * ε ^ 2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp h1
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have hterm1 : (1 / (2 * ε)) * ((ν + 2) / (4 * (ν - 1) * (ν - 2))) ≤ ε / 4 := by
    calc (1 / (2 * ε)) * ((ν + 2) / (4 * (ν - 1) * (ν - 2)))
        ≤ (1 / (2 * ε)) * (ε ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hfrac1.trans hfrac2) (by positivity)
      _ = ε / 4 := by field_simp [hε.ne']; ring
  have hlt : r ^ 2 * (ε / 4 + ε / 2) < δ := by
    have h1 : r ^ 2 * (ε / 4 + ε / 2) ≤ r ^ 2 * ε := by nlinarith [sq_nonneg r]
    have h2 : r ^ 2 * ε < (r ^ 2 + 1) * ε := by nlinarith
    have h3 : (r ^ 2 + 1) * ε = δ := mul_div_cancel₀ δ hr1.ne'
    linarith
  exact hle_int.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)).trans_lt hlt)

/-- **Matérn-to-Gaussian smoothness limit**: as `ν → ∞`, `maternKernel ν ℓ x z` converges to
`gaussianKernel ℓ x z` for every length-scale `0 < ℓ` and inputs `x, z : E`. -/
theorem tendsto_maternKernel_atTop_gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x z : E) :
    Tendsto (fun ν : ℝ ↦ maternKernel ν ℓ x z) atTop (𝓝 (gaussianKernel ℓ x z)) := by
  have heq : gaussianKernel ℓ x z = Real.exp (-(‖x - z‖ / ℓ) ^ 2 / 2) := by
    rw [gaussianKernel_def]
    congr 1
    field_simp [hℓ.ne']
  rw [heq]
  exact tendsto_maternProfile_atTop (‖x - z‖ / ℓ)

/-- The Laplace (exponential / Ornstein–Uhlenbeck) kernel
`k_Lap(x, z; ℓ) = exp(-‖x - z‖ / ℓ)` with linear length-scale denominator `ℓ`. -/
def laplaceKernel {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) : ℝ :=
  Real.exp (-‖x - z‖ / ℓ)

/-- Unfolds `laplaceKernel` to its exponential formula. -/
theorem laplaceKernel_def {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    laplaceKernel ℓ x z = Real.exp (-‖x - z‖ / ℓ) := by rfl

/-- Diagonal evaluation `k_Lap(x, x; ℓ) = 1`. -/
@[simp, grind =]
theorem laplaceKernel_self {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x : E) :
    laplaceKernel ℓ x x = 1 := by
  simp [laplaceKernel_def]

/-- Symmetry `k_Lap(x, z; ℓ) = k_Lap(z, x; ℓ)`. -/
theorem laplaceKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    laplaceKernel ℓ x z = laplaceKernel ℓ z x := by
  simp only [laplaceKernel_def, norm_sub_rev]

/-- Strict positivity of the Laplace kernel. -/
theorem laplaceKernel_pos {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    0 < laplaceKernel ℓ x z :=
  Real.exp_pos _

/-- Nonnegativity of the Laplace kernel. -/
theorem laplaceKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    0 ≤ laplaceKernel ℓ x z :=
  (laplaceKernel_pos ℓ x z).le

/-- Unit upper bound `k_Lap(x, z; ℓ) ≤ 1` for `0 < ℓ`. -/
theorem laplaceKernel_le_one {E : Type*} [SeminormedAddCommGroup E] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x z : E) : laplaceKernel ℓ x z ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff, div_nonpos_iff]
  right
  exact ⟨by linarith [norm_nonneg (x - z)], hℓ.le⟩

/-- The squared-length-scale Laplace expression `exp(-‖x - z‖ / ℓ^2)` as printed in Section 4.1. -/
def laplaceKernelSqScale {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) : ℝ :=
  Real.exp (-‖x - z‖ / ℓ ^ 2)

/-- Unfolds `laplaceKernelSqScale` to `exp(-‖x - z‖ / ℓ^2)`. -/
theorem laplaceKernelSqScale_def {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (x z : E) :
    laplaceKernelSqScale ℓ x z = Real.exp (-‖x - z‖ / ℓ ^ 2) := by rfl

/-- At smoothness `ν = 1 / 2`, the unit-scale Matérn profile simplifies to `exp(-|r|)`. -/
theorem maternProfile_one_half (r : ℝ) :
    Real.maternProfile (1 / 2) r = Real.exp (-|r|) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have habs : 0 < |r| := abs_pos.mpr hr
    rw [Real.maternProfile_of_ne_zero (1 / 2) hr,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      show (2 : ℝ) * (1 / 2) = 1 by ring, Real.sqrt_one, one_mul,
      Real.Gamma_one_half_eq, Real.besselK_one_half habs,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hcoeff : Real.sqrt 2 / Real.sqrt Real.pi * Real.sqrt |r| *
        Real.sqrt (Real.pi / (2 * |r|)) = 1 := by
      rw [div_mul_eq_mul_div, ← Real.sqrt_mul zero_le_two,
        div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * |r|),
        show 2 * |r| * (Real.pi / (2 * |r|)) = Real.pi by field_simp [habs.ne'],
        div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    calc Real.sqrt 2 / Real.sqrt Real.pi * Real.sqrt |r| *
          (Real.sqrt (Real.pi / (2 * |r|)) * Real.exp (-|r|))
        = (Real.sqrt 2 / Real.sqrt Real.pi * Real.sqrt |r| *
            Real.sqrt (Real.pi / (2 * |r|))) * Real.exp (-|r|) := by ring
      _ = Real.exp (-|r|) := by rw [hcoeff, one_mul]

/-- **Matérn $\nu = 1/2$ reduction to the Laplace kernel**: for `0 < ℓ` and all `x, z : E`,
`maternKernel (1 / 2) ℓ x z = laplaceKernel ℓ x z = exp(-‖x - z‖ / ℓ)`. -/
theorem maternKernel_one_half_eq_laplaceKernel {E : Type*} [SeminormedAddCommGroup E]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x z : E) :
    maternKernel (1 / 2) ℓ x z = laplaceKernel ℓ x z := by
  have hdiv : 0 ≤ ‖x - z‖ / ℓ := div_nonneg (norm_nonneg _) hℓ.le
  rw [maternKernel_def, maternProfile_one_half, abs_of_nonneg hdiv, laplaceKernel_def, neg_div]

/-- For distinct points `x ≠ z` and `0 < ℓ`, `laplaceKernel ℓ x z` and
`laplaceKernelSqScale ℓ x z` coincide if and only if `ℓ = 1`. -/
theorem laplaceKernel_eq_laplaceKernelSqScale_iff {E : Type*} [NormedAddCommGroup E]
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x z : E} (hxz : x ≠ z) :
    laplaceKernel ℓ x z = laplaceKernelSqScale ℓ x z ↔ ℓ = 1 := by
  have hnorm : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
  rw [laplaceKernel_def, laplaceKernelSqScale_def, Real.exp_eq_exp]
  constructor
  · intro h
    have h1 : (-‖x - z‖ / ℓ) * ℓ ^ 2 = (-‖x - z‖ / ℓ ^ 2) * ℓ ^ 2 := congrArg (· * ℓ ^ 2) h
    have h2 : -‖x - z‖ * ℓ = -‖x - z‖ * 1 := by
      calc -‖x - z‖ * ℓ = (-‖x - z‖ / ℓ) * ℓ ^ 2 := by field_simp [hℓ.ne']
        _ = (-‖x - z‖ / ℓ ^ 2) * ℓ ^ 2 := h1
        _ = -‖x - z‖ * 1 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hℓ.ne'), mul_one]
    exact mul_left_cancel₀ (neg_ne_zero.mpr hnorm.ne') h2
  · rintro rfl
    norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` showing that for `ℓ = 2 > 0` and distinct inputs,
`maternKernel (1 / 2) ℓ x z` equals `laplaceKernel ℓ x z = exp(-‖x - z‖ / ℓ)` rather than
`laplaceKernelSqScale ℓ x z = exp(-‖x - z‖ / ℓ^2)`. -/
theorem exists_maternKernel_one_half_ne_laplaceKernelSqScale :
    ∃ (x z : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ),
      0 < ℓ ∧ x ≠ z ∧ maternKernel (1 / 2) ℓ x z ≠ laplaceKernelSqScale ℓ x z := by
  refine ⟨WithLp.toLp 2 ![1, 0], 0, 2, two_pos, ?_, ?_⟩
  · intro h
    have h0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
        (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0
  · rw [maternKernel_one_half_eq_laplaceKernel two_pos]
    intro h
    have h1 := (laplaceKernel_eq_laplaceKernelSqScale_iff two_pos (by
      intro h0
      have h0' : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
          (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := congrFun (congrArg WithLp.ofLp h0) 0
      norm_num at h0')).mp h
    norm_num at h1

/-! ### Section 4.2: Finite and Infinite Neural Tangent Kernels -/

/-- The unit sphere `𝕊^{d-1} = {x ∈ ℝ^d : ‖x‖ = 1}` in `EuclideanSpace ℝ (Fin d)`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖x‖ = 1}

/-- Unfolds `unitSphere`. -/
theorem unitSphere_def (d : ℕ) :
    unitSphere d = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = 1} := by rfl

/-- Membership in `unitSphere d` is equivalent to having unit Euclidean norm. -/
@[simp, grind =]
theorem mem_unitSphere_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitSphere d ↔ ‖x‖ = 1 :=
  Iff.rfl

/-- `unitSphere d` coincides with the metric unit sphere `Metric.sphere 0 1`. -/
theorem unitSphere_eq_sphere (d : ℕ) :
    unitSphere d = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  simp [unitSphere_def]

/-- The scalar-output finite Neural Tangent Kernel
`k_NTK(x, z; θ) = ∑_{p ∈ P} ∂_{θ_p} f(x; θ) * ∂_{θ_p} f(z; θ)`. -/
def finiteNTK {X P : Type*} [Fintype P] (df : P → X → ℝ) (x z : X) : ℝ :=
  ∑ p : P, df p x * df p z

/-- Unfolds `finiteNTK`. -/
theorem finiteNTK_def {X P : Type*} [Fintype P] (df : P → X → ℝ) (x z : X) :
    finiteNTK df x z = ∑ p : P, df p x * df p z := by rfl

/-- Symmetry of the finite Neural Tangent Kernel. -/
theorem finiteNTK_symm {X P : Type*} [Fintype P] (df : P → X → ℝ) (x z : X) :
    finiteNTK df x z = finiteNTK df z x := by
  simp only [finiteNTK_def, mul_comm]

/-- Diagonal nonnegativity `0 ≤ k_NTK(x, x; θ)` of the finite Neural Tangent Kernel. -/
theorem finiteNTK_self_nonneg {X P : Type*} [Fintype P] (df : P → X → ℝ) (x : X) :
    0 ≤ finiteNTK df x x :=
  Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (df p x)

/-- On any input type `X`, the Gram matrix of `finiteNTK df` is positive semidefinite. -/
theorem posSemidef_finiteNTK {X P : Type*} [Fintype P] (df : P → X → ℝ) :
    Matrix.PosSemidef (Matrix.of (finiteNTK df)) := by
  have heq : Matrix.of (finiteNTK df) = ∑ p : P, Matrix.of (fun x z ↦ df p x * df p z) := by
    ext x z
    simp [finiteNTK_def, Matrix.sum_apply]
  rw [heq]
  refine Matrix.posSemidef_sum Finset.univ fun p _ ↦ ⟨?_, fun v ↦ ?_⟩
  · ext x z
    simp [mul_comm]
  · have hsq : (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * (Matrix.of (fun x z ↦ df p x * df p z) i j) * xj) =
        (v.sum fun i xi ↦ xi * df p i) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact sq_nonneg _

/-- Tensor-product matrix form of the finite Neural Tangent Kernel for multi-output networks:
`k_NTK(x, z; θ)_{i, j} = ∑_{p ∈ P} ∂_{θ_p} f_i(x; θ) * ∂_{θ_p} f_j(z; θ)`. -/
def finiteNTKMatrix {X P Q : Type*} [Fintype P] (df : P → X → Q → ℝ) (x z : X) :
    Matrix Q Q ℝ :=
  ∑ p : P, Matrix.of fun i j ↦ df p x i * df p z j

/-- Unfolds `finiteNTKMatrix`. -/
theorem finiteNTKMatrix_def {X P Q : Type*} [Fintype P] (df : P → X → Q → ℝ) (x z : X) :
    finiteNTKMatrix df x z = ∑ p : P, Matrix.of fun i j ↦ df p x i * df p z j := by rfl

/-- Entrywise evaluation of `finiteNTKMatrix`. -/
@[simp, grind =]
theorem finiteNTKMatrix_apply {X P Q : Type*} [Fintype P] (df : P → X → Q → ℝ)
    (x z : X) (i j : Q) :
    finiteNTKMatrix df x z i j = ∑ p : P, df p x i * df p z j := by
  simp [finiteNTKMatrix_def, Matrix.sum_apply]

/-- Transpose symmetry `(finiteNTKMatrix df x z)ᵀ = finiteNTKMatrix df z x`. -/
theorem finiteNTKMatrix_transpose {X P Q : Type*} [Fintype P] (df : P → X → Q → ℝ) (x z : X) :
    (finiteNTKMatrix df x z)ᵀ = finiteNTKMatrix df z x := by
  ext i j
  simp [mul_comm]

/-- Cho–Saul arc-cosine kernel function of degree `0`:
`κ_0(u) = (π - arccos u) / π`. -/
def arcCosine0 (u : ℝ) : ℝ :=
  (Real.pi - Real.arccos u) / Real.pi

/-- Unfolds `arcCosine0`. -/
theorem arcCosine0_def (u : ℝ) :
    arcCosine0 u = (Real.pi - Real.arccos u) / Real.pi := by rfl

/-- Cho–Saul arc-cosine kernel function of degree `1`:
`κ_1(u) = (u * (π - arccos u) + √(1 - u^2)) / π`. -/
def arcCosine1 (u : ℝ) : ℝ :=
  (u * (Real.pi - Real.arccos u) + Real.sqrt (1 - u ^ 2)) / Real.pi

/-- Unfolds `arcCosine1`. -/
theorem arcCosine1_def (u : ℝ) :
    arcCosine1 u = (u * (Real.pi - Real.arccos u) + Real.sqrt (1 - u ^ 2)) / Real.pi := by rfl

@[simp, grind =]
theorem arcCosine0_one : arcCosine0 1 = 1 := by
  rw [arcCosine0_def, Real.arccos_one, sub_zero, div_self Real.pi_ne_zero]

@[simp, grind =]
theorem arcCosine1_one : arcCosine1 1 = 1 := by
  rw [arcCosine1_def, Real.arccos_one]
  simp [Real.pi_ne_zero]

@[simp, grind =]
theorem arcCosine0_zero : arcCosine0 0 = 1 / 2 := by
  rw [arcCosine0_def, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]
  ring

@[simp, grind =]
theorem arcCosine1_zero : arcCosine1 0 = 1 / Real.pi := by
  rw [arcCosine1_def]
  simp

@[simp, grind =]
theorem arcCosine0_neg_one : arcCosine0 (-1) = 0 := by
  rw [arcCosine0_def, Real.arccos_neg_one, sub_self, zero_div]

@[simp, grind =]
theorem arcCosine1_neg_one : arcCosine1 (-1) = 0 := by
  rw [arcCosine1_def, Real.arccos_neg_one]
  simp

/-- Nonnegativity `0 ≤ κ_0(u)` for all `u : ℝ`. -/
theorem arcCosine0_nonneg (u : ℝ) : 0 ≤ arcCosine0 u := by
  rw [arcCosine0_def]
  exact div_nonneg (sub_nonneg.mpr (Real.arccos_le_pi u)) Real.pi_pos.le

/-- Unit upper bound `κ_0(u) ≤ 1` for all `u : ℝ`. -/
theorem arcCosine0_le_one (u : ℝ) : arcCosine0 u ≤ 1 := by
  rw [arcCosine0_def, div_le_one Real.pi_pos]
  linarith [Real.arccos_nonneg u]

/-- On `(-1, 1)`, the derivative of `arcCosine1` is `arcCosine0` (`κ_1'(u) = κ_0(u)`). -/
theorem hasDerivAt_arcCosine1 {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt arcCosine1 (arcCosine0 u) u := by
  have h1 : 0 < 1 - u ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hd_sub : HasDerivAt (fun x : ℝ ↦ Real.pi - Real.arccos x)
      (1 / Real.sqrt (1 - u ^ 2)) u := by
    simpa using (Real.hasDerivAt_arccos hu1.ne' hu2.ne).const_sub Real.pi
  have hd_mul : HasDerivAt (fun x : ℝ ↦ x * (Real.pi - Real.arccos x))
      (1 * (Real.pi - Real.arccos u) + u * (1 / Real.sqrt (1 - u ^ 2))) u :=
    (hasDerivAt_id u).mul hd_sub
  have hd_sq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
    simpa [show -(2 * u ^ (2 - 1)) = -2 * u by ring] using (hasDerivAt_pow 2 u).const_sub 1
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    HasDerivAt.sqrt hd_sq h1.ne'
  refine ((hd_mul.add hd_sqrt).div_const Real.pi).congr_deriv ?_
  rw [arcCosine0_def]
  field_simp [hsqrt_ne, Real.pi_ne_zero]
  ring

/-- `arcCosine1` is monotone nondecreasing on `[-1, 1]`. -/
theorem monotoneOn_arcCosine1 : MonotoneOn arcCosine1 (Icc (-1) 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1)
    (by unfold arcCosine1; fun_prop) (f' := arcCosine0) ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_arcCosine1 hu.1 hu.2).hasDerivWithinAt
  · intro u _
    exact arcCosine0_nonneg u

/-- Nonnegativity `0 ≤ κ_1(u)` for `u ∈ [-1, 1]`. -/
theorem arcCosine1_nonneg {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) : 0 ≤ arcCosine1 u := by
  rw [← arcCosine1_neg_one]
  exact monotoneOn_arcCosine1 (left_mem_Icc.mpr (by norm_num)) ⟨hu1, hu2⟩ hu1

/-- Unit upper bound `κ_1(u) ≤ 1` for `u ∈ [-1, 1]`. -/
theorem arcCosine1_le_one {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) : arcCosine1 u ≤ 1 := by
  rw [← arcCosine1_one]
  exact monotoneOn_arcCosine1 ⟨hu1, hu2⟩ (right_mem_Icc.mpr (by norm_num)) hu2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive pre-activation covariance `Σ^{(h)}(x, z)` for a ReLU network with scale `c_σ = 2`:
`Σ^{(0)}(x, z) = ⟪x, z⟫` and
`Σ^{(h+1)}(x, z) = κ_1(Σ^{(h)}(x, z) / √(Σ^{(h)}(x, x) * Σ^{(h)}(z, z))) *
  √(Σ^{(h)}(x, x) * Σ^{(h)}(z, z))`. -/
def ntkSigma : ℕ → E → E → ℝ
  | 0, x, z => ⟪x, z⟫_ℝ
  | h + 1, x, z =>
      arcCosine1 (ntkSigma h x z / Real.sqrt (ntkSigma h x x * ntkSigma h z z)) *
        Real.sqrt (ntkSigma h x x * ntkSigma h z z)

@[simp, grind =]
theorem ntkSigma_zero (x z : E) : ntkSigma 0 x z = ⟪x, z⟫_ℝ := by rfl

/-- Cosine normalization `λ^{(h)}(x, z) = Σ^{(h)}(x, z) / √(Σ^{(h)}(x, x) * Σ^{(h)}(z, z))`. -/
def ntkCosNorm (h : ℕ) (x z : E) : ℝ :=
  ntkSigma h x z / Real.sqrt (ntkSigma h x x * ntkSigma h z z)

/-- Unfolds `ntkCosNorm`. -/
theorem ntkCosNorm_def (h : ℕ) (x z : E) :
    ntkCosNorm h x z = ntkSigma h x z / Real.sqrt (ntkSigma h x x * ntkSigma h z z) := by rfl

@[simp, grind =]
theorem ntkSigma_succ (h : ℕ) (x z : E) :
    ntkSigma (h + 1) x z =
      arcCosine1 (ntkCosNorm h x z) * Real.sqrt (ntkSigma h x x * ntkSigma h z z) := by rfl

/-- Derivative covariance factor `Σ̇^{(h)}(x, z) = κ_0(λ^{(h-1)}(x, z))` for layer `h ≥ 1`. -/
def ntkDotSigma (h : ℕ) (x z : E) : ℝ :=
  arcCosine0 (ntkCosNorm (h - 1) x z)

/-- Unfolds `ntkDotSigma`. -/
theorem ntkDotSigma_def (h : ℕ) (x z : E) :
    ntkDotSigma h x z = arcCosine0 (ntkCosNorm (h - 1) x z) := by rfl

@[simp, grind =]
theorem ntkDotSigma_succ (h : ℕ) (x z : E) :
    ntkDotSigma (h + 1) x z = arcCosine0 (ntkCosNorm h x z) := by rfl

/-- Recursive Neural Tangent Kernel component `Θ^{(h)}(x, z)` with bias parameter `β`:
`Θ^{(0)}(x, z) = Σ^{(0)}(x, z) + β^2` and
`Θ^{(h+1)}(x, z) = Θ^{(h)}(x, z) * κ_0(λ^{(h)}(x, z)) + Σ^{(h+1)}(x, z) + β^2`. -/
def ntkTheta (β : ℝ) : ℕ → E → E → ℝ
  | 0, x, z => ntkSigma 0 x z + β ^ 2
  | h + 1, x, z => ntkTheta β h x z * arcCosine0 (ntkCosNorm h x z) + ntkSigma (h + 1) x z + β ^ 2

@[simp, grind =]
theorem ntkTheta_zero (β : ℝ) (x z : E) :
    ntkTheta β 0 x z = ntkSigma 0 x z + β ^ 2 := by rfl

@[simp, grind =]
theorem ntkTheta_succ (β : ℝ) (h : ℕ) (x z : E) :
    ntkTheta β (h + 1) x z =
      ntkTheta β h x z * arcCosine0 (ntkCosNorm h x z) + ntkSigma (h + 1) x z + β ^ 2 := by rfl

/-- The deterministic infinite-width Neural Tangent Kernel
`k_NTK(x, z; L + 1, β) := Θ^{(L)}(x, z)` for a network of depth `D = L + 1` and bias `β`. -/
def infiniteNTK (L : ℕ) (β : ℝ) (x z : E) : ℝ :=
  ntkTheta β L x z

/-- Unfolds `infiniteNTK` to `ntkTheta`. -/
theorem infiniteNTK_def (L : ℕ) (β : ℝ) (x z : E) :
    infiniteNTK L β x z = ntkTheta β L x z := by rfl

/-- The normalized infinite-width Neural Tangent Kernel
`k̈_NTK(x, z; L + 1, β) = (1 / ((L + 1) * (β^2 + 1))) * Θ^{(L)}(x, z)`. -/
def normalizedNTK (L : ℕ) (β : ℝ) (x z : E) : ℝ :=
  (1 / (((L : ℝ) + 1) * (β ^ 2 + 1))) * infiniteNTK L β x z

/-- Unfolds `normalizedNTK`. -/
theorem normalizedNTK_def (L : ℕ) (β : ℝ) (x z : E) :
    normalizedNTK L β x z = (1 / (((L : ℝ) + 1) * (β ^ 2 + 1))) * infiniteNTK L β x z := by rfl

/-- Symmetry of `ntkSigma h`. -/
theorem ntkSigma_symm (h : ℕ) (x z : E) : ntkSigma h x z = ntkSigma h z x := by
  induction h with
  | zero => exact real_inner_comm z x
  | succ h ih =>
    simp only [ntkSigma_succ, ntkCosNorm_def, ih, mul_comm (ntkSigma h x x)]

/-- Symmetry of `ntkCosNorm h`. -/
theorem ntkCosNorm_symm (h : ℕ) (x z : E) : ntkCosNorm h x z = ntkCosNorm h z x := by
  simp only [ntkCosNorm_def, ntkSigma_symm h x z, mul_comm (ntkSigma h x x)]

/-- Symmetry of `ntkDotSigma h`. -/
theorem ntkDotSigma_symm (h : ℕ) (x z : E) : ntkDotSigma h x z = ntkDotSigma h z x := by
  simp only [ntkDotSigma_def, ntkCosNorm_symm]

/-- Symmetry of `ntkTheta β h`. -/
theorem ntkTheta_symm (β : ℝ) (h : ℕ) (x z : E) : ntkTheta β h x z = ntkTheta β h z x := by
  induction h with
  | zero => simp [ntkSigma_symm 0 x z]
  | succ h ih =>
    rw [ntkTheta_succ, ntkTheta_succ, ih, ntkCosNorm_symm h x z, ntkSigma_symm (h + 1) x z]

/-- Symmetry of `infiniteNTK L β`. -/
theorem infiniteNTK_symm (L : ℕ) (β : ℝ) (x z : E) :
    infiniteNTK L β x z = infiniteNTK L β z x :=
  ntkTheta_symm β L x z

/-- Symmetry of `normalizedNTK L β`. -/
theorem normalizedNTK_symm (L : ℕ) (β : ℝ) (x z : E) :
    normalizedNTK L β x z = normalizedNTK L β z x := by
  simp only [normalizedNTK_def, infiniteNTK_symm]

/-- Exact diagonal norm invariance `Σ^{(h)}(x, x) = ‖x‖^2` at every layer `h : ℕ` and input
`x : E`. -/
@[simp, grind =]
theorem ntkSigma_self (h : ℕ) (x : E) : ntkSigma h x x = ‖x‖ ^ 2 := by
  induction h with
  | zero => exact real_inner_self_eq_norm_sq x
  | succ h ih =>
    have hsqrt : Real.sqrt (‖x‖ ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [← sq, Real.sqrt_sq (sq_nonneg ‖x‖)]
    rw [ntkSigma_succ, ntkCosNorm_def, ih, hsqrt]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      rw [div_self hnorm, arcCosine1_one, one_mul]

/-- Simplifies `ntkCosNorm h x z` using `ntkSigma_self`:
`λ^{(h)}(x, z) = Σ^{(h)}(x, z) / (‖x‖ * ‖z‖)`. -/
theorem ntkCosNorm_eq_div_norm_mul_norm (h : ℕ) (x z : E) :
    ntkCosNorm h x z = ntkSigma h x z / (‖x‖ * ‖z‖) := by
  rw [ntkCosNorm_def, ntkSigma_self, ntkSigma_self,
    Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg z)]

/-- Cauchy–Schwarz and arc-cosine propagation bound `|λ^{(h)}(x, z)| ≤ 1` for all `h : ℕ` and
`x, z : E`. -/
theorem abs_ntkCosNorm_le_one (h : ℕ) (x z : E) : |ntkCosNorm h x z| ≤ 1 := by
  induction h with
  | zero =>
    rw [ntkCosNorm_eq_div_norm_mul_norm, ntkSigma_zero]
    rcases eq_or_ne (‖x‖ * ‖z‖) 0 with h0 | h0
    · rw [h0, div_zero, abs_zero]
      exact zero_le_one
    · have hpos : 0 < ‖x‖ * ‖z‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg z)) (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_real_inner_le_norm x z
  | succ h ih =>
    rw [ntkCosNorm_eq_div_norm_mul_norm, ntkSigma_succ, ntkSigma_self, ntkSigma_self,
      Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg z)]
    rcases eq_or_ne (‖x‖ * ‖z‖) 0 with h0 | h0
    · rw [h0, mul_zero, div_zero, abs_zero]
      exact zero_le_one
    · rw [mul_div_cancel_right₀ _ h0]
      have h1 := (abs_le.mp ih).1
      have h2 := (abs_le.mp ih).2
      rw [abs_of_nonneg (arcCosine1_nonneg h1 h2)]
      exact arcCosine1_le_one h1 h2

/-- For every nonzero input `x ≠ 0`, `ntkCosNorm h x x = 1`. -/
theorem ntkCosNorm_self_of_ne_zero (h : ℕ) {x : E} (hx : x ≠ 0) :
    ntkCosNorm h x x = 1 := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [ntkCosNorm_eq_div_norm_mul_norm, ntkSigma_self, sq, div_self (mul_ne_zero hnorm hnorm)]

/-- For every nonzero input `x ≠ 0`, `Θ^{(L)}(x, x) = (L + 1) * (‖x‖^2 + β^2)`. -/
theorem ntkTheta_self_of_ne_zero (β : ℝ) (L : ℕ) {x : E} (hx : x ≠ 0) :
    ntkTheta β L x x = ((L : ℝ) + 1) * (‖x‖ ^ 2 + β ^ 2) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [ntkTheta_succ, ih, ntkCosNorm_self_of_ne_zero L hx, arcCosine0_one,
      ntkSigma_self (L + 1) x]
    push_cast
    ring

/-- For every nonzero input `x ≠ 0`,
`k̈_NTK(x, x; L + 1, β) = (‖x‖^2 + β^2) / (β^2 + 1)`. -/
theorem normalizedNTK_self_of_ne_zero (L : ℕ) (β : ℝ) {x : E} (hx : x ≠ 0) :
    normalizedNTK L β x x = (‖x‖ ^ 2 + β ^ 2) / (β ^ 2 + 1) := by
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  have hβ : β ^ 2 + 1 ≠ 0 := by positivity
  rw [normalizedNTK_def, infiniteNTK_def, ntkTheta_self_of_ne_zero β L hx]
  field_simp [hL, hβ]

/-- On the unit sphere `unitSphere d`, the normalized NTK has unit diagonal:
`k̈_NTK(x, x; L + 1, β) = 1`. -/
theorem normalizedNTK_self_of_mem_unitSphere {d : ℕ} (L : ℕ) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSphere d) :
    normalizedNTK L β x x = 1 := by
  have hnorm : ‖x‖ = 1 := mem_unitSphere_iff.mp hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [normalizedNTK_self_of_ne_zero L β hx0, hnorm, one_pow, add_comm (1 : ℝ),
    div_self (by positivity)]

private lemma ntkTheta_zero_self_le (β : ℝ) (L : ℕ) :
    ntkTheta β L (0 : E) (0 : E) ≤ ((L : ℝ) + 1) * β ^ 2 := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [ntkTheta_succ, ntkCosNorm_eq_div_norm_mul_norm, norm_zero, mul_zero, div_zero,
      arcCosine0_zero, ntkSigma_self, norm_zero]
    push_cast
    nlinarith [sq_nonneg β]

/-- Sharp characterization of unit diagonal for the normalized NTK:
`k̈_NTK(x, x; L + 1, β) = 1` holds if and only if `‖x‖ = 1`. -/
theorem normalizedNTK_self_eq_one_iff (L : ℕ) (β : ℝ) (x : E) :
    normalizedNTK L β x x = 1 ↔ ‖x‖ = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, zero_ne_one, iff_false]
    have hL : 0 < (L : ℝ) + 1 := by positivity
    have hβ : 0 < β ^ 2 + 1 := by positivity
    have hlt : ntkTheta β L (0 : E) (0 : E) < ((L : ℝ) + 1) * (β ^ 2 + 1) :=
      (ntkTheta_zero_self_le β L).trans_lt (by nlinarith)
    rw [normalizedNTK_def, infiniteNTK_def, one_div_mul_eq_div]
    exact ((div_lt_one (mul_pos hL hβ)).mpr hlt).ne
  · rw [normalizedNTK_self_of_ne_zero L β hx, div_eq_one_iff_eq (by positivity)]
    constructor
    · intro h
      have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
    · intro h
      rw [h]
      ring

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` showing that for `x = ![2, 0]` (`‖x‖ = 2 ≠ 1`),
`k̈_NTK(x, x; L + 1, β) = (4 + β^2) / (β^2 + 1) ≠ 1`. -/
theorem exists_normalizedNTK_self_ne_one (L : ℕ) (β : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧ normalizedNTK L β x x ≠ 1 := by
  refine ⟨WithLp.toLp 2 ![2, 0], ?_, ?_⟩
  · intro h
    have h0 : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
        (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0
  · rw [ne_eq, normalizedNTK_self_eq_one_iff]
    have hnorm : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    rw [hnorm]
    norm_num

/-! ### Appendix A: Neural Tangent Kernel Gradient with respect to $\beta$ -/

/-- The bias coefficient of `Θ^{(L)}(x, z)`:
`ntkDotSigmaCoeff L x z = ∑_{i=0}^L ∏_{j=i}^{L-1} κ_0(λ^{(j)}(x, z)) =
  1 + ∑_{i=1}^L ∏_{j=i}^L Σ̇^{(j)}(x, z)`. -/
def ntkDotSigmaCoeff (L : ℕ) (x z : E) : ℝ :=
  ∑ i ∈ Finset.range (L + 1), ∏ j ∈ Finset.Ico i L, arcCosine0 (ntkCosNorm j x z)

/-- Unfolds `ntkDotSigmaCoeff`. -/
theorem ntkDotSigmaCoeff_def (L : ℕ) (x z : E) :
    ntkDotSigmaCoeff L x z =
      ∑ i ∈ Finset.range (L + 1), ∏ j ∈ Finset.Ico i L, arcCosine0 (ntkCosNorm j x z) := by rfl

@[simp, grind =]
theorem ntkDotSigmaCoeff_zero (x z : E) : ntkDotSigmaCoeff 0 x z = 1 := by
  simp [ntkDotSigmaCoeff_def]

@[simp, grind =]
theorem ntkDotSigmaCoeff_succ (L : ℕ) (x z : E) :
    ntkDotSigmaCoeff (L + 1) x z =
      ntkDotSigmaCoeff L x z * arcCosine0 (ntkCosNorm L x z) + 1 := by
  rw [ntkDotSigmaCoeff_def, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
    ntkDotSigmaCoeff_def, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _

@[grind =]
theorem ntkDotSigmaCoeff_one (x z : E) :
    ntkDotSigmaCoeff 1 x z = arcCosine0 (ntkCosNorm 0 x z) + 1 := by
  rw [ntkDotSigmaCoeff_succ 0, ntkDotSigmaCoeff_zero, one_mul]

/-- Exact affine-in-`β^2` decomposition of `Θ^{(L)}`:
`Θ^{(L)}(x, z; β) = Θ^{(L)}(x, z; 0) + β^2 * ntkDotSigmaCoeff L x z`. -/
theorem ntkTheta_eq_add_mul_ntkDotSigmaCoeff (β : ℝ) (L : ℕ) (x z : E) :
    ntkTheta β L x z = ntkTheta 0 L x z + β ^ 2 * ntkDotSigmaCoeff L x z := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [ntkTheta_succ, ntkTheta_succ 0, ih, ntkDotSigmaCoeff_succ]
    ring

/-- **Unconditional derivative of $\Theta^{(L)}$ with respect to $\beta$**:
`∂_β Θ^{(L)}(x, z; β) = 2 * β * ntkDotSigmaCoeff L x z`. -/
theorem hasDerivAt_ntkTheta_beta (L : ℕ) (x z : E) (β : ℝ) :
    HasDerivAt (fun b ↦ ntkTheta b L x z) (2 * β * ntkDotSigmaCoeff L x z) β := by
  have heq : (fun b ↦ ntkTheta b L x z) =
      fun b ↦ ntkTheta 0 L x z + b ^ 2 * ntkDotSigmaCoeff L x z :=
    funext fun b ↦ ntkTheta_eq_add_mul_ntkDotSigmaCoeff b L x z
  rw [heq]
  refine (((hasDerivAt_pow 2 β).mul_const (ntkDotSigmaCoeff L x z)).const_add
    (ntkTheta 0 L x z)).congr_deriv ?_
  ring

/-- Explicit `deriv` formula for `b ↦ ntkTheta b L x z`. -/
theorem deriv_ntkTheta_beta (L : ℕ) (x z : E) (β : ℝ) :
    deriv (fun b ↦ ntkTheta b L x z) β = 2 * β * ntkDotSigmaCoeff L x z :=
  (hasDerivAt_ntkTheta_beta L x z β).deriv

/-- When every factor `κ_0(λ^{(j)}(x, z))` for `0 ≤ j < L` is nonzero, `ntkDotSigmaCoeff L x z`
factors into `(∏_{i=0}^{L-1} κ_0(λ^{(i)})) * (1 + ∑_{i=0}^{L-1} (∏_{j=0}^i κ_0(λ^{(j)}))⁻¹)`. -/
theorem ntkDotSigmaCoeff_eq_prod_mul_one_add_sum_inv (L : ℕ) (x z : E)
    (h : ∀ j ∈ Finset.range L, arcCosine0 (ntkCosNorm j x z) ≠ 0) :
    ntkDotSigmaCoeff L x z =
      (∏ i ∈ Finset.range L, arcCosine0 (ntkCosNorm i x z)) *
        (1 + ∑ i ∈ Finset.range L,
          (∏ j ∈ Finset.range (i + 1), arcCosine0 (ntkCosNorm j x z))⁻¹) := by
  rw [ntkDotSigmaCoeff_def, Finset.sum_range_succ', Nat.Ico_zero_eq_range, mul_add, mul_one,
    add_comm (∏ i ∈ Finset.range L, arcCosine0 (ntkCosNorm i x z)), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hsplit := Finset.prod_range_mul_prod_Ico
    (fun j ↦ arcCosine0 (ntkCosNorm j x z)) hiL
  have hne : (∏ j ∈ Finset.range (i + 1), arcCosine0 (ntkCosNorm j x z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      h j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hiL))
  rw [← hsplit, mul_comm (∏ j ∈ Finset.range (i + 1), _), mul_inv_cancel_right₀ hne]

/-- **Factored derivative of $\Theta^{(L)}$ with respect to $\beta$**: whenever
`κ_0(λ^{(j)}(x, z)) ≠ 0` for all `j < L`,
`∂_β Θ^{(L)} = 2 * β * (∏_{i=1}^L Σ̇^{(i)}) * (1 + ∑_{i=1}^L (∏_{j=1}^i Σ̇^{(j)})⁻¹)`. -/
theorem hasDerivAt_ntkTheta_beta_factored (L : ℕ) (x z : E) (β : ℝ)
    (h : ∀ j ∈ Finset.range L, arcCosine0 (ntkCosNorm j x z) ≠ 0) :
    HasDerivAt (fun b ↦ ntkTheta b L x z)
      (2 * β * (∏ i ∈ Finset.range L, arcCosine0 (ntkCosNorm i x z)) *
        (1 + ∑ i ∈ Finset.range L,
          (∏ j ∈ Finset.range (i + 1), arcCosine0 (ntkCosNorm j x z))⁻¹)) β := by
  refine (hasDerivAt_ntkTheta_beta L x z β).congr_deriv ?_
  rw [ntkDotSigmaCoeff_eq_prod_mul_one_add_sum_inv L x z h]
  ring

/-- Concrete witness on `unitSphere 2` (`x = ![1, 0]`, `z = ![0, 1]`, `L = 1`, `β = 1 > 0`)
showing that `∂_β Θ^{(1)}(x, z; 1) = 3`, whereas replacing the leading factor `∏_{i=1}^1 Σ̇^{(i)}`
by `∏_{i=1}^1 Σ^{(i)}` in the printed display gives `6 / π ≠ 3`. -/
theorem exists_deriv_ntkTheta_ne_printed_sigma_prod :
    ∃ (x z : EuclideanSpace ℝ (Fin 2)),
      x ∈ unitSphere 2 ∧ z ∈ unitSphere 2 ∧
      deriv (fun b ↦ ntkTheta b 1 x z) 1 = 3 ∧
      deriv (fun b ↦ ntkTheta b 1 x z) 1 ≠
        2 * (1 : ℝ) * (∏ i ∈ Finset.range 1, ntkSigma (i + 1) x z) *
          (1 + ∑ i ∈ Finset.range 1,
            (∏ j ∈ Finset.range (i + 1), arcCosine0 (ntkCosNorm j x z))⁻¹) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hz : ‖z‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [z, Fin.sum_univ_two]
  have hxz : ⟪x, z⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, x, z, Fin.sum_univ_two]
  have hcos0 : ntkCosNorm 0 x z = 0 := by
    rw [ntkCosNorm_eq_div_norm_mul_norm, ntkSigma_zero, hxz, zero_div]
  have hsig1 : ntkSigma 1 x z = 1 / Real.pi := by
    rw [ntkSigma_succ, hcos0, arcCosine1_zero, ntkSigma_self, ntkSigma_self, hx, hz]
    norm_num
  have hderiv : deriv (fun b ↦ ntkTheta b 1 x z) 1 = 3 := by
    rw [deriv_ntkTheta_beta, ntkDotSigmaCoeff_one, hcos0, arcCosine0_zero]
    norm_num
  refine ⟨x, z, hx, hz, hderiv, ?_⟩
  rw [hderiv, Finset.prod_range_one, Finset.sum_range_one, Finset.prod_range_one,
    hsig1, hcos0, arcCosine0_zero]
  intro h
  have hpi : Real.pi = 2 := by
    field_simp [Real.pi_ne_zero] at h
    linarith
  have hsin := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hsin
  linarith

/-- **Partial derivative of the normalized NTK with respect to $\beta$**:
`∂_β k̈_NTK(x, z; L + 1, β) = (1 / ((L + 1) * (β^2 + 1))) *
  (∂_β Θ^{(L)}(x, z; β) - (2 * β / (β^2 + 1)) * Θ^{(L)}(x, z; β))`. -/
theorem hasDerivAt_normalizedNTK_beta (L : ℕ) (x z : E) (β : ℝ) :
    HasDerivAt (fun b ↦ normalizedNTK L b x z)
      ((1 / (((L : ℝ) + 1) * (β ^ 2 + 1))) *
        (deriv (fun b ↦ ntkTheta b L x z) β -
          (2 * β / (β ^ 2 + 1)) * ntkTheta β L x z)) β := by
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  have hβ : β ^ 2 + 1 ≠ 0 := by positivity
  have hd_denom : HasDerivAt (fun b : ℝ ↦ ((L : ℝ) + 1) * (b ^ 2 + 1))
      (((L : ℝ) + 1) * (2 * β)) β := by
    have h1 : HasDerivAt (fun b : ℝ ↦ b ^ 2 + 1) (2 * β) β := by
      simpa [show 2 * β ^ (2 - 1) = 2 * β by ring] using (hasDerivAt_pow 2 β).add_const 1
    exact h1.const_mul ((L : ℝ) + 1)
  have hd_u : HasDerivAt (fun b : ℝ ↦ 1 / (((L : ℝ) + 1) * (b ^ 2 + 1)))
      ((0 * (((L : ℝ) + 1) * (β ^ 2 + 1)) - 1 * (((L : ℝ) + 1) * (2 * β))) /
        (((L : ℝ) + 1) * (β ^ 2 + 1)) ^ 2) β :=
    (hasDerivAt_const β (1 : ℝ)).div hd_denom (mul_ne_zero hL hβ)
  have hd_v : HasDerivAt (fun b ↦ infiniteNTK L b x z)
      (deriv (fun b ↦ ntkTheta b L x z) β) β := by
    rw [deriv_ntkTheta_beta]
    exact hasDerivAt_ntkTheta_beta L x z β
  refine (hd_u.mul hd_v).congr_deriv ?_
  rw [infiniteNTK_def]
  field_simp [hL, hβ]
  ring

/-- Explicit `deriv` formula for `b ↦ normalizedNTK L b x z`. -/
theorem deriv_normalizedNTK_beta (L : ℕ) (x z : E) (β : ℝ) :
    deriv (fun b ↦ normalizedNTK L b x z) β =
      (1 / (((L : ℝ) + 1) * (β ^ 2 + 1))) *
        (deriv (fun b ↦ ntkTheta b L x z) β -
          (2 * β / (β ^ 2 + 1)) * ntkTheta β L x z) :=
  (hasDerivAt_normalizedNTK_beta L x z β).deriv

/-! ### Appendix B: Large-Bias Asymptotics of $\beta \to \infty$ -/

private lemma tendsto_const_div_sq_add_one_atTop (c : ℝ) :
    Tendsto (fun β : ℝ ↦ c / (β ^ 2 + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ ↦ β ^ 2 + 1) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.div_atTop h1

private lemma tendsto_sq_div_sq_add_one_atTop :
    Tendsto (fun β : ℝ ↦ β ^ 2 / (β ^ 2 + 1)) atTop (𝓝 1) := by
  have h : (fun β : ℝ ↦ β ^ 2 / (β ^ 2 + 1)) = fun β : ℝ ↦ 1 - 1 / (β ^ 2 + 1) := by
    ext β
    have hβ : β ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hβ]
    ring
  rw [h]
  simpa using tendsto_const_nhds.sub (tendsto_const_div_sq_add_one_atTop 1)

/-- General depth-$L$ large-bias limit of `(β^2 + 1)⁻¹ * Θ^{(L)}(x, z; β)` as `β → ∞`. -/
theorem tendsto_ntkTheta_div_sq_add_one_atTop (L : ℕ) (x z : E) :
    Tendsto (fun β : ℝ ↦ ntkTheta β L x z / (β ^ 2 + 1)) atTop
      (𝓝 (ntkDotSigmaCoeff L x z)) := by
  have heq : (fun β : ℝ ↦ ntkTheta β L x z / (β ^ 2 + 1)) =
      fun β : ℝ ↦ ntkTheta 0 L x z / (β ^ 2 + 1) +
        (β ^ 2 / (β ^ 2 + 1)) * ntkDotSigmaCoeff L x z := by
    ext β
    rw [ntkTheta_eq_add_mul_ntkDotSigmaCoeff, add_div, mul_div_right_comm]
  rw [heq]
  simpa using (tendsto_const_div_sq_add_one_atTop (ntkTheta 0 L x z)).add
    (tendsto_sq_div_sq_add_one_atTop.mul_const (ntkDotSigmaCoeff L x z))

/-- **General depth-$L$ large-bias limit of the normalized NTK**: as `β → ∞`,
`k̈_NTK(x, z; L + 1, β) → ntkDotSigmaCoeff L x z / (L + 1)`. -/
theorem tendsto_normalizedNTK_atTop (L : ℕ) (x z : E) :
    Tendsto (fun β : ℝ ↦ normalizedNTK L β x z) atTop
      (𝓝 (ntkDotSigmaCoeff L x z / ((L : ℝ) + 1))) := by
  have heq : (fun β : ℝ ↦ normalizedNTK L β x z) =
      fun β : ℝ ↦ (ntkTheta β L x z / (β ^ 2 + 1)) / ((L : ℝ) + 1) := by
    ext β
    rw [normalizedNTK_def, infiniteNTK_def, one_div_mul_eq_div,
      mul_comm ((L : ℝ) + 1) (β ^ 2 + 1), div_div]
  rw [heq]
  exact (tendsto_ntkTheta_div_sq_add_one_atTop L x z).div_const ((L : ℝ) + 1)

/-- At `L = 1`, `(β^2 + 1)⁻¹ * Θ^{(1)}(x, z; β) → 2 - arccos(λ^{(0)}(x, z)) / π` as `β → ∞`. -/
theorem tendsto_ntkTheta_one_div_sq_add_one_atTop (x z : E) :
    Tendsto (fun β : ℝ ↦ ntkTheta β 1 x z / (β ^ 2 + 1)) atTop
      (𝓝 (2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi)) := by
  have heq : ntkDotSigmaCoeff 1 x z = 2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi := by
    rw [ntkDotSigmaCoeff_one, arcCosine0_def]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← heq]
  exact tendsto_ntkTheta_div_sq_add_one_atTop 1 x z

/-- For the normalized 1-hidden-layer NTK (`L = 1`, depth `D = L + 1 = 2`),
`k̈_NTK(x, z; 2, β) → (2 - arccos(λ^{(0)}(x, z)) / π) / 2` as `β → ∞`. -/
theorem tendsto_normalizedNTK_one_hidden_atTop (x z : E) :
    Tendsto (fun β : ℝ ↦ normalizedNTK 1 β x z) atTop
      (𝓝 ((2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi) / 2)) := by
  have heq : ntkDotSigmaCoeff 1 x z / (((1 : ℕ) : ℝ) + 1) =
      (2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi) / 2 := by
    rw [ntkDotSigmaCoeff_one, arcCosine0_def]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← heq]
  exact tendsto_normalizedNTK_atTop 1 x z

/-- For the normalized 0-hidden-layer NTK (`L = 0`, depth `D = L + 1 = 1`),
`k̈_NTK(x, z; 1, β) → 1` as `β → ∞`. -/
theorem tendsto_normalizedNTK_zero_hidden_atTop (x z : E) :
    Tendsto (fun β : ℝ ↦ normalizedNTK 0 β x z) atTop (𝓝 1) := by
  simpa using tendsto_normalizedNTK_atTop 0 x z

/-- Concrete witness on `unitSphere 2` (`x = ![1, 0]`, `z = ![0, 1]`) showing that
`2 - arccos(λ^{(0)}(x, z)) / π = 3 / 2`, whereas the normalized NTK limits as `β → ∞` are
`1 ≠ 3 / 2` for `L = 0` (`D = 1`) and `3 / 4 ≠ 3 / 2` for `L = 1` (`D = 2`). -/
theorem exists_normalizedNTK_limit_ne_two_sub_arccos_div_pi :
    ∃ (x z : EuclideanSpace ℝ (Fin 2)),
      x ∈ unitSphere 2 ∧ z ∈ unitSphere 2 ∧
      2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi = 3 / 2 ∧
      Tendsto (fun β : ℝ ↦ normalizedNTK 0 β x z) atTop (𝓝 1) ∧
      Tendsto (fun β : ℝ ↦ normalizedNTK 1 β x z) atTop (𝓝 (3 / 4)) ∧
      (1 : ℝ) ≠ 2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi ∧
      (3 / 4 : ℝ) ≠ 2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hz : ‖z‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [z, Fin.sum_univ_two]
  have hxz : ⟪x, z⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, x, z, Fin.sum_univ_two]
  have hcos0 : ntkCosNorm 0 x z = 0 := by
    rw [ntkCosNorm_eq_div_norm_mul_norm, ntkSigma_zero, hxz, zero_div]
  have hval : 2 - Real.arccos (ntkCosNorm 0 x z) / Real.pi = 3 / 2 := by
    rw [hcos0, Real.arccos_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hlim1 : Tendsto (fun β : ℝ ↦ normalizedNTK 1 β x z) atTop (𝓝 (3 / 4)) := by
    have h := tendsto_normalizedNTK_one_hidden_atTop x z
    rw [hval, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at h
    exact h
  refine ⟨x, z, hx, hz, hval, tendsto_normalizedNTK_zero_hidden_atTop x z, hlim1, ?_, ?_⟩ <;>
    · rw [hval]; norm_num

/-! ### Section 4.4: Equivalence and Length-Scale Matching of Laplace and Neural Tangent Kernels -/

/-- The pointwise matched Laplace length-scale
`ℓ(x, z; L + 1, β) = ‖x - z‖ / (-log(k̈_NTK(x, z; L + 1, β)))`. -/
def matchedLengthScale (L : ℕ) (β : ℝ) (x z : E) : ℝ :=
  ‖x - z‖ / (-Real.log (normalizedNTK L β x z))

/-- Unfolds `matchedLengthScale`. -/
theorem matchedLengthScale_def (L : ℕ) (β : ℝ) (x z : E) :
    matchedLengthScale L β x z = ‖x - z‖ / (-Real.log (normalizedNTK L β x z)) := by rfl

/-- Symmetry `matchedLengthScale L β x z = matchedLengthScale L β z x`. -/
theorem matchedLengthScale_symm (L : ℕ) (β : ℝ) (x z : E) :
    matchedLengthScale L β x z = matchedLengthScale L β z x := by
  simp only [matchedLengthScale_def, norm_sub_rev, normalizedNTK_symm]

/-- Pointwise absolute kernel discrepancy
`d_{L+1, β, ℓ}(x, z) = |k̈_NTK(x, z; L + 1, β) - k_Lap(x, z; ℓ)|`. -/
def kernelAbsDiff (L : ℕ) (β ℓ : ℝ) (x z : E) : ℝ :=
  |normalizedNTK L β x z - laplaceKernel ℓ x z|

/-- Unfolds `kernelAbsDiff`. -/
theorem kernelAbsDiff_def (L : ℕ) (β ℓ : ℝ) (x z : E) :
    kernelAbsDiff L β ℓ x z = |normalizedNTK L β x z - laplaceKernel ℓ x z| := by rfl

/-- Nonnegativity of `kernelAbsDiff`. -/
theorem kernelAbsDiff_nonneg (L : ℕ) (β ℓ : ℝ) (x z : E) :
    0 ≤ kernelAbsDiff L β ℓ x z :=
  abs_nonneg _

/-- For distinct inputs `x ≠ z` with `0 < k̈_NTK(x, z; L + 1, β) < 1`, the matched length-scale
`matchedLengthScale L β x z` is strictly positive. -/
theorem matchedLengthScale_pos {L : ℕ} {β : ℝ} {x z : E} (hxz : x ≠ z)
    (hpos : 0 < normalizedNTK L β x z) (hlt : normalizedNTK L β x z < 1) :
    0 < matchedLengthScale L β x z := by
  have hnorm : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
  have hlog : Real.log (normalizedNTK L β x z) < 0 := Real.log_neg hpos hlt
  rw [matchedLengthScale_def]
  exact div_pos hnorm (neg_pos.mpr hlog)

/-- **Pointwise Laplace–NTK length-scale matching equivalence**: for distinct inputs `x ≠ z`,
`0 < ℓ`, and `0 < k̈_NTK(x, z; L + 1, β) < 1`,
`k_Lap(x, z; ℓ) = k̈_NTK(x, z; L + 1, β) ↔ ℓ = matchedLengthScale L β x z`. -/
theorem laplaceKernel_eq_normalizedNTK_iff {L : ℕ} {β ℓ : ℝ} {x z : E}
    (hxz : x ≠ z) (hℓ : 0 < ℓ)
    (hpos : 0 < normalizedNTK L β x z) (hlt : normalizedNTK L β x z < 1) :
    laplaceKernel ℓ x z = normalizedNTK L β x z ↔ ℓ = matchedLengthScale L β x z := by
  have hnorm : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
  have hlog_neg : Real.log (normalizedNTK L β x z) < 0 := Real.log_neg hpos hlt
  have hneg_log_ne : -Real.log (normalizedNTK L β x z) ≠ 0 := (neg_pos.mpr hlog_neg).ne'
  rw [laplaceKernel_def, ← Real.exp_log hpos, Real.exp_eq_exp, matchedLengthScale_def]
  constructor
  · intro h
    have h1 : ‖x - z‖ / ℓ = -Real.log (normalizedNTK L β x z) := by
      linarith [show -‖x - z‖ / ℓ = -(‖x - z‖ / ℓ) by ring]
    rw [← h1, div_div_cancel₀ hnorm.ne']
  · rintro rfl
    rw [neg_div, div_div_cancel₀ hnorm.ne', neg_neg]

/-- `kernelAbsDiff L β ℓ x z = 0` holds if and only if `ℓ = matchedLengthScale L β x z`. -/
theorem kernelAbsDiff_eq_zero_iff {L : ℕ} {β ℓ : ℝ} {x z : E}
    (hxz : x ≠ z) (hℓ : 0 < ℓ)
    (hpos : 0 < normalizedNTK L β x z) (hlt : normalizedNTK L β x z < 1) :
    kernelAbsDiff L β ℓ x z = 0 ↔ ℓ = matchedLengthScale L β x z := by
  rw [kernelAbsDiff_def, abs_eq_zero, sub_eq_zero, eq_comm,
    laplaceKernel_eq_normalizedNTK_iff hxz hℓ hpos hlt]

/-- Evaluating `kernelAbsDiff` at `ℓ = matchedLengthScale L β x z` yields zero discrepancy. -/
theorem kernelAbsDiff_matchedLengthScale {L : ℕ} {β : ℝ} {x z : E}
    (hxz : x ≠ z) (hpos : 0 < normalizedNTK L β x z) (hlt : normalizedNTK L β x z < 1) :
    kernelAbsDiff L β (matchedLengthScale L β x z) x z = 0 :=
  (kernelAbsDiff_eq_zero_iff hxz (matchedLengthScale_pos hxz hpos hlt) hpos hlt).mpr rfl

/-- **Non-existence of a universal single-pair matching length-scale on $\mathbb{S}^1$**:
for `L = 0` and any `β : ℝ`, there do not exist a single length-scale `0 < ℓ` matching the Laplace
kernel to the normalized NTK simultaneously on orthogonal and antipodal unit vectors in
`unitSphere 2`. -/
theorem not_exists_single_laplace_lengthScale_eq_normalizedNTK_zero (β : ℝ) :
    ¬ ∃ ℓ : ℝ, 0 < ℓ ∧
      (∀ x z : EuclideanSpace ℝ (Fin 2), x ∈ unitSphere 2 → z ∈ unitSphere 2 →
        laplaceKernel ℓ x z = normalizedNTK 0 β x z) := by
  rintro ⟨ℓ, hℓ, hmatch⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hx : x ∈ unitSphere 2 := by
    rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hz₁ : z₁ ∈ unitSphere 2 := by
    rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
    simp [z₁, Fin.sum_univ_two]
  have hz₂ : z₂ ∈ unitSphere 2 := by
    rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
    simp [z₂, Fin.sum_univ_two]
  have h1 := hmatch x z₁ hx hz₁
  have h2 := hmatch x z₂ hx hz₂
  have hntk2 : normalizedNTK 0 β x z₂ = (β ^ 2 - 1) / (β ^ 2 + 1) := by
    have hinner : ⟪x, z₂⟫_ℝ = -1 := by
      simp [PiLp.inner_apply, x, z₂, Fin.sum_univ_two]
    rw [normalizedNTK_def, infiniteNTK_def, ntkTheta_zero, ntkSigma_zero, hinner]
    ring
  have hntk1 : normalizedNTK 0 β x z₁ = β ^ 2 / (β ^ 2 + 1) := by
    have hinner : ⟪x, z₁⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, x, z₁, Fin.sum_univ_two]
    rw [normalizedNTK_def, infiniteNTK_def, ntkTheta_zero, ntkSigma_zero, hinner]
    ring
  have hnorm1 : ‖x - z₁‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, z₁, Fin.sum_univ_two]
    norm_num
  have hnorm2 : ‖x - z₂‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, z₂, Fin.sum_univ_two]
    norm_num
  rw [laplaceKernel_def, hnorm1, hntk1] at h1
  rw [laplaceKernel_def, hnorm2, hntk2] at h2
  have hexp_sq : Real.exp (-Real.sqrt 2 / ℓ) ^ 2 = Real.exp (-2 * Real.sqrt 2 / ℓ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp_lt : Real.exp (-Real.sqrt 2 / ℓ) ^ 2 < Real.exp (-2 / ℓ) := by
    rw [hexp_sq, Real.exp_lt_exp]
    have hsqrt2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact div_lt_div_of_pos_right (by linarith) hℓ
  have hrat_gt : (β ^ 2 - 1) / (β ^ 2 + 1) < (β ^ 2 / (β ^ 2 + 1)) ^ 2 := by
    rw [div_pow, ← sub_pos]
    have hdiff : (β ^ 2) ^ 2 / (β ^ 2 + 1) ^ 2 - (β ^ 2 - 1) / (β ^ 2 + 1) =
        1 / (β ^ 2 + 1) ^ 2 := by
      field_simp [show β ^ 2 + 1 ≠ 0 by positivity]
      ring
    rw [hdiff]
    positivity
  rw [← h1, ← h2] at hrat_gt
  exact (lt_irrefl _) (hexp_lt.trans hrat_gt)

/-- Sample mean of the matched Laplace length-scales over a finite sample of `n` input pairs
`(x_i, z_i)`. -/
def matchedLengthScaleSampleMean {n : Type*} [Fintype n] (L : ℕ) (β : ℝ) (x z : n → E) : ℝ :=
  (∑ i : n, matchedLengthScale L β (x i) (z i)) / (Fintype.card n : ℝ)

/-- Unfolds `matchedLengthScaleSampleMean`. -/
theorem matchedLengthScaleSampleMean_def {n : Type*} [Fintype n] (L : ℕ) (β : ℝ) (x z : n → E) :
    matchedLengthScaleSampleMean L β x z =
      (∑ i : n, matchedLengthScale L β (x i) (z i)) / (Fintype.card n : ℝ) := by rfl

/-- Sample variance of the matched Laplace length-scales over a finite sample of `n` input pairs
`(x_i, z_i)`. -/
def matchedLengthScaleSampleVar {n : Type*} [Fintype n] (L : ℕ) (β : ℝ) (x z : n → E) : ℝ :=
  (∑ i : n, (matchedLengthScale L β (x i) (z i) -
    matchedLengthScaleSampleMean L β x z) ^ 2) / (Fintype.card n : ℝ)

/-- Unfolds `matchedLengthScaleSampleVar`. -/
theorem matchedLengthScaleSampleVar_def {n : Type*} [Fintype n] (L : ℕ) (β : ℝ) (x z : n → E) :
    matchedLengthScaleSampleVar L β x z =
      (∑ i : n, (matchedLengthScale L β (x i) (z i) -
        matchedLengthScaleSampleMean L β x z) ^ 2) / (Fintype.card n : ℝ) := by rfl

/-- Nonnegativity of `matchedLengthScaleSampleVar`. -/
theorem matchedLengthScaleSampleVar_nonneg {n : Type*} [Fintype n] (L : ℕ) (β : ℝ) (x z : n → E) :
    0 ≤ matchedLengthScaleSampleVar L β x z :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite sample `[Nonempty n]`, the matched length-scale sample variance vanishes
if and only if every pair `(x_i, z_i)` produces the same matched length-scale equal to the sample
mean. -/
theorem matchedLengthScaleSampleVar_eq_zero_iff {n : Type*} [Fintype n] [Nonempty n]
    (L : ℕ) (β : ℝ) (x z : n → E) :
    matchedLengthScaleSampleVar L β x z = 0 ↔
      ∀ i : n, matchedLengthScale L β (x i) (z i) = matchedLengthScaleSampleMean L β x z := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [matchedLengthScaleSampleVar_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h i, sub_self, zero_pow two_ne_zero]

end Papers.arxiv_2208_03761

end
