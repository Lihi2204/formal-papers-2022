module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PDE-Scaled Heat Kernel, Power-Exponential Bessel-$K$ Integral, and Scaled Bessel-$K$ Spatial ODE

Analytic foundations for Variance Gamma non-local and spatial equations:

1. **PDE-scaled Brownian heat kernel, drifted heat kernel, and heat semigroup**: defines
   `heatKernelPDE`, `driftedHeatKernelPDE`, and `heatSemigroupPDE` under the PDE scaling
   $g(t, x) = e^{-x^2 / (4t)} / \sqrt{4\pi t}$, proving Gaussian law bridges
   (`gaussianReal 0 (2 * t).toNNReal` and `gaussianReal (θ * t) (2 * t).toNNReal`), Esscher
   completing-the-square factorization, forward-phase angular Fourier transforms, the
   one-dimensional classical heat equation, and heat semigroup shift, symmetric half-line,
   constant-preservation, and Fourier multiplier laws.
2. **Gradshteyn–Ryzhik power-exponential Bessel-$K$ integral and subordinated jump kernel**:
   evaluates $\int_0^\infty x^{\nu - 1} \exp(-\beta x^q - \alpha x^{-q})\,\mathrm{d}x$ across all
   $\nu \in \mathbb{R}$ and $q, \alpha, \beta > 0$, records the half-integer closed form of
   $K_{-1/2}$ alongside `Real.besselK_one_half`, and deduces the subordinated heat-to-Laplace
   jump-kernel identity
   $\int_0^\infty g(y, z) e^{-b y} y^{-1}\,\mathrm{d}y = e^{-\sqrt{b}|z|} / |z|$.
3. **Scaled Bessel-$K$ spatial differential equation**: defines `scaledAbsBesselK`
   ($|x|^\nu K_\nu(|x|\sqrt{b})$) and proves its $C^\infty$ smoothness and second-order spatial ODE
   on $\mathbb{R} \setminus \{0\}$.

## Main declarations

* `heatKernelPDE`, `driftedHeatKernelPDE`, `driftedHeatKernelPDE_mul_exp_neg`: PDE-scaled heat
  kernels and Esscher tilt.
* `integrable_heatKernelPDE`, `integral_heatKernelPDE`,
  `withDensity_heatKernelPDE_eq_gaussianReal`, `integrable_driftedHeatKernelPDE`,
  `integral_driftedHeatKernelPDE`, `withDensity_driftedHeatKernelPDE_eq_gaussianReal`:
  normalization and Gaussian measure bridges.
* `angularFourierPos_heatKernelPDE`, `angularFourierPos_driftedHeatKernelPDE`,
  `contDiff_heatKernelPDE`, `hasDerivAt_heatKernelPDE_space`, `deriv_heatKernelPDE_space_eq`,
  `differentiableAt_heatKernelPDE_time`, `deriv_heatKernelPDE_time_eq_deriv_deriv_space`:
  forward-phase characteristic functions, spatial derivative, and classical heat PDE.
* `heatKernelPDE_convolution_heatKernelPDE`, `heatSemigroupPDE`,
  `heatSemigroupPDE_eq_integral_sub`, `heatSemigroupPDE_eq_integral_gaussianReal`,
  `heatSemigroupPDE_eq_integral_Ioi`, `heatSemigroupPDE_const`, `heatSemigroupPDE_add`,
  `angularFourierPos_heatSemigroupPDE`: kernel convolution, PDE heat semigroup representations,
  semigroup law, and Fourier multiplier.
* `integral_sq_mul_heatKernelPDE`, `integrable_deriv_heatKernelPDE`,
  `abs_deriv_heatKernelPDE_le`, `heatKernelPDE_le_of_abs_ge`,
  `heatKernelPDE_le_mul_sqrt_of_abs_ge`, `abs_deriv_heatKernelPDE_le_of_abs_ge`,
  `deriv_driftedHeatKernelPDE_space_eq`, `driftedHeatKernelPDE_le_of_abs_ge`,
  `abs_deriv_driftedHeatKernelPDE_le_of_abs_ge`: second spatial moment, derivative integrability,
  and uniform global/off-origin kernel and derivative bounds.
* `integrableOn_rpow_mul_exp_neg_rpow_sub_rpow`, `integral_rpow_mul_exp_neg_rpow_sub_rpow`,
  `besselK_neg_one_half`, `integrableOn_heatKernelPDE_mul_exp_div_Ioi`,
  `integral_heatKernelPDE_mul_exp_div_Ioi`: Gradshteyn–Ryzhik Bessel-$K$ integral, order-$-1/2$
  closed form, and subordinated heat-to-jump-kernel identity.
* `scaledAbsBesselK`, `contDiffAt_scaledAbsBesselK`, `mul_deriv_deriv_scaledAbsBesselK_sub`:
  smoothness and spatial ODE of $|x|^\nu K_\nu(|x|\sqrt{b})$ away from the origin.

## Source correspondence

* `main.tex` (`arXiv:2210.09816v1`):
  - Section 2, lines 109–110 & 144–155 (`\label{Phillips}`, `\label{charPhillips}`):
    `heatKernelPDE`, `heatSemigroupPDE`, `angularFourierPos_heatKernelPDE`,
    `angularFourierPos_heatSemigroupPDE`, `deriv_heatKernelPDE_time_eq_deriv_deriv_space`,
    `integral_heatKernelPDE_mul_exp_div_Ioi`.
  - Section 2, lines 121–142 (`\label{4.28a}`, `\label{gh}`, `\label{densityVG}`):
    `integrableOn_rpow_mul_exp_neg_rpow_sub_rpow`, `integral_rpow_mul_exp_neg_rpow_sub_rpow`,
    `besselK_neg_one_half` (generalizing the power-exponential integral from $\nu > 0$ to all
    $\nu \in \mathbb{R}$).
  - Section 3.1, lines 308–311: `driftedHeatKernelPDE`,
    `driftedHeatKernelPDE_mul_exp_neg`, `angularFourierPos_driftedHeatKernelPDE`.
  - Section 3.2, lines 335–345 (`\label{eq2}`): `scaledAbsBesselK`,
    `contDiffAt_scaledAbsBesselK`, `mul_deriv_deriv_scaledAbsBesselK_sub`.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ContDiff ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. PDE-scaled Brownian heat kernel, drifted heat kernel, and heat semigroup -/

/-- PDE-scaled one-dimensional Brownian heat kernel
$g(t, x) = \exp(-x^2 / (4t)) / \sqrt{4\pi t}$ for $t > 0$, vanishing for $t \le 0$. -/
noncomputable def heatKernelPDE (t x : ℝ) : ℝ :=
  if 0 < t then Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) else 0

/-- Unfolds `heatKernelPDE` to its conditional Gaussian expression. -/
theorem heatKernelPDE_def (t x : ℝ) :
    heatKernelPDE t x =
      if 0 < t then Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) else 0 :=
  rfl

@[simp, grind =]
theorem heatKernelPDE_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernelPDE t x = Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) :=
  ite_eq_left ht

@[simp, grind =]
theorem heatKernelPDE_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : heatKernelPDE t x = 0 :=
  ite_eq_right (not_lt.mpr ht)

@[simp, grind =]
theorem heatKernelPDE_neg_right (t x : ℝ) : heatKernelPDE t (-x) = heatKernelPDE t x := by
  simp [heatKernelPDE_def]

/-- `heatKernelPDE t x` is nonnegative for all `t, x : ℝ`. -/
theorem heatKernelPDE_nonneg (t x : ℝ) : 0 ≤ heatKernelPDE t x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [heatKernelPDE_of_pos ht]; positivity

/-- `heatKernelPDE t x` is strictly positive for `0 < t`. -/
theorem heatKernelPDE_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernelPDE t x := by
  rw [heatKernelPDE_of_pos ht]; positivity

@[fun_prop]
theorem measurable_uncurry_heatKernelPDE : Measurable (Function.uncurry heatKernelPDE) := by
  have heq : Function.uncurry heatKernelPDE = fun p : ℝ × ℝ ↦
      if 0 < p.1 then Real.exp (-p.2 ^ 2 / (4 * p.1)) / Real.sqrt (4 * Real.pi * p.1) else 0 := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

/-- Spatial measurability of `heatKernelPDE t` for every `t : ℝ`. -/
@[fun_prop]
theorem measurable_heatKernelPDE (t : ℝ) : Measurable (heatKernelPDE t) :=
  measurable_uncurry_heatKernelPDE.comp (measurable_prodMk_left (x := t))

/-- Temporal measurability of `t ↦ heatKernelPDE t x` for every `x : ℝ`. -/
@[fun_prop]
theorem measurable_heatKernelPDE_left (x : ℝ) : Measurable (fun t : ℝ ↦ heatKernelPDE t x) :=
  measurable_uncurry_heatKernelPDE.comp (measurable_prodMk_right (y := x))

/-- For `0 < t`, `heatKernelPDE t x` coincides with the one-dimensional `TauCeti.heatKernel`. -/
theorem heatKernelPDE_eq_tauCetiHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernelPDE t x = TauCeti.heatKernel t x := by
  rw [heatKernelPDE_of_pos ht, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_inv_mul]

/-- PDE-scaled heat kernel with constant drift $\theta \in \mathbb{R}$, given by
$g^\theta(t, x) = g(t, x - \theta t)$. -/
noncomputable def driftedHeatKernelPDE (θ t x : ℝ) : ℝ :=
  heatKernelPDE t (x - θ * t)

/-- Unfolds `driftedHeatKernelPDE` in terms of `heatKernelPDE`. -/
theorem driftedHeatKernelPDE_def (θ t x : ℝ) :
    driftedHeatKernelPDE θ t x = heatKernelPDE t (x - θ * t) :=
  rfl

@[simp, grind =]
theorem driftedHeatKernelPDE_apply (θ t x : ℝ) :
    driftedHeatKernelPDE θ t x = heatKernelPDE t (x - θ * t) :=
  rfl

@[simp]
theorem driftedHeatKernelPDE_zero_left : driftedHeatKernelPDE 0 = heatKernelPDE := by
  ext t x; simp

/-- Explicit Gaussian expression for `driftedHeatKernelPDE θ t x` when `0 < t`. -/
theorem driftedHeatKernelPDE_of_pos (θ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    driftedHeatKernelPDE θ t x =
      Real.exp (-(x - θ * t) ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) := by
  rw [driftedHeatKernelPDE_apply, heatKernelPDE_of_pos ht]

/-- `driftedHeatKernelPDE θ t x` vanishes for `t ≤ 0`. -/
theorem driftedHeatKernelPDE_of_nonpos (θ : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    driftedHeatKernelPDE θ t x = 0 := by
  rw [driftedHeatKernelPDE_apply, heatKernelPDE_of_nonpos ht]

/-- `driftedHeatKernelPDE θ t x` is nonnegative for all `θ, t, x : ℝ`. -/
theorem driftedHeatKernelPDE_nonneg (θ t x : ℝ) : 0 ≤ driftedHeatKernelPDE θ t x :=
  heatKernelPDE_nonneg t (x - θ * t)

/-- `driftedHeatKernelPDE θ t x` is strictly positive for `0 < t`. -/
theorem driftedHeatKernelPDE_pos (θ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < driftedHeatKernelPDE θ t x :=
  heatKernelPDE_pos ht (x - θ * t)

/-- Spatial measurability of `driftedHeatKernelPDE θ t` for all `θ, t : ℝ`. -/
@[fun_prop]
theorem measurable_driftedHeatKernelPDE (θ t : ℝ) : Measurable (driftedHeatKernelPDE θ t) :=
  (measurable_heatKernelPDE t).comp (measurable_id.sub measurable_const)

/-- Completing-the-square (Esscher-tilt) factorization for `driftedHeatKernelPDE`: for `0 < s`,
$g^\theta(s, x) e^{-b s} = e^{\theta x / 2} g(s, x) e^{-(b + \theta^2 / 4) s}$. -/
theorem driftedHeatKernelPDE_mul_exp_neg {s : ℝ} (hs : 0 < s) (θ b x : ℝ) :
    driftedHeatKernelPDE θ s x * Real.exp (-b * s) =
      Real.exp (θ * x / 2) * heatKernelPDE s x * Real.exp (-(b + θ ^ 2 / 4) * s) := by
  rw [driftedHeatKernelPDE_of_pos θ hs x, heatKernelPDE_of_pos hs x]
  have hsqrt : Real.sqrt (4 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hs.ne']
  ring

/-- Bridge from `heatKernelPDE t` (`0 < t`) to `gaussianPDFReal 0 (2 * t).toNNReal`. -/
theorem heatKernelPDE_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernelPDE t x = gaussianPDFReal 0 (2 * t).toNNReal x := by
  rw [heatKernelPDE_of_pos ht, gaussianPDFReal_def]
  have h2t : ((2 * t).toNNReal : ℝ) = 2 * t := Real.coe_toNNReal _ (by positivity)
  simp only [h2t, sub_zero]
  rw [show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring,
    show 2 * (2 * t) = 4 * t by ring, div_eq_inv_mul]

/-- Bridge from `driftedHeatKernelPDE θ t` (`0 < t`) to
`gaussianPDFReal (θ * t) (2 * t).toNNReal`. -/
theorem driftedHeatKernelPDE_eq_gaussianPDFReal (θ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    driftedHeatKernelPDE θ t x = gaussianPDFReal (θ * t) (2 * t).toNNReal x := by
  rw [driftedHeatKernelPDE_apply, heatKernelPDE_eq_gaussianPDFReal ht, gaussianPDFReal_sub,
    zero_add]

/-- For `0 < t`, `heatKernelPDE t` is Lebesgue integrable on `ℝ`. -/
theorem integrable_heatKernelPDE {t : ℝ} (ht : 0 < t) : Integrable (heatKernelPDE t) volume := by
  rw [funext (heatKernelPDE_eq_gaussianPDFReal ht)]
  exact integrable_gaussianPDFReal 0 (2 * t).toNNReal

/-- For `0 < t`, `heatKernelPDE t` integrates to `1` over `ℝ`. -/
theorem integral_heatKernelPDE {t : ℝ} (ht : 0 < t) : ∫ x : ℝ, heatKernelPDE t x = 1 := by
  rw [funext (heatKernelPDE_eq_gaussianPDFReal ht)]
  exact integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr (by positivity)).ne'

/-- For `0 < t`, the measure with density `heatKernelPDE t` against Lebesgue measure is the
centered Gaussian law `gaussianReal 0 (2 * t).toNNReal` of variance `2 * t`. -/
theorem withDensity_heatKernelPDE_eq_gaussianReal {t : ℝ} (ht : 0 < t) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (heatKernelPDE t x)) =
      gaussianReal 0 (2 * t).toNNReal := by
  have hv : (2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [gaussianReal_of_var_ne_zero 0 hv]
  congr 1; ext x
  rw [heatKernelPDE_eq_gaussianPDFReal ht, gaussianPDF_def]

/-- For `0 < t`, `driftedHeatKernelPDE θ t` is Lebesgue integrable on `ℝ`. -/
theorem integrable_driftedHeatKernelPDE (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (driftedHeatKernelPDE θ t) volume := by
  rw [funext (driftedHeatKernelPDE_eq_gaussianPDFReal θ ht)]
  exact integrable_gaussianPDFReal (θ * t) (2 * t).toNNReal

/-- For `0 < t`, `driftedHeatKernelPDE θ t` integrates to `1` over `ℝ`. -/
theorem integral_driftedHeatKernelPDE (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, driftedHeatKernelPDE θ t x = 1 := by
  rw [funext (driftedHeatKernelPDE_eq_gaussianPDFReal θ ht)]
  exact integral_gaussianPDFReal_eq_one (θ * t) (Real.toNNReal_pos.mpr (by positivity)).ne'

/-- For `0 < t`, the measure with density `driftedHeatKernelPDE θ t` against Lebesgue measure is
the Gaussian law `gaussianReal (θ * t) (2 * t).toNNReal` of mean `θ * t` and variance `2 * t`. -/
theorem withDensity_driftedHeatKernelPDE_eq_gaussianReal (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (driftedHeatKernelPDE θ t x)) =
      gaussianReal (θ * t) (2 * t).toNNReal := by
  have hv : (2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [gaussianReal_of_var_ne_zero (θ * t) hv]
  congr 1; ext x
  rw [driftedHeatKernelPDE_eq_gaussianPDFReal θ ht, gaussianPDF_def]

/-- Forward-phase angular Fourier transform of `heatKernelPDE s` for `0 < s`:
$\int_{-\infty}^\infty e^{i\xi x} g(s, x)\,\mathrm{d}x = e^{-s\xi^2}$. -/
theorem angularFourierPos_heatKernelPDE {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (heatKernelPDE s x : ℂ)) ξ =
      Complex.exp (-(s : ℂ) * (ξ : ℂ) ^ 2) := by
  have hfun : (fun x : ℝ ↦ (heatKernelPDE s x : ℂ)) =
      fun x : ℝ ↦ (TauCeti.heatKernel s x : ℂ) := by
    ext x; exact congrArg Complex.ofReal (heatKernelPDE_eq_tauCetiHeatKernel hs x)
  rw [MeasureTheory.angularFourierPos_eq_fourier, hfun, TauCeti.fourier_heatKernel hs,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_exp]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- Forward-phase angular Fourier transform of `driftedHeatKernelPDE θ s` for `0 < s`:
$\int_{-\infty}^\infty e^{i\xi x} g^\theta(s, x)\,\mathrm{d}x = e^{-s(\xi^2 - i\xi\theta)}$. -/
theorem angularFourierPos_driftedHeatKernelPDE {s : ℝ} (hs : 0 < s) (θ ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (driftedHeatKernelPDE θ s x : ℂ)) ξ =
      Complex.exp (-(s : ℂ) * ((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ))) := by
  rw [MeasureTheory.angularFourierPos_def]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((y + θ * s : ℝ) : ℂ)) *
      (heatKernelPDE s y : ℂ)) (θ * s)
  simp only [driftedHeatKernelPDE_apply]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (heatKernelPDE s (x - θ * s) : ℂ)) =
      ∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((x - θ * s + θ * s : ℝ) : ℂ)) *
        (heatKernelPDE s (x - θ * s) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [sub_add_cancel]
  rw [hlhs, hshift]
  have hmul : (∫ y : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((y + θ * s : ℝ) : ℂ)) *
        (heatKernelPDE s y : ℂ)) =
      Complex.exp (Complex.I * (ξ : ℂ) * (θ : ℂ) * (s : ℂ)) *
        MeasureTheory.angularFourierPos (fun y : ℝ ↦ (heatKernelPDE s y : ℂ)) ξ := by
    rw [MeasureTheory.angularFourierPos_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hmul, angularFourierPos_heatKernelPDE hs ξ, ← Complex.exp_add]
  congr 1; ring

/-- Spatial analyticity and smoothness `ContDiff ℝ ⊤ (heatKernelPDE s)` for every `s : ℝ`. -/
theorem contDiff_heatKernelPDE (s : ℝ) : ContDiff ℝ ⊤ (heatKernelPDE s) := by
  by_cases hs : 0 < s
  · rw [funext (heatKernelPDE_eq_tauCetiHeatKernel hs)]
    exact TauCeti.contDiff_heatKernel s
  · rw [funext (heatKernelPDE_of_nonpos (not_lt.mp hs))]
    exact contDiff_const

/-- Exact first spatial derivative of `heatKernelPDE s` at `x` for `0 < s`:
$\partial_x g(s, x) = -(x / (2s)) g(s, x)$. -/
theorem hasDerivAt_heatKernelPDE_space {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (heatKernelPDE s) (-(x / (2 * s)) * heatKernelPDE s x) x := by
  have heq : heatKernelPDE s = fun y : ℝ ↦
      Real.exp (-y ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s) :=
    funext (heatKernelPDE_of_pos hs)
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * s)) (-(2 * x) / (4 * s)) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const (4 * s)).congr_deriv ?_
    ring
  refine (h1.exp.div_const (Real.sqrt (4 * Real.pi * s))).congr_deriv ?_
  field_simp [hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * s)).ne']
  ring

/-- Spatial derivative formula for `heatKernelPDE s` when `0 < s`:
`deriv (heatKernelPDE s) x = -(x / (2 * s)) * heatKernelPDE s x`. -/
theorem deriv_heatKernelPDE_space_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (heatKernelPDE s) x = -(x / (2 * s)) * heatKernelPDE s x :=
  (hasDerivAt_heatKernelPDE_space hs x).deriv

private lemma deriv_deriv_heatKernelPDE_space {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (deriv (heatKernelPDE s)) x =
      (x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernelPDE s x := by
  have hd1 : deriv (heatKernelPDE s) = fun y : ℝ ↦ -(y / (2 * s)) * heatKernelPDE s y :=
    funext fun y ↦ (hasDerivAt_heatKernelPDE_space hs y).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * s))) (-(1 / (2 * s))) x :=
    (((hasDerivAt_id' x).div_const (2 * s)).neg).congr_deriv (by ring)
  refine ((hlin.mul (hasDerivAt_heatKernelPDE_space hs x)).congr_deriv ?_).deriv
  field_simp [hs.ne']; ring

/-- Exact time derivative of `τ ↦ heatKernelPDE τ x` at `0 < s`, equal to the second spatial
derivative `deriv (deriv (heatKernelPDE s)) x`. -/
theorem hasDerivAt_heatKernelPDE_time {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ heatKernelPDE τ x) (deriv (deriv (heatKernelPDE s)) x) s := by
  have h4πs : 0 < 4 * Real.pi * s := by positivity
  have hev : (fun τ : ℝ ↦ heatKernelPDE τ x) =ᶠ[𝓝 s]
      fun τ : ℝ ↦ (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 4 * τ⁻¹) := by
    filter_upwards [eventually_gt_nhds hs] with τ hτ
    rw [heatKernelPDE_of_pos hτ, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      div_eq_inv_mul, show -x ^ 2 / (4 * τ) = -x ^ 2 / 4 * τ⁻¹ by ring]
  have hpow : HasDerivAt (fun τ : ℝ ↦ (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)))
      (-(1 / (2 * s)) * (4 * Real.pi * s) ^ (-(1 / 2 : ℝ))) s := by
    refine (((hasDerivAt_id s).const_mul (4 * Real.pi)).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl h4πs.ne')).congr_deriv ?_
    rw [id, Real.rpow_sub_one h4πs.ne']
    field_simp [h4πs.ne', hs.ne', Real.pi_ne_zero]
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-x ^ 2 / 4 * τ⁻¹))
      (Real.exp (-x ^ 2 / 4 * s⁻¹) * (x ^ 2 / (4 * s ^ 2))) s := by
    refine ((hasDerivAt_inv hs.ne').const_mul (-x ^ 2 / 4)).exp.congr_deriv ?_
    field_simp [hs.ne']
  refine ((hpow.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deriv_deriv_heatKernelPDE_space hs x, heatKernelPDE_of_pos hs x,
    Real.rpow_neg h4πs.le, ← Real.sqrt_eq_rpow,
    show -x ^ 2 / 4 * s⁻¹ = -x ^ 2 / (4 * s) by ring]
  field_simp [hs.ne', (Real.sqrt_pos.mpr h4πs).ne']; ring

/-- For `0 < s` and `x : ℝ`, `τ ↦ heatKernelPDE τ x` is differentiable at `s`. -/
theorem differentiableAt_heatKernelPDE_time {s : ℝ} (hs : 0 < s) (x : ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ heatKernelPDE τ x) s :=
  (hasDerivAt_heatKernelPDE_time hs x).differentiableAt

/-- **Classical one-dimensional heat equation**: for `0 < s` and `x : ℝ`,
$\partial_s g(s, x) = \partial_x^2 g(s, x)$. -/
theorem deriv_heatKernelPDE_time_eq_deriv_deriv_space {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (fun τ : ℝ ↦ heatKernelPDE τ x) s = deriv (deriv (heatKernelPDE s)) x :=
  (hasDerivAt_heatKernelPDE_time hs x).deriv

/-- PDE-scaled Brownian heat semigroup on $\mathbb{R}$, given for $t > 0$ by
$(G_t u)(x) = \int_{-\infty}^\infty g(t, x - y) u(y)\,\mathrm{d}y$ and by $u(x)$ for $t \le 0$. -/
noncomputable def heatSemigroupPDE (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < t then ∫ y : ℝ, heatKernelPDE t (x - y) * u y else u x

/-- Unfolds `heatSemigroupPDE` to its conditional convolution integral. -/
theorem heatSemigroupPDE_def (t : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    heatSemigroupPDE t u x =
      if 0 < t then ∫ y : ℝ, heatKernelPDE t (x - y) * u y else u x :=
  rfl

@[simp, grind =]
theorem heatSemigroupPDE_of_pos {t : ℝ} (ht : 0 < t) (u : ℝ → ℝ) (x : ℝ) :
    heatSemigroupPDE t u x = ∫ y : ℝ, heatKernelPDE t (x - y) * u y :=
  ite_eq_left ht

@[simp, grind =]
theorem heatSemigroupPDE_of_nonpos {t : ℝ} (ht : t ≤ 0) (u : ℝ → ℝ) (x : ℝ) :
    heatSemigroupPDE t u x = u x :=
  ite_eq_right (not_lt.mpr ht)

/-- Shift representation of `heatSemigroupPDE`: for `0 < t`,
$(G_t u)(x) = \int_{-\infty}^\infty g(t, z) u(x - z)\,\mathrm{d}z$. -/
theorem heatSemigroupPDE_eq_integral_sub {t : ℝ} (ht : 0 < t) (u : ℝ → ℝ) (x : ℝ) :
    heatSemigroupPDE t u x = ∫ z : ℝ, heatKernelPDE t z * u (x - z) := by
  rw [heatSemigroupPDE_of_pos ht,
    ← integral_sub_left_eq_self (fun y : ℝ ↦ heatKernelPDE t (x - y) * u y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]

/-- Pointwise upper bound `heatKernelPDE t x ≤ 1 / √(4 * π * t)` for `0 < t`. -/
theorem heatKernelPDE_le_inv_sqrt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernelPDE t x ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
  rw [heatKernelPDE_of_pos ht]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))

/-- For `0 < t` and `u ∈ L¹(ℝ)`, the convolution integrand `y ↦ heatKernelPDE t (x - y) * u y` is
integrable on `ℝ`. -/
theorem integrable_heatKernelPDE_mul_of_integrable {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernelPDE t (x - y) * u y) volume := by
  have hkm : AEStronglyMeasurable (fun y : ℝ ↦ heatKernelPDE t (x - y)) volume :=
    ((measurable_heatKernelPDE t).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (hu.norm.const_mul (1 / Real.sqrt (4 * Real.pi * t))).mono'
    (hkm.mul hu.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg t (x - y)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_inv_sqrt ht (x - y)) (abs_nonneg _)

/-- Symmetric positive-half-line representation of `heatSemigroupPDE`: for `0 < t` and an
integrable convolution integrand at `x`,
$(G_t u)(x) = \int_0^\infty (u(x + z) + u(x - z)) g(t, z)\,\mathrm{d}z$. -/
theorem heatSemigroupPDE_eq_integral_Ioi {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (fun y : ℝ ↦ heatKernelPDE t (x - y) * u y) volume) :
    heatSemigroupPDE t u x =
      ∫ z in Ioi (0 : ℝ), (u (x + z) + u (x - z)) * heatKernelPDE t z := by
  rw [heatSemigroupPDE_eq_integral_sub ht u x]
  let g : ℝ → ℝ := fun z ↦ heatKernelPDE t z * u (x - z)
  have hg : Integrable g volume := by
    have hcomp := hu.comp_sub_left x
    refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [g]; rw [sub_sub_cancel]
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2
  rw [← setIntegral_univ (f := g), ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]
  have hIic : (∫ z in Iic (0 : ℝ), g z) = ∫ z in Ioi (0 : ℝ), g (-z) := by simp
  have hg_neg : IntegrableOn (fun z : ℝ ↦ g (-z)) (Ioi 0) volume := by
    exact (hg.comp_neg).integrableOn
  rw [hIic, ← integral_add hg_neg hg.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  dsimp [g]
  rw [heatKernelPDE_neg_right, sub_neg_eq_add]; ring

/-- Symmetric positive-half-line representation of `heatSemigroupPDE` for `0 < t` and
`u ∈ L¹(ℝ)`. -/
theorem heatSemigroupPDE_eq_integral_Ioi_of_integrable {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u volume) (x : ℝ) :
    heatSemigroupPDE t u x =
      ∫ z in Ioi (0 : ℝ), (u (x + z) + u (x - z)) * heatKernelPDE t z :=
  heatSemigroupPDE_eq_integral_Ioi ht (integrable_heatKernelPDE_mul_of_integrable ht hu x)

/-- Constant functions are fixed points of `heatSemigroupPDE` for all `t : ℝ`. -/
@[simp]
theorem heatSemigroupPDE_const (t c x : ℝ) : heatSemigroupPDE t (fun _ ↦ c) x = c := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [heatSemigroupPDE_eq_integral_sub ht, integral_mul_const, integral_heatKernelPDE ht, one_mul]

private lemma integrable_heatKernelPDE_mul_prod {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u volume) :
    Integrable (fun p : ℝ × ℝ ↦ heatKernelPDE t (p.1 - p.2) * u p.2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ heatKernelPDE t (p.1 - p.2) * u p.2)
      (volume.prod volume) :=
    (((measurable_heatKernelPDE t).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      (hu.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
  have hinner : ∀ y : ℝ,
      (∫⁻ x : ℝ, ‖heatKernelPDE t (x - y) * u y‖ₑ) = ‖u y‖ₑ := fun y ↦ by
    simp_rw [eNorm_mul, mul_comm _ ‖u y‖ₑ]
    have hkx : AEMeasurable (fun x : ℝ ↦ ‖heatKernelPDE t (x - y)‖ₑ) volume :=
      ((measurable_heatKernelPDE t).comp (measurable_id.sub measurable_const)).eNorm.aemeasurable
    rw [lintegral_const_mul'' _ hkx,
      lintegral_sub_right_eq_self (fun z : ℝ ↦ ‖heatKernelPDE t z‖ₑ) y]
    have hnn : ∀ z : ℝ, ‖heatKernelPDE t z‖ₑ = ENNReal.ofReal (heatKernelPDE t z) := fun z ↦
      Real.eNorm_eq_ofReal (heatKernelPDE_nonneg t z)
    simp_rw [hnn]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernelPDE ht)
      (ae_of_all _ (heatKernelPDE_nonneg t)), integral_heatKernelPDE ht, ENNReal.ofReal_one,
      mul_one]
  simp_rw [hinner]
  exact hu.2

/-- For `0 < t` and `u ∈ L¹(ℝ)`, `heatSemigroupPDE t u` belongs to `L¹(ℝ)`. -/
theorem integrable_heatSemigroupPDE {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u volume) : Integrable (heatSemigroupPDE t u) volume := by
  have hprod := (integrable_heatKernelPDE_mul_prod ht hu).integral_prod_left
  exact hprod.congr (Eventually.of_forall fun x ↦ (heatSemigroupPDE_of_pos ht u x).symm)

/-- **Fourier multiplier theorem for `heatSemigroupPDE`**: for `0 < t` and `u ∈ L¹(ℝ)`,
$\mathcal{F}_+[G_t u](\xi) = e^{-t\xi^2} \mathcal{F}_+[u](\xi)$. -/
theorem angularFourierPos_heatSemigroupPDE {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ}
    (hu : Integrable u volume) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (heatSemigroupPDE t u x : ℂ)) ξ =
      Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
  let F : ℝ → ℝ → ℂ := fun x y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * ((heatKernelPDE t (x - y) * u y : ℝ) : ℂ)
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hdom := integrable_heatKernelPDE_mul_prod ht hu
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
      refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hdom.aestronglyMeasurable
    refine hdom.norm.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, F]
    have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((ξ * p.1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (heatSemigroupPDE t u x : ℂ)) = ∫ x : ℝ, ∫ y : ℝ, F x y := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [heatSemigroupPDE_of_pos ht u x, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ y : ℝ, ∫ x : ℝ, F x y) =
      ∫ y : ℝ, Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * (u y : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hsplit : (fun x : ℝ ↦ F x y) = fun x : ℝ ↦
        (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * (u y : ℂ)) *
          (Complex.exp (Complex.I * (ξ : ℂ) * ((x - y : ℝ) : ℂ)) *
            (heatKernelPDE t (x - y) : ℂ)) := by
      ext x; dsimp [F]
      have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((x - y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.ofReal_mul]; ring
    dsimp only
    rw [hsplit, integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun z : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * (heatKernelPDE t z : ℂ)) y,
      ← MeasureTheory.angularFourierPos_def, angularFourierPos_heatKernelPDE ht ξ, mul_comm]
  rw [hrhs, integral_const_mul, MeasureTheory.angularFourierPos_def]

/-- Semigroup convolution identity for `heatKernelPDE`: for `0 < s`, `0 < t`, and `x : ℝ`,
$\int_{-\infty}^\infty g(s, x - y) g(t, y)\,\mathrm{d}y = g(s + t, x)$. -/
theorem heatKernelPDE_convolution_heatKernelPDE {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernelPDE s (x - y) * heatKernelPDE t y = heatKernelPDE (s + t) x := by
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ) ht hs) x
  rw [MeasureTheory.convolution_def] at hconv
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  have hlhs : (∫ y : ℝ, heatKernelPDE s (x - y) * heatKernelPDE t y) =
      ∫ y : ℝ, TauCeti.heatKernel t y * TauCeti.heatKernel s (x - y) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [heatKernelPDE_eq_tauCetiHeatKernel hs, heatKernelPDE_eq_tauCetiHeatKernel ht, mul_comm]
  rw [hlhs, hconv, add_comm t s, heatKernelPDE_eq_tauCetiHeatKernel (add_pos hs ht)]

/-- Semigroup property of `heatSemigroupPDE` on `L¹(ℝ)`: for `0 ≤ s`, `0 ≤ t`, `u ∈ L¹(ℝ)`, and
`x : ℝ`, $(G_s (G_t u))(x) = (G_{s + t} u)(x)$. -/
theorem heatSemigroupPDE_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {u : ℝ → ℝ}
    (hu : Integrable u volume) (x : ℝ) :
    heatSemigroupPDE s (heatSemigroupPDE t u) x = heatSemigroupPDE (s + t) u x := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · have h0 : heatSemigroupPDE 0 u = u := funext fun y ↦ heatSemigroupPDE_of_nonpos le_rfl u y
    rw [h0, add_zero]
  let F : ℝ → ℝ → ℝ := fun y z ↦ heatKernelPDE s (x - y) * (heatKernelPDE t (y - z) * u z)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hdom := integrable_heatKernelPDE_mul_prod ht hu
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
      (((measurable_heatKernelPDE s).comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable).mul
        hdom.aestronglyMeasurable
    refine (hdom.norm.const_mul (1 / Real.sqrt (4 * Real.pi * s))).mono' hmeas
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_of_nonneg (heatKernelPDE_nonneg s (x - p.1))]
    exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_inv_sqrt hs (x - p.1)) (abs_nonneg _)
  rw [heatSemigroupPDE_of_pos hs, heatSemigroupPDE_of_pos (add_pos hs ht)]
  have hlhs : (∫ y : ℝ, heatKernelPDE s (x - y) * heatSemigroupPDE t u y) =
      ∫ y : ℝ, ∫ z : ℝ, F y z := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp [F]
    rw [heatSemigroupPDE_of_pos ht, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp [F]
  have hpull : (∫ y : ℝ, heatKernelPDE s (x - y) * (heatKernelPDE t (y - z) * u z)) =
      (∫ y : ℝ, heatKernelPDE s (x - y) * heatKernelPDE t (y - z)) * u z := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hpull]
  congr 1
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ heatKernelPDE s ((x - z) - y) * heatKernelPDE t y) z
  have hsub : (fun y : ℝ ↦ heatKernelPDE s (x - y) * heatKernelPDE t (y - z)) =
      fun y : ℝ ↦ heatKernelPDE s ((x - z) - (y - z)) * heatKernelPDE t (y - z) := by
    ext y; rw [sub_sub_sub_cancel_right]
  rw [hsub, hshift, heatKernelPDE_convolution_heatKernelPDE hs ht]

/-- Brownian expectation representation of `heatSemigroupPDE`: for `0 < t`, `u : ℝ → ℝ`, and
`x : ℝ`, $(G_t u)(x) = \int_{\mathbb{R}} u(x + z)\,\mathrm{d}\mathcal{N}(0, 2t)(z)$. -/
theorem heatSemigroupPDE_eq_integral_gaussianReal {t : ℝ} (ht : 0 < t) (u : ℝ → ℝ) (x : ℝ) :
    heatSemigroupPDE t u x = ∫ z : ℝ, u (x + z) ∂(gaussianReal 0 (2 * t).toNNReal) := by
  rw [← withDensity_heatKernelPDE_eq_gaussianReal ht,
    integral_withDensity_eq_integral_toReal_smul (measurable_heatKernelPDE t).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    heatSemigroupPDE_eq_integral_sub ht u x,
    ← integral_neg_eq_self (fun z : ℝ ↦ heatKernelPDE t z * u (x - z)) volume]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [heatKernelPDE_neg_right, sub_neg_eq_add, ENNReal.toReal_ofReal (heatKernelPDE_nonneg t z),
    smul_eq_mul]

/-- Second spatial moment of `heatKernelPDE s` for `0 < s`: `x ↦ x ^ 2 * heatKernelPDE s x` is
Lebesgue integrable on `ℝ` with integral `2 * s`. -/
theorem integral_sq_mul_heatKernelPDE {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x ^ 2 * heatKernelPDE s x) volume ∧
      ∫ x : ℝ, x ^ 2 * heatKernelPDE s x = 2 * s := by
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (heatKernelPDE s x)) :=
    (measurable_heatKernelPDE s).ennreal_ofReal
  have hf_lt : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal (heatKernelPDE s x) < (∞ : ℝ≥0∞) :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hμ := withDensity_heatKernelPDE_eq_gaussianReal hs
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (2 * s).toNNReal) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := (2 * s).toNNReal) 2
  have hint_g : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (2 * s).toNNReal) :=
    hmem.integrable_sq
  have hint : Integrable (fun x : ℝ ↦ x ^ 2 * heatKernelPDE s x) volume := by
    rw [← hμ, integrable_withDensity_iff hf_meas hf_lt] at hint_g
    refine hint_g.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (heatKernelPDE_nonneg s x)]
  refine ⟨hint, ?_⟩
  have hvar : Var[id; gaussianReal 0 (2 * s).toNNReal] = 2 * s := by
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  rw [← hμ, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt] at hvar
  rw [← hvar]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (heatKernelPDE_nonneg s x), smul_eq_mul, mul_comm]

/-- For `0 < s`, the spatial derivative `deriv (heatKernelPDE s)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_deriv_heatKernelPDE {s : ℝ} (hs : 0 < s) :
    Integrable (deriv (heatKernelPDE s)) volume := by
  have hdom : Integrable
      (fun x : ℝ ↦ (2 * s)⁻¹ * (x ^ 2 * heatKernelPDE s x + heatKernelPDE s x)) volume :=
    ((integral_sq_mul_heatKernelPDE hs).1.add (integrable_heatKernelPDE hs)).const_mul (2 * s)⁻¹
  have hmeas : AEStronglyMeasurable (deriv (heatKernelPDE s)) volume := by
    have heq : deriv (heatKernelPDE s) = fun x : ℝ ↦ -(x / (2 * s)) * heatKernelPDE s x :=
      funext (deriv_heatKernelPDE_space_eq hs)
    rw [heq]
    exact (((measurable_id.div_const (2 * s)).neg).mul
      (measurable_heatKernelPDE s)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [deriv_heatKernelPDE_space_eq hs x, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * s), abs_of_nonneg (heatKernelPDE_nonneg s x)]
  have hx : |x| ≤ x ^ 2 + 1 := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have hdiv : |x| / (2 * s) * heatKernelPDE s x = (2 * s)⁻¹ * (|x| * heatKernelPDE s x) := by
    ring
  rw [hdiv]
  have h1 : |x| * heatKernelPDE s x ≤ (x ^ 2 + 1) * heatKernelPDE s x :=
    mul_le_mul_of_nonneg_right hx (heatKernelPDE_nonneg s x)
  have h2 : (x ^ 2 + 1) * heatKernelPDE s x = x ^ 2 * heatKernelPDE s x + heatKernelPDE s x := by
    ring
  rw [h2] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma sqrt_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt u * Real.exp (-u) ≤ 1 := by
  have h1 : Real.sqrt u ≤ u + 1 := by
    have hsq := Real.sq_sqrt hu
    nlinarith [sq_nonneg (Real.sqrt u - 1), Real.sqrt_nonneg u]
  calc Real.sqrt u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (h1.trans (Real.add_one_le_exp u)) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma mul_exp_neg_le_one (u : ℝ) :
    u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma mul_sqrt_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    u * Real.sqrt u * Real.exp (-u) ≤ 3 := by
  have hpow : u * Real.sqrt u ≤ 1 + u ^ 2 := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hs1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
      nlinarith [Real.sqrt_nonneg u, sq_nonneg u]
    · have hsu : Real.sqrt u ≤ u := by
        have hsq : u ≤ u ^ 2 := by nlinarith
        calc Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hsq
          _ = u := Real.sqrt_sq hu
      nlinarith [Real.sqrt_nonneg u]
  have h1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu
  have h2 : u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu 2
  have h3 : u * Real.sqrt u ≤ 3 * Real.exp u := by linarith
  calc u * Real.sqrt u * Real.exp (-u) ≤ (3 * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 3 * (Real.exp u * Real.exp (-u)) := by ring
    _ = 3 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Global spatial derivative bound for `heatKernelPDE s` when `0 < s`:
$|\partial_x g(s, x)| \le (4\pi)^{-1/2} s^{-1}$ for all $x \in \mathbb{R}$. -/
theorem abs_deriv_heatKernelPDE_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |deriv (heatKernelPDE s) x| ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ) := by
  rw [deriv_heatKernelPDE_space_eq hs x, heatKernelPDE_of_pos hs x, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * s),
    abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))]
  set u : ℝ := x ^ 2 / (4 * s)
  have hu : 0 ≤ u := by positivity
  have hsqrt_u : Real.sqrt u = |x| / (2 * Real.sqrt s) := by
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt_4pis : Real.sqrt (4 * Real.pi * s) = Real.sqrt (4 * Real.pi) * Real.sqrt s :=
    Real.sqrt_mul (by positivity) s
  have h4pi : (4 * Real.pi) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (4 * Real.pi))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hs1 : s ^ (-1 : ℝ) = s⁻¹ := Real.rpow_neg_one s
  have hfactor : |x| / (2 * s) * (Real.exp (-x ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)) =
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ)) * (Real.sqrt u * Real.exp (-u)) := by
    rw [hsqrt_u, hsqrt_4pis, h4pi, hs1, show -x ^ 2 / (4 * s) = -u by dsimp [u]; ring]
    field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi)).ne']
  rw [hfactor]
  calc ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ)) * (Real.sqrt u * Real.exp (-u))
      ≤ ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_le_one hu) (by positivity)
    _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ) := mul_one _

/-- Uniform off-origin bound for `heatKernelPDE`: for `0 < δ`, `0 < s`, and `δ ≤ |x|`,
$g(s, x) \le 1 / (\delta \sqrt{\pi})$. -/
theorem heatKernelPDE_le_of_abs_ge {δ : ℝ} (hδ : 0 < δ) {s x : ℝ} (hs : 0 < s) (hx : δ ≤ |x|) :
    heatKernelPDE s x ≤ 1 / (δ * Real.sqrt Real.pi) := by
  rw [heatKernelPDE_of_pos hs x]
  set u : ℝ := δ ^ 2 / (4 * s)
  have hu : 0 ≤ u := by positivity
  have hsq : δ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hδ.le hx 2
  have hexp : Real.exp (-x ^ 2 / (4 * s)) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp [u]
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
  have hsqrt_u : Real.sqrt u = δ / (2 * Real.sqrt s) := by
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt_4pis : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  calc Real.exp (-x ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)
      ≤ Real.exp (-u) / Real.sqrt (4 * Real.pi * s) :=
        div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
    _ = (Real.sqrt u * Real.exp (-u)) / (δ * Real.sqrt Real.pi) := by
        rw [hsqrt_u, hsqrt_4pis]
        field_simp [hδ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hs).ne']
    _ ≤ 1 / (δ * Real.sqrt Real.pi) :=
        div_le_div_of_nonneg_right (sqrt_mul_exp_neg_le_one hu) (by positivity)

/-- Small-time off-origin decay of `heatKernelPDE`: for every `0 < δ`, there exists `C ≥ 0` such
that $g(s, x) \le C \sqrt{s}$ for all `0 < s` and `δ ≤ |x|`. -/
theorem heatKernelPDE_le_mul_sqrt_of_abs_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s x : ℝ}, 0 < s → δ ≤ |x| → heatKernelPDE s x ≤ C * Real.sqrt s := by
  refine ⟨2 / (δ ^ 2 * Real.sqrt Real.pi), by positivity, fun {s x} hs hx ↦ ?_⟩
  rw [heatKernelPDE_of_pos hs x]
  set u : ℝ := δ ^ 2 / (4 * s)
  have hsq : δ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hδ.le hx 2
  have hexp : Real.exp (-x ^ 2 / (4 * s)) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp [u]
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
  have hsqrt_4pis : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hfactor : Real.exp (-u) / Real.sqrt (4 * Real.pi * s) =
      (2 / (δ ^ 2 * Real.sqrt Real.pi) * Real.sqrt s) * (u * Real.exp (-u)) := by
    rw [hsqrt_4pis]
    have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    dsimp [u]
    field_simp [hδ.ne', hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hs).ne']
    nlinarith [hss]
  calc Real.exp (-x ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)
      ≤ Real.exp (-u) / Real.sqrt (4 * Real.pi * s) :=
        div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
    _ = (2 / (δ ^ 2 * Real.sqrt Real.pi) * Real.sqrt s) * (u * Real.exp (-u)) := hfactor
    _ ≤ (2 / (δ ^ 2 * Real.sqrt Real.pi) * Real.sqrt s) * 1 :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le_one u) (by positivity)
    _ = 2 / (δ ^ 2 * Real.sqrt Real.pi) * Real.sqrt s := mul_one _

/-- Uniform off-origin spatial derivative bound for `heatKernelPDE`: for every `0 < δ`, there
exists `C ≥ 0` such that $|\partial_x g(s, x)| \le C$ for all `0 < s` and `δ ≤ |x|`. -/
theorem abs_deriv_heatKernelPDE_le_of_abs_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s x : ℝ}, 0 < s → δ ≤ |x| → |deriv (heatKernelPDE s) x| ≤ C := by
  refine ⟨6 / (δ ^ 2 * Real.sqrt Real.pi), by positivity, fun {s x} hs hx ↦ ?_⟩
  have hx_pos : 0 < |x| := lt_of_lt_of_le hδ hx
  rw [deriv_heatKernelPDE_space_eq hs x, heatKernelPDE_of_pos hs x, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * s),
    abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))]
  set v : ℝ := x ^ 2 / (4 * s)
  have hv : 0 ≤ v := by positivity
  have hsqrt_v : Real.sqrt v = |x| / (2 * Real.sqrt s) := by
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt_4pis : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hfactor : |x| / (2 * s) * (Real.exp (-x ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)) =
      (2 / (|x| ^ 2 * Real.sqrt Real.pi)) * (v * Real.sqrt v * Real.exp (-v)) := by
    rw [hsqrt_v, hsqrt_4pis, show -x ^ 2 / (4 * s) = -v by dsimp [v]; ring]
    dsimp [v]
    rw [← sq_abs x]
    field_simp [hs.ne', hx_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr hs).ne']
    ring
  rw [hfactor]
  have hcoeff : 2 / (|x| ^ 2 * Real.sqrt Real.pi) ≤ 2 / (δ ^ 2 * Real.sqrt Real.pi) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hx 2) (Real.sqrt_nonneg _)
  calc (2 / (|x| ^ 2 * Real.sqrt Real.pi)) * (v * Real.sqrt v * Real.exp (-v))
      ≤ (2 / (|x| ^ 2 * Real.sqrt Real.pi)) * 3 :=
        mul_le_mul_of_nonneg_left (mul_sqrt_mul_exp_neg_le hv) (by positivity)
    _ ≤ (2 / (δ ^ 2 * Real.sqrt Real.pi)) * 3 :=
        mul_le_mul_of_nonneg_right hcoeff (by norm_num)
    _ = 6 / (δ ^ 2 * Real.sqrt Real.pi) := by ring

/-- Spatial derivative of `driftedHeatKernelPDE θ s` as a shifted derivative of
`heatKernelPDE s`. -/
theorem deriv_driftedHeatKernelPDE_space_eq (θ s x : ℝ) :
    deriv (driftedHeatKernelPDE θ s) x = deriv (heatKernelPDE s) (x - θ * s) :=
  deriv_comp_sub_const (heatKernelPDE s) (θ * s) x

/-- Uniform off-origin bound for `driftedHeatKernelPDE`: for every `θ : ℝ` and `0 < δ`, there
exists `C ≥ 0` such that $g^\theta(s, x) \le C$ for all `0 < s` and `δ ≤ |x|`. -/
theorem driftedHeatKernelPDE_le_of_abs_ge (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s x : ℝ}, 0 < s → δ ≤ |x| → driftedHeatKernelPDE θ s x ≤ C := by
  set s₀ : ℝ := δ / (2 * (|θ| + 1))
  have hs₀ : 0 < s₀ := by positivity
  refine ⟨max (1 / ((δ / 2) * Real.sqrt Real.pi)) (1 / Real.sqrt (4 * Real.pi * s₀)),
    le_trans (by positivity) (le_max_left _ _), fun {s x} hs hx ↦ ?_⟩
  rcases le_or_gt s s₀ with hle | hgt
  · have hdrift : |θ * s| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hs]
      have h1 : |θ| * s ≤ (|θ| + 1) * s₀ :=
        mul_le_mul (by linarith) hle hs.le (by positivity)
      have h2 : (|θ| + 1) * s₀ = δ / 2 := by
        dsimp [s₀]; field_simp [(by positivity : (0 : ℝ) < |θ| + 1).ne']
      linarith
    have hshift : δ / 2 ≤ |x - θ * s| := by
      have htri := abs_sub_abs_le_abs_sub x (θ * s)
      linarith
    exact (heatKernelPDE_le_of_abs_ge (half_pos hδ) hs hshift).trans (le_max_left _ _)
  · have h1 : driftedHeatKernelPDE θ s x ≤ 1 / Real.sqrt (4 * Real.pi * s) :=
      heatKernelPDE_le_inv_sqrt hs (x - θ * s)
    have h2 : 1 / Real.sqrt (4 * Real.pi * s) ≤ 1 / Real.sqrt (4 * Real.pi * s₀) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    exact (h1.trans h2).trans (le_max_right _ _)

/-- Uniform off-origin spatial derivative bound for `driftedHeatKernelPDE`: for every `θ : ℝ` and
`0 < δ`, there exists `C ≥ 0` such that $|\partial_x g^\theta(s, x)| \le C$ for all `0 < s` and
`δ ≤ |x|`. -/
theorem abs_deriv_driftedHeatKernelPDE_le_of_abs_ge (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {s x : ℝ}, 0 < s → δ ≤ |x| → |deriv (driftedHeatKernelPDE θ s) x| ≤ C := by
  set s₀ : ℝ := δ / (2 * (|θ| + 1))
  have hs₀ : 0 < s₀ := by positivity
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := abs_deriv_heatKernelPDE_le_of_abs_ge (half_pos hδ)
  set C₂ : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s₀ ^ (-1 : ℝ)
  refine ⟨max C₁ C₂, le_trans hC₁_nonneg (le_max_left _ _), fun {s x} hs hx ↦ ?_⟩
  rw [deriv_driftedHeatKernelPDE_space_eq θ s x]
  rcases le_or_gt s s₀ with hle | hgt
  · have hdrift : |θ * s| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hs]
      have h1 : |θ| * s ≤ (|θ| + 1) * s₀ :=
        mul_le_mul (by linarith) hle hs.le (by positivity)
      have h2 : (|θ| + 1) * s₀ = δ / 2 := by
        dsimp [s₀]; field_simp [(by positivity : (0 : ℝ) < |θ| + 1).ne']
      linarith
    have hshift : δ / 2 ≤ |x - θ * s| := by
      have htri := abs_sub_abs_le_abs_sub x (θ * s)
      linarith
    exact (hC₁ hs hshift).trans (le_max_left _ _)
  · have h1 := abs_deriv_heatKernelPDE_le hs (x - θ * s)
    have h2 : (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ) ≤ C₂ := by
      dsimp [C₂]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ hs₀ hgt.le
    exact (h1.trans h2).trans (le_max_right _ _)

/-! ### 2. Gradshteyn–Ryzhik power-exponential Bessel-$K$ integral and $K_{-1/2}$ closed form -/

private lemma rpow_image_Ioi {q : ℝ} (hq : 0 < q) : (fun x : ℝ ↦ x ^ q) '' Ioi 0 = Ioi 0 := by
  ext u
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ Real.rpow_pos_of_pos hx q,
    fun hu ↦ ⟨u ^ q⁻¹, Real.rpow_pos_of_pos hu _, ?_⟩⟩
  rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]

private lemma injOn_rpow_Ioi {q : ℝ} (hq : 0 < q) : InjOn (fun x : ℝ ↦ x ^ q) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : (x ^ q) ^ q⁻¹ = (y ^ q) ^ q⁻¹ := congrArg (· ^ q⁻¹) hxy
  rwa [← Real.rpow_mul (mem_Ioi.mp hx).le, ← Real.rpow_mul (mem_Ioi.mp hy).le,
    mul_inv_cancel₀ hq.ne', Real.rpow_one, Real.rpow_one] at h1

private lemma abs_deriv_rpow_smul_gigKernel_eq (ν : ℝ) {q α β x : ℝ}
    (hq : 0 < q) (hx : 0 < x) :
    |q * x ^ (q - 1)| •
        (q⁻¹ * ProbabilityTheory.gigKernel (ν / q) (2 * β) (2 * α) (x ^ q)) =
      x ^ (ν - 1) * Real.exp (-β * x ^ q - α * x ^ (-q)) := by
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  rw [smul_eq_mul, abs_of_pos (mul_pos hq (Real.rpow_pos_of_pos hx (q - 1))),
    ProbabilityTheory.gigKernel_of_pos (ν / q) (2 * β) (2 * α) hxq,
    ← Real.rpow_mul hx.le, show q * (ν / q - 1) = ν - q by field_simp [hq.ne']]
  have hpow : q * x ^ (q - 1) * (q⁻¹ * x ^ (ν - q)) = x ^ (ν - 1) := by
    calc q * x ^ (q - 1) * (q⁻¹ * x ^ (ν - q))
        = (q * q⁻¹) * (x ^ (q - 1) * x ^ (ν - q)) := by ring
      _ = x ^ (ν - 1) := by
          rw [mul_inv_cancel₀ hq.ne', one_mul, ← Real.rpow_add hx,
            show q - 1 + (ν - q) = ν - 1 by ring]
  have hexp : -(2 * β * x ^ q + 2 * α / x ^ q) / 2 = -β * x ^ q - α * x ^ (-q) := by
    rw [Real.rpow_neg hx.le]; field_simp [hxq.ne']; ring
  rw [hexp]
  linear_combination Real.exp (-β * x ^ q - α * x ^ (-q)) * hpow

/-- Integrability of the Gradshteyn–Ryzhik power-exponential integrand
$x \mapsto x^{\nu - 1} \exp(-\beta x^q - \alpha x^{-q})$ on $(0, \infty)$ for all
$\nu \in \mathbb{R}$ and $q, \alpha, \beta > 0$. -/
theorem integrableOn_rpow_mul_exp_neg_rpow_sub_rpow (ν : ℝ) {q α β : ℝ}
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-β * x ^ q - α * x ^ (-q))) (Ioi 0) := by
  have hgig : IntegrableOn
      (fun u : ℝ ↦ q⁻¹ * ProbabilityTheory.gigKernel (ν / q) (2 * β) (2 * α) u) (Ioi 0) :=
    (ProbabilityTheory.integrableOn_gigKernel_Ioi (ν / q)
      (by positivity : 0 < 2 * β) (by positivity : 0 < 2 * α)).const_mul q⁻¹
  rw [← rpow_image_Ioi hq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).hasDerivWithinAt)
    (injOn_rpow_Ioi hq)] at hgig
  exact hgig.congr_fun (fun x hx ↦ abs_deriv_rpow_smul_gigKernel_eq ν hq hx) measurableSet_Ioi

/-- **Gradshteyn–Ryzhik power-exponential Bessel-$K$ integral**: for all $\nu \in \mathbb{R}$ and
$q, \alpha, \beta > 0$,
$\int_0^\infty x^{\nu - 1} \exp(-\beta x^q - \alpha x^{-q})\,\mathrm{d}x =
  \frac{2}{q} (\alpha / \beta)^{\nu / (2q)} K_{\nu / q}(2\sqrt{\alpha\beta})$. -/
theorem integral_rpow_mul_exp_neg_rpow_sub_rpow (ν : ℝ) {q α β : ℝ}
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * Real.exp (-β * x ^ q - α * x ^ (-q)) =
      (2 / q) * (α / β) ^ (ν / (2 * q)) * Real.besselK (ν / q) (2 * Real.sqrt (α * β)) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).hasDerivWithinAt)
    (injOn_rpow_Ioi hq)
    (fun u : ℝ ↦ q⁻¹ * ProbabilityTheory.gigKernel (ν / q) (2 * β) (2 * α) u)
  rw [rpow_image_Ioi hq, integral_const_mul,
    ProbabilityTheory.integral_gigKernel_Ioi (ν / q) (by positivity) (by positivity),
    ProbabilityTheory.gigNormConst_def,
    setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ abs_deriv_rpow_smul_gigKernel_eq ν hq hx)] at hsub
  rw [← hsub]
  have hdiv : (2 * α) / (2 * β) = α / β := by field_simp
  have hexp_div : (ν / q) / 2 = ν / (2 * q) := by ring
  have hsqrt : Real.sqrt ((2 * β) * (2 * α)) = 2 * Real.sqrt (α * β) := by
    rw [show (2 * β) * (2 * α) = 4 * (α * β) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [hdiv, hexp_div, hsqrt]
  ring

/-- Half-integer closed form $K_{-1/2}(x) = \sqrt{\pi / (2x)} e^{-x}$ for $x > 0$. -/
theorem besselK_neg_one_half {x : ℝ} (hx : 0 < x) :
    Real.besselK (-1 / 2) x = Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left, Real.besselK_one_half hx]

private lemma heatKernelPDE_mul_exp_div_eq_rpow {y : ℝ} (hy : 0 < y) (b z : ℝ) :
    heatKernelPDE y z * (Real.exp (-b * y) / y) =
      (2 * Real.sqrt Real.pi)⁻¹ *
        (y ^ (-1 / 2 - 1 : ℝ) * Real.exp (-b * y ^ (1 : ℝ) - (z ^ 2 / 4) * y ^ (-1 : ℝ))) := by
  rw [heatKernelPDE_of_pos hy z]
  have hsqrt : Real.sqrt (4 * Real.pi * y) = 2 * Real.sqrt Real.pi * y ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_eq_rpow y]
  have hypow : (y ^ (1 / 2 : ℝ))⁻¹ * y⁻¹ = y ^ (-1 / 2 - 1 : ℝ) := by
    rw [← Real.rpow_neg hy.le, ← Real.rpow_neg_one, ← Real.rpow_add hy]
    congr 1; ring
  have hexp : Real.exp (-z ^ 2 / (4 * y)) * Real.exp (-b * y) =
      Real.exp (-b * y ^ (1 : ℝ) - (z ^ 2 / 4) * y ^ (-1 : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_one, Real.rpow_neg_one]
    congr 1; field_simp [hy.ne']; ring
  rw [hsqrt]
  calc Real.exp (-z ^ 2 / (4 * y)) / (2 * Real.sqrt Real.pi * y ^ (1 / 2 : ℝ)) *
        (Real.exp (-b * y) / y)
      = (2 * Real.sqrt Real.pi)⁻¹ * (((y ^ (1 / 2 : ℝ))⁻¹ * y⁻¹) *
          (Real.exp (-z ^ 2 / (4 * y)) * Real.exp (-b * y))) := by
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hy.ne',
          (Real.rpow_pos_of_pos hy (1 / 2)).ne']
    _ = (2 * Real.sqrt Real.pi)⁻¹ *
          (y ^ (-1 / 2 - 1 : ℝ) * Real.exp (-b * y ^ (1 : ℝ) - (z ^ 2 / 4) * y ^ (-1 : ℝ))) := by
        rw [hypow, hexp]

/-- Integrability of the Gamma-subordinated Brownian jump-kernel integrand
$y \mapsto g(y, z) e^{-b y} / y$ on $(0, \infty)$ for $b > 0$ and $z \ne 0$. -/
theorem integrableOn_heatKernelPDE_mul_exp_div_Ioi {b z : ℝ} (hb : 0 < b) (hz : z ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ heatKernelPDE y z * (Real.exp (-b * y) / y)) (Ioi 0) := by
  have hz2 : 0 < z ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hz) (by norm_num)
  exact IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_neg_rpow_sub_rpow (-1 / 2) one_pos hz2 hb).const_mul
      (2 * Real.sqrt Real.pi)⁻¹)
    (fun y hy ↦ (heatKernelPDE_mul_exp_div_eq_rpow hy b z).symm) measurableSet_Ioi

/-- **Subordinated heat-to-jump-kernel identity**: for $b > 0$ and $z \ne 0$,
$\int_0^\infty g(y, z) \frac{e^{-b y}}{y}\,\mathrm{d}y = \frac{e^{-\sqrt{b}|z|}}{|z|}$. -/
theorem integral_heatKernelPDE_mul_exp_div_Ioi {b z : ℝ} (hb : 0 < b) (hz : z ≠ 0) :
    ∫ y in Ioi (0 : ℝ), heatKernelPDE y z * (Real.exp (-b * y) / y) =
      Real.exp (-Real.sqrt b * |z|) / |z| := by
  have hz_abs : 0 < |z| := abs_pos.mpr hz
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hz2 : 0 < z ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hz) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ heatKernelPDE_mul_exp_div_eq_rpow hy b z),
    integral_const_mul,
    integral_rpow_mul_exp_neg_rpow_sub_rpow (-1 / 2) one_pos hz2 hb]
  have harg : 2 * Real.sqrt (z ^ 2 / 4 * b) = |z| * Real.sqrt b := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  rw [div_one, show (-1 / 2 : ℝ) / (2 * 1) = -1 / 4 by ring,
    show (-1 / 2 : ℝ) / 1 = -1 / 2 by ring, harg,
    besselK_neg_one_half (mul_pos hz_abs hsb)]
  have hpref : (2 * Real.sqrt Real.pi)⁻¹ *
      (2 * (z ^ 2 / 4 / b) ^ (-1 / 4 : ℝ) *
        Real.sqrt (Real.pi / (2 * (|z| * Real.sqrt b)))) = |z|⁻¹ := by
    have hsq : z ^ 2 / 4 / b = (|z| / (2 * Real.sqrt b)) ^ 2 := by
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hb.le]; ring
    have hpow : (z ^ 2 / 4 / b) ^ (-1 / 4 : ℝ) =
        Real.sqrt (2 * Real.sqrt b / |z|) := by
      rw [hsq, ← Real.rpow_natCast (|z| / (2 * Real.sqrt b)),
        ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
    rw [hpow, mul_assoc 2,
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.sqrt b / |z|),
      show 2 * Real.sqrt b / |z| * (Real.pi / (2 * (|z| * Real.sqrt b))) =
        Real.pi / |z| ^ 2 by field_simp [hz_abs.ne', hsb.ne'],
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hz_abs.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hz_abs.ne']
  calc (2 * Real.sqrt Real.pi)⁻¹ *
        (2 * (z ^ 2 / 4 / b) ^ (-1 / 4 : ℝ) *
          (Real.sqrt (Real.pi / (2 * (|z| * Real.sqrt b))) * Real.exp (-(|z| * Real.sqrt b))))
      = ((2 * Real.sqrt Real.pi)⁻¹ *
          (2 * (z ^ 2 / 4 / b) ^ (-1 / 4 : ℝ) *
            Real.sqrt (Real.pi / (2 * (|z| * Real.sqrt b))))) *
          Real.exp (-Real.sqrt b * |z|) := by
        rw [show -(|z| * Real.sqrt b) = -Real.sqrt b * |z| by ring]; ring
    _ = Real.exp (-Real.sqrt b * |z|) / |z| := by
        rw [hpref, div_eq_inv_mul]

/-! ### 3. Scaled Bessel-$K$ spatial differential equation on $\mathbb{R} \setminus \{0\}$ -/

/-- Scaled modified Bessel kernel $|x|^\nu K_\nu(|x|\sqrt{b})$ appearing in the spatial
representation of the Variance Gamma probability density. -/
noncomputable def scaledAbsBesselK (ν b x : ℝ) : ℝ :=
  |x| ^ ν * Real.besselK ν (|x| * Real.sqrt b)

/-- Unfolds `scaledAbsBesselK` to $|x|^\nu K_\nu(|x|\sqrt{b})$. -/
theorem scaledAbsBesselK_def (ν b x : ℝ) :
    scaledAbsBesselK ν b x = |x| ^ ν * Real.besselK ν (|x| * Real.sqrt b) :=
  rfl

@[grind =]
theorem scaledAbsBesselK_apply (ν b x : ℝ) :
    scaledAbsBesselK ν b x = |x| ^ ν * Real.besselK ν (|x| * Real.sqrt b) :=
  rfl

@[simp, grind =]
theorem scaledAbsBesselK_neg_right (ν b x : ℝ) :
    scaledAbsBesselK ν b (-x) = scaledAbsBesselK ν b x := by
  simp [scaledAbsBesselK_def]

private lemma contDiffAt_scaledAbsBesselK_of_pos (ν : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (scaledAbsBesselK ν b) x := by
  have hc : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hev : scaledAbsBesselK ν b =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ ν * Real.besselK ν (y * Real.sqrt b) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [scaledAbsBesselK_def, abs_of_pos hy]
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y ^ ν) x :=
    contDiffAt_id.rpow_const_of_ne hx.ne'
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.besselK ν (y * Real.sqrt b)) x :=
    ((Real.contDiffOn_besselK_Ioi ν).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hx hc))).comp x (contDiffAt_id.mul contDiffAt_const)
  exact (h1.mul h2).congr_of_eventuallyEq hev

/-- For `ν : ℝ`, `0 < b`, and `x ≠ 0`, `scaledAbsBesselK ν b` is $C^\infty$-smooth at `x`. -/
theorem contDiffAt_scaledAbsBesselK (ν : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (scaledAbsBesselK ν b) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have heq : scaledAbsBesselK ν b = fun y : ℝ ↦ scaledAbsBesselK ν b (-y) :=
      funext fun y ↦ (scaledAbsBesselK_neg_right ν b y).symm
    rw [heq]
    exact (contDiffAt_scaledAbsBesselK_of_pos ν hb (neg_pos.mpr hneg)).comp x contDiffAt_id.neg
  · exact contDiffAt_scaledAbsBesselK_of_pos ν hb hpos

private lemma hasDerivAt_besselK_eq_neg_sub_local (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Real.besselK ν) (-(ν / z * Real.besselK ν z) - Real.besselK (ν - 1) z) z :=
  (Real.hasDerivAt_besselK ν hz).congr_deriv
    (by linear_combination -(Real.besselK_add_one_sub_besselK_sub_one ν hz) / 2)

private lemma hasDerivAt_besselK_eq_sub_local (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Real.besselK ν) (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z) z :=
  (Real.hasDerivAt_besselK ν hz).congr_deriv
    (by linear_combination (Real.besselK_add_one_sub_besselK_sub_one ν hz) / 2)

private lemma hasDerivAt_scaledAbsBesselK_of_pos (ν : ℝ) {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    HasDerivAt (scaledAbsBesselK ν b)
      (-Real.sqrt b * y ^ ν * Real.besselK (ν - 1) (y * Real.sqrt b)) y := by
  have hc : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hyc : 0 < y * Real.sqrt b := mul_pos hy hc
  have hev : scaledAbsBesselK ν b =ᶠ[𝓝 y]
      fun z : ℝ ↦ z ^ ν * Real.besselK ν (z * Real.sqrt b) := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    rw [scaledAbsBesselK_def, abs_of_pos hz]
  have hp : HasDerivAt (fun z : ℝ ↦ z ^ ν) (ν * y ^ (ν - 1)) y := by
    simpa using (Real.hasDerivAt_rpow_const (x := y) (p := ν) (Or.inl hy.ne'))
  have hK : HasDerivAt (fun z : ℝ ↦ Real.besselK ν (z * Real.sqrt b))
      ((-(ν / (y * Real.sqrt b) * Real.besselK ν (y * Real.sqrt b)) -
          Real.besselK (ν - 1) (y * Real.sqrt b)) * Real.sqrt b) y :=
    (hasDerivAt_besselK_eq_neg_sub_local ν hyc).comp y
      ((hasDerivAt_id y).mul_const (Real.sqrt b)) |>.congr_deriv (by simp)
  refine ((hp.mul hK).congr_of_eventuallyEq hev).congr_deriv ?_
  have hypow : y ^ ν / y = y ^ (ν - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy, sub_eq_add_neg]
  have hcancel : y ^ ν * (-(ν / (y * Real.sqrt b) * Real.besselK ν (y * Real.sqrt b)) *
      Real.sqrt b) = -(ν * y ^ (ν - 1) * Real.besselK ν (y * Real.sqrt b)) := by
    calc y ^ ν * (-(ν / (y * Real.sqrt b) * Real.besselK ν (y * Real.sqrt b)) * Real.sqrt b)
        = -(ν * (y ^ ν / y) * Real.besselK ν (y * Real.sqrt b)) := by
            field_simp [hy.ne', hc.ne']
      _ = -(ν * y ^ (ν - 1) * Real.besselK ν (y * Real.sqrt b)) := by rw [hypow]
  linear_combination hcancel

private lemma hasDerivAt_deriv_scaledAbsBesselK_of_pos (ν : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (deriv (scaledAbsBesselK ν b))
      (-Real.sqrt b * (ν * x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b) +
        x ^ ν * (((ν - 1) / (x * Real.sqrt b) * Real.besselK (ν - 1) (x * Real.sqrt b) -
          Real.besselK ν (x * Real.sqrt b)) * Real.sqrt b))) x := by
  have hc : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hxc : 0 < x * Real.sqrt b := mul_pos hx hc
  have hd1_ev : deriv (scaledAbsBesselK ν b) =ᶠ[𝓝 x]
      fun y : ℝ ↦ -Real.sqrt b * (y ^ ν * Real.besselK (ν - 1) (y * Real.sqrt b)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [(hasDerivAt_scaledAbsBesselK_of_pos ν hb hy).deriv, mul_assoc]
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * x ^ (ν - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (x := x) (p := ν) (Or.inl hx.ne'))
  have hK : HasDerivAt (fun y : ℝ ↦ Real.besselK (ν - 1) (y * Real.sqrt b))
      ((((ν - 1) / (x * Real.sqrt b) * Real.besselK (ν - 1) (x * Real.sqrt b) -
        Real.besselK ν (x * Real.sqrt b))) * Real.sqrt b) x := by
    have hd := (hasDerivAt_besselK_eq_sub_local (ν - 1) hxc).comp x
      ((hasDerivAt_id x).mul_const (Real.sqrt b))
    rw [sub_add_cancel] at hd
    exact hd.congr_deriv (by simp)
  exact ((hp.mul hK).const_mul (-Real.sqrt b)).congr_of_eventuallyEq hd1_ev

private lemma deriv_deriv_scaledAbsBesselK_of_pos (ν : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : 0 < x) :
    deriv (deriv (scaledAbsBesselK ν b)) x =
      b * scaledAbsBesselK ν b x -
        Real.sqrt b * (2 * ν - 1) * scaledAbsBesselK (ν - 1) b x := by
  have hc : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [(hasDerivAt_deriv_scaledAbsBesselK_of_pos ν hb hx).deriv,
    scaledAbsBesselK_def, scaledAbsBesselK_def, abs_of_pos hx]
  have hxpow : x ^ ν / x = x ^ (ν - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx, sub_eq_add_neg]
  have hcsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  have h1 : x ^ ν * (((ν - 1) / (x * Real.sqrt b) * Real.besselK (ν - 1) (x * Real.sqrt b) -
        Real.besselK ν (x * Real.sqrt b)) * Real.sqrt b) =
      (ν - 1) * (x ^ ν / x) * Real.besselK (ν - 1) (x * Real.sqrt b) -
        Real.sqrt b * x ^ ν * Real.besselK ν (x * Real.sqrt b) := by
    field_simp [hx.ne', hc.ne']
  rw [h1, hxpow]
  calc -Real.sqrt b * (ν * x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b) +
        ((ν - 1) * x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b) -
          Real.sqrt b * x ^ ν * Real.besselK ν (x * Real.sqrt b)))
      = (Real.sqrt b * Real.sqrt b) * (x ^ ν * Real.besselK ν (x * Real.sqrt b)) -
          Real.sqrt b * (2 * ν - 1) *
            (x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b)) := by ring
    _ = b * (x ^ ν * Real.besselK ν (x * Real.sqrt b)) -
          Real.sqrt b * (2 * ν - 1) *
            (x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b)) := by rw [hcsq]

private lemma deriv_scaledAbsBesselK_neg_of_neg (ν : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : x < 0) :
    deriv (scaledAbsBesselK ν b) x = -deriv (scaledAbsBesselK ν b) (-x) := by
  have hpos := hasDerivAt_scaledAbsBesselK_of_pos ν hb (neg_pos.mpr hx)
  have hcomp : HasDerivAt (scaledAbsBesselK ν b ∘ fun z : ℝ ↦ -z)
      (-deriv (scaledAbsBesselK ν b) (-x)) x :=
    (hpos.comp x (hasDerivAt_id' x).neg).congr_deriv (by rw [hpos.deriv]; ring)
  have heq : (scaledAbsBesselK ν b ∘ fun z : ℝ ↦ -z) = scaledAbsBesselK ν b :=
    funext (scaledAbsBesselK_neg_right ν b)
  rw [heq] at hcomp
  exact hcomp.deriv

private lemma deriv_deriv_scaledAbsBesselK_neg_of_neg (ν : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : x < 0) :
    deriv (deriv (scaledAbsBesselK ν b)) x = deriv (deriv (scaledAbsBesselK ν b)) (-x) := by
  have hd1_ev : deriv (scaledAbsBesselK ν b) =ᶠ[𝓝 x]
      fun w : ℝ ↦ -deriv (scaledAbsBesselK ν b) (-w) := by
    filter_upwards [eventually_lt_nhds hx] with w hw using
      deriv_scaledAbsBesselK_neg_of_neg ν hb hw
  have hd2 := hasDerivAt_deriv_scaledAbsBesselK_of_pos ν hb (neg_pos.mpr hx)
  have hcomp : HasDerivAt (deriv (scaledAbsBesselK ν b))
      (deriv (deriv (scaledAbsBesselK ν b)) (-x)) x :=
    (((hd2.comp x (hasDerivAt_id' x).neg).neg).congr_of_eventuallyEq hd1_ev).congr_deriv
      (by rw [hd2.deriv]; ring)
  exact hcomp.deriv

/-- Exact second spatial derivative recurrence for `scaledAbsBesselK` on `ℝ \ {0}`:
for all `ν : ℝ`, `0 < b`, and `x ≠ 0`,
`deriv (deriv (scaledAbsBesselK ν b)) x = b * scaledAbsBesselK ν b x -`
`Real.sqrt b * (2 * ν - 1) * scaledAbsBesselK (ν - 1) b x`. -/
theorem deriv_deriv_scaledAbsBesselK (ν : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x ≠ 0) :
    deriv (deriv (scaledAbsBesselK ν b)) x =
      b * scaledAbsBesselK ν b x -
        Real.sqrt b * (2 * ν - 1) * scaledAbsBesselK (ν - 1) b x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [deriv_deriv_scaledAbsBesselK_neg_of_neg ν hb hneg,
      deriv_deriv_scaledAbsBesselK_of_pos ν hb (neg_pos.mpr hneg),
      scaledAbsBesselK_neg_right, scaledAbsBesselK_neg_right]
  · exact deriv_deriv_scaledAbsBesselK_of_pos ν hb hpos

private lemma mul_deriv_deriv_scaledAbsBesselK_sub_of_pos (ν : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : 0 < x) :
    x * deriv (deriv (scaledAbsBesselK ν b)) x -
        (2 * ν - 1) * deriv (scaledAbsBesselK ν b) x -
        b * x * scaledAbsBesselK ν b x = 0 := by
  rw [deriv_deriv_scaledAbsBesselK_of_pos ν hb hx,
    (hasDerivAt_scaledAbsBesselK_of_pos ν hb hx).deriv,
    scaledAbsBesselK_def (ν - 1), abs_of_pos hx]
  have hxpow : x * x ^ (ν - 1) = x ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  calc x * (b * scaledAbsBesselK ν b x -
        Real.sqrt b * (2 * ν - 1) * (x ^ (ν - 1) * Real.besselK (ν - 1) (x * Real.sqrt b))) -
        (2 * ν - 1) * (-Real.sqrt b * x ^ ν * Real.besselK (ν - 1) (x * Real.sqrt b)) -
        b * x * scaledAbsBesselK ν b x
      = Real.sqrt b * (2 * ν - 1) * (x ^ ν - x * x ^ (ν - 1)) *
          Real.besselK (ν - 1) (x * Real.sqrt b) := by ring
    _ = 0 := by rw [hxpow]; ring

/-- **Spatial differential equation for `scaledAbsBesselK` on $\mathbb{R} \setminus \{0\}$**:
for all $\nu \in \mathbb{R}$, $b > 0$, and $x \ne 0$, the function
$w(x) = |x|^\nu K_\nu(|x|\sqrt{b})$ satisfies
$x w''(x) - (2\nu - 1) w'(x) - b x w(x) = 0$. -/
theorem mul_deriv_deriv_scaledAbsBesselK_sub (ν : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x ≠ 0) :
    x * deriv (deriv (scaledAbsBesselK ν b)) x -
      (2 * ν - 1) * deriv (scaledAbsBesselK ν b) x -
      b * x * scaledAbsBesselK ν b x = 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [deriv_deriv_scaledAbsBesselK_neg_of_neg ν hb hneg,
      deriv_scaledAbsBesselK_neg_of_neg ν hb hneg, ← scaledAbsBesselK_neg_right ν b x]
    linear_combination -mul_deriv_deriv_scaledAbsBesselK_sub_of_pos ν hb (neg_pos.mpr hneg)
  · exact mul_deriv_deriv_scaledAbsBesselK_sub_of_pos ν hb hpos

end Papers.arxiv_2210_09816
