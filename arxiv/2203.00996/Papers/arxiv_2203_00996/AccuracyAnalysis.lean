module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import Papers.arxiv_2203_00996.ConvolutionQuadrature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Standard vs Modified Convolution Quadrature Accuracy and $K_0$ Asymptotics

This module formalizes Section 5 of Aldahham and Banjai (`arXiv:2203.00996v1`, lines 367–389),
comparing the time-discretization error of standard versus modified convolution quadrature (CQ)
on the 3D exponential Laplace kernel $e^{-s r}$ and establishing the large-argument asymptotic of
Macdonald's modified Bessel function $K_0$ used in the 2D argument. All results are proved under
standard Lean axioms.

## Main declarations

* **Closed right-half-plane A-stability for `bdf2Symbol` and `trapezoidalSymbol`**:
  `re_bdf2Symbol_nonneg_of_norm_le_one`, `re_bdf2Symbol_exp_neg_nonneg`,
  `re_trapezoidalSymbol_nonneg_of_norm_le_one`, `re_trapezoidalSymbol_exp_neg_nonneg`.
* **Standard CQ 3D exponential error chain**:
  `norm_exp_neg_sub_exp_neg_discrete_le`, `norm_mul_sub_cqDiscreteSymbol_le`,
  `standardCQ_exp_error_chain`, `standardCQ_bdf2_exp_error_chain`,
  `standardCQ_trapezoidal_exp_error_chain`, `standardCQ_imagFreq_wavelength_bound`,
  `standardCQ_bdf2_imagFreq_wavelength_bound`,
  `standardCQ_trapezoidal_imagFreq_wavelength_bound`.
* **Modified CQ 3D exponential error chain**:
  `modifiedCQ_exp_error_chain`, `modifiedCQ_bdf2_exp_error_chain`,
  `modifiedCQ_trapezoidal_exp_error_chain`, `modifiedCQ_delay_panel_bound`,
  `modifiedCQ_imagFreq_uniform_bound`, `modifiedCQ_bdf2_imagFreq_uniform_bound`,
  `modifiedCQ_trapezoidal_imagFreq_uniform_bound`.
* **Large-argument asymptotic of $K_0$**:
  `tendsto_real_besselK_zero_div_asymptotic`,
  `tendsto_complex_besselK_zero_ofReal_div_asymptotic`,
  `tendsto_complex_besselK_zero_sector_asymptotic`,
  `tendsto_complex_besselK_zero_sector`.

## Source correspondence

* `template.tex`, Section 5 (lines 367–389):
  * Lines 368–374: `norm_exp_neg_sub_exp_neg_discrete_le`, `norm_mul_sub_cqDiscreteSymbol_le`,
    `standardCQ_exp_error_chain`, `standardCQ_bdf2_exp_error_chain`,
    `standardCQ_trapezoidal_exp_error_chain`, `standardCQ_imagFreq_wavelength_bound`.
  * Lines 375–383: `modifiedCQ_exp_error_chain`, `modifiedCQ_bdf2_exp_error_chain`,
    `modifiedCQ_trapezoidal_exp_error_chain`, `modifiedCQ_delay_panel_bound`,
    `modifiedCQ_imagFreq_uniform_bound`.
  * Lines 385–388: `tendsto_real_besselK_zero_div_asymptotic`,
    `tendsto_complex_besselK_zero_ofReal_div_asymptotic`,
    `tendsto_complex_besselK_zero_sector_asymptotic`, `tendsto_complex_besselK_zero_sector`.

## Formalization Notes

None in Section 5 (`arXiv:2203.00996v1`). Note that `Complex.besselK` is defined via Schläfli's
integral on $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ ($|\arg z| < \pi/2$), so the complex
asymptotic `tendsto_complex_besselK_zero_sector_asymptotic` is proved on every closed sector
$\mathrm{Re}\,z \ge \delta \|z\|$ ($\delta > 0$) inside the open right half-plane.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2203_00996

/-! ### Closed Right-Half-Plane A-Stability and Exponential Lipschitz Lemma -/

private lemma norm_exp_sub_exp_le_of_re_nonpos {u v : ℂ} (hu : u.re ≤ 0) (hv : v.re ≤ 0) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ : ℝ ↦ Complex.exp (v + (τ : ℂ) * (u - v)))
        (Complex.exp (v + (t : ℂ) * (u - v)) * (u - v)) (Icc 0 1) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ v + (τ : ℂ) * (u - v)) (u - v) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u - v)).const_add v
    exact hlin.cexp.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖Complex.exp (v + (t : ℂ) * (u - v)) * (u - v)‖ ≤ ‖u - v‖ := fun t ht ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : (v + (t : ℂ) * (u - v)).re ≤ 0 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, zero_mul, sub_zero]
      nlinarith [ht.1, ht.2]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    (right_mem_Icc.mpr zero_le_one)

/-- Closed unit-disk A-stability of `bdf2Symbol`: $\mathrm{Re}\,\delta_{\mathrm{BDF2}}(\zeta) \ge 0$
for all $\|\zeta\| \le 1$. -/
theorem re_bdf2Symbol_nonneg_of_norm_le_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    0 ≤ (bdf2Symbol ζ).re := by
  rw [re_bdf2Symbol_eq]
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  nlinarith [sq_nonneg (1 - ζ.re)]

/-- Closed right-half-plane A-stability of `bdf2Symbol` in $z$:
$\mathrm{Re}\,\delta_{\mathrm{BDF2}}(e^{-z}) \ge 0$ for $\mathrm{Re}\,z \ge 0$. -/
theorem re_bdf2Symbol_exp_neg_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (bdf2Symbol (Complex.exp (-z))).re := by
  refine re_bdf2Symbol_nonneg_of_norm_le_one ?_
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
  linarith

/-- Closed unit-disk A-stability of `trapezoidalSymbol`:
$\mathrm{Re}\,\delta_{\mathrm{trap}}(\zeta) \ge 0$ for every $\|\zeta\| \le 1$ (including
$\zeta = -1$, where totalized division gives $0$). -/
theorem re_trapezoidalSymbol_nonneg_of_norm_le_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    0 ≤ (trapezoidalSymbol ζ).re := by
  rw [re_trapezoidalSymbol_eq]
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  exact div_nonneg (by linarith) (sq_nonneg _)

/-- Closed right-half-plane A-stability of `trapezoidalSymbol` in $z$:
$\mathrm{Re}\,\delta_{\mathrm{trap}}(e^{-z}) \ge 0$ for $\mathrm{Re}\,z \ge 0$. -/
theorem re_trapezoidalSymbol_exp_neg_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (trapezoidalSymbol (Complex.exp (-z))).re := by
  refine re_trapezoidalSymbol_nonneg_of_norm_le_one ?_
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
  linarith

/-! ### Standard CQ Exponential Kernel Error Chain -/

/-- First inequality of the Section 5 3D standard CQ chain: when $r \ge 0$, $\Delta t > 0$,
$\mathrm{Re}\,s \ge 0$, and $\mathrm{Re}\,\delta(e^{-s \Delta t}) \ge 0$, both $-s r$ and
$-s^{\Delta t} r$ lie in the closed left half-plane where $z \mapsto e^z$ is $1$-Lipschitz, giving
$\|e^{-s r} - e^{-s^{\Delta t} r}\| \le r \|s - s^{\Delta t}\|$. -/
theorem norm_exp_neg_sub_exp_neg_discrete_le {δ : ℂ → ℂ} {r dt : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re)
    (hre : 0 ≤ (δ (Complex.exp (-s * (dt : ℂ)))).re) :
    ‖Complex.exp (-s * (r : ℂ)) - Complex.exp (-cqDiscreteSymbol δ dt s * (r : ℂ))‖ ≤
      r * ‖s - cqDiscreteSymbol δ dt s‖ := by
  have hu : (-s * (r : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hv : (-cqDiscreteSymbol δ dt s * (r : ℂ)).re ≤ 0 := by
    rw [cqDiscreteSymbol_def]
    have hdt_re : (δ (Complex.exp (-s * (dt : ℂ))) / (dt : ℂ)).re =
        (δ (Complex.exp (-s * (dt : ℂ)))).re / dt := by
      simp [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hdt_re]
    have hpos : 0 ≤ (δ (Complex.exp (-s * (dt : ℂ)))).re / dt := div_nonneg hre hdt.le
    nlinarith
  calc ‖Complex.exp (-s * (r : ℂ)) - Complex.exp (-cqDiscreteSymbol δ dt s * (r : ℂ))‖
      ≤ ‖(-s * (r : ℂ)) - (-cqDiscreteSymbol δ dt s * (r : ℂ))‖ :=
        norm_exp_sub_exp_le_of_re_nonpos hu hv
    _ = r * ‖s - cqDiscreteSymbol δ dt s‖ := by
        rw [show (-s * (r : ℂ)) - (-cqDiscreteSymbol δ dt s * (r : ℂ)) =
          -(r : ℂ) * (s - cqDiscreteSymbol δ dt s) by ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Second inequality of the Section 5 3D standard CQ chain: if
$\|\delta(e^{-s \Delta t}) - s \Delta t\| \le C_0 \|s \Delta t\|^3$, then for $r \ge 0$ and
$\Delta t > 0$,
$r \|s - s^{\Delta t}\| \le C_0 \|r s\| \|s \Delta t\|^2$. -/
theorem norm_mul_sub_cqDiscreteSymbol_le {δ : ℂ → ℂ} {C₀ r dt : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hdt : 0 < dt)
    (hord : ‖δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)‖ ≤ C₀ * ‖s * (dt : ℂ)‖ ^ 3) :
    r * ‖s - cqDiscreteSymbol δ dt s‖ ≤ C₀ * ‖(r : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  have hsub : s - cqDiscreteSymbol δ dt s =
      -(δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)) / (dt : ℂ) := by
    rw [cqDiscreteSymbol_def]; field_simp [hdtC]; ring
  rw [hsub, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hdt.le]
  have hdiv : ‖δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)‖ / dt ≤
      C₀ * ‖s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
    rw [div_le_iff₀ hdt]
    have hnorm_dt : C₀ * ‖s * (dt : ℂ)‖ ^ 3 = C₀ * ‖s‖ * ‖s * (dt : ℂ)‖ ^ 2 * dt := by
      rw [pow_succ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdt.le]; ring
    linarith [hord, hnorm_dt]
  calc r * (‖δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)‖ / dt)
      ≤ r * (C₀ * ‖s‖ * ‖s * (dt : ℂ)‖ ^ 2) := mul_le_mul_of_nonneg_left hdiv hr
    _ = C₀ * ‖(r : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
        have hrs : ‖(r : ℂ) * s‖ = r * ‖s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
        rw [hrs]; ring

/-- **Standard CQ 3D exponential kernel error chain** (Section 5, line 370): combines both steps of
$|e^{-s r} - e^{-s^{\Delta t} r}| \le r |s - s^{\Delta t}| \le C_0 |r s| |s \Delta t|^2$. -/
theorem standardCQ_exp_error_chain {δ : ℂ → ℂ} {C₀ r dt : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re)
    (hre : 0 ≤ (δ (Complex.exp (-s * (dt : ℂ)))).re)
    (hord : ‖δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)‖ ≤ C₀ * ‖s * (dt : ℂ)‖ ^ 3) :
    ‖Complex.exp (-s * (r : ℂ)) - Complex.exp (-cqDiscreteSymbol δ dt s * (r : ℂ))‖ ≤
        r * ‖s - cqDiscreteSymbol δ dt s‖ ∧
      r * ‖s - cqDiscreteSymbol δ dt s‖ ≤ C₀ * ‖(r : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 :=
  ⟨norm_exp_neg_sub_exp_neg_discrete_le hr hdt hs hre,
    norm_mul_sub_cqDiscreteSymbol_le hr hdt hord⟩

/-- Unconditional specialization of `standardCQ_exp_error_chain` to `bdf2Symbol` (`C₀ = 2`,
`‖s Δt‖ ≤ 1`). -/
theorem standardCQ_bdf2_exp_error_chain {r dt : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re) (hstep : ‖s * (dt : ℂ)‖ ≤ 1) :
    ‖Complex.exp (-s * (r : ℂ)) -
        Complex.exp (-cqDiscreteSymbol bdf2Symbol dt s * (r : ℂ))‖ ≤
        r * ‖s - cqDiscreteSymbol bdf2Symbol dt s‖ ∧
      r * ‖s - cqDiscreteSymbol bdf2Symbol dt s‖ ≤
        2 * ‖(r : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hre : 0 ≤ (s * (dt : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hs hdt.le
  exact standardCQ_exp_error_chain hr hdt hs
    (by simpa [neg_mul] using re_bdf2Symbol_exp_neg_nonneg hre)
    (by simpa [neg_mul] using norm_bdf2Symbol_exp_neg_sub_le hstep)

/-- Unconditional specialization of `standardCQ_exp_error_chain` to `trapezoidalSymbol` (`C₀ = 2`,
`‖s Δt‖ ≤ 1 / 2`). -/
theorem standardCQ_trapezoidal_exp_error_chain {r dt : ℝ} {s : ℂ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re) (hstep : ‖s * (dt : ℂ)‖ ≤ 1 / 2) :
    ‖Complex.exp (-s * (r : ℂ)) -
        Complex.exp (-cqDiscreteSymbol trapezoidalSymbol dt s * (r : ℂ))‖ ≤
        r * ‖s - cqDiscreteSymbol trapezoidalSymbol dt s‖ ∧
      r * ‖s - cqDiscreteSymbol trapezoidalSymbol dt s‖ ≤
        2 * ‖(r : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hre : 0 ≤ (s * (dt : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hs hdt.le
  exact standardCQ_exp_error_chain hr hdt hs
    (by simpa [neg_mul] using re_trapezoidalSymbol_exp_neg_nonneg hre)
    (by simpa [neg_mul] using norm_trapezoidalSymbol_exp_neg_sub_le hstep)

/-- Purely imaginary frequency consequence $s = i \omega$ (Section 5, lines 372–373): for
$|\omega| \le \omega_{\max}$ and $r \Delta t^2 \omega_{\max}^3 \le \varepsilon$, the standard CQ
exponential error is bounded by $C_0 \varepsilon$ (requiring $\Delta t \propto \omega_{\max}^{-3/2}$
for fixed $r > 0$). -/
theorem standardCQ_imagFreq_wavelength_bound {δ : ℂ → ℂ} {C₀ r dt w wMax ε : ℝ}
    (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (hdt : 0 < dt) (hw : |w| ≤ wMax)
    (hre : 0 ≤ (δ (Complex.exp (-(Complex.I * (w : ℂ)) * (dt : ℂ)))).re)
    (hord : ‖δ (Complex.exp (-(Complex.I * (w : ℂ)) * (dt : ℂ))) -
        (Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤
      C₀ * ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 3)
    (htol : r * dt ^ 2 * wMax ^ 3 ≤ ε) :
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-cqDiscreteSymbol δ dt (Complex.I * (w : ℂ)) * (r : ℂ))‖ ≤ C₀ * ε := by
  have hs_re : 0 ≤ (Complex.I * (w : ℂ)).re := by simp
  obtain ⟨h1, h2⟩ := standardCQ_exp_error_chain hr hdt hs_re hre hord
  have hwMax0 : 0 ≤ wMax := (abs_nonneg w).trans hw
  have hprod : ‖(r : ℂ) * (Complex.I * (w : ℂ))‖ * ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 2 ≤
      r * dt ^ 2 * wMax ^ 3 := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_pos hdt, mul_pow]
    calc (r * |w|) * (|w| ^ 2 * dt ^ 2) = (r * dt ^ 2) * |w| ^ 3 := by ring
      _ ≤ (r * dt ^ 2) * wMax ^ 3 := by gcongr
  calc ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
          Complex.exp (-cqDiscreteSymbol δ dt (Complex.I * (w : ℂ)) * (r : ℂ))‖
      ≤ C₀ * ‖(r : ℂ) * (Complex.I * (w : ℂ))‖ * ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 2 :=
        h1.trans h2
    _ ≤ C₀ * (r * dt ^ 2 * wMax ^ 3) := by nlinarith
    _ ≤ C₀ * ε := mul_le_mul_of_nonneg_left htol hC₀

/-- BDF2 specialization of `standardCQ_imagFreq_wavelength_bound` (`C₀ = 2`). -/
theorem standardCQ_bdf2_imagFreq_wavelength_bound {r dt w wMax ε : ℝ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hw : |w| ≤ wMax) (hstep : wMax * dt ≤ 1)
    (htol : r * dt ^ 2 * wMax ^ 3 ≤ ε) :
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-cqDiscreteSymbol bdf2Symbol dt (Complex.I * (w : ℂ)) * (r : ℂ))‖ ≤
      2 * ε := by
  have hs_re : 0 ≤ ((Complex.I * (w : ℂ)) * (dt : ℂ)).re := by simp
  have hnorm : ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤ 1 := by
    simpa [abs_of_pos hdt] using
      (mul_le_mul_of_nonneg_right hw hdt.le).trans hstep
  exact standardCQ_imagFreq_wavelength_bound (by norm_num) hr hdt hw
    (by simpa [neg_mul] using re_bdf2Symbol_exp_neg_nonneg hs_re)
    (by simpa [neg_mul] using norm_bdf2Symbol_exp_neg_sub_le hnorm) htol

/-- Trapezoidal specialization of `standardCQ_imagFreq_wavelength_bound` (`C₀ = 2`). -/
theorem standardCQ_trapezoidal_imagFreq_wavelength_bound {r dt w wMax ε : ℝ}
    (hr : 0 ≤ r) (hdt : 0 < dt) (hw : |w| ≤ wMax) (hstep : wMax * dt ≤ 1 / 2)
    (htol : r * dt ^ 2 * wMax ^ 3 ≤ ε) :
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-cqDiscreteSymbol trapezoidalSymbol dt (Complex.I * (w : ℂ)) * (r : ℂ))‖ ≤
      2 * ε := by
  have hs_re : 0 ≤ ((Complex.I * (w : ℂ)) * (dt : ℂ)).re := by simp
  have hnorm : ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤ 1 / 2 := by
    simpa [abs_of_pos hdt] using
      (mul_le_mul_of_nonneg_right hw hdt.le).trans hstep
  exact standardCQ_imagFreq_wavelength_bound (by norm_num) hr hdt hw
    (by simpa [neg_mul] using re_trapezoidalSymbol_exp_neg_nonneg hs_re)
    (by simpa [neg_mul] using norm_trapezoidalSymbol_exp_neg_sub_le hnorm) htol

/-! ### Modified CQ Exponential Kernel Error Chain -/

/-- **Modified CQ 3D exponential kernel error chain** (Section 5, lines 377–380): for
$0 \le t_m \le r$, $\Delta t > 0$, and $\mathrm{Re}\,s \ge 0$, proves both steps of
$|e^{-s r} - e^{-s t_m} e^{-s^{\Delta t}(r - t_m)}| \le
|e^{-s(r - t_m)} - e^{-s^{\Delta t}(r - t_m)}| \le C_0 |(r - t_m) s| |s \Delta t|^2$. -/
theorem modifiedCQ_exp_error_chain {δ : ℂ → ℂ} {C₀ r tm dt : ℝ} {s : ℂ}
    (htm0 : 0 ≤ tm) (htmr : tm ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re)
    (hre : 0 ≤ (δ (Complex.exp (-s * (dt : ℂ)))).re)
    (hord : ‖δ (Complex.exp (-s * (dt : ℂ))) - s * (dt : ℂ)‖ ≤ C₀ * ‖s * (dt : ℂ)‖ ^ 3) :
    ‖Complex.exp (-s * (r : ℂ)) -
        Complex.exp (-s * (tm : ℂ)) *
          Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))‖ ≤
        ‖Complex.exp (-s * ((r - tm : ℝ) : ℂ)) -
          Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))‖ ∧
      ‖Complex.exp (-s * ((r - tm : ℝ) : ℂ)) -
          Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))‖ ≤
        C₀ * ‖((r - tm : ℝ) : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hfac : Complex.exp (-s * (r : ℂ)) -
      Complex.exp (-s * (tm : ℂ)) *
        Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ)) =
      Complex.exp (-s * (tm : ℂ)) *
        (Complex.exp (-s * ((r - tm : ℝ) : ℂ)) -
          Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))) := by
    have hexp_sum : Complex.exp (-s * (tm : ℂ)) * Complex.exp (-s * ((r - tm : ℝ) : ℂ)) =
        Complex.exp (-s * (r : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_sub, hexp_sum]
  have hexp_le : ‖Complex.exp (-s * (tm : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hstep1 : ‖Complex.exp (-s * (r : ℂ)) -
      Complex.exp (-s * (tm : ℂ)) *
        Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))‖ ≤
      ‖Complex.exp (-s * ((r - tm : ℝ) : ℂ)) -
        Complex.exp (-cqDiscreteSymbol δ dt s * ((r - tm : ℝ) : ℂ))‖ := by
    rw [hfac, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  obtain ⟨hc1, hc2⟩ := standardCQ_exp_error_chain (sub_nonneg.mpr htmr) hdt hs hre hord
  exact ⟨hstep1, hc1.trans hc2⟩

/-- Unconditional specialization of `modifiedCQ_exp_error_chain` to `bdf2Symbol` (`C₀ = 2`). -/
theorem modifiedCQ_bdf2_exp_error_chain {r tm dt : ℝ} {s : ℂ}
    (htm0 : 0 ≤ tm) (htmr : tm ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re)
    (hstep : ‖s * (dt : ℂ)‖ ≤ 1) :
    ‖Complex.exp (-s * (r : ℂ)) -
        Complex.exp (-s * (tm : ℂ)) *
          Complex.exp (-cqDiscreteSymbol bdf2Symbol dt s * ((r - tm : ℝ) : ℂ))‖ ≤
      2 * ‖((r - tm : ℝ) : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hre : 0 ≤ (s * (dt : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hs hdt.le
  obtain ⟨h1, h2⟩ := modifiedCQ_exp_error_chain htm0 htmr hdt hs
    (by simpa [neg_mul] using re_bdf2Symbol_exp_neg_nonneg hre)
    (by simpa [neg_mul] using norm_bdf2Symbol_exp_neg_sub_le hstep)
  exact h1.trans h2

/-- Unconditional specialization of `modifiedCQ_exp_error_chain` to `trapezoidalSymbol`
(`C₀ = 2`). -/
theorem modifiedCQ_trapezoidal_exp_error_chain {r tm dt : ℝ} {s : ℂ}
    (htm0 : 0 ≤ tm) (htmr : tm ≤ r) (hdt : 0 < dt) (hs : 0 ≤ s.re)
    (hstep : ‖s * (dt : ℂ)‖ ≤ 1 / 2) :
    ‖Complex.exp (-s * (r : ℂ)) -
        Complex.exp (-s * (tm : ℂ)) *
          Complex.exp (-cqDiscreteSymbol trapezoidalSymbol dt s * ((r - tm : ℝ) : ℂ))‖ ≤
      2 * ‖((r - tm : ℝ) : ℂ) * s‖ * ‖s * (dt : ℂ)‖ ^ 2 := by
  have hre : 0 ≤ (s * (dt : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hs hdt.le
  obtain ⟨h1, h2⟩ := modifiedCQ_exp_error_chain htm0 htmr hdt hs
    (by simpa [neg_mul] using re_trapezoidalSymbol_exp_neg_nonneg hre)
    (by simpa [neg_mul] using norm_trapezoidalSymbol_exp_neg_sub_le hstep)
  exact h1.trans h2

/-- Floor-shift remainder bound $0 \le r - t_m \le C_h h + \Delta t$ (Section 5, lines 381–382):
when $t_m = \lfloor r_{ij} / \Delta t \rfloor \Delta t$ and $0 \le r_{ij} \le r \le r_{ij} + C_h h$,
the residual propagation distance satisfies $r - t_m = \mathcal{O}(h) + \mathcal{O}(\Delta t)$. -/
theorem modifiedCQ_delay_panel_bound {r rij h Ch dt : ℝ}
    (hrij0 : 0 ≤ rij) (hrij_le : rij ≤ r) (hr_le : r ≤ rij + Ch * h) (hdt : 0 < dt) :
    let tm := (⌊rij / dt⌋₊ : ℝ) * dt
    0 ≤ tm ∧ tm ≤ r ∧ 0 ≤ r - tm ∧ r - tm ≤ Ch * h + dt := by
  intro tm
  have htm0 : 0 ≤ tm := by dsimp [tm]; positivity
  have htm_le_rij : tm ≤ rij := by
    dsimp [tm]
    exact (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg hrij0 hdt.le))
  have hrij_lt : rij < tm + dt := by
    dsimp [tm]
    have hlt : rij / dt < (⌊rij / dt⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (rij / dt)
    linarith [(div_lt_iff₀ hdt).mp hlt]
  refine ⟨htm0, htm_le_rij.trans hrij_le, by linarith, by linarith⟩

/-- Uniform $r$-independent wavelength accuracy of the modified CQ scheme (Section 5,
lines 382–383): under $h \le \kappa \Delta t$ and $(\Delta t \, \omega_{\max})^3 \le \varepsilon$,
the modified exponential error on $s = i \omega$ ($|\omega| \le \omega_{\max}$) is bounded by
$C_0 (C_h \kappa + 1) \varepsilon$, independent of the source-receiver distance $r$. -/
theorem modifiedCQ_imagFreq_uniform_bound {δ : ℂ → ℂ} {C₀ r rij h Ch κ dt w wMax ε : ℝ}
    (hC₀ : 0 ≤ C₀) (hCh : 0 ≤ Ch) (hκ : 0 ≤ κ) (hrij0 : 0 ≤ rij) (hrij_le : rij ≤ r)
    (hr_le : r ≤ rij + Ch * h) (hdt : 0 < dt) (hh : h ≤ κ * dt) (hw : |w| ≤ wMax)
    (hre : 0 ≤ (δ (Complex.exp (-(Complex.I * (w : ℂ)) * (dt : ℂ)))).re)
    (hord : ‖δ (Complex.exp (-(Complex.I * (w : ℂ)) * (dt : ℂ))) -
        (Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤
      C₀ * ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 3)
    (htol : (dt * wMax) ^ 3 ≤ ε) :
    let tm := (⌊rij / dt⌋₊ : ℝ) * dt
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-(Complex.I * (w : ℂ)) * (tm : ℂ)) *
          Complex.exp (-cqDiscreteSymbol δ dt (Complex.I * (w : ℂ)) * ((r - tm : ℝ) : ℂ))‖ ≤
      C₀ * (Ch * κ + 1) * ε := by
  intro tm
  obtain ⟨htm0, htmr, hsub0, hsub_le⟩ := modifiedCQ_delay_panel_bound hrij0 hrij_le hr_le hdt
  change 0 ≤ tm at htm0
  change tm ≤ r at htmr
  change 0 ≤ r - tm at hsub0
  change r - tm ≤ Ch * h + dt at hsub_le
  have hs_re : 0 ≤ (Complex.I * (w : ℂ)).re := by simp
  obtain ⟨hm1, hm2⟩ := modifiedCQ_exp_error_chain htm0 htmr hdt hs_re hre hord
  have hsub_dt : r - tm ≤ (Ch * κ + 1) * dt := by nlinarith
  have hwMax0 : 0 ≤ wMax := (abs_nonneg w).trans hw
  have hprod : ‖((r - tm : ℝ) : ℂ) * (Complex.I * (w : ℂ))‖ *
      ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 2 ≤ (Ch * κ + 1) * (dt * wMax) ^ 3 := by
    have hlhs : ‖((r - tm : ℝ) : ℂ) * (Complex.I * (w : ℂ))‖ *
        ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 2 = (r - tm) * (dt ^ 2 * |w| ^ 3) := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hsub0, abs_of_pos hdt, mul_pow]
      ring
    rw [hlhs]
    calc (r - tm) * (dt ^ 2 * |w| ^ 3)
        ≤ ((Ch * κ + 1) * dt) * (dt ^ 2 * wMax ^ 3) := by
          refine mul_le_mul hsub_dt ?_ (by positivity) (by positivity)
          gcongr
      _ = (Ch * κ + 1) * (dt * wMax) ^ 3 := by ring
  calc ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
          Complex.exp (-(Complex.I * (w : ℂ)) * (tm : ℂ)) *
            Complex.exp (-cqDiscreteSymbol δ dt (Complex.I * (w : ℂ)) * ((r - tm : ℝ) : ℂ))‖
      ≤ C₀ * ‖((r - tm : ℝ) : ℂ) * (Complex.I * (w : ℂ))‖ *
          ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ^ 2 := hm1.trans hm2
    _ ≤ C₀ * ((Ch * κ + 1) * (dt * wMax) ^ 3) := by nlinarith
    _ ≤ C₀ * ((Ch * κ + 1) * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htol (by positivity)) hC₀
    _ = C₀ * (Ch * κ + 1) * ε := by ring

/-- BDF2 specialization of `modifiedCQ_imagFreq_uniform_bound` (`C₀ = 2`). -/
theorem modifiedCQ_bdf2_imagFreq_uniform_bound {r rij h Ch κ dt w wMax ε : ℝ}
    (hCh : 0 ≤ Ch) (hκ : 0 ≤ κ) (hrij0 : 0 ≤ rij) (hrij_le : rij ≤ r)
    (hr_le : r ≤ rij + Ch * h) (hdt : 0 < dt) (hh : h ≤ κ * dt) (hw : |w| ≤ wMax)
    (hstep : wMax * dt ≤ 1) (htol : (dt * wMax) ^ 3 ≤ ε) :
    let tm := (⌊rij / dt⌋₊ : ℝ) * dt
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-(Complex.I * (w : ℂ)) * (tm : ℂ)) *
          Complex.exp
            (-cqDiscreteSymbol bdf2Symbol dt (Complex.I * (w : ℂ)) * ((r - tm : ℝ) : ℂ))‖ ≤
      2 * (Ch * κ + 1) * ε := by
  have hs_re : 0 ≤ ((Complex.I * (w : ℂ)) * (dt : ℂ)).re := by simp
  have hnorm : ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤ 1 := by
    simpa [abs_of_pos hdt] using (mul_le_mul_of_nonneg_right hw hdt.le).trans hstep
  exact modifiedCQ_imagFreq_uniform_bound (by norm_num) hCh hκ hrij0 hrij_le hr_le hdt hh hw
    (by simpa [neg_mul] using re_bdf2Symbol_exp_neg_nonneg hs_re)
    (by simpa [neg_mul] using norm_bdf2Symbol_exp_neg_sub_le hnorm) htol

/-- Trapezoidal specialization of `modifiedCQ_imagFreq_uniform_bound` (`C₀ = 2`). -/
theorem modifiedCQ_trapezoidal_imagFreq_uniform_bound {r rij h Ch κ dt w wMax ε : ℝ}
    (hCh : 0 ≤ Ch) (hκ : 0 ≤ κ) (hrij0 : 0 ≤ rij) (hrij_le : rij ≤ r)
    (hr_le : r ≤ rij + Ch * h) (hdt : 0 < dt) (hh : h ≤ κ * dt) (hw : |w| ≤ wMax)
    (hstep : wMax * dt ≤ 1 / 2) (htol : (dt * wMax) ^ 3 ≤ ε) :
    let tm := (⌊rij / dt⌋₊ : ℝ) * dt
    ‖Complex.exp (-(Complex.I * (w : ℂ)) * (r : ℂ)) -
        Complex.exp (-(Complex.I * (w : ℂ)) * (tm : ℂ)) *
          Complex.exp (-cqDiscreteSymbol trapezoidalSymbol dt (Complex.I * (w : ℂ)) *
            ((r - tm : ℝ) : ℂ))‖ ≤
      2 * (Ch * κ + 1) * ε := by
  have hs_re : 0 ≤ ((Complex.I * (w : ℂ)) * (dt : ℂ)).re := by simp
  have hnorm : ‖(Complex.I * (w : ℂ)) * (dt : ℂ)‖ ≤ 1 / 2 := by
    simpa [abs_of_pos hdt] using (mul_le_mul_of_nonneg_right hw hdt.le).trans hstep
  exact modifiedCQ_imagFreq_uniform_bound (by norm_num) hCh hκ hrij0 hrij_le hr_le hdt hh hw
    (by simpa [neg_mul] using re_trapezoidalSymbol_exp_neg_nonneg hs_re)
    (by simpa [neg_mul] using norm_trapezoidalSymbol_exp_neg_sub_le hnorm) htol

/-! ### Large-Argument Asymptotics of Macdonald's Modified Bessel Function $K_0$ -/

private lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ by rw [mul_comm 2 n, pow_mul]; positivity) (Real.hasSum_cosh t)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma tendsto_cosh_sub_one_div_sq :
    Tendsto (fun t : ℝ ↦ (Real.cosh t - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hsinh : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
    have hs0 : Tendsto (slope Real.sinh 0) (𝓝[≠] 0) (𝓝 (Real.cosh 0)) :=
      (Real.hasDerivAt_sinh 0).tendsto_slope
    rw [Real.cosh_zero] at hs0
    exact hs0.congr fun t ↦ by simp [slope_def_field]
  have hhalf : ∀ t : ℝ,
      (Real.cosh t - 1) / t ^ 2 = (1 / 2) * (Real.sinh (t / 2) / (t / 2)) ^ 2 := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have h2 : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
        have hc := Real.cosh_two_mul (t / 2)
        have hs := Real.cosh_sq_sub_sinh_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at hc
        linarith
      rw [h2]; field_simp [ht0]
  have ht2 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      exact div_ne_zero ht0 two_ne_zero
  simpa using ((hsinh.comp ht2).pow 2).const_mul (1 / 2 : ℝ) |>.congr'
    (Eventually.of_forall fun t ↦ (hhalf t).symm)

/-- **Large-argument asymptotic of $K_0(x)$ on $(0, \infty)$** (Section 5, lines 385–388):
$K_0(x) / (\sqrt{\pi / (2 x)} \, e^{-x}) \to 1$ as $x \to \infty$. -/
theorem tendsto_real_besselK_zero_div_asymptotic :
    Tendsto (fun x : ℝ ↦ Real.besselK 0 x / (Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)))
      atTop (𝓝 1) := by
  let g : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (-x * (Real.cosh (u / Real.sqrt x) - 1))
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ u in Ioi (0 : ℝ), g x u) atTop
      (𝓝 (Real.sqrt (Real.pi / 2))) := by
    have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        Real.sqrt (Real.pi / 2) := by
      rw [integral_gaussian_Ioi (1 / 2)]
      rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    rw [← hgauss]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) ?_ ?_
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      exact (by fun_prop : Continuous (g x)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt x)
      rw [div_pow, Real.sq_sqrt hx.le] at hc
      have hmul := mul_le_mul_of_nonneg_left
        (show u ^ 2 / (2 * x) ≤ Real.cosh (u / Real.sqrt x) - 1 by
          linarith [show u ^ 2 / x / 2 = u ^ 2 / (2 * x) by ring]) hx.le
      have hsimp : x * (u ^ 2 / (2 * x)) = (1 / 2) * u ^ 2 := by field_simp [hx.ne']
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp only [g]
      refine (Real.continuous_exp.tendsto _).comp ?_
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hsq_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        have ht : Tendsto (fun x : ℝ ↦ u / Real.sqrt x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        have ht_nhds : Tendsto (fun x : ℝ ↦ u / Real.sqrt x) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
            (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
              div_ne_zero hu0 (Real.sqrt_pos.mpr hx).ne')
        have hcomp := (tendsto_cosh_sub_one_div_sq.comp ht_nhds).const_mul (-u ^ 2)
        rw [show -u ^ 2 * (1 / 2 : ℝ) = -(1 / 2 : ℝ) * u ^ 2 by ring] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_apply]
        rw [div_pow, Real.sq_sqrt hx.le]
        field_simp [hx.ne', hsq_ne]
  have hcongr : (fun x : ℝ ↦ Real.besselK 0 x /
      (Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x))) =ᶠ[atTop]
      fun x : ℝ ↦ (Real.sqrt (Real.pi / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), g x u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsub : ∫ u in Ioi (0 : ℝ), g x u = Real.sqrt x * Real.exp x * Real.besselK 0 x := by
      have hchg := integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-x * (Real.cosh t - 1))) 0
        (inv_pos.mpr hsqrt_pos)
      simp only [inv_inv, mul_zero, smul_eq_mul] at hchg
      have heq : (fun u : ℝ ↦ g x u) = fun u : ℝ ↦
          Real.exp (-x * (Real.cosh ((Real.sqrt x)⁻¹ * u) - 1)) := by
        ext u; dsimp [g]; rw [div_eq_inv_mul]
      rw [heq, hchg, Real.besselK_def]
      have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-x * (Real.cosh t - 1))) =
          Real.exp x * ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]
        congr 1; ring
      rw [hpull]; ring
    have hpi_split : Real.sqrt (Real.pi / (2 * x)) = Real.sqrt (Real.pi / 2) / Real.sqrt x := by
      rw [show Real.pi / (2 * x) = (Real.pi / 2) / x by ring, Real.sqrt_div (by positivity)]
    rw [hsub, hpi_split, Real.exp_neg]
    have hpi2 : Real.sqrt (Real.pi / 2) ≠ 0 := by positivity
    have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp [hsqrt_pos.ne', hpi2, hexp_ne]
  have hpi2_ne : Real.sqrt (Real.pi / 2) ≠ 0 := by positivity
  have hlim_prod := hlim_int.const_mul (Real.sqrt (Real.pi / 2))⁻¹
  rw [inv_mul_cancel₀ hpi2_ne] at hlim_prod
  exact hlim_prod.congr' hcongr.symm

/-- Complex-valued bridge for the large-argument asymptotic of `Complex.besselK 0` along
`(0, ∞)`. -/
theorem tendsto_complex_besselK_zero_ofReal_div_asymptotic :
    Tendsto (fun x : ℝ ↦
      Complex.besselK 0 (x : ℂ) / ((Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) : ℝ) : ℂ))
      atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto 1).comp tendsto_real_besselK_zero_div_asymptotic
  refine h.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.besselK_ofReal, Complex.ofReal_div]

private lemma mul_cpow_ofReal_pos {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hrC), Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma complex_besselK_zero_sector_prefactor {z : ℂ} (hz_re : 0 < z.re) :
    let r : ℝ := ‖z‖
    let w : ℂ := z / (r : ℂ)
    let a : ℂ := 2 * w / (Real.pi : ℂ)
    ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) =
        a ^ ((1 / 2 : ℝ) : ℂ) * (Real.sqrt r : ℂ) ∧
      a ^ ((1 / 2 : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), Complex.exp (-(w / 2) * (u : ℂ) ^ 2) = 1 ∧
      ‖a ^ ((1 / 2 : ℝ) : ℂ)‖ = (2 / Real.pi) ^ (1 / 2 : ℝ) := by
  intro r w a
  have hr : 0 < r := hz_re.trans_le (Complex.re_le_norm z)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hw_re : 0 < w.re := by
    dsimp [w]; rw [Complex.div_ofReal_re]; exact div_pos hz_re hr
  have ha_re : 0 < a.re := by
    dsimp [a]; rw [Complex.div_ofReal_re]; exact div_pos (by simpa using hw_re) Real.pi_pos
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_re
  have ha_arg : a.arg ≠ Real.pi := by
    intro hpi
    have hre_neg : a.re < 0 := (Complex.arg_eq_pi_iff.mp hpi).1
    linarith
  have h2z_eq : 2 * z / (Real.pi : ℂ) = a * (r : ℂ) := by
    dsimp [a, w]; field_simp [hrC]
  have hcpow_split : ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) =
      a ^ ((1 / 2 : ℝ) : ℂ) * (Real.sqrt r : ℂ) := by
    rw [h2z_eq, mul_cpow_ofReal_pos ha_ne hr]
    congr 1
    rw [← Complex.ofReal_cpow hr.le (1 / 2), Real.sqrt_eq_rpow]
  have hb_re : 0 < (w / 2).re := by
    have : (w / 2).re = w.re / 2 := by simp
    linarith
  have hgauss := integral_gaussian_complex_Ioi hb_re
  have hpi_eq : (Real.pi : ℂ) / (w / 2) = a⁻¹ * ((4 : ℝ) : ℂ) := by
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
    dsimp [a]
    field_simp [hw_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    norm_num
  have hfour : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4) (1 / 2), ← Real.sqrt_eq_rpow, h4]
    norm_num
  have hinv_cpow : (a⁻¹ * ((4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (a ^ ((1 / 2 : ℝ) : ℂ))⁻¹ * 2 := by
    rw [mul_cpow_ofReal_pos (inv_ne_zero ha_ne) (by norm_num : (0 : ℝ) < 4), hfour,
      Complex.inv_cpow a (1 / 2 : ℂ) ha_arg]
    norm_num
  have ha_cpow_ne : a ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr ha_ne
  have hprod_one : a ^ ((1 / 2 : ℝ) : ℂ) *
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(w / 2) * (u : ℂ) ^ 2) = 1 := by
    rw [hgauss, hpi_eq, hinv_cpow]
    field_simp [ha_cpow_ne]
  have hnorm_a : ‖a ^ ((1 / 2 : ℝ) : ℂ)‖ = (2 / Real.pi) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_real]
    have ha_norm : ‖a‖ = 2 / Real.pi := by
      dsimp [a]
      rw [norm_div, norm_mul, Complex.norm_ofNat, hw_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [ha_norm]
  exact ⟨hcpow_split, hprod_one, hnorm_a⟩

private lemma tendsto_sector_error_integral_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ),
        min (s * (Real.cosh (u / Real.sqrt s) - 1) - u ^ 2 / 2) (2 * Real.exp (-(δ / 2) * u ^ 2)))
      atTop (𝓝 0) := by
  let E : ℝ → ℝ → ℝ := fun s u ↦
    min (s * (Real.cosh (u / Real.sqrt s) - 1) - u ^ 2 / 2) (2 * Real.exp (-(δ / 2) * u ^ 2))
  change Tendsto (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), E s u) atTop (𝓝 (0 : ℝ))
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := atTop) (F := E) (f := fun _ ↦ (0 : ℝ))
    (fun u : ℝ ↦ 2 * Real.exp (-(δ / 2) * u ^ 2)) ?_ ?_
    ((integrable_exp_neg_mul_sq (half_pos hδ)).const_mul 2).integrableOn ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    exact (by fun_prop : Continuous (E s)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hnonneg_diff : 0 ≤ s * (Real.cosh (u / Real.sqrt s) - 1) - u ^ 2 / 2 := by
      have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt s)
      rw [div_pow, Real.sq_sqrt hs.le] at hc
      have hmul := mul_le_mul_of_nonneg_left
        (show u ^ 2 / (2 * s) ≤ Real.cosh (u / Real.sqrt s) - 1 by
          linarith [show u ^ 2 / s / 2 = u ^ 2 / (2 * s) by ring]) hs.le
      have hsimp : s * (u ^ 2 / (2 * s)) = u ^ 2 / 2 := by field_simp [hs.ne']
      linarith
    have hnonneg : 0 ≤ E s u := le_min hnonneg_diff (by positivity)
    rw [Real.norm_of_nonneg hnonneg]
    exact min_le_right _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp only [E]
    have hlim_diff : Tendsto (fun s : ℝ ↦ s * (Real.cosh (u / Real.sqrt s) - 1) - u ^ 2 / 2)
        atTop (𝓝 0) := by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hsq_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        have ht : Tendsto (fun s : ℝ ↦ u / Real.sqrt s) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        have ht_nhds : Tendsto (fun s : ℝ ↦ u / Real.sqrt s) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
            (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦
              div_ne_zero hu0 (Real.sqrt_pos.mpr hs).ne')
        have hcomp := (tendsto_cosh_sub_one_div_sq.comp ht_nhds).const_mul (u ^ 2)
        have hsub0 : Tendsto (fun s : ℝ ↦ u ^ 2 * ((Real.cosh (u / Real.sqrt s) - 1) /
            (u / Real.sqrt s) ^ 2) - u ^ 2 / 2) atTop (𝓝 (u ^ 2 * (1 / 2) - u ^ 2 / 2)) :=
          hcomp.sub_const (u ^ 2 / 2)
        rw [show u ^ 2 * (1 / 2 : ℝ) - u ^ 2 / 2 = 0 by ring] at hsub0
        refine hsub0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [div_pow, Real.sq_sqrt hs.le]
        field_simp [hs.ne', hsq_ne]
    have hmin := hlim_diff.min (tendsto_const_nhds (x := 2 * Real.exp (-(δ / 2) * u ^ 2)))
    rwa [min_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(δ / 2) * u ^ 2))] at hmin

/-- **Complex sector large-argument asymptotic of `Complex.besselK 0`** (Section 5, line 387):
for every sector parameter $\delta > 0$,
$$\sqrt{\frac{2 z}{\pi}} \, e^z \, K_0(z) \longrightarrow 1$$
as $\|z\| \to \infty$ inside the closed sector
$\{\, z \in \mathbb{C} : \delta \|z\| \le \mathrm{Re}\,z \,\}$ (uniformly across all angles
$|\arg z| \le \arccos \delta < \pi/2$). -/
theorem tendsto_complex_besselK_zero_sector_asymptotic {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ ↦
      ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) * Complex.exp z * Complex.besselK 0 z)
      (atTop.comap norm ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}) (𝓝 1) := by
  let l : Filter ℂ := atTop.comap norm ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  let E : ℝ → ℝ → ℝ := fun s u ↦
    min (s * (Real.cosh (u / Real.sqrt s) - 1) - u ^ 2 / 2) (2 * Real.exp (-(δ / 2) * u ^ 2))
  have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop :=
    tendsto_inf_left tendsto_comap
  have hlim_rhs : Tendsto (fun z : ℂ ↦
      (2 / Real.pi) ^ (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), E ‖z‖ u) l (𝓝 0) := by
    have h0 := ((tendsto_sector_error_integral_zero hδ).comp hnorm_top).const_mul
      ((2 / Real.pi) ^ (1 / 2 : ℝ))
    rw [mul_zero] at h0
    exact h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  have hge1 : ∀ᶠ z in l, (1 : ℝ) ≤ ‖z‖ := hnorm_top (eventually_ge_atTop 1)
  have hsec : ∀ᶠ z in l, δ * ‖z‖ ≤ z.re := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hge1, hsec] with z hr1 hzsec
  set r : ℝ := ‖z‖
  set w : ℂ := z / (r : ℂ)
  set a : ℂ := 2 * w / (Real.pi : ℂ)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hz_re : 0 < z.re := (mul_pos hδ hr).trans_le hzsec
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz_eq : z = w * (r : ℂ) := by dsimp [w]; field_simp [hrC]
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hw_re : δ ≤ w.re := by
    dsimp [w]; rw [Complex.div_ofReal_re]; exact (le_div_iff₀ hr).mpr (by linarith)
  have hw_re_pos : 0 < w.re := hδ.trans_le hw_re
  obtain ⟨hcpow_split, hprod_one, hnorm_a⟩ := complex_besselK_zero_sector_prefactor hz_re
  change ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) =
      a ^ ((1 / 2 : ℝ) : ℂ) * (Real.sqrt r : ℂ) at hcpow_split
  change a ^ ((1 / 2 : ℝ) : ℂ) *
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(w / 2) * (u : ℂ) ^ 2) = 1 at hprod_one
  change ‖a ^ ((1 / 2 : ℝ) : ℂ)‖ = (2 / Real.pi) ^ (1 / 2 : ℝ) at hnorm_a
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsub_K : ∫ u in Ioi (0 : ℝ), Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)) =
      (Real.sqrt r : ℂ) * (Complex.exp z * Complex.besselK 0 z) := by
    have hchg := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Complex.exp (-z * ((Real.cosh t - 1 : ℝ) : ℂ))) 0 (inv_pos.mpr hsqrt_pos)
    simp only [inv_inv, mul_zero, Complex.real_smul] at hchg
    have heq : (fun u : ℝ ↦ Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ))) =
        fun u : ℝ ↦ Complex.exp (-z * ((Real.cosh ((Real.sqrt r)⁻¹ * u) - 1 : ℝ) : ℂ)) := by
      ext u; rw [div_eq_inv_mul]
    rw [heq, hchg, Complex.besselK_def]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [zero_mul, Real.cosh_zero, Complex.ofReal_one, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre_bound : ∀ u : ℝ, (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)).re ≤
      -(δ / 2) * u ^ 2 := fun u ↦ by
    have hre_z : (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)).re =
        -z.re * (Real.cosh (u / Real.sqrt r) - 1) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_z]
    have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt r)
    rw [div_pow, Real.sq_sqrt hr.le] at hc
    have hmul := mul_le_mul_of_nonneg_left
      (show u ^ 2 / (2 * r) ≤ Real.cosh (u / Real.sqrt r) - 1 by
        linarith [show u ^ 2 / r / 2 = u ^ 2 / (2 * r) by ring]) hz_re.le
    have hprod_le : (δ * r) * (u ^ 2 / (2 * r)) ≤ z.re * (u ^ 2 / (2 * r)) :=
      mul_le_mul_of_nonneg_right hzsec (by positivity)
    have hsimp : (δ * r) * (u ^ 2 / (2 * r)) = (δ / 2) * u ^ 2 := by field_simp [hr.ne']
    linarith
  have hf_int : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)))
      (Ioi 0) volume := by
    refine Integrable.mono'
      (integrable_exp_neg_mul_sq (half_pos hδ)).integrableOn
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hre_bound u)
  have hg_int : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-(w / 2) * (u : ℂ) ^ 2)) (Ioi 0) volume :=
    (integrable_cexp_neg_mul_sq (by simpa using half_pos hw_re_pos)).integrableOn
  have hfac_diff : ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) * Complex.exp z *
      Complex.besselK 0 z - 1 =
      a ^ ((1 / 2 : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
        (Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)) -
          Complex.exp (-(w / 2) * (u : ℂ) ^ 2)) := by
    have h1 : ((2 * z / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) * Complex.exp z *
        Complex.besselK 0 z =
        a ^ ((1 / 2 : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ), Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)) := by
      rw [hcpow_split, hsub_K]; ring
    rw [h1, integral_sub hf_int hg_int, mul_sub, hprod_one]
  have hE_int : IntegrableOn (E r) (Ioi 0) volume := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (half_pos hδ)).const_mul 2).integrableOn
      (by fun_prop : Continuous (E r)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt r)
    rw [div_pow, Real.sq_sqrt hr.le] at hc
    have hmul := mul_le_mul_of_nonneg_left
      (show u ^ 2 / (2 * r) ≤ Real.cosh (u / Real.sqrt r) - 1 by
        linarith [show u ^ 2 / r / 2 = u ^ 2 / (2 * r) by ring]) hr.le
    have hsimp : r * (u ^ 2 / (2 * r)) = u ^ 2 / 2 := by field_simp [hr.ne']
    have hnonneg : 0 ≤ E r u := le_min (by linarith) (by positivity)
    rw [Real.norm_of_nonneg hnonneg]
    exact min_le_right _ _
  have hint_le : ‖∫ u in Ioi (0 : ℝ),
      (Complex.exp (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)) -
        Complex.exp (-(w / 2) * (u : ℂ) ^ 2))‖ ≤ ∫ u in Ioi (0 : ℝ), E r u := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hf_int.sub hg_int).norm hE_int measurableSet_Ioi fun u _ ↦ ?_
    have hreA : (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)).re ≤ -(δ / 2) * u ^ 2 :=
      hre_bound u
    have hreB : (-(w / 2) * (u : ℂ) ^ 2).re ≤ -(δ / 2) * u ^ 2 := by
      have hre_w : (-(w / 2) * (u : ℂ) ^ 2).re = -(w.re / 2) * u ^ 2 := by
        simp [← Complex.ofReal_pow, Complex.mul_re]
      rw [hre_w]
      nlinarith [sq_nonneg u]
    have hA0 : (-z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)).re ≤ 0 :=
      hreA.trans (by nlinarith [sq_nonneg u])
    have hB0 : (-(w / 2) * (u : ℂ) ^ 2).re ≤ 0 :=
      hreB.trans (by nlinarith [sq_nonneg u])
    refine le_min ?_ ?_
    · refine (norm_exp_sub_exp_le_of_re_nonpos hA0 hB0).trans ?_
      have hfac : -z * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ) -
          (-(w / 2) * (u : ℂ) ^ 2) =
          -w * ((r * (Real.cosh (u / Real.sqrt r) - 1) - u ^ 2 / 2 : ℝ) : ℂ) := by
        rw [hz_eq]; push_cast; ring
      have hdiff_nn : 0 ≤ r * (Real.cosh (u / Real.sqrt r) - 1) - u ^ 2 / 2 := by
        have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt r)
        rw [div_pow, Real.sq_sqrt hr.le] at hc
        have hmul := mul_le_mul_of_nonneg_left
          (show u ^ 2 / (2 * r) ≤ Real.cosh (u / Real.sqrt r) - 1 by
            linarith [show u ^ 2 / r / 2 = u ^ 2 / (2 * r) by ring]) hr.le
        have hsimp : r * (u ^ 2 / (2 * r)) = u ^ 2 / 2 := by field_simp [hr.ne']
        linarith
      rw [hfac, norm_mul, norm_neg, hw_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hdiff_nn]
    · refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, Complex.norm_exp]
      linarith [Real.exp_le_exp.mpr hreA, Real.exp_le_exp.mpr hreB]
  rw [hfac_diff, norm_mul, hnorm_a]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Filter-indexed corollary of `tendsto_complex_besselK_zero_sector_asymptotic`: for any
parameterized family `f : α → ℂ` along a filter `l` with `‖f a‖ → ∞` and
`δ * ‖f a‖ ≤ (f a).re` eventually (`0 < δ`),
`((2 * f a / π) ^ (1 / 2)) * exp (f a) * K_0(f a) → 1`. -/
theorem tendsto_complex_besselK_zero_sector {δ : ℝ} (hδ : 0 < δ) {α : Type*}
    {l : Filter α} {f : α → ℂ} (hnorm : Tendsto (fun a ↦ ‖f a‖) l atTop)
    (hsec : ∀ᶠ a in l, δ * ‖f a‖ ≤ (f a).re) :
    Tendsto (fun a ↦
      ((2 * f a / (Real.pi : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) * Complex.exp (f a) *
        Complex.besselK 0 (f a)) l (𝓝 1) :=
  (tendsto_complex_besselK_zero_sector_asymptotic hδ).comp
    (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hnorm, tendsto_principal.mpr hsec⟩)

end Papers.arxiv_2203_00996

end
