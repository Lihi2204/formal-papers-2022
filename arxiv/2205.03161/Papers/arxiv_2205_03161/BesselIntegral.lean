module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FoxWright.CriticalDisk
public import PaperLib.Analysis.FoxWright.Hypergeometric
public import PaperLib.Analysis.SpecialFunctions.ComplexArctan
public import Papers.arxiv_2205_03161.MellinHurwitz

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.CotangentIntegral

/-!
# Bessel--Fox--Wright Definite Integral, Convergence Regimes, and Fourier Transforms

This module formalizes the half-integer Bessel kernel identities, the generalized Bessel integral
$F_1(\mu, \xi, a, \nu, y) = \int_0^\infty x^\mu e^{-a x^\xi} \sqrt{x y}\,J_\nu(x y)\,dx$, its
Fox--Wright ${}_1\Psi_1$ evaluation in its convergent regimes, divergence counterexamples outside
those regimes, and the ${}_2 F_1$ and Gamma--arctangent evaluations of the Fourier cosine and sine
transforms of $x^{\eta - 1} e^{-a x}$ from Sections 1--2 of S. A. Dar, M. Kamarujjama, and
R. B. Paris, `arXiv:2205.03161v1`.

## Main declarations

* Half-integer Bessel identities (`besselJ_one_half_ofReal_of_pos`,
  `besselJ_neg_one_half_ofReal_of_pos`, `real_sqrt_mul_besselJ_one_half`,
  `real_sqrt_mul_besselJ_neg_one_half`) and exponent `foxWrightSigma`.
* Generalized Bessel integral `besselFoxWrightIntegral1` / `realBesselFoxWrightIntegral1`, Fourier
  bridges, integrability, and ${}_1\Psi_1$ evaluations
  (`besselFoxWrightIntegral1_eq_foxWright_of_one_lt`, `besselFoxWrightIntegral1_eq_foxWright_one`).
* Divergence counterexamples outside the convergence regimes
  (`counterexample_besselFoxWrightIntegral1_subcritical`,
  `counterexample_besselFoxWrightIntegral1_exterior`).
* ${}_2 F_1$ and Gamma--arctangent evaluations of Fourier cosine and sine transforms of
  $x^{\eta - 1} e^{-a x}$ (`fourierCosineTransform_cpow_mul_exp_eq_ordinaryHypergeometric`,
  `fourierSineTransform_cpow_mul_exp_eq_ordinaryHypergeometric`,
  `fourierCosineTransform_cpow_mul_exp`, `fourierSineTransform_cpow_mul_exp`, and
  `fourierSineTransform_inv_mul_exp`).

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Sections 1--2): `\label{e15}`
  (lines 90--92, Part 1); `\label{e110}` (line 126, Part 2); `\label{e21}` (lines 149--162, Part 3);
  ${}_2 F_1$ and oscillatory Gamma specializations (lines 164--173, Part 4).

## Formalization Notes

* `arXiv:2205.03161v1`, Section 2, `\label{e21}` (lines 147--156): stated under $\xi > 0, a > 0,
  y > 0, \mathrm{Re}(\mu + \nu) > -1/2$, the ${}_1\Psi_1$ series has $\Delta = 1 - 2/\xi$: for
  $0 < \xi < 1$ ($\Delta < -1$) it diverges for all $y > 0$
  (`Papers.arxiv_2205_03161.not_summable_foxWrightTerm_theorem1_of_lt_one`,
  `Papers.arxiv_2205_03161.counterexample_besselFoxWrightIntegral1_subcritical`); for $\xi = 1$
  ($\Delta = -1, \delta = 1/4$) ${}_1\Psi_1$ and ${}_2 F_1(-y^2 / a^2)$ converge on
  $0 < y < \mathrm{Re}(a)$ (`Papers.arxiv_2205_03161.besselFoxWrightIntegral1_eq_foxWright_one`)
  and diverge
  for $y > \|a\|$ (`Papers.arxiv_2205_03161.not_summable_foxWrightTerm_theorem1_one_of_lt`,
  `Papers.arxiv_2205_03161.counterexample_besselFoxWrightIntegral1_exterior`); for $\xi > 1$
  ($\Delta > -1$)
  ${}_1\Psi_1$ holds for all $y > 0, \mathrm{Re}(a) > 0, \mathrm{Re}(\mu + \nu) > -3/2$
  (`Papers.arxiv_2205_03161.besselFoxWrightIntegral1_eq_foxWright_of_one_lt`).
* `arXiv:2205.03161v1`, Section 2, lines 172--173: in $\Gamma(\eta)(a^2 + y^2)^{-\eta/2}
  \sin(\eta \arctan(y/a))$ on $\mathrm{Re}(\eta) > -1$, $\eta = 0$ is a removable singularity
  requiring $\eta \ne 0$ (`Papers.arxiv_2205_03161.fourierSineTransform_cpow_mul_exp`), with the
  $\eta = 0$
  value $\arctan(y / a)$ proved in `Papers.arxiv_2205_03161.fourierSineTransform_inv_mul_exp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 1: Half-Integer Bessel Kernel Identities and Fox--Wright Exponent Parameter -/
section HalfIntegerBessel
/-- Complex half-integer Bessel identity: $J_{1/2}(x) = \sqrt{2/(\pi x)} \sin x$ for $x > 0$. -/
theorem besselJ_one_half_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.besselJ (1 / 2) (x : ℂ) =
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * Complex.sin (x : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_besselJ_of_pos (1 / 2) hx, Real.besselJ_one_half hx]; push_cast; rfl

/-- Complex half-integer Bessel identity: $J_{-1/2}(x) = \sqrt{2/(\pi x)} \cos x$ for $x > 0$. -/
theorem besselJ_neg_one_half_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.besselJ (-1 / 2) (x : ℂ) =
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * Complex.cos (x : ℂ) := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_besselJ_of_pos (-1 / 2) hx, Real.besselJ_neg_one_half hx]; push_cast; rfl

/-- Real kernel identity: $\sqrt{x y} J_{1/2}(x y) = \sqrt{2/\pi} \sin(x y)$ for $x, y > 0$. -/
theorem real_sqrt_mul_besselJ_one_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) * Real.besselJ (1 / 2) (x * y) =
      Real.sqrt (2 / Real.pi) * Real.sin (x * y) := by
  have hxy : 0 < x * y := mul_pos hx hy
  rw [Real.besselJ_one_half hxy, ← mul_assoc, ← Real.sqrt_mul hxy.le]
  congr 2; field_simp [hxy.ne', Real.pi_ne_zero]

/-- Complex kernel identity: $\sqrt{x y} J_{1/2}(x y) = \sqrt{2/\pi} \sin(x y)$ for $x, y > 0$. -/
theorem sqrt_mul_besselJ_one_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt (x * y) : ℂ) * Complex.besselJ (1 / 2) ((x * y : ℝ) : ℂ) =
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.sin ((x * y : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_besselJ_of_pos (1 / 2) (mul_pos hx hy), ← Complex.ofReal_mul,
    real_sqrt_mul_besselJ_one_half hx hy]; push_cast; rfl

/-- Real kernel identity: $\sqrt{x y} J_{-1/2}(x y) = \sqrt{2/\pi} \cos(x y)$ for $x, y > 0$. -/
theorem real_sqrt_mul_besselJ_neg_one_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) * Real.besselJ (-1 / 2) (x * y) =
      Real.sqrt (2 / Real.pi) * Real.cos (x * y) := by
  have hxy : 0 < x * y := mul_pos hx hy
  rw [Real.besselJ_neg_one_half hxy, ← mul_assoc, ← Real.sqrt_mul hxy.le]
  congr 2; field_simp [hxy.ne', Real.pi_ne_zero]

/-- Complex kernel identity: $\sqrt{x y} J_{-1/2}(x y) = \sqrt{2/\pi} \cos(x y)$ for $x, y > 0$. -/
theorem sqrt_mul_besselJ_neg_one_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt (x * y) : ℂ) * Complex.besselJ (-1 / 2) ((x * y : ℝ) : ℂ) =
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.cos ((x * y : ℝ) : ℂ) := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_besselJ_of_pos (-1 / 2) (mul_pos hx hy), ← Complex.ofReal_mul,
    real_sqrt_mul_besselJ_neg_one_half hx hy]; push_cast; rfl

/-- Scaled Mellin--Gamma exponent parameter $\sigma = (2\mu + 2\nu + 3) / (2\xi)$. -/
def foxWrightSigma (μ : ℂ) (ξ : ℝ) (ν : ℂ) : ℂ := (2 * μ + 2 * ν + 3) / (2 * (ξ : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2205_03161.foxWrightSigma`. -/
theorem foxWrightSigma_def (μ : ℂ) (ξ : ℝ) (ν : ℂ) :
    foxWrightSigma μ ξ ν = (2 * μ + 2 * ν + 3) / (2 * (ξ : ℂ)) := rfl

@[simp, grind =] theorem foxWrightSigma_re (μ : ℂ) (ξ : ℝ) (ν : ℂ) :
    (foxWrightSigma μ ξ ν).re = (2 * μ.re + 2 * ν.re + 3) / (2 * ξ) := by
  rw [foxWrightSigma_def, show (2 : ℂ) * (ξ : ℂ) = ((2 * ξ : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re]; simp

@[simp, grind =] theorem foxWrightSigma_ofReal (μ ξ ν : ℝ) :
    foxWrightSigma (μ : ℂ) ξ (ν : ℂ) = (((2 * μ + 2 * ν + 3) / (2 * ξ) : ℝ) : ℂ) := by
  rw [foxWrightSigma_def]; push_cast; rfl

/-- Specialization of `foxWrightSigma` at $\mu = \eta - 1$, $\xi = 1$, and $\nu = -1 / 2$. -/
theorem foxWrightSigma_sub_one_one_neg_one_half (η : ℂ) :
    foxWrightSigma (η - 1) 1 (-1 / 2) = η := by rw [foxWrightSigma_def]; push_cast; ring

/-- Specialization of `foxWrightSigma` at $\mu = \eta - 1$, $\xi = 1$, and $\nu = 1 / 2$. -/
theorem foxWrightSigma_sub_one_one_one_half (η : ℂ) :
    foxWrightSigma (η - 1) 1 (1 / 2) = η + 1 := by rw [foxWrightSigma_def]; push_cast; ring

end HalfIntegerBessel

/-! ### Part 2: First Generalized Bessel Definite Integral $F_1$ -/
section IntegralF1
/-- First generalized Bessel definite integral
$F_1(\mu, \xi, a, \nu, y) = \int_0^\infty x^\mu e^{-a x^\xi} \sqrt{x y}\,J_\nu(x y)\,dx$
for $\mu, a, \nu \in \mathbb{C}$ and $\xi, y \in \mathbb{R}$. -/
def besselFoxWrightIntegral1 (μ : ℂ) (ξ : ℝ) (a ν : ℂ) (y : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
    (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.besselFoxWrightIntegral1`. -/
theorem besselFoxWrightIntegral1_def (μ : ℂ) (ξ : ℝ) (a ν : ℂ) (y : ℝ) :
    besselFoxWrightIntegral1 μ ξ a ν y = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ *
      Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) * (Real.sqrt (x * y) : ℂ) *
      Complex.besselJ ν ((x * y : ℝ) : ℂ) := rfl

@[simp, grind =] theorem besselFoxWrightIntegral1_zero_right (μ : ℂ) (ξ : ℝ) (a ν : ℂ) :
    besselFoxWrightIntegral1 μ ξ a ν 0 = 0 := by simp [besselFoxWrightIntegral1_def]

/-- Real-valued generalized Bessel definite integral
$F_1(\mu, \xi, a, \nu, y) = \int_0^\infty x^\mu e^{-a x^\xi} \sqrt{x y}\,J_\nu(x y)\,dx$. -/
def realBesselFoxWrightIntegral1 (μ ξ a ν y : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-a * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realBesselFoxWrightIntegral1`. -/
theorem realBesselFoxWrightIntegral1_def (μ ξ a ν y : ℝ) :
    realBesselFoxWrightIntegral1 μ ξ a ν y = ∫ x in Set.Ioi (0 : ℝ),
      x ^ μ * Real.exp (-a * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y) := rfl

@[simp, grind =] theorem realBesselFoxWrightIntegral1_zero_right (μ ξ a ν : ℝ) :
    realBesselFoxWrightIntegral1 μ ξ a ν 0 = 0 := by simp [realBesselFoxWrightIntegral1_def]

/-- Coercion compatibility between `realBesselFoxWrightIntegral1` and `besselFoxWrightIntegral1`
for $y \ge 0$. -/
@[simp, grind =] theorem ofReal_realBesselFoxWrightIntegral1 (μ ξ a ν : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (realBesselFoxWrightIntegral1 μ ξ a ν y : ℂ) =
      besselFoxWrightIntegral1 (μ : ℂ) ξ (a : ℂ) (ν : ℂ) y := by
  rw [realBesselFoxWrightIntegral1_def, besselFoxWrightIntegral1_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cpow hx.le,
    Real.ofReal_besselJ_of_nonneg ν (mul_nonneg hx.le hy)]

/-- Half-integer cosine transform bridge: for $y > 0$,
$F_1(\eta - 1, 1, a, -1/2, y) = \sqrt{2/\pi}\,F_C(x \mapsto x^{\eta - 1} e^{-a x}; y)$. -/
theorem besselFoxWrightIntegral1_neg_one_half_eq_fourierCosineTransform
    (η a : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral1 (η - 1) 1 a (-1 / 2) y = (Real.sqrt (2 / Real.pi) : ℂ) *
      fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y := by
  rw [besselFoxWrightIntegral1_def, fourierCosineTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _),
    sqrt_mul_besselJ_neg_one_half hx hy, Complex.ofReal_cos, mul_comm x y]; ring

/-- Half-integer sine transform bridge: for $y > 0$,
$F_1(\eta - 1, 1, a, 1/2, y) = \sqrt{2/\pi}\,F_S(x \mapsto x^{\eta - 1} e^{-a x}; y)$. -/
theorem besselFoxWrightIntegral1_one_half_eq_fourierSineTransform
    (η a : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral1 (η - 1) 1 a (1 / 2) y = (Real.sqrt (2 / Real.pi) : ℂ) *
      fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y := by
  rw [besselFoxWrightIntegral1_def, fourierSineTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _),
    sqrt_mul_besselJ_one_half hx hy, Complex.ofReal_sin, mul_comm x y]; ring

/-- Global Bochner integrability of the integrand of `besselFoxWrightIntegral1` for $\xi > 0$,
$\mathrm{Re}(a) > 0$, $y > 0$, real order $\nu > -1$, and $\mathrm{Re}(\mu) + \nu > -3 / 2$. -/
theorem integrableOn_besselFoxWrightIntegral1_of_real_order {μ a : ℂ} {ξ ν y : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a.re) (hy : 0 < y) (hν : -1 < ν) (hμν : -3 / 2 < μ.re + ν) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ (ν : ℂ) ((x * y : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC_pos, hJ⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le hν
  let K : ℝ := C * y ^ (ν + 1 / 2) * max 1 ((1 + y) ^ (-ν - 1 / 2))
  have hdom1 : IntegrableOn (fun x : ℝ ↦ K * (x ^ (μ.re + ν + 1 / 2) * Real.exp (-a.re * x ^ ξ)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hξ ha).const_mul K
  have hdom2 : IntegrableOn (fun x : ℝ ↦ K * (x ^ μ.re * Real.exp (-a.re * x ^ ξ)))
      (Set.Ioi (1 : ℝ)) := by
    refine (((integrableOn_rpow_mul_exp_neg_mul_rpow (s := max μ.re 0 + 1)
      (by linarith [le_max_right μ.re 0]) hξ ha).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul K).mono'
      ((continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id fun x (hx : 1 < x) ↦
        Or.inl (zero_lt_one.trans hx).ne').mul (Real.continuous_exp.comp (continuous_const.mul
        (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hξ.le))).continuousOn)
        ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hK_nn : 0 ≤ K := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hK_nn
    simpa only [add_sub_cancel_right] using Real.rpow_le_rpow_of_exponent_le hx.le
      (le_trans (le_max_left μ.re 0) (by linarith))
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ (ν : ℂ) ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (x * y) ^ (-ν) * Real.besselJ ν (x * y)) (Set.Ioi 0) :=
      (PaperLib.Real.continuousOn_rpow_neg_mul_besselJ ν).comp (f := fun x : ℝ ↦ x * y)
        (continuousOn_id.mul continuousOn_const) fun x (hx : 0 < x) ↦ mul_pos hx hy
    have hreal : ContinuousOn (fun x : ℝ ↦ Real.besselJ ν (x * y)) (Set.Ioi (0 : ℝ)) :=
      ((ContinuousOn.rpow_const (p := ν) (continuousOn_id.mul continuousOn_const)
        fun x (hx : 0 < x) ↦ Or.inl (mul_pos hx hy).ne').mul h1).congr fun x (hx : 0 < x) ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
          rw [← mul_assoc, ← Real.rpow_add (mul_pos hx hy), add_neg_cancel, Real.rpow_zero, one_mul]
    have hJcont : ContinuousOn (fun x : ℝ ↦ Complex.besselJ (ν : ℂ) ((x * y : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := (Complex.continuous_ofReal.comp_continuousOn hreal).congr
      fun x (hx : 0 < x) ↦ (Real.ofReal_besselJ_of_pos ν (mul_pos hx hy)).symm
    refine (((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun x (hx : 0 < x) ↦ Or.inl (by simpa using hx)).mul (ContinuousOn.cexp
      (continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun x (hx : 0 < x) ↦ Or.inl (by simpa using hx))))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_id.mul continuous_const))).continuousOn).mul hJcont
  have hnorm : ∀ {x : ℝ}, 0 < x →
      ‖(x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ (ν : ℂ) ((x * y : ℝ) : ℂ)‖ ≤
      x ^ μ.re * Real.exp (-a.re * x ^ ξ) *
        (C * y ^ (ν + 1 / 2) * x ^ (ν + 1 / 2) * (1 + x * y) ^ (-ν - 1 / 2)) := fun {x} hx0 ↦ by
    have hxy : 0 < x * y := mul_pos hx0 hy
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_exp,
      ← Complex.ofReal_cpow hx0.le ξ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.ofReal_besselJ_of_pos ν hxy, Complex.norm_real, Real.norm_eq_abs,
      show (-a * ((x ^ ξ : ℝ) : ℂ)).re = -a.re * x ^ ξ by simp, mul_assoc (_ * _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show Real.sqrt (x * y) * |Real.besselJ ν (x * y)| =
        (x * y) ^ (ν + 1 / 2) * |(x * y) ^ (-ν) * Real.besselJ ν (x * y)| by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxy _), Real.sqrt_eq_rpow, ← mul_assoc,
            ← Real.rpow_add hxy]; ring_nf, Real.mul_rpow hx0.le hy.le]
    exact (mul_le_mul_of_nonneg_left (hJ (x * y) hxy) (by positivity)).trans_eq (by ring)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union
    ((hdom1.mono_set Set.Ioc_subset_Ioi_self).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_)
    (((hdom1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).add hdom2).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have h1xy : (1 + x * y) ^ (-ν - 1 / 2) ≤ max 1 ((1 + y) ^ (-ν - 1 / 2)) := by
      rcases le_or_gt 0 (-ν - 1 / 2) with hα | hα
      · exact (Real.rpow_le_rpow (by positivity) (by nlinarith [hx.2]) hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) hα.le).trans (le_max_left _ _)
    refine (hnorm hx0).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1xy
      (by positivity)) (by positivity)).trans_eq ?_)
    rw [show x ^ μ.re * Real.exp (-a.re * x ^ ξ) *
        (C * y ^ (ν + 1 / 2) * x ^ (ν + 1 / 2) * max 1 ((1 + y) ^ (-ν - 1 / 2))) =
      K * ((x ^ μ.re * x ^ (ν + 1 / 2)) * Real.exp (-a.re * x ^ ξ)) by dsimp [K]; ring,
      ← Real.rpow_add hx0]; ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1xy : (1 + x * y) ^ (-ν - 1 / 2) ≤
        max 1 ((1 + y) ^ (-ν - 1 / 2)) * (1 + x ^ (-ν - 1 / 2)) := by
      rcases le_or_gt 0 (-ν - 1 / 2) with hα | hα
      · exact (Real.rpow_le_rpow (by positivity) (show 1 + x * y ≤ x * (1 + y) by nlinarith)
          hα).trans ((by rw [Real.mul_rpow hx0.le (by positivity), mul_comm] :
            (x * (1 + y)) ^ (-ν - 1 / 2) = (1 + y) ^ (-ν - 1 / 2) * x ^ (-ν - 1 / 2)).trans_le
          (mul_le_mul (le_max_right _ _) (by linarith [Real.rpow_nonneg hx0.le (-ν - 1 / 2)])
            (by positivity) (by positivity)))
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) hα.le).trans
          (by nlinarith [le_max_left 1 ((1 + y) ^ (-ν - 1 / 2)),
            Real.rpow_nonneg hx0.le (-ν - 1 / 2)])
    refine (hnorm hx0).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1xy
      (by positivity)) (by positivity)).trans_eq ?_)
    dsimp only [Pi.add_apply]
    rw [show x ^ μ.re * Real.exp (-a.re * x ^ ξ) *
        (C * y ^ (ν + 1 / 2) * x ^ (ν + 1 / 2) *
          (max 1 ((1 + y) ^ (-ν - 1 / 2)) * (1 + x ^ (-ν - 1 / 2)))) =
      K * ((x ^ μ.re * x ^ (ν + 1 / 2) + x ^ μ.re * (x ^ (ν + 1 / 2) * x ^ (-ν - 1 / 2))) *
        Real.exp (-a.re * x ^ ξ)) by dsimp [K]; ring,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      show ν + 1 / 2 + (-ν - 1 / 2) = 0 by ring, Real.rpow_zero, mul_one]; ring_nf

/-- Global Lebesgue integrability of the integrand of
`Papers.arxiv_2205_03161.realBesselFoxWrightIntegral1`
for all $\xi > 0$, $a > 0$, $y > 0$, $\nu > -1$, and $\mu + \nu > -3 / 2$. -/
theorem integrableOn_realBesselFoxWrightIntegral1 {μ ξ a ν y : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a) (hy : 0 < y) (hν : -1 < ν) (hμν : -3 / 2 < μ + ν) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ μ * Real.exp (-a * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y))
      (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
    Complex.reCLM.integrable_comp (integrableOn_besselFoxWrightIntegral1_of_real_order
      (μ := (μ : ℂ)) (a := (a : ℂ)) hξ (by simpa using ha) hy hν (by simpa using hμν))
  refine hint.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [← Real.ofReal_besselJ_of_pos ν (mul_pos hx hy), ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

end IntegralF1

/-! ### Part 3: Fox--Wright Evaluation of $F_1$ and Convergence-Regime Sharpness -/
section Theorem1AndSharpness
private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private def besselSeriesIntegrand (μ : ℂ) (ξ : ℝ) (a ν : ℂ) (y : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
    ((-((y : ℂ) ^ 2 / 4)) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (k : ℂ)))) *
    ((x : ℂ) ^ (μ + ν + 1 / 2 + 2 * (k : ℂ)) * Complex.exp (-((x : ℂ) ^ (ξ : ℂ)) * a))

private lemma hasSum_besselSeriesIntegrand (μ : ℂ) (ξ : ℝ) (a ν : ℂ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun k : ℕ ↦ besselSeriesIntegrand μ ξ a ν y k x)
      ((x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsqrt : (Real.sqrt (x * y) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hx.le hy.le, Complex.ofReal_mul,
      Complex.ofReal_cpow hx.le, Complex.ofReal_cpow hy.le]; push_cast; rfl
  refine ((Complex.hasSum_besselJ ν ((x * y : ℝ) : ℂ)).mul_left
    ((x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) * (Real.sqrt (x * y) : ℂ))).congr_fun
    fun k ↦ ?_
  dsimp only [besselSeriesIntegrand]
  have hpow : (((x * y : ℝ) : ℂ) / 2) ^ (2 * (k : ℂ) + ν) =
      ((x : ℂ) ^ (ν + 2 * (k : ℂ)) * (y : ℂ) ^ ν / (2 : ℂ) ^ ν) * ((y : ℂ) ^ 2 / 4) ^ k := by
    have hxy2_ne : (((x * y : ℝ) : ℂ) / 2) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hx hy).ne') two_ne_zero
    have hy2 : (2 : ℂ) ^ ν * ((y / 2 : ℝ) : ℂ) ^ ν = (y : ℂ) ^ ν := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.mul_cpow_ofReal_nonneg zero_le_two (by positivity)]; push_cast; ring_nf
    have hdiv_nu : (((x * y : ℝ) : ℂ) / 2) ^ ν = (x : ℂ) ^ ν * (y : ℂ) ^ ν / (2 : ℂ) ^ ν := by
      rw [show (((x * y : ℝ) : ℂ) / 2) = (x : ℂ) * (((y / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg hx.le (by positivity),
        eq_div_iff (cpow_ne_zero_of_ne_zero two_ne_zero ν)]
      linear_combination (x : ℂ) ^ ν * hy2
    have hxk : (x : ℂ) ^ ν * (x : ℂ) ^ (2 * (k : ℂ)) = (x : ℂ) ^ (ν + 2 * (k : ℂ)) :=
      (Complex.cpow_add _ _ hxC).symm
    rw [show (2 : ℂ) * (k : ℂ) + ν = ν + ((2 * k : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hxy2_ne, Complex.cpow_natCast, hdiv_nu, Complex.ofReal_mul, div_pow,
      mul_pow, pow_mul (y : ℂ) 2 k, pow_mul (2 : ℂ) 2 k, show (2 : ℂ) ^ 2 = 4 by norm_num,
      ← Complex.cpow_natCast (x : ℂ) (2 * k),
      show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring, div_pow]
    linear_combination ((y : ℂ) ^ 2) ^ k / (4 : ℂ) ^ k * (y : ℂ) ^ ν / (2 : ℂ) ^ ν * hxk
  have hx_all : (x : ℂ) ^ μ * (x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (ν + 2 * (k : ℂ)) =
      (x : ℂ) ^ (μ + ν + 1 / 2 + 2 * (k : ℂ)) := by
    rw [← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC]; congr 1; ring
  have hy_all : (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ ν = (y : ℂ) ^ (ν + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hyC]; congr 1; ring
  rw [hsqrt, hpow, show (k : ℂ) + ν + 1 = ν + 1 + (k : ℂ) by ring,
    show -a * (x : ℂ) ^ (ξ : ℂ) = -((x : ℂ) ^ (ξ : ℂ)) * a by ring, ← hx_all, ← hy_all,
    show (-((y : ℂ) ^ 2 / 4)) ^ k = (-1 : ℂ) ^ k * ((y : ℂ) ^ 2 / 4) ^ k by
      rw [← mul_pow]; ring_nf]; ring

private lemma cpow_neg_add_nat_mul_div {a σ : ℂ} {ξ : ℝ} (ha : a ≠ 0) (k : ℕ) :
    a ^ (-(σ + (k : ℂ) * ((2 / ξ : ℝ) : ℂ))) = a ^ (-σ) * ((a ^ ((2 / ξ : ℝ) : ℂ)) ^ k)⁻¹ := by
  rw [Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero ha,
    Complex.cpow_def_of_ne_zero ha, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

private lemma real_integral_rpow_mul_exp_neg_mul_rpow {α s r : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x ^ α) =
      α⁻¹ * Real.Gamma (s / α) * r ^ (-s / α) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, show (∫ x in Set.Ioi (0 : ℝ),
      ((x ^ (s - 1) * Real.exp (-r * x ^ α) : ℝ) : ℂ)) = ∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((x : ℂ) ^ (α : ℂ)) * (r : ℂ)) from
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cpow hx.le]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring,
    Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi hα (by simpa using hs) (by simpa using hr),
    show (s : ℂ) / (α : ℂ) = ((s / α : ℝ) : ℂ) by push_cast; rfl,
    show -(s : ℂ) / (α : ℂ) = ((-s / α : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← Complex.ofReal_cpow hr.le]; push_cast; rfl

private lemma integral_besselSeriesIntegrand {μ a ν : ℂ} {ξ y : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a.re) (hμν : -3 / 2 < (μ + ν).re) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), besselSeriesIntegrand μ ξ a ν y k x =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ) * a ^ foxWrightSigma μ ξ ν)) *
        Complex.genWrightTerm ![foxWrightSigma μ ξ ν] ![2 / ξ] ![ν + 1] ![1]
          (-((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ))) k := by
  let s : ℂ := μ + ν + 3 / 2 + 2 * (k : ℂ)
  have hs_re : 0 < s.re := by
    have : s.re = (μ + ν).re + 3 / 2 + 2 * (k : ℝ) := by simp [s]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have hs_div : s / (ξ : ℂ) = foxWrightSigma μ ξ ν + (k : ℂ) * ((2 / ξ : ℝ) : ℂ) := by
    dsimp [s]; rw [foxWrightSigma_def]; push_cast; field_simp [hξC]
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hgamma := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := ξ) (s := s) (z := a)
    hξ hs_re ha
  rw [show s - 1 = μ + ν + 1 / 2 + 2 * (k : ℂ) by dsimp [s]; ring] at hgamma
  dsimp only [besselSeriesIntegrand]
  rw [integral_const_mul, hgamma, show -s / (ξ : ℂ) = -(s / (ξ : ℂ)) by ring, hs_div,
    cpow_neg_add_nat_mul_div ha_ne k, Complex.cpow_neg a (foxWrightSigma μ ξ ν),
    Complex.genWrightTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul,
    mul_comm ((2 / ξ : ℝ) : ℂ) (k : ℂ)]
  rw [show -((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ)) = (-((y : ℂ) ^ 2 / 4)) *
      (a ^ ((2 / ξ : ℝ) : ℂ))⁻¹ by field_simp [cpow_ne_zero_of_ne_zero ha_ne _], mul_pow, inv_pow]
  field_simp [cpow_ne_zero_of_ne_zero two_ne_zero ν, hξC, cpow_ne_zero_of_ne_zero ha_ne _,
    Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma integral_norm_besselSeriesIntegrand {μ a ν : ℂ} {ξ y : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), ‖besselSeriesIntegrand μ ξ a ν y k x‖ =
      (‖(y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν‖ / (ξ * a.re ^ (foxWrightSigma μ ξ ν).re)) *
        ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
          ((y ^ 2 / (4 * a.re ^ (2 / ξ)) : ℝ) : ℂ) k‖ := by
  let σR : ℝ := (foxWrightSigma μ ξ ν).re
  let sR : ℝ := μ.re + ν.re + 3 / 2 + 2 * (k : ℝ)
  have hs_pos : 0 < sR := by
    dsimp [sR]; rw [Complex.add_re] at hμν; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hσR_pos : 0 < σR := by
    dsimp [σR]; rw [foxWrightSigma_re]
    exact div_pos (by rw [Complex.add_re] at hμν; linarith) (by positivity)
  have hs_div : sR / ξ = σR + (k : ℝ) * (2 / ξ) := by
    dsimp [sR, σR]; rw [foxWrightSigma_re]; field_simp [hξ.ne']
  let c_k : ℝ := ‖((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
    ((-((y : ℂ) ^ 2 / 4)) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (k : ℂ))))‖
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), ‖besselSeriesIntegrand μ ξ a ν y k x‖ =
      c_k * (x ^ (sR - 1) * Real.exp (-a.re * x ^ ξ)) := fun x (hx : 0 < x) ↦ by
    dsimp only [besselSeriesIntegrand, c_k, sR]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
      ← Complex.ofReal_cpow hx.le ξ,
      show (-((x ^ ξ : ℝ) : ℂ) * a).re = -a.re * x ^ ξ by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero]; ring,
      show (μ + ν + 1 / 2 + 2 * (k : ℂ)).re = (μ.re + ν.re + 3 / 2 + 2 * (k : ℝ)) - 1 by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
          Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
          mul_zero, sub_zero]; ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    real_integral_rpow_mul_exp_neg_mul_rpow hξ hs_pos ha, show -sR / ξ = -(sR / ξ) by ring, hs_div,
    Complex.genWrightTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  dsimp only [c_k]; simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
  have hG_norm : ‖Complex.Gamma ((σR : ℂ) + ((2 / ξ : ℝ) : ℂ) * (k : ℂ))‖ =
      Real.Gamma (σR + (k : ℝ) * (2 / ξ)) := by
    rw [show (σR : ℂ) + ((2 / ξ : ℝ) : ℂ) * (k : ℂ) = ((σR + (k : ℝ) * (2 / ξ) : ℝ) : ℂ) by
        push_cast; ring, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hy_norm : ‖(-((y : ℂ) ^ 2 / 4)) ^ k‖ = (y ^ 2 / 4) ^ k := by
    rw [norm_pow, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le,
      show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  have hz_norm : ‖(((y ^ 2 / (4 * a.re ^ (2 / ξ)) : ℝ) : ℂ)) ^ k‖ =
      (y ^ 2 / 4) ^ k * (a.re ^ ((k : ℝ) * (2 / ξ)))⁻¹ := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show y ^ 2 / (4 * a.re ^ (2 / ξ)) = (y ^ 2 / 4) * (a.re ^ (2 / ξ))⁻¹ by ring,
      mul_pow, inv_pow, ← Real.rpow_natCast (a.re ^ (2 / ξ)), ← Real.rpow_mul ha.le,
      mul_comm (2 / ξ) (k : ℝ)]
  have ha_split : a.re ^ (-(σR + (k : ℝ) * (2 / ξ))) =
      (a.re ^ σR)⁻¹ * (a.re ^ ((k : ℝ) * (2 / ξ)))⁻¹ := by
    rw [neg_add, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_neg ha.le]
  rw [norm_mul, norm_div, norm_mul, norm_div, norm_div, norm_mul, norm_div,
    Complex.norm_natCast, hG_norm, hy_norm, hz_norm, ha_split]
  have ha_sig_ne : a.re ^ σR ≠ 0 := (Real.rpow_pos_of_pos ha σR).ne'
  dsimp only [σR] at ha_sig_ne ⊢
  field_simp [hξ.ne', ha_sig_ne, Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma eval_and_integrableOn_besselFoxWrightIntegral1_of_summable {μ a ν : ℂ} {ξ y : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hsum : Summable fun k : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * a.re ^ (2 / ξ)) : ℝ) : ℂ) k‖) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    besselFoxWrightIntegral1 μ ξ a ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ) * a ^ foxWrightSigma μ ξ ν)) *
        Complex.genWright 1 1 ![foxWrightSigma μ ξ ν] ![2 / ξ] ![ν + 1] ![1]
          (-((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ))) := by
  let F : ℕ → ℝ → ℂ := besselSeriesIntegrand μ ξ a ν y
  have hF_int (k : ℕ) : Integrable (F k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hs_re : 0 < (μ + ν + 3 / 2 + 2 * (k : ℂ)).re := by
      have : (μ + ν + 3 / 2 + 2 * (k : ℂ)).re = (μ + ν).re + 3 / 2 + 2 * (k : ℝ) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
      (Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi hξ hs_re ha).const_mul
        (((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
          ((-((y : ℂ) ^ 2 / 4)) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (k : ℂ)))))
    exact hint.congr_fun (fun _ _ ↦ by dsimp only [F, besselSeriesIntegrand]; ring_nf)
      measurableSet_Ioi
  have hB_int_sum : Summable fun k : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F k x‖ :=
    (hsum.mul_left
      (‖(y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν‖ / (ξ * a.re ^ (foxWrightSigma μ ξ ν).re))).congr
      fun k ↦ (integral_norm_besselSeriesIntegrand hξ ha hy hμν k).symm
  have hlin_lt_top : (∫⁻ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, ‖F k x‖ₑ) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
    simp_rw [fun k ↦ show (∫⁻ x in Set.Ioi (0 : ℝ), ‖F k x‖ₑ) =
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖F k x‖) by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int k).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm (F k x)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hB_int_sum]
    exact ENNReal.ofReal_lt_top
  have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), HasSum (fun k : ℕ ↦ F k x)
      ((x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hx ↦
      hasSum_besselSeriesIntegrand μ ξ a ν hx hy)
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N x ↦ ∑ k ∈ Finset.range N, F k x) (fun N ↦ by
        rw [← Finset.sum_fn]; exact Finset.aestronglyMeasurable_sum _ fun k _ ↦ (hF_int k).1)
      (by filter_upwards [hlim] with x hx using hx.tendsto_sum_nat),
    lt_of_le_of_lt (lintegral_mono_ae (by
      filter_upwards [hlim] with x hx; rw [← hx.tsum_eq]; exact eNorm_tsum_le_tsum_eNorm))
      hlin_lt_top⟩, ?_⟩
  have hhasSum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hB_int_sum
  rw [besselFoxWrightIntegral1_def,
    ← integral_congr_ae (by filter_upwards [hlim] with x hx using hx.tsum_eq),
    ← hhasSum_int.tsum_eq, Complex.genWright_eq_tsum_genWrightTerm, ← tsum_mul_left]
  exact tsum_congr fun k ↦ integral_besselSeriesIntegrand hξ ha hμν k

private lemma summable_norm_foxWrightTerm_theorem1_of_one_lt {μ a ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) :
    Summable fun k : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ ξ ν).re : ℂ)] ![2 / ξ] ![ν + 1] ![1]
        ((y ^ 2 / (4 * a.re ^ (2 / ξ)) : ℝ) : ℂ) k‖ := by
  have hξ0 : 0 < ξ := zero_lt_one.trans hξ
  have hΔ : -1 < Complex.genWrightDelta ![2 / ξ] ![1] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    linarith [(div_lt_iff₀ hξ0).mpr (show (2 : ℝ) < 2 * ξ by linarith)]
  refine (Complex.summable_norm_genWright_term (α := ![2 / ξ])
    ![(↑(foxWrightSigma μ ξ ν).re : ℂ)]
    (fun i ↦ by fin_cases i; exact (div_pos two_pos hξ0).le) ![ν + 1] (β := ![1])
    (by simpa [Complex.genWrightDelta_def] using hΔ)
    ((y ^ 2 / (4 * a.re ^ (2 / ξ)) : ℝ) : ℂ)).congr fun k ↦ ?_
  rw [Complex.genWrightTerm_def]

private lemma summable_norm_foxWrightTerm_theorem1_one {μ a ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hya : y < a.re) :
    Summable fun k : ℕ ↦
      ‖Complex.genWrightTerm ![(↑(foxWrightSigma μ 1 ν).re : ℂ)] ![(2 : ℝ) / 1] ![ν + 1] ![1]
        ((y ^ 2 / (4 * a.re ^ ((2 : ℝ) / 1)) : ℝ) : ℂ) k‖ := by
  have ha : 0 < a.re := hy.trans hya
  have hΔ : Complex.genWrightDelta ![(2 : ℝ) / 1] ![1] = -1 := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]; norm_num
  have hρ : Complex.genWrightRadius ![(2 : ℝ) / 1] ![1] = 1 / 4 := by
    rw [Complex.genWrightRadius_def, Fin.prod_univ_one, Fin.prod_univ_one]
    norm_num [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
  have hz : ‖((y ^ 2 / (4 * a.re ^ ((2 : ℝ) / 1)) : ℝ) : ℂ)‖ <
      Complex.genWrightRadius ![(2 : ℝ) / 1] ![1] := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two, div_lt_iff₀ (by positivity)]
    nlinarith
  exact Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one
    ![(↑(foxWrightSigma μ 1 ν).re : ℂ)] ![ν + 1]
    (fun i ↦ by fin_cases i; norm_num) (fun j ↦ by fin_cases j; norm_num) hΔ hz

/-- Bochner integrability of `besselFoxWrightIntegral1` for $\nu \in \mathbb{C}$ in $\xi > 1$,
$\mathrm{Re}(a) > 0$, $y > 0$, and $\mathrm{Re}(\mu + \nu) > -3 / 2$. -/
theorem integrableOn_besselFoxWrightIntegral1_of_one_lt {μ a ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (ha : 0 < a.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ (ξ : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
  (eval_and_integrableOn_besselFoxWrightIntegral1_of_summable (zero_lt_one.trans hξ) ha hy hμν
    (summable_norm_foxWrightTerm_theorem1_of_one_lt hξ)).1

/-- **Repaired Fox--Wright evaluation of $F_1$ in $\xi > 1$**: for $\xi > 1$, $\mathrm{Re}(a) > 0$,
$y > 0$, $\mathrm{Re}(\mu + \nu) > -3 / 2$, and $\sigma = (2\mu + 2\nu + 3)/(2\xi)$,
$F_1(\mu, \xi, a, \nu, y) = \frac{y^{\nu + 1/2}}{2^\nu \xi a^\sigma}\,{}_1\Psi_1[(\sigma, 2/\xi);
(\nu + 1, 1) \mid -y^2 / (4 a^{2/\xi})]$. -/
theorem besselFoxWrightIntegral1_eq_foxWright_of_one_lt {μ a ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (ha : 0 < a.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re) :
    besselFoxWrightIntegral1 μ ξ a ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ) * a ^ foxWrightSigma μ ξ ν)) *
        Complex.genWright 1 1 ![foxWrightSigma μ ξ ν] ![2 / ξ] ![ν + 1] ![1]
          (-((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ))) :=
  (eval_and_integrableOn_besselFoxWrightIntegral1_of_summable (zero_lt_one.trans hξ) ha hy hμν
    (summable_norm_foxWrightTerm_theorem1_of_one_lt hξ)).2

/-- Real Fox--Wright evaluation of $F_1$ in $\xi > 1$: for $\xi > 1$, $a > 0$, $y > 0$,
$\mu + \nu > -3 / 2$, and $\sigma = (2\mu + 2\nu + 3)/(2\xi)$, $F_1(\mu, \xi, a, \nu, y) =
\frac{y^{\nu + 1/2}}{2^\nu \xi a^\sigma}\,{}_1\Psi_1[(\sigma, 2/\xi); (\nu + 1, 1) \mid
-y^2 / (4 a^{2/\xi})]$. -/
theorem realBesselFoxWrightIntegral1_eq_foxWright_of_one_lt {μ ξ a ν y : ℝ}
    (hξ : 1 < ξ) (ha : 0 < a) (hy : 0 < y) (hμν : -3 / 2 < μ + ν) :
    realBesselFoxWrightIntegral1 μ ξ a ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * ξ * a ^ ((2 * μ + 2 * ν + 3) / (2 * ξ)))) *
        Real.genWright 1 1 ![(2 * μ + 2 * ν + 3) / (2 * ξ)] ![2 / ξ] ![ν + 1] ![1]
          (-y ^ 2 / (4 * a ^ (2 / ξ))) := by
  apply Complex.ofReal_injective
  rw [ofReal_realBesselFoxWrightIntegral1 μ ξ a ν hy.le,
    besselFoxWrightIntegral1_eq_foxWright_of_one_lt hξ (by simpa using ha) hy
      (by simpa [Complex.add_re] using hμν), Complex.ofReal_mul, Complex.ofReal_genWright 1 1]
  congr 1
  · rw [foxWrightSigma_ofReal, Complex.ofReal_div (y ^ (ν + 1 / 2)), Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_cpow hy.le, Complex.ofReal_cpow zero_le_two,
      Complex.ofReal_cpow ha.le]; push_cast; rfl
  · congr 1
    · funext i; fin_cases i; simp [foxWrightSigma_ofReal]
    · funext j; fin_cases j; simp
    · rw [← Complex.ofReal_cpow ha.le]; push_cast; ring

/-- Bochner integrability of `besselFoxWrightIntegral1` at $\xi = 1$ inside $0 < y < \mathrm{Re}(a)$
for $\mathrm{Re}(\mu + \nu) > -3 / 2$. -/
theorem integrableOn_besselFoxWrightIntegral1_one {μ a ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hya : y < a.re) (hμν : -3 / 2 < (μ + ν).re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-a * (x : ℂ) ^ ((1 : ℝ) : ℂ)) *
        (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
  (eval_and_integrableOn_besselFoxWrightIntegral1_of_summable one_pos (hy.trans hya) hy hμν
    (summable_norm_foxWrightTerm_theorem1_one hy hya)).1

/-- **Repaired Fox--Wright evaluation of $F_1$ at $\xi = 1$**: for $0 < y < \mathrm{Re}(a)$ and
$\mathrm{Re}(\mu + \nu) > -3 / 2$, with $\sigma = \mu + \nu + 3/2$, $F_1(\mu, 1, a, \nu, y) =
\frac{y^{\nu + 1/2}}{2^\nu a^\sigma}\,{}_1\Psi_1[(\sigma, 2); (\nu + 1, 1) \mid -y^2 / (4 a^2)]$. -/
theorem besselFoxWrightIntegral1_eq_foxWright_one {μ a ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hya : y < a.re) (hμν : -3 / 2 < (μ + ν).re) :
    besselFoxWrightIntegral1 μ 1 a ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * a ^ foxWrightSigma μ 1 ν)) *
        Complex.genWright 1 1 ![foxWrightSigma μ 1 ν] ![2] ![ν + 1] ![1]
          (-((y : ℂ) ^ 2) / (4 * a ^ 2)) := by
  have heval := (eval_and_integrableOn_besselFoxWrightIntegral1_of_summable one_pos
    (hy.trans hya) hy hμν (summable_norm_foxWrightTerm_theorem1_one hy hya)).2
  rw [heval, show a ^ (((2 : ℝ) / 1 : ℝ) : ℂ) = a ^ 2 by
      rw [show ((2 : ℝ) / 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Complex.ofReal_natCast,
        Complex.cpow_natCast],
    show (![(2 : ℝ) / 1] : Fin 1 → ℝ) = ![2] by funext i; fin_cases i; norm_num,
    Complex.ofReal_one, mul_one]

/-- Real Fox--Wright evaluation of $F_1$ at $\xi = 1$: for $0 < y < a$ and $\mu + \nu > -3 / 2$,
$F_1(\mu, 1, a, \nu, y) = \frac{y^{\nu + 1/2}}{2^\nu a^{\mu + \nu + 3/2}}\,
{}_1\Psi_1[(\mu + \nu + 3/2, 2); (\nu + 1, 1) \mid -y^2 / (4 a^2)]$. -/
theorem realBesselFoxWrightIntegral1_eq_foxWright_one {μ a ν y : ℝ}
    (hy : 0 < y) (hya : y < a) (hμν : -3 / 2 < μ + ν) :
    realBesselFoxWrightIntegral1 μ 1 a ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * a ^ (μ + ν + 3 / 2))) *
        Real.genWright 1 1 ![μ + ν + 3 / 2] ![2] ![ν + 1] ![1] (-y ^ 2 / (4 * a ^ 2)) := by
  have ha : 0 < a := hy.trans hya
  apply Complex.ofReal_injective
  rw [ofReal_realBesselFoxWrightIntegral1 μ 1 a ν hy.le,
    besselFoxWrightIntegral1_eq_foxWright_one hy (by simpa using hya)
      (by simpa [Complex.add_re] using hμν), Complex.ofReal_mul, Complex.ofReal_genWright 1 1]
  have hsig : foxWrightSigma (μ : ℂ) 1 (ν : ℂ) = ((μ + ν + 3 / 2 : ℝ) : ℂ) := by
    rw [foxWrightSigma_ofReal]; congr 1; ring
  congr 1
  · rw [hsig, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hy.le,
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow ha.le]; push_cast; rfl
  · congr 1
    · funext i; fin_cases i; simp [hsig]
    · funext j; fin_cases j; simp
    · push_cast; ring

private lemma realFoxWright_eq_zero_of_not_summable {σ A ν B z : ℝ}
    (hnot : ¬ Summable (Complex.genWrightTerm ![(σ : ℂ)] ![A] ![(ν : ℂ) + 1] ![B] (z : ℂ))) :
    Real.genWright 1 1 ![σ] ![A] ![ν + 1] ![B] z = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_genWright, Complex.ofReal_zero, Complex.genWright_eq_tsum_genWrightTerm,
    tsum_eq_zero_of_not_summable ?_]
  refine fun hs ↦ hnot (hs.congr fun _ ↦ ?_)
  congr 1 <;> [funext i; funext j] <;> [fin_cases i; fin_cases j] <;> simp

private lemma sigma_not_neg_nat {σ : ℂ} {A : ℝ} (hσ : 0 < σ.re) (hA : 0 ≤ A)
    (k : ℕ) (i : Fin 1) (m : ℕ) : (![σ] i + ((![A] i : ℝ) : ℂ) * (k : ℂ)) ≠ -(m : ℂ) := by
  fin_cases i; intro h
  have hre := congrArg Complex.re h
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re] at hre
  linarith [mul_nonneg hA (Nat.cast_nonneg k), Nat.cast_nonneg (α := ℝ) m]

/-- Sub-critical divergence in $0 < \xi < 1$: for $0 < \xi < 1$, $\mathrm{Re}(a) > 0$, $y > 0$,
$\mathrm{Re}(\sigma) > 0$, and $\nu + 1$ avoiding nonpositive integers, the series terms of
${}_1\Psi_1[(\sigma, 2/\xi); (\nu + 1, 1) \mid -y^2 / (4 a^{2/\xi})]$ are not summable. -/
theorem not_summable_foxWrightTerm_theorem1_of_lt_one {σ a ν : ℂ} {ξ y : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (ha : 0 < a.re) (hy : 0 < y) (hσ : 0 < σ.re)
    (hν : ∀ (k m : ℕ), ν + 1 + (k : ℂ) ≠ -(m : ℂ)) :
    ¬ Summable (Complex.genWrightTerm ![σ] ![2 / ξ] ![ν + 1] ![1]
      (-((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ)))) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hz_ne : -((y : ℂ) ^ 2) / (4 * a ^ ((2 / ξ : ℝ) : ℂ)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hy.ne')))
      (mul_ne_zero (by norm_num) (cpow_ne_zero_of_ne_zero ha_ne _))
  have hΔ : Complex.genWrightDelta ![2 / ξ] ![1] < -1 := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    linarith [(lt_div_iff₀ hξ0).mpr (show 2 * ξ < 2 by linarith)]
  exact Complex.not_summable_genWrightTerm_of_delta_lt_neg_one
    (sigma_not_neg_nat hσ (div_pos two_pos hξ0).le)
    (fun k j m h ↦ by fin_cases j; exact hν k m (by simpa using h))
    (fun i ↦ by fin_cases i; exact (div_pos two_pos hξ0).le)
    (fun j ↦ by fin_cases j; norm_num) hΔ hz_ne

/-- Sub-critical counterexample ($\xi = 1/2, a = 10, y = 1, \mu = 1, \nu = -1/2, \sigma = 6$)
satisfying $\xi > 0, a > 0, y > 0, \mu + \nu = 1/2 > -1/2$: the Bessel integral is integrable and
strictly positive, whereas the ${}_1\Psi_1$ series diverges (so its `tsum` vanishes). -/
theorem counterexample_besselFoxWrightIntegral1_subcritical :
    let μ : ℝ := 1; let ξ : ℝ := 1 / 2; let a : ℝ := 10; let ν : ℝ := -1 / 2; let y : ℝ := 1
    let σ : ℝ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    0 < ξ ∧ 0 < a ∧ 0 < y ∧ -1 / 2 < μ + ν ∧
      IntegrableOn
        (fun x : ℝ ↦ x ^ μ * Real.exp (-a * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y))
        (Set.Ioi (0 : ℝ)) ∧
      0 < realBesselFoxWrightIntegral1 μ ξ a ν y ∧
      ¬ Summable (Complex.genWrightTerm ![(σ : ℂ)] ![2 / ξ] ![(ν : ℂ) + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (a : ℂ) ^ ((2 / ξ : ℝ) : ℂ)))) ∧
      realBesselFoxWrightIntegral1 μ ξ a ν y ≠
        (y ^ (ν + 1 / 2) / (2 ^ ν * ξ * a ^ σ)) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1] (-y ^ 2 / (4 * a ^ (2 / ξ))) := by
  dsimp only
  have hint := integrableOn_realBesselFoxWrightIntegral1 (μ := 1) (ξ := 1 / 2) (a := 10)
    (ν := -1 / 2) (y := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot_sum : ¬ Summable (Complex.genWrightTerm
      ![(((2 * (1 : ℝ) + 2 * (-1 / 2 : ℝ) + 3) / (2 * (1 / 2 : ℝ)) : ℝ) : ℂ)]
      ![2 / (1 / 2 : ℝ)] ![((-1 / 2 : ℝ) : ℂ) + 1] ![1]
      (-(((1 : ℝ) : ℂ) ^ 2) / (4 * ((10 : ℝ) : ℂ) ^ ((2 / (1 / 2 : ℝ) : ℝ) : ℂ)))) := by
    refine not_summable_foxWrightTerm_theorem1_of_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) fun k m h ↦ ?_
    have hre : (-1 / 2 : ℝ) + 1 + (k : ℝ) = -(m : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hpos_int : 0 < realBesselFoxWrightIntegral1 1 (1 / 2) 10 (-1 / 2) 1 := by
    rw [realBesselFoxWrightIntegral1_def, show (∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) *
        Real.exp (-10 * x ^ (1 / 2 : ℝ)) * Real.sqrt (x * 1) * Real.besselJ (-1 / 2) (x * 1)) =
        Real.sqrt (2 / Real.pi) *
          ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-10 * x ^ (1 / 2 : ℝ)) * Real.cos x by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [mul_assoc (_ * _), real_sqrt_mul_besselJ_neg_one_half hx one_pos, Real.rpow_one, mul_one]
      ring]
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
    have hc : IntegrableOn _ (Set.Ioi (0 : ℝ)) := hint.const_mul (Real.sqrt (2 / Real.pi))⁻¹
    have hint_cos : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-10 * x ^ (1 / 2 : ℝ)) * Real.cos x)
        (Set.Ioi (0 : ℝ)) := hc.congr_fun (fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [mul_assoc (_ * _), real_sqrt_mul_besselJ_neg_one_half hx one_pos, Real.rpow_one, mul_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 / Real.pi)).ne'])
      measurableSet_Ioi
    have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ)))
        (Set.Ioi (0 : ℝ)) := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num)
      (by norm_num)
    have hint2 : IntegrableOn
        (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ ((4 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ))))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)).const_mul _
    have hlow : ∫ x in Set.Ioi (0 : ℝ), (x ^ ((2 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ)) -
          (1 / 2 : ℝ) * (x ^ ((4 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ)))) ≤
        ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-10 * x ^ (1 / 2 : ℝ)) * Real.cos x :=
      setIntegral_mono_on (hint1.sub hint2) hint_cos measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [show x ^ ((2 : ℝ) - 1) = x by norm_num,
          show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (by positivity)).trans'
          (by ring_nf; rfl)
    have heval : ∫ x in Set.Ioi (0 : ℝ), (x ^ ((2 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ)) -
          (1 / 2 : ℝ) * (x ^ ((4 : ℝ) - 1) * Real.exp (-10 * x ^ (1 / 2 : ℝ)))) =
        2 * Real.Gamma 4 * (10 : ℝ) ^ (-4 : ℝ) - Real.Gamma 8 * (10 : ℝ) ^ (-8 : ℝ) := by
      rw [integral_sub hint1 hint2, integral_const_mul,
        real_integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num),
        real_integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hval_pos : 0 < 2 * Real.Gamma 4 * (10 : ℝ) ^ (-4 : ℝ) -
        Real.Gamma 8 * (10 : ℝ) ^ (-8 : ℝ) := by
      rw [show (-4 : ℝ) = (-4 : ℤ) by norm_num, Real.rpow_intCast,
        show (-8 : ℝ) = (-8 : ℤ) by norm_num, Real.rpow_intCast,
        show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
        show (8 : ℝ) = ((7 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    exact hval_pos.trans_le (heval.symm.trans_le hlow)
  have hrhs_zero : Real.genWright 1 1
      ![(2 * (1 : ℝ) + 2 * (-1 / 2 : ℝ) + 3) / (2 * (1 / 2 : ℝ))] ![2 / (1 / 2 : ℝ)]
      ![(-1 / 2 : ℝ) + 1] ![1] (-(1 : ℝ) ^ 2 / (4 * (10 : ℝ) ^ (2 / (1 / 2 : ℝ)))) = 0 :=
    realFoxWright_eq_zero_of_not_summable fun hs ↦ hnot_sum (hs.congr fun _ ↦ by
      congr 1; rw [← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 10)]; push_cast; ring)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hint, hpos_int, hnot_sum, ?_⟩
  rw [hrhs_zero, mul_zero]; exact hpos_int.ne'

/-- Exterior-disk divergence at $\xi = 1$: whenever $0 < \|a\| < y$, $\mathrm{Re}(\sigma) > 0$,
and $\nu + 1$ avoids nonpositive integers, the series terms of
${}_1\Psi_1[(\sigma, 2); (\nu + 1, 1) \mid -y^2 / (4 a^2)]$ are not summable. -/
theorem not_summable_foxWrightTerm_theorem1_one_of_lt {σ a ν : ℂ} {y : ℝ}
    (ha_pos : 0 < ‖a‖) (hay : ‖a‖ < y) (hσ : 0 < σ.re)
    (hν : ∀ (k m : ℕ), ν + 1 + (k : ℂ) ≠ -(m : ℂ)) :
    ¬ Summable (Complex.genWrightTerm ![σ] ![2] ![ν + 1] ![1] (-((y : ℂ) ^ 2) / (4 * a ^ 2))) := by
  have hy : 0 < y := ha_pos.trans hay
  have hΔ : Complex.genWrightDelta ![2] ![1] = -1 := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]; norm_num
  have hρ : Complex.genWrightRadius ![2] ![1] = 1 / 4 := by
    rw [Complex.genWrightRadius_def, Fin.prod_univ_one, Fin.prod_univ_one]
    norm_num [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
  have hz : Complex.genWrightRadius ![2] ![1] < ‖-((y : ℂ) ^ 2) / (4 * a ^ 2)‖ := by
    rw [hρ, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le,
      norm_mul, norm_pow, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, lt_div_iff₀ (by positivity)]
    nlinarith
  exact Complex.not_summable_genWrightTerm_of_radius_lt_norm
    (sigma_not_neg_nat hσ zero_le_two)
    (fun k j m h ↦ by fin_cases j; exact hν k m (by simpa using h))
    (fun i ↦ by fin_cases i; norm_num) (fun j ↦ by fin_cases j; norm_num) hΔ hz

/-! ### Part 4: Hypergeometric ${}_2F_1$ and Oscillatory Gamma Fourier Transforms -/
private lemma ofReal_ordinaryHypergeometric (r1 r2 r3 z : ℝ) :
    ((₂F₁ r1 r2 r3 z : ℝ) : ℂ) = ₂F₁ (r1 : ℂ) (r2 : ℂ) (r3 : ℂ) (z : ℂ) := by
  have hp (x : ℝ) (n : ℕ) : (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (x : ℂ) := by
    change Complex.ofRealHom ((ascPochhammer ℝ n).eval x) =
      (ascPochhammer ℂ n).eval (Complex.ofRealHom x)
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  rw [ordinaryHypergeometric, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    ordinaryHypergeometric_sum_eq]
  simp only [smul_eq_mul]; rw [Complex.ofReal_tsum]
  exact tsum_congr fun _ ↦ by push_cast [hp]; rfl

private lemma ofReal_rpow_mul_exp (η a x : ℝ) (hx : 0 < x) :
    ((x ^ (η - 1) * Real.exp (-a * x) : ℝ) : ℂ) =
      (x : ℂ) ^ ((η : ℂ) - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp]; push_cast; rfl

private lemma ofReal_realFourierCosine_rpow_mul_exp (η a y : ℝ) :
    (realFourierCosineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y : ℂ) =
      fourierCosineTransform
        (fun x : ℝ ↦ (x : ℂ) ^ ((η : ℂ) - 1) * Complex.exp (-(a : ℂ) * (x : ℂ))) y := by
  rw [ofReal_realFourierCosineTransform, fourierCosineTransform_def, fourierCosineTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [ofReal_rpow_mul_exp η a x hx]

private lemma ofReal_realFourierSine_rpow_mul_exp (η a y : ℝ) :
    (realFourierSineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y : ℂ) =
      fourierSineTransform
        (fun x : ℝ ↦ (x : ℂ) ^ ((η : ℂ) - 1) * Complex.exp (-(a : ℂ) * (x : ℂ))) y := by
  rw [ofReal_realFourierSineTransform, fourierSineTransform_def, fourierSineTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [ofReal_rpow_mul_exp η a x hx]

private lemma sqrt2_mul_sqrtPi_cancel {L R : ℂ}
    (h : ((Real.sqrt 2 : ℂ) / Real.sqrt Real.pi) * L =
      ((Real.sqrt 2 : ℂ) / Real.sqrt Real.pi) * R) : L = R :=
  mul_left_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')) h

/-- Hypergeometric ${}_2F_1$ representation of the Fourier cosine transform of
$x^{\eta - 1} e^{-a x}$ inside $0 < y < \mathrm{Re}(a)$ for $\mathrm{Re}(\eta) > 0$:
$\int_0^\infty x^{\eta - 1} e^{-a x} \cos(y x)\,dx =
\frac{\Gamma(\eta)}{a^\eta}\,{}_2F_1(\eta/2, (\eta + 1)/2; 1/2; -y^2 / a^2)$. -/
theorem fourierCosineTransform_cpow_mul_exp_eq_ordinaryHypergeometric {η a : ℂ} {y : ℝ}
    (hy : 0 < y) (hya : y < a.re) (hη : 0 < η.re) :
    fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y =
      (Complex.Gamma η / a ^ η) * ₂F₁ (η / 2) (η / 2 + 1 / 2) (1 / 2) (-((y : ℂ) ^ 2 / a ^ 2)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by linarith [hy.trans hya, show a.re = 0 by simp [h]]
  have hη_np : ∀ m : ℕ, η ≠ -(m : ℂ) := fun m h ↦ by
    have hre : η.re = -(m : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hμν : -3 / 2 < ((η - 1) + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.div_ofNat_re]; linarith
  have hb := besselFoxWrightIntegral1_neg_one_half_eq_fourierCosineTransform η a hy
  rw [besselFoxWrightIntegral1_eq_foxWright_one hy hya hμν,
    foxWrightSigma_sub_one_one_neg_one_half, show (-1 / 2 : ℂ) + 1 / 2 = 0 by ring,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.cpow_zero,
    show -((y : ℂ) ^ 2) / (4 * a ^ 2) = -(((y : ℂ) ^ 2 / a ^ 2)) / 4 by field_simp [ha_ne],
    Complex.genWright_two_half_eq_ordinaryHypergeometric hη_np ((y : ℂ) ^ 2 / a ^ 2),
    show (2 : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg zero_le_two,
        ← Real.sqrt_eq_rpow, Complex.ofReal_inv],
    Real.sqrt_div zero_le_two, Complex.ofReal_div] at hb
  apply sqrt2_mul_sqrtPi_cancel; rw [← hb]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
    cpow_ne_zero_of_ne_zero ha_ne η]

/-- Real-parameter ${}_2F_1$ representation of the Fourier cosine transform of
$x^{\eta - 1} e^{-a x}$ inside the convergence interval $0 < y < a$ for $\eta > 0$. -/
theorem realFourierCosineTransform_rpow_mul_exp_eq_ordinaryHypergeometric {η a y : ℝ}
    (hy : 0 < y) (hya : y < a) (hη : 0 < η) :
    realFourierCosineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y =
      (Real.Gamma η / a ^ η) * ₂F₁ (η / 2) (η / 2 + 1 / 2) (1 / 2) (-(y ^ 2 / a ^ 2)) := by
  apply Complex.ofReal_injective
  rw [ofReal_realFourierCosine_rpow_mul_exp,
    fourierCosineTransform_cpow_mul_exp_eq_ordinaryHypergeometric hy (by simpa using hya)
      (by simpa using hη), Complex.ofReal_mul, ofReal_ordinaryHypergeometric,
    Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_cpow (hy.trans hya).le]
  push_cast; rfl

/-- Hypergeometric ${}_2F_1$ representation of the Fourier sine transform of $x^{\eta - 1} e^{-a x}$
inside $0 < y < \mathrm{Re}(a)$ for $\mathrm{Re}(\eta) > -1$:
$\int_0^\infty x^{\eta - 1} e^{-a x} \sin(y x)\,dx =
\frac{y\,\Gamma(\eta + 1)}{a^{\eta + 1}}\,{}_2F_1((\eta + 1)/2, \eta/2 + 1; 3/2; -y^2 / a^2)$. -/
theorem fourierSineTransform_cpow_mul_exp_eq_ordinaryHypergeometric {η a : ℂ} {y : ℝ}
    (hy : 0 < y) (hya : y < a.re) (hη : -1 < η.re) :
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y =
      ((y : ℂ) * Complex.Gamma (η + 1) / a ^ (η + 1)) *
        ₂F₁ ((η + 1) / 2) (η / 2 + 1) (3 / 2) (-((y : ℂ) ^ 2 / a ^ 2)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by linarith [hy.trans hya, show a.re = 0 by simp [h]]
  have hη_np : ∀ m : ℕ, η + 1 ≠ -(m : ℂ) := fun m h ↦ by
    have hre : η.re + 1 = -(m : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hμν : -3 / 2 < ((η - 1) + (1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hb := besselFoxWrightIntegral1_one_half_eq_fourierSineTransform η a hy
  rw [besselFoxWrightIntegral1_eq_foxWright_one hy hya hμν,
    foxWrightSigma_sub_one_one_one_half, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by ring, Complex.cpow_one,
    show -((y : ℂ) ^ 2) / (4 * a ^ 2) = -(((y : ℂ) ^ 2 / a ^ 2)) / 4 by field_simp [ha_ne],
    Complex.genWright_two_three_halves_eq_ordinaryHypergeometric hη_np ((y : ℂ) ^ 2 / a ^ 2),
    show (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
        ← Real.sqrt_eq_rpow], Real.sqrt_div zero_le_two, Complex.ofReal_div] at hb
  apply sqrt2_mul_sqrtPi_cancel; rw [← hb]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  set F21 := ₂F₁ ((η + 1) / 2) (η / 2 + 1) (3 / 2) (-((y : ℂ) ^ 2 / a ^ 2))
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
    cpow_ne_zero_of_ne_zero ha_ne (η + 1)]
  linear_combination -(y : ℂ) * Complex.Gamma (η + 1) * F21 * hsq2

/-- Real-parameter ${}_2F_1$ representation of the Fourier sine transform of
$x^{\eta - 1} e^{-a x}$ inside the convergence interval $0 < y < a$ for $\eta > -1$. -/
theorem realFourierSineTransform_rpow_mul_exp_eq_ordinaryHypergeometric {η a y : ℝ}
    (hy : 0 < y) (hya : y < a) (hη : -1 < η) :
    realFourierSineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y =
      (y * Real.Gamma (η + 1) / a ^ (η + 1)) *
        ₂F₁ ((η + 1) / 2) (η / 2 + 1) (3 / 2) (-(y ^ 2 / a ^ 2)) := by
  apply Complex.ofReal_injective
  rw [ofReal_realFourierSine_rpow_mul_exp,
    fourierSineTransform_cpow_mul_exp_eq_ordinaryHypergeometric hy (by simpa using hya)
      (by simpa using hη), Complex.ofReal_mul, ofReal_ordinaryHypergeometric,
    show ((η : ℂ) + 1) = ((η + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (hy.trans hya).le]; push_cast; rfl

private lemma add_sub_I_mul_re_pos {a w : ℂ} (hwa : |w.im| < a.re) :
    0 < (a - Complex.I * w).re ∧ 0 < (a + Complex.I * w).re :=
  ⟨by have : (a - Complex.I * w).re = a.re + w.im := by simp
      linarith [(abs_lt.mp hwa).1],
   by have : (a + Complex.I * w).re = a.re - w.im := by simp [sub_eq_add_neg]
      linarith [(abs_lt.mp hwa).2]⟩

private lemma cpow_add_sub_mul_I_eq {a w η : ℂ} (hwa : |w.im| < a.re) :
    (a - Complex.I * w) ^ (-η) =
      (a ^ 2 + w ^ 2) ^ (-η / 2) * Complex.exp (Complex.I * η * Complex.arctan (w / a)) ∧
    (a + Complex.I * w) ^ (-η) =
      (a ^ 2 + w ^ 2) ^ (-η / 2) * Complex.exp (-(Complex.I * η * Complex.arctan (w / a))) := by
  obtain ⟨hpos_m, hpos_p⟩ := add_sub_I_mul_re_pos hwa
  have ha_ne : a ≠ 0 := fun h ↦ by linarith [abs_nonneg w.im, show a.re = 0 by simp [h]]
  have hp_ne : a + Complex.I * w ≠ 0 := fun h ↦ by simp [h] at hpos_p
  have hm_ne : a - Complex.I * w ≠ 0 := fun h ↦ by simp [h] at hpos_m
  have hsq_eq : (a + Complex.I * w) * (a - Complex.I * w) = a ^ 2 + w ^ 2 := by
    linear_combination -(w ^ 2 * Complex.I_sq)
  have hsq_ne : a ^ 2 + w ^ 2 ≠ 0 := by rw [← hsq_eq]; exact mul_ne_zero hp_ne hm_ne
  have harg_p := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos_p)
  have harg_m := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos_m)
  have harg_m_ne_pi : (a - Complex.I * w).arg ≠ Real.pi := by
    linarith [(abs_lt.mp harg_m).2, Real.pi_pos]
  have hlog_sum : Complex.log (a + Complex.I * w) + Complex.log (a - Complex.I * w) =
      Complex.log (a ^ 2 + w ^ 2) := by
    rw [← Complex.log_mul hp_ne hm_ne ⟨by linarith [(abs_lt.mp harg_p).1, (abs_lt.mp harg_m).1],
      by linarith [(abs_lt.mp harg_p).2, (abs_lt.mp harg_m).2]⟩, hsq_eq]
  have hlog_diff : Complex.log (a + Complex.I * w) - Complex.log (a - Complex.I * w) =
      2 * Complex.I * Complex.arctan (w / a) := by
    have hden := Complex.one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane
      (Complex.div_mem_arctanSlitPlane_of_abs_im_lt_re hwa)
    rw [sub_eq_add_neg, ← Complex.log_inv _ harg_m_ne_pi,
      ← Complex.log_mul hp_ne (inv_ne_zero hm_ne) (by
        rw [Complex.arg_inv]; simp only [harg_m_ne_pi, ↓reduceIte]
        exact ⟨by linarith [(abs_lt.mp harg_p).1, (abs_lt.mp harg_m).2],
          by linarith [(abs_lt.mp harg_p).2, (abs_lt.mp harg_m).1]⟩),
      show (a + Complex.I * w) * (a - Complex.I * w)⁻¹ =
        (1 + (w / a) * Complex.I) / (1 - (w / a) * Complex.I) by field_simp [ha_ne, hm_ne, hden],
      Complex.arctan]
    linear_combination
      Complex.log ((1 + w / a * Complex.I) / (1 - w / a * Complex.I)) * Complex.I_sq
  exact ⟨by rw [Complex.cpow_def_of_ne_zero hm_ne, Complex.cpow_def_of_ne_zero hsq_ne,
      show Complex.log (a - Complex.I * w) = Complex.log (a ^ 2 + w ^ 2) / 2 -
        Complex.I * Complex.arctan (w / a) by linear_combination (hlog_sum - hlog_diff) / 2,
      ← Complex.exp_add]; congr 1; ring,
    by rw [Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hsq_ne,
      show Complex.log (a + Complex.I * w) = Complex.log (a ^ 2 + w ^ 2) / 2 +
        Complex.I * Complex.arctan (w / a) by linear_combination (hlog_sum + hlog_diff) / 2,
      ← Complex.exp_add]; congr 1; ring⟩

private lemma integrableOn_cpow_mul_exp_neg_mul_Ioi {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
  (Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi one_pos hs hz).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Complex.ofReal_one, Complex.cpow_one, neg_mul, mul_comm _ z,
      ← neg_mul]) measurableSet_Ioi

private lemma integral_cpow_mul_exp_neg_mul_Ioi {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ)) =
      Complex.Gamma s * z ^ (-s) := by
  have h := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := s) (z := z) one_pos hs hz
  simp only [Complex.ofReal_one, Complex.cpow_one, inv_one, one_mul, div_one] at h
  rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul, mul_comm z,
    ← neg_mul]

private lemma exp_sub_add_mul_I_eq (a w : ℂ) (x : ℝ) :
    Complex.exp (-(a - Complex.I * w) * (x : ℂ)) =
      Complex.exp (-a * (x : ℂ)) * Complex.exp (w * (x : ℂ) * Complex.I) ∧
    Complex.exp (-(a + Complex.I * w) * (x : ℂ)) =
      Complex.exp (-a * (x : ℂ)) * Complex.exp (-(w * (x : ℂ)) * Complex.I) :=
  ⟨by rw [← Complex.exp_add]; congr 1; ring, by rw [← Complex.exp_add]; congr 1; ring⟩

/-- Bochner integrability of $x^{\eta - 1} e^{-a x} \cos(w x)$ on $(0, \infty)$ for
$|\mathrm{Im}(w)| < \mathrm{Re}(a)$ and $\mathrm{Re}(\eta) > 0$. -/
theorem integrableOn_cpow_mul_exp_neg_mul_cos_Ioi {η a w : ℂ}
    (hwa : |w.im| < a.re) (hη : 0 < η.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨hm, hp⟩ := add_sub_I_mul_re_pos hwa
  have hsum : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_cpow_mul_exp_neg_mul_Ioi hη hm).add
      (integrableOn_cpow_mul_exp_neg_mul_Ioi hη hp)).div_const 2
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]; rw [Complex.cos, (exp_sub_add_mul_I_eq a w x).1,
    (exp_sub_add_mul_I_eq a w x).2]; ring

/-- Oscillatory Gamma cosine integral on $(0, \infty)$ for $|\mathrm{Im}(w)| < \mathrm{Re}(a)$ and
$\mathrm{Re}(\eta) > 0$: $\int_0^\infty x^{\eta - 1} e^{-a x} \cos(w x)\,dx =
\Gamma(\eta)\,(a^2 + w^2)^{-\eta / 2}\,\cos(\eta \arctan(w / a))$. -/
theorem integral_cpow_mul_exp_neg_mul_cos_Ioi {η a w : ℂ}
    (hwa : |w.im| < a.re) (hη : 0 < η.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
      Complex.Gamma η * (a ^ 2 + w ^ 2) ^ (-η / 2) * Complex.cos (η * Complex.arctan (w / a)) := by
  obtain ⟨hm, hp⟩ := add_sub_I_mul_re_pos hwa
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
      ((∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (η - 1) * Complex.exp (-(a - Complex.I * w) * (x : ℂ))) +
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (η - 1) * Complex.exp (-(a + Complex.I * w) * (x : ℂ))) / 2 := by
    rw [← integral_add (integrableOn_cpow_mul_exp_neg_mul_Ioi hη hm)
      (integrableOn_cpow_mul_exp_neg_mul_Ioi hη hp), ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [Complex.cos, (exp_sub_add_mul_I_eq a w x).1, (exp_sub_add_mul_I_eq a w x).2]; ring
  obtain ⟨hcp_m, hcp_p⟩ := cpow_add_sub_mul_I_eq (η := η) hwa
  rw [hcongr, integral_cpow_mul_exp_neg_mul_Ioi hη hm, integral_cpow_mul_exp_neg_mul_Ioi hη hp,
    hcp_m, hcp_p, Complex.cos,
    show η * Complex.arctan (w / a) * Complex.I = Complex.I * η * Complex.arctan (w / a) by ring,
    show -(η * Complex.arctan (w / a)) * Complex.I =
      -(Complex.I * η * Complex.arctan (w / a)) by ring]; ring

/-- Fourier cosine transform of $x^{\eta - 1} e^{-a x}$ for $\mathrm{Re}(a) > 0$,
$y \in \mathbb{R}$, and $\mathrm{Re}(\eta) > 0$: $F_C(x \mapsto x^{\eta - 1} e^{-a x}; y) =
\Gamma(\eta)\,(a^2 + y^2)^{-\eta / 2}\,\cos(\eta \arctan(y / a))$. -/
theorem fourierCosineTransform_cpow_mul_exp {η a : ℂ} (ha : 0 < a.re) (y : ℝ) (hη : 0 < η.re) :
    fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y =
      Complex.Gamma η * (a ^ 2 + (y : ℂ) ^ 2) ^ (-η / 2) *
        Complex.cos (η * Complex.arctan ((y : ℂ) / a)) := by
  rw [fourierCosineTransform_def, ← integral_cpow_mul_exp_neg_mul_cos_Ioi (w := (y : ℂ))
    (by simpa using ha) hη]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; rfl

/-- Real Fourier cosine transform of $x^{\eta - 1} e^{-a x}$ for $a > 0$, $y \in \mathbb{R}$, and
$\eta > 0$: $\int_0^\infty x^{\eta - 1} e^{-a x} \cos(y x)\,dx =
\Gamma(\eta)\,(a^2 + y^2)^{-\eta / 2}\,\cos(\eta \arctan(y / a))$. -/
theorem realFourierCosineTransform_rpow_mul_exp {η a : ℝ} (ha : 0 < a) (y : ℝ) (hη : 0 < η) :
    realFourierCosineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y =
      Real.Gamma η * (a ^ 2 + y ^ 2) ^ (-η / 2) * Real.cos (η * Real.arctan (y / a)) := by
  apply Complex.ofReal_injective
  rw [ofReal_realFourierCosine_rpow_mul_exp, fourierCosineTransform_cpow_mul_exp (by simpa using ha)
      y (by simpa using hη), Complex.Gamma_ofReal,
    show ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) = ((a ^ 2 + y ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show -(η : ℂ) / 2 = ((-η / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), show ((y : ℂ) / (a : ℂ)) = ((y / a : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_arctan, ← Complex.ofReal_mul η, ← Complex.ofReal_cos,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]

private lemma norm_sin_mul_ofReal_le {w : ℂ} {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.sin (w * (x : ℂ))‖ ≤ ‖w‖ * x * Real.exp (|w.im| * x) := by
  let g : ℝ → ℂ := fun t ↦ Complex.sin (w * (t : ℂ))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (w * Complex.cos (w * (t : ℂ))) t := fun t ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
    exact ((Complex.hasDerivAt_sin (w * (t : ℂ))).scomp t hin).congr_deriv (by rw [smul_eq_mul])
  have hcos_le : ∀ t ∈ Set.Icc (0 : ℝ) x,
      ‖w * Complex.cos (w * (t : ℂ))‖ ≤ ‖w‖ * Real.exp (|w.im| * x) := fun t ht ↦ by
    rw [norm_mul, Complex.cos]
    have h1 : ‖Complex.exp (w * (t : ℂ) * Complex.I)‖ ≤ Real.exp (|w.im| * x) := by
      rw [Complex.norm_exp, show (w * (t : ℂ) * Complex.I).re = -w.im * t by simp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
    have h2 : ‖Complex.exp (-(w * (t : ℂ)) * Complex.I)‖ ≤ Real.exp (|w.im| * x) := by
      rw [Complex.norm_exp, show (-(w * (t : ℂ)) * Complex.I).re = w.im * t by simp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith [norm_add_le (Complex.exp (w * (t : ℂ) * Complex.I))
      (Complex.exp (-(w * (t : ℂ)) * Complex.I))]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hcos_le (convex_Icc 0 x)
    (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  rw [show g 0 = 0 by simp [g], sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at hmvt
  simpa [g, mul_assoc, mul_comm, mul_left_comm] using hmvt

/-- Bochner integrability of $x^{\eta - 1} e^{-a x} \sin(w x)$ on $(0, \infty)$ across the entire
strip $|\mathrm{Im}(w)| < \mathrm{Re}(a)$ and $\mathrm{Re}(\eta) > -1$ (including $\eta = 0$). -/
theorem integrableOn_cpow_mul_exp_neg_mul_sin_Ioi {η a w : ℂ}
    (hwa : |w.im| < a.re) (hη : -1 < η.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  let δ : ℝ := a.re - |w.im|
  have hdom : IntegrableOn (fun x : ℝ ↦ ‖w‖ * (x ^ ((η.re + 1) - 1) * Real.exp (-δ * x ^ (1 : ℝ))))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (sub_pos.mpr hwa)).const_mul ‖w‖
  refine hdom.mono' (((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun x (hx : 0 < x) ↦ Or.inl (by simpa using hx)).mul
      (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.continuousOn (by fun_prop)) |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
    show (η - 1).re = η.re - 1 by simp, show (-a * (x : ℂ)).re = -a.re * x by simp, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (norm_sin_mul_ofReal_le hx.le) (by positivity)).trans_eq ?_
  rw [show x ^ (η.re - 1) * Real.exp (-a.re * x) * (‖w‖ * x * Real.exp (|w.im| * x)) =
      ‖w‖ * ((x ^ (η.re - 1) * x ^ (1 : ℝ)) * (Real.exp (-a.re * x) * Real.exp (|w.im| * x))) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hx, ← Real.exp_add]; dsimp only [δ]
  congr 1; congr 1 <;> [congr 1; congr 1] <;> ring

private lemma cpow_add_sub_mul_I_inv {a w : ℂ} (hwa : |w.im| < a.re) :
    a - Complex.I * w =
      (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.exp (-(Complex.I * Complex.arctan (w / a))) ∧
    a + Complex.I * w =
      (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * Complex.arctan (w / a)) := by
  obtain ⟨hm, hp⟩ := cpow_add_sub_mul_I_eq (η := 1) hwa
  rw [Complex.cpow_neg_one, mul_one] at hm hp
  have hpow : ((a ^ 2 + w ^ 2) ^ (-1 / 2 : ℂ))⁻¹ = (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg, inv_inv]
  exact ⟨by have h := congrArg Inv.inv hm; rwa [inv_inv, mul_inv, hpow, ← Complex.exp_neg] at h,
    by have h := congrArg Inv.inv hp; rwa [inv_inv, mul_inv, hpow, ← Complex.exp_neg, neg_neg] at h⟩

private lemma sin_add_one_mul_sub_eq (a w η θ : ℂ)
    (hm : a - Complex.I * w = (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.exp (-(Complex.I * θ)))
    (hp : a + Complex.I * w = (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)) :
    a * Complex.sin ((η + 1) * θ) - w * Complex.cos ((η + 1) * θ) =
      (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.sin (η * θ) := by
  set E := Complex.exp (η * θ * Complex.I)
  set E' := Complex.exp (-(η * θ) * Complex.I)
  set U := Complex.exp (Complex.I * θ)
  set U' := Complex.exp (-(Complex.I * θ))
  rw [Complex.sin, Complex.cos, Complex.sin,
    show Complex.exp ((η + 1) * θ * Complex.I) = E * U by rw [← Complex.exp_add]; congr 1; ring,
    show Complex.exp (-((η + 1) * θ) * Complex.I) = E' * U' by
      rw [← Complex.exp_add]; congr 1; ring,
    show a * ((E' * U' - E * U) * Complex.I / 2) - w * ((E * U + E' * U') / 2) =
      ((a + Complex.I * w) * U' * E' - (a - Complex.I * w) * U * E) * Complex.I / 2 by
        linear_combination -(w / 2) * (E' * U' + E * U) * Complex.I_sq, hm, hp,
    show (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * U' * U = (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one],
    show (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * U * U' = (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]]; ring

/-- Closed-form oscillatory Gamma sine integral on $(0, \infty)$ for complex frequency $w$ in
$|\mathrm{Im}(w)| < \mathrm{Re}(a)$ across $\mathrm{Re}(\eta) > -1$, $\eta \ne 0$:
$\int_0^\infty x^{\eta - 1} e^{-a x} \sin(w x)\,dx =
\Gamma(\eta)\,(a^2 + w^2)^{-\eta / 2}\,\sin(\eta \arctan(w / a))$. -/
theorem integral_cpow_mul_exp_neg_mul_sin_Ioi {η a w : ℂ}
    (hwa : |w.im| < a.re) (hη : -1 < η.re) (hη0 : η ≠ 0) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)) =
      Complex.Gamma η * (a ^ 2 + w ^ 2) ^ (-η / 2) * Complex.sin (η * Complex.arctan (w / a)) := by
  have hre_pos : ∀ {ζ : ℂ}, 0 < ζ.re → ∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (ζ - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)) =
        Complex.Gamma ζ * (a ^ 2 + w ^ 2) ^ (-ζ / 2) *
          Complex.sin (ζ * Complex.arctan (w / a)) := fun {ζ} hζ ↦ by
    obtain ⟨hm, hp⟩ := add_sub_I_mul_re_pos hwa
    obtain ⟨hcp_m, hcp_p⟩ := cpow_add_sub_mul_I_eq (η := ζ) hwa
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (ζ - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (ζ - 1) * Complex.exp (-(a - Complex.I * w) * (x : ℂ))) -
          ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (ζ - 1) * Complex.exp (-(a + Complex.I * w) * (x : ℂ))) *
          (-Complex.I / 2) := by
      rw [← integral_sub (integrableOn_cpow_mul_exp_neg_mul_Ioi hζ hm)
        (integrableOn_cpow_mul_exp_neg_mul_Ioi hζ hp), ← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [Complex.sin, (exp_sub_add_mul_I_eq a w x).1, (exp_sub_add_mul_I_eq a w x).2]; ring
    rw [hcongr, integral_cpow_mul_exp_neg_mul_Ioi hζ hm, integral_cpow_mul_exp_neg_mul_Ioi hζ hp,
      hcp_m, hcp_p, Complex.sin,
      show ζ * Complex.arctan (w / a) * Complex.I = Complex.I * ζ * Complex.arctan (w / a) by ring,
      show -(ζ * Complex.arctan (w / a)) * Complex.I =
        -(Complex.I * ζ * Complex.arctan (w / a)) by ring]; ring
  have hη1 : 0 < (η + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  let H : ℝ → ℂ := fun x ↦ (x : ℂ) ^ η * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ))
  let f1 : ℝ → ℂ := fun x ↦
    η * ((x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)))
  let f2 : ℝ → ℂ := fun x ↦
    a * ((x : ℂ) ^ ((η + 1) - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)))
  let f3 : ℝ → ℂ := fun x ↦
    w * ((x : ℂ) ^ ((η + 1) - 1) * Complex.exp (-a * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt H (((f1 - f2) + f3) x) x :=
    fun x (hx : 0 < x) ↦ by
      dsimp only [H, Pi.add_apply, Pi.sub_apply, f1, f2, f3]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ η) (η * (x : ℂ) ^ (η - 1)) x :=
        (((hasDerivAt_id (x : ℂ)).cpow_const (c := η) (Or.inl (by simpa using hx))).scomp x
          (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by simp [smul_eq_mul])
      have hin2 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
      have hin3 : HasDerivAt (fun t : ℝ ↦ w * (t : ℂ)) w x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)))
          (-a * Complex.exp (-a * (x : ℂ))) x := hin2.cexp.congr_deriv (by ring)
      have hd3 := ((Complex.hasDerivAt_sin (w * (x : ℂ))).scomp x hin3).congr_deriv
        (by rw [smul_eq_mul])
      refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]; rw [show (η + 1) - 1 = η by ring]; ring
  let δ : ℝ := a.re - |w.im|
  have hδ : 0 < δ := sub_pos.mpr hwa
  have hH_norm : ∀ {x : ℝ}, 0 < x → ‖H x‖ ≤ ‖w‖ * x ^ (η.re + 1) * Real.exp (-δ * x) :=
    fun {x} hx ↦ by
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        show (-a * (x : ℂ)).re = -a.re * x by simp]
      refine (mul_le_mul_of_nonneg_left (norm_sin_mul_ofReal_le hx.le) (by positivity)).trans_eq ?_
      rw [show x ^ η.re * Real.exp (-a.re * x) * (‖w‖ * x * Real.exp (|w.im| * x)) =
          ‖w‖ * (x ^ η.re * x ^ (1 : ℝ)) * (Real.exp (-a.re * x) * Real.exp (|w.im| * x)) by
            rw [Real.rpow_one]; ring,
        ← Real.rpow_add hx, ← Real.exp_add]; dsimp only [δ]; congr 2; ring
  have hcont0 : ContinuousWithinAt H (Set.Ici (0 : ℝ)) 0 := by
    have hH0 : H 0 = 0 := by simp [H]
    rw [ContinuousWithinAt, hH0]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ ‖w‖ * x ^ (η.re + 1) * Real.exp (-δ * x))
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
          rcases hx.eq_or_lt with rfl | hx_pos
          · rw [hH0, norm_zero, Real.zero_rpow (by linarith)]; ring_nf; rfl
          · exact hH_norm hx_pos) ?_
    have hcont_a : Continuous fun x : ℝ ↦ ‖w‖ * x ^ (η.re + 1) * Real.exp (-δ * x) :=
      (continuous_const.mul (Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr (by linarith))).mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))
    have ht := hcont_a.tendsto 0
    rw [show ‖w‖ * (0 : ℝ) ^ (η.re + 1) * Real.exp (-δ * 0) = 0 by
      rw [Real.zero_rpow (by linarith)]; ring] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have hlim_top : Tendsto H atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun x : ℝ ↦ ‖w‖ * (x ^ (η.re + 1) * Real.exp (-δ * x)))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          simpa [mul_assoc] using hH_norm hx)
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (η.re + 1) δ hδ).const_mul ‖w‖)
  have hf1 : IntegrableOn f1 (Set.Ioi (0 : ℝ)) :=
    (integrableOn_cpow_mul_exp_neg_mul_sin_Ioi hwa hη).const_mul η
  have hf2 : IntegrableOn f2 (Set.Ioi (0 : ℝ)) :=
    (integrableOn_cpow_mul_exp_neg_mul_sin_Ioi (η := η + 1) hwa (by linarith)).const_mul a
  have hf3 : IntegrableOn f3 (Set.Ioi (0 : ℝ)) :=
    (integrableOn_cpow_mul_exp_neg_mul_cos_Ioi (η := η + 1) hwa hη1).const_mul w
  have hzero : ∫ x in Set.Ioi (0 : ℝ), ((f1 - f2) + f3) x = 0 := by
    simpa [H] using integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
      ((hf1.sub hf2).add hf3) hlim_top
  change (∫ x in Set.Ioi (0 : ℝ), (f1 - f2) x + f3 x) = 0 at hzero
  rw [integral_add (hf1.sub hf2) hf3, show (∫ x in Set.Ioi (0 : ℝ), (f1 - f2) x) =
      ∫ x in Set.Ioi (0 : ℝ), f1 x - f2 x from rfl, integral_sub hf1 hf2] at hzero
  dsimp only [f1, f2, f3] at hzero
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hre_pos hη1,
    integral_cpow_mul_exp_neg_mul_cos_Ioi hwa hη1, Complex.Gamma_add_one η hη0] at hzero
  apply mul_left_cancel₀ hη0
  rw [show η * ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ)) * Complex.sin (w * (x : ℂ)) =
      η * Complex.Gamma η * (a ^ 2 + w ^ 2) ^ (-(η + 1) / 2) *
        (a * Complex.sin ((η + 1) * Complex.arctan (w / a)) -
          w * Complex.cos ((η + 1) * Complex.arctan (w / a))) by linear_combination hzero]
  obtain ⟨hm_pos, hp_pos⟩ := add_sub_I_mul_re_pos hwa
  have hsq_ne : a ^ 2 + w ^ 2 ≠ 0 := by
    rw [show a ^ 2 + w ^ 2 = (a + Complex.I * w) * (a - Complex.I * w) by
      linear_combination w ^ 2 * Complex.I_sq]
    exact mul_ne_zero (fun h ↦ by simp [h] at hp_pos) (fun h ↦ by simp [h] at hm_pos)
  obtain ⟨hexp_m, hexp_p⟩ := cpow_add_sub_mul_I_inv hwa
  rw [sin_add_one_mul_sub_eq a w η (Complex.arctan (w / a)) hexp_m hexp_p,
    show η * Complex.Gamma η * (a ^ 2 + w ^ 2) ^ (-(η + 1) / 2) *
        ((a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ) * Complex.sin (η * Complex.arctan (w / a))) =
      η * Complex.Gamma η * ((a ^ 2 + w ^ 2) ^ (-(η + 1) / 2) * (a ^ 2 + w ^ 2) ^ (1 / 2 : ℂ)) *
        Complex.sin (η * Complex.arctan (w / a)) by ring,
    ← Complex.cpow_add _ _ hsq_ne, show -(η + 1) / 2 + (1 / 2 : ℂ) = -η / 2 by ring]; ring

/-- Fourier sine transform of $x^{\eta - 1} e^{-a x}$ for $\mathrm{Re}(a) > 0$, $y \in \mathbb{R}$,
$\mathrm{Re}(\eta) > -1$, and $\eta \ne 0$: $F_S(x \mapsto x^{\eta - 1} e^{-a x}; y) =
\Gamma(\eta)\,(a^2 + y^2)^{-\eta / 2}\,\sin(\eta \arctan(y / a))$. -/
theorem fourierSineTransform_cpow_mul_exp {η a : ℂ}
    (ha : 0 < a.re) (y : ℝ) (hη : -1 < η.re) (hη0 : η ≠ 0) :
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-a * (x : ℂ))) y =
      Complex.Gamma η * (a ^ 2 + (y : ℂ) ^ 2) ^ (-η / 2) *
        Complex.sin (η * Complex.arctan ((y : ℂ) / a)) := by
  rw [fourierSineTransform_def, ← integral_cpow_mul_exp_neg_mul_sin_Ioi (w := (y : ℂ))
    (by simpa using ha) hη hη0]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; rfl

/-- Real Fourier sine transform of $x^{\eta - 1} e^{-a x}$ for $a > 0$, $y \in \mathbb{R}$,
$\eta > -1$, and $\eta \ne 0$: $\int_0^\infty x^{\eta - 1} e^{-a x} \sin(y x)\,dx =
\Gamma(\eta)\,(a^2 + y^2)^{-\eta / 2}\,\sin(\eta \arctan(y / a))$. -/
theorem realFourierSineTransform_rpow_mul_exp {η a : ℝ}
    (ha : 0 < a) (y : ℝ) (hη : -1 < η) (hη0 : η ≠ 0) :
    realFourierSineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-a * x)) y =
      Real.Gamma η * (a ^ 2 + y ^ 2) ^ (-η / 2) * Real.sin (η * Real.arctan (y / a)) := by
  apply Complex.ofReal_injective
  rw [ofReal_realFourierSine_rpow_mul_exp, fourierSineTransform_cpow_mul_exp (by simpa using ha) y
      (by simpa using hη) (Complex.ofReal_ne_zero.mpr hη0), Complex.Gamma_ofReal,
    show ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) = ((a ^ 2 + y ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show -(η : ℂ) / 2 = ((-η / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), show ((y : ℂ) / (a : ℂ)) = ((y / a : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_arctan, ← Complex.ofReal_mul η, ← Complex.ofReal_sin,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-- Exterior-disk counterexample ($\xi = 1, a = 1, y = 3, \mu = 0, \nu = 1/2, \sigma = 2$)
satisfying $\xi > 0, a > 0, y > 0, \mu + \nu = 1/2 > -1/2$: the Bessel integral equals
$\sqrt{2/\pi}\,(3/10) > 0$, whereas ${}_1\Psi_1$ at $-9/4$ diverges outside $|z| \le 1/4$. -/
theorem counterexample_besselFoxWrightIntegral1_exterior :
    let μ : ℝ := 0; let ξ : ℝ := 1; let a : ℝ := 1; let ν : ℝ := 1 / 2; let y : ℝ := 3
    let σ : ℝ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    0 < ξ ∧ 0 < a ∧ 0 < y ∧ -1 / 2 < μ + ν ∧
      IntegrableOn
        (fun x : ℝ ↦ x ^ μ * Real.exp (-a * x ^ ξ) * Real.sqrt (x * y) * Real.besselJ ν (x * y))
        (Set.Ioi (0 : ℝ)) ∧
      realBesselFoxWrightIntegral1 μ ξ a ν y = Real.sqrt (2 / Real.pi) * (3 / 10) ∧
      0 < realBesselFoxWrightIntegral1 μ ξ a ν y ∧
      ¬ Summable (Complex.genWrightTerm ![(σ : ℂ)] ![2] ![(ν : ℂ) + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (a : ℂ) ^ 2))) ∧
      realBesselFoxWrightIntegral1 μ ξ a ν y ≠
        (y ^ (ν + 1 / 2) / (2 ^ ν * ξ * a ^ σ)) *
          Real.genWright 1 1 ![σ] ![2] ![ν + 1] ![1] (-y ^ 2 / (4 * a ^ 2)) := by
  dsimp only
  have hint := integrableOn_realBesselFoxWrightIntegral1 (μ := 0) (ξ := 1) (a := 1)
    (ν := 1 / 2) (y := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot_sum : ¬ Summable (Complex.genWrightTerm
      ![(((2 * (0 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (1 : ℝ)) : ℝ) : ℂ)] ![2]
      ![((1 / 2 : ℝ) : ℂ) + 1] ![1] (-(((3 : ℝ) : ℂ) ^ 2) / (4 * ((1 : ℝ) : ℂ) ^ 2))) := by
    refine not_summable_foxWrightTerm_theorem1_one_of_lt (by norm_num) (by norm_num)
      (by norm_num) fun k m h ↦ ?_
    have hre : (1 / 2 : ℝ) + 1 + (k : ℝ) = -(m : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have heval_sin : realFourierSineTransform (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * Real.exp (-1 * x)) 3 =
      3 / 10 := by
    rw [realFourierSineTransform_rpow_mul_exp one_pos 3 (by norm_num) one_ne_zero, Real.Gamma_one,
      one_mul, one_mul, div_one, Real.sin_arctan, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, show (1 : ℝ) ^ 2 + 3 ^ 2 = 10 by norm_num,
      show (1 : ℝ) + 3 ^ 2 = 10 by norm_num]
    have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']; nlinarith
  have heval_F1 : realBesselFoxWrightIntegral1 0 1 1 (1 / 2) 3 =
      Real.sqrt (2 / Real.pi) * (3 / 10) := by
    rw [realBesselFoxWrightIntegral1_def, ← heval_sin, realFourierSineTransform_def,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [mul_assoc (_ * _), real_sqrt_mul_besselJ_one_half hx (by norm_num), Real.rpow_zero,
      show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one, mul_comm x 3]; ring
  have hpos_F1 : 0 < realBesselFoxWrightIntegral1 0 1 1 (1 / 2) 3 := by rw [heval_F1]; positivity
  have hrhs_zero : Real.genWright 1 1 ![(2 * (0 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (1 : ℝ))] ![2]
      ![(1 / 2 : ℝ) + 1] ![1] (-(3 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) = 0 :=
    realFoxWright_eq_zero_of_not_summable fun hs ↦ hnot_sum (hs.congr fun _ ↦ by
      congr 1; push_cast; ring)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hint, heval_F1, hpos_F1, hnot_sum, ?_⟩
  rw [hrhs_zero, mul_zero]; exact hpos_F1.ne'

/-- Removable $\eta = 0$ Dirichlet--Laplace sine evaluation: for $\mathrm{Re}(a) > 0$ and
$y \in \mathbb{R}$, $F_S(x \mapsto x^{-1} e^{-a x}; y) = \int_0^\infty x^{-1} e^{-a x}
\sin(y x)\,dx = \arctan(y / a)$. -/
theorem fourierSineTransform_inv_mul_exp {a : ℂ} (ha : 0 < a.re) (y : ℝ) :
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.exp (-a * (x : ℂ))) y =
      Complex.arctan ((y : ℂ) / a) := by
  wlog hy : 0 ≤ y generalizing y
  · have hneg := this (-y) (by linarith)
    rw [Complex.ofReal_neg, neg_div, Complex.arctan_neg_of_mem_arctanSlitPlane
      (Complex.div_mem_arctanSlitPlane_of_abs_im_lt_re (by simpa using ha)),
      fourierSineTransform_neg] at hneg
    exact neg_inj.mp hneg.symm |>.symm
  let K : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-a * (x : ℂ)) * (Real.cos (t * x) : ℂ)
  have hdom_x : Integrable (fun x : ℝ ↦ Real.exp (-a.re * x)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0) one_pos ha).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 y))) := by
    refine (Integrable.mul_prod hdom_x
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [Function.uncurry, K]; fun_prop))
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-a * (p.1 : ℂ)).re = -a.re * p.1 by simp]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
  have hinner_t : ∀ x ∈ Set.Ioi (0 : ℝ), ∫ t in Set.Ioc 0 y, K x t =
      (x : ℂ)⁻¹ * Complex.exp (-a * (x : ℂ)) * (Real.sin (y * x) : ℂ) := fun x (hx : 0 < x) ↦ by
    dsimp only [K]
    have hcos_int : ∫ t in (0 : ℝ)..y, Real.cos (t * x) = Real.sin (y * x) / x := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        (((Real.hasDerivAt_sin (t * x)).comp t ((hasDerivAt_id t).mul_const x)).div_const
          x).congr_deriv (by field_simp [hx.ne']))
        (Continuous.intervalIntegrable (by fun_prop) 0 y)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hy,
      show (∫ t in (0 : ℝ)..y, (Real.cos (t * x) : ℂ)) =
        ((∫ t in (0 : ℝ)..y, Real.cos (t * x) : ℝ) : ℂ) by
          rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy,
            integral_complex_ofReal], hcos_int, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  have hinner_x : ∀ t : ℝ, ∫ x in Set.Ioi (0 : ℝ), K x t = a / (a ^ 2 + (t : ℂ) ^ 2) := fun t ↦ by
    obtain ⟨hm, hp⟩ := add_sub_I_mul_re_pos (w := (t : ℂ)) (by simpa using ha)
    have hm_ne : a - Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by simp [h] at hm
    have hp_ne : a + Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by simp [h] at hp
    have hsq_ne : a ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      rw [show a ^ 2 + (t : ℂ) ^ 2 = (a - Complex.I * (t : ℂ)) * (a + Complex.I * (t : ℂ)) by
        linear_combination (t : ℂ) ^ 2 * Complex.I_sq]; exact mul_ne_zero hm_ne hp_ne
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), K x t =
        ((∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) *
            Complex.exp (-(a - Complex.I * (t : ℂ)) * (x : ℂ))) +
          ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) *
            Complex.exp (-(a + Complex.I * (t : ℂ)) * (x : ℂ))) / 2 := by
      rw [← integral_add (integrableOn_cpow_mul_exp_neg_mul_Ioi one_pos hm)
        (integrableOn_cpow_mul_exp_neg_mul_Ioi one_pos hp), ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [K]; rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_cos,
        Complex.ofReal_mul, Complex.cos, (exp_sub_add_mul_I_eq a (t : ℂ) x).1,
        (exp_sub_add_mul_I_eq a (t : ℂ) x).2]; ring
    rw [hcongr, integral_cpow_mul_exp_neg_mul_Ioi one_pos hm,
      integral_cpow_mul_exp_neg_mul_Ioi one_pos hp, Complex.Gamma_one, one_mul,
      Complex.cpow_neg_one, Complex.cpow_neg_one]
    field_simp [hm_ne, hp_ne, hsq_ne]; linear_combination 2 * a * (t : ℂ) ^ 2 * Complex.I_sq
  rw [fourierSineTransform_def,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hinner_t x hx).symm,
    MeasureTheory.integral_integral_swap hK_int]
  simp_rw [hinner_x]; rw [← intervalIntegral.integral_of_le hy]
  exact Complex.integral_div_sq_add_sq_eq_arctan ha y

/-- Real $\eta = 0$ Dirichlet--Laplace sine evaluation: for $a > 0$ and $y \in \mathbb{R}$,
$\int_0^\infty x^{-1} e^{-a x} \sin(y x)\,dx = \arctan(y / a)$. -/
theorem realFourierSineTransform_inv_mul_exp {a : ℝ} (ha : 0 < a) (y : ℝ) :
    realFourierSineTransform (fun x : ℝ ↦ x⁻¹ * Real.exp (-a * x)) y = Real.arctan (y / a) := by
  apply Complex.ofReal_injective
  rw [ofReal_realFourierSineTransform, show fourierSineTransform
      (fun x : ℝ ↦ ((x⁻¹ * Real.exp (-a * x) : ℝ) : ℂ)) y =
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.exp (-(a : ℂ) * (x : ℂ))) y from by
      rw [fourierSineTransform_def, fourierSineTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        push_cast [Complex.ofReal_exp]; rfl,
    fourierSineTransform_inv_mul_exp (by simpa using ha) y,
    show ((y : ℂ) / (a : ℂ)) = ((y / a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_arctan]

end Theorem1AndSharpness

end Papers.arxiv_2205_03161

end
