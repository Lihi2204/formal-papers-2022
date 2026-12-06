module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Kuznetsov–Ma Breather for the Focusing Cubic Nonlinear Schrödinger Equation

Exact Kuznetsov–Ma breather benchmark solution in Section 5.1.6 of
Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **Breather parameters & denominator positivity**: `breatherP`, `breatherOmega`, and
   `kuznetsovMaDenom`, with uniform upper bound `kuznetsovMaDenom ν x t ≤ 2 * (1 - ν)` (`0 ≤ ν`)
   and global strict negativity across $\mathbb{R}^2$ for `1 < ν`.
2. **Exact breather profile & symmetries**: `kuznetsovMaBreather`, even spatial parity
   `kuznetsovMaBreather_neg_x`, and temporal modulus periodicity
   `norm_kuznetsovMaBreather_add_period` with period `2 * π / breatherOmega ν`.
3. **Focusing cubic NLS theorem**: `kuznetsovMaBreather_nls_eq` proving
   $i \partial_t \psi + \partial_x^2 \psi + \|\psi\|^2 \psi = 0$ globally on $\mathbb{R}^2$ for
   every `1 < ν`, plus the benchmark-domain witness `kuznetsovMaBreather_benchmark_witness` at
   `ν = 2 ∈ [1.5, 3.5]`.

## Main declarations

- `Papers.arxiv_2205_10573.breatherP`, `Papers.arxiv_2205_10573.breatherOmega`,
  `Papers.arxiv_2205_10573.breatherP_pos`, `Papers.arxiv_2205_10573.breatherP_sq`,
  `Papers.arxiv_2205_10573.breatherOmega_pos`.
- `Papers.arxiv_2205_10573.kuznetsovMaDenom`, `Papers.arxiv_2205_10573.kuznetsovMaDenom_le`,
  `Papers.arxiv_2205_10573.kuznetsovMaDenom_lt_zero`,
  `Papers.arxiv_2205_10573.kuznetsovMaDenom_ne_zero`,
  `Papers.arxiv_2205_10573.kuznetsovMaDenom_cast_ne_zero`.
- `Papers.arxiv_2205_10573.kuznetsovMaBreather`,
  `Papers.arxiv_2205_10573.kuznetsovMaBreather_neg_x`,
  `Papers.arxiv_2205_10573.norm_kuznetsovMaBreather_add_period`,
  `Papers.arxiv_2205_10573.kuznetsovMaBreather_nls_eq`,
  `Papers.arxiv_2205_10573.kuznetsovMaBreather_benchmark_witness`.

## Source correspondence

Cites `main.tex` (`arXiv:2205.10573v2`):
- Section 5.1.6 (Nonlinear Schrödinger, Eq. (11), `main.tex` lines 290–297): all declarations in
  this module.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10573

/-! ### 1. Breather parameters and denominator non-vanishing -/

/-- Spatial decay rate parameter $p(\nu) = 2 \sqrt{\nu^2 - 1}$ of the Kuznetsov–Ma breather. -/
@[nolint defsWithUnderscore]
def breatherP (ν : ℝ) : ℝ := 2 * Real.sqrt (ν ^ 2 - 1)

/-- Definitional formula for `breatherP`. -/
lemma breatherP_def (ν : ℝ) : breatherP ν = 2 * Real.sqrt (ν ^ 2 - 1) := by rfl

/-- Temporal modulation frequency $\omega(\nu) = p(\nu) \nu$ of the Kuznetsov–Ma breather. -/
@[nolint defsWithUnderscore]
def breatherOmega (ν : ℝ) : ℝ := breatherP ν * ν

/-- Definitional formula for `breatherOmega`. -/
lemma breatherOmega_def (ν : ℝ) : breatherOmega ν = breatherP ν * ν := by rfl

/-- Strict positivity of `breatherP ν` for `1 < ν`. -/
theorem breatherP_pos {ν : ℝ} (hν : 1 < ν) : 0 < breatherP ν := by
  rw [breatherP_def]; have hsq : 0 < ν ^ 2 - 1 := by nlinarith
  positivity

/-- Algebraic identity `breatherP ν ^ 2 = 4 * (ν ^ 2 - 1)` for `1 ≤ ν`. -/
theorem breatherP_sq {ν : ℝ} (hν : 1 ≤ ν) : breatherP ν ^ 2 = 4 * (ν ^ 2 - 1) := by
  rw [breatherP_def, mul_pow, Real.sq_sqrt (by nlinarith)]; ring

/-- Strict positivity of `breatherOmega ν` for `1 < ν`. -/
theorem breatherOmega_pos {ν : ℝ} (hν : 1 < ν) : 0 < breatherOmega ν :=
  mul_pos (breatherP_pos hν) (zero_lt_one.trans hν)

/-- Real denominator $2 \cos(\omega t) - 2 \nu \cosh(p x / \sqrt{2})$ of the Kuznetsov–Ma breather
profile. -/
@[nolint defsWithUnderscore]
def kuznetsovMaDenom (ν x t : ℝ) : ℝ :=
  2 * Real.cos (breatherOmega ν * t) - 2 * ν * Real.cosh (breatherP ν * x / Real.sqrt 2)

/-- Definitional formula for `kuznetsovMaDenom`. -/
lemma kuznetsovMaDenom_def (ν : ℝ) :
    kuznetsovMaDenom ν = fun x t ↦
      2 * Real.cos (breatherOmega ν * t) -
        2 * ν * Real.cosh (breatherP ν * x / Real.sqrt 2) := by rfl

/-- Pointwise evaluation of `kuznetsovMaDenom`. -/
@[simp, grind =] lemma kuznetsovMaDenom_apply (ν x t : ℝ) :
    kuznetsovMaDenom ν x t =
      2 * Real.cos (breatherOmega ν * t) -
        2 * ν * Real.cosh (breatherP ν * x / Real.sqrt 2) := by rfl

/-- Uniform upper bound `kuznetsovMaDenom ν x t ≤ 2 * (1 - ν)` for every `0 ≤ ν`. -/
theorem kuznetsovMaDenom_le {ν : ℝ} (hν : 0 ≤ ν) (x t : ℝ) :
    kuznetsovMaDenom ν x t ≤ 2 * (1 - ν) := by
  rw [kuznetsovMaDenom_apply]
  nlinarith [Real.cos_le_one (breatherOmega ν * t),
    Real.one_le_cosh (breatherP ν * x / Real.sqrt 2)]

/-- Strict negativity of `kuznetsovMaDenom ν x t` across $\mathbb{R}^2$ whenever `1 < ν`. -/
theorem kuznetsovMaDenom_lt_zero {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    kuznetsovMaDenom ν x t < 0 :=
  (kuznetsovMaDenom_le (by linarith) x t).trans_lt (by linarith)

/-- Non-vanishing of `kuznetsovMaDenom ν x t` in `ℝ` for `1 < ν`. -/
theorem kuznetsovMaDenom_ne_zero {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    kuznetsovMaDenom ν x t ≠ 0 := (kuznetsovMaDenom_lt_zero hν x t).ne

/-- Non-vanishing of `(kuznetsovMaDenom ν x t : ℂ)` across $\mathbb{R}^2$ for `1 < ν`. -/
theorem kuznetsovMaDenom_cast_ne_zero {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    (kuznetsovMaDenom ν x t : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (kuznetsovMaDenom_ne_zero hν x t)

/-! ### 2. Exact Kuznetsov–Ma breather profile and symmetries -/

/-- Exact Kuznetsov–Ma breather profile (Section 5.1.6, Eq. (11))
$\psi(x, t) = \bigl(\frac{-p^2 \cos(\omega t) - 2 i p \nu \sin(\omega t)}
{2 \cos(\omega t) - 2 \nu \cosh(p x / \sqrt{2})} - 1\bigr) e^{i t}$. -/
@[nolint defsWithUnderscore]
def kuznetsovMaBreather (ν x t : ℝ) : ℂ :=
  ((((-(breatherP ν ^ 2) * Real.cos (breatherOmega ν * t) : ℝ) : ℂ) -
      2 * Complex.I * (breatherP ν : ℂ) * (ν : ℂ) * (Real.sin (breatherOmega ν * t) : ℂ)) /
    (kuznetsovMaDenom ν x t : ℂ) - 1) * Complex.exp (Complex.I * (t : ℂ))

/-- Definitional formula for `kuznetsovMaBreather`. -/
lemma kuznetsovMaBreather_def (ν : ℝ) :
    kuznetsovMaBreather ν = fun x t ↦
      ((((-(breatherP ν ^ 2) * Real.cos (breatherOmega ν * t) : ℝ) : ℂ) -
          2 * Complex.I * (breatherP ν : ℂ) * (ν : ℂ) * (Real.sin (breatherOmega ν * t) : ℂ)) /
        (kuznetsovMaDenom ν x t : ℂ) - 1) * Complex.exp (Complex.I * (t : ℂ)) := by rfl

/-- Pointwise evaluation of `kuznetsovMaBreather`. -/
@[simp, grind =] lemma kuznetsovMaBreather_apply (ν x t : ℝ) :
    kuznetsovMaBreather ν x t =
      ((((-(breatherP ν ^ 2) * Real.cos (breatherOmega ν * t) : ℝ) : ℂ) -
          2 * Complex.I * (breatherP ν : ℂ) * (ν : ℂ) * (Real.sin (breatherOmega ν * t) : ℂ)) /
        (kuznetsovMaDenom ν x t : ℂ) - 1) * Complex.exp (Complex.I * (t : ℂ)) := by rfl

private lemma norm_exp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, ← Circle.coe_exp, Circle.norm_coe]

/-- Even spatial symmetry $\psi(-x, t) = \psi(x, t)$ of `kuznetsovMaBreather`. -/
theorem kuznetsovMaBreather_neg_x (ν x t : ℝ) :
    kuznetsovMaBreather ν (-x) t = kuznetsovMaBreather ν x t := by
  rw [kuznetsovMaBreather_apply, kuznetsovMaBreather_apply, kuznetsovMaDenom_apply,
    kuznetsovMaDenom_apply, show breatherP ν * -x / Real.sqrt 2 =
      -(breatherP ν * x / Real.sqrt 2) by ring, Real.cosh_neg]

/-- Temporal periodicity of the modulus `‖kuznetsovMaBreather ν x t‖` with period
$2 \pi / \omega(\nu)$ for every `1 < ν`. -/
theorem norm_kuznetsovMaBreather_add_period {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    ‖kuznetsovMaBreather ν x (t + 2 * Real.pi / breatherOmega ν)‖ =
      ‖kuznetsovMaBreather ν x t‖ := by
  have harg : breatherOmega ν * (t + 2 * Real.pi / breatherOmega ν) =
      breatherOmega ν * t + 2 * Real.pi := by field_simp [(breatherOmega_pos hν).ne']
  rw [kuznetsovMaBreather_apply, kuznetsovMaBreather_apply, norm_mul, norm_mul,
    norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one, mul_one, kuznetsovMaDenom_apply,
    kuznetsovMaDenom_apply, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma norm_sq_kuznetsovMaBreather {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    ‖kuznetsovMaBreather ν x t‖ ^ 2 =
      ((-(breatherP ν ^ 2) * Real.cos (breatherOmega ν * t) - kuznetsovMaDenom ν x t) ^ 2 +
          (-2 * breatherP ν * ν * Real.sin (breatherOmega ν * t)) ^ 2) /
        (kuznetsovMaDenom ν x t) ^ 2 := by
  let A : ℝ := -(breatherP ν ^ 2) * Real.cos (breatherOmega ν * t)
  let B : ℝ := -2 * breatherP ν * ν * Real.sin (breatherOmega ν * t)
  let D : ℝ := kuznetsovMaDenom ν x t
  have hD : D ≠ 0 := kuznetsovMaDenom_ne_zero hν x t
  have hQ : ((((A : ℂ) -
        2 * Complex.I * (breatherP ν : ℂ) * (ν : ℂ) * (Real.sin (breatherOmega ν * t) : ℂ)) /
      (D : ℂ) - 1)) = (((A - D) / D : ℝ) : ℂ) + ((B / D : ℝ) : ℂ) * Complex.I := by
    dsimp [B]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hD]; ring
  rw [kuznetsovMaBreather_apply, norm_mul, norm_exp_I_mul_ofReal, mul_one]
  change ‖(((A : ℂ) -
      2 * Complex.I * (breatherP ν : ℂ) * (ν : ℂ) * (Real.sin (breatherOmega ν * t) : ℂ)) /
    (D : ℂ) - 1)‖ ^ 2 = ((A - D) ^ 2 + B ^ 2) / D ^ 2
  rw [hQ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  field_simp [hD]

/-! ### 3. Focusing cubic nonlinear Schrödinger equation and benchmark witness -/

/-- **Global exact focusing cubic NLS theorem for the Kuznetsov–Ma breather.** For every parameter
`1 < ν` and all `(x, t) ∈ ℝ × ℝ`, `kuznetsovMaBreather ν` satisfies
$i \partial_t \psi + \partial_x^2 \psi + \|\psi\|^2 \psi = 0$. -/
theorem kuznetsovMaBreather_nls_eq {ν : ℝ} (hν : 1 < ν) (x t : ℝ) :
    Complex.I * deriv (fun s ↦ kuznetsovMaBreather ν x s) t +
        deriv (deriv (fun y ↦ kuznetsovMaBreather ν y t)) x +
        ((‖kuznetsovMaBreather ν x t‖ ^ 2 : ℝ) : ℂ) * kuznetsovMaBreather ν x t = 0 := by
  let p := breatherP ν; let omg := breatherOmega ν; let κ := p / Real.sqrt 2
  let c := Real.cos (omg * t); let s := Real.sin (omg * t)
  let C := Real.cosh (κ * x); let S := Real.sinh (κ * x); let D := kuznetsovMaDenom ν x t
  let A := -(p ^ 2) * c; let B := -2 * p * ν * s
  let N : ℂ := ((A : ℂ) - 2 * Complex.I * (p : ℂ) * (ν : ℂ) * (s : ℂ))
  let E : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hDc_ne : (D : ℂ) ≠ 0 := kuznetsovMaDenom_cast_ne_zero hν x t
  have hd_E : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ))) (Complex.I * E) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    exact ((Complex.hasDerivAt_exp _).comp t hlin).congr_deriv (mul_comm E Complex.I)
  have hd_omg : HasDerivAt (fun r : ℝ ↦ omg * r) omg t := by
    simpa using (hasDerivAt_id t).const_mul _
  have hd_cos : HasDerivAt (fun r : ℝ ↦ Real.cos (omg * r)) (-omg * s) t :=
    ((Real.hasDerivAt_cos (omg * t)).comp t hd_omg).congr_deriv (by dsimp [s]; ring)
  have hd_sin : HasDerivAt (fun r : ℝ ↦ Real.sin (omg * r)) (omg * c) t :=
    ((Real.hasDerivAt_sin (omg * t)).comp t hd_omg).congr_deriv (by dsimp [c]; ring)
  have hd_Nt : HasDerivAt (fun r : ℝ ↦ (((-(p ^ 2) * Real.cos (omg * r) : ℝ) : ℂ) -
        2 * Complex.I * (p : ℂ) * (ν : ℂ) * (Real.sin (omg * r) : ℂ)))
      (((p ^ 2 * omg * s : ℝ) : ℂ) - 2 * Complex.I * (p : ℂ) * (ν : ℂ) * ((omg * c : ℝ) : ℂ)) t :=
    (((hd_cos.const_mul (-(p ^ 2))).congr_deriv (by ring)).ofReal_comp).fun_sub
      ((hd_sin.ofReal_comp).const_mul (2 * Complex.I * (p : ℂ) * (ν : ℂ)))
  have hd_Dt : HasDerivAt (fun r : ℝ ↦ (kuznetsovMaDenom ν x r : ℂ))
      ((-2 * omg * s : ℝ) : ℂ) t := by
    simp only [kuznetsovMaDenom_apply]
    exact (((hd_cos.const_mul 2).sub_const _).congr_deriv (by ring)).ofReal_comp
  have hd_ψt : HasDerivAt (fun r ↦ kuznetsovMaBreather ν x r)
      ((((((p ^ 2 * omg * s : ℝ) : ℂ) -
            2 * Complex.I * (p : ℂ) * (ν : ℂ) * ((omg * c : ℝ) : ℂ)) *
            (D : ℂ) - N * ((-2 * omg * s : ℝ) : ℂ)) / (D : ℂ) ^ 2) * E +
        (N / (D : ℂ) - 1) * (Complex.I * E)) t := by
    simp only [kuznetsovMaBreather_apply]
    exact ((hd_Nt.fun_div hd_Dt hDc_ne).sub_const 1).fun_mul hd_E
  have hd_Dx (y : ℝ) : HasDerivAt (fun z : ℝ ↦ (kuznetsovMaDenom ν z t : ℂ))
      ((-2 * ν * κ * Real.sinh (κ * y) : ℝ) : ℂ) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ p * z / Real.sqrt 2) κ y := by
      simpa [κ, div_eq_mul_inv] using ((hasDerivAt_id y).const_mul p).div_const (Real.sqrt 2)
    have hc : HasDerivAt (fun z : ℝ ↦ Real.cosh (p * z / Real.sqrt 2))
        (Real.sinh (κ * y) * κ) y := by
      simpa only [Function.comp_def, show p * y / Real.sqrt 2 = κ * y by dsimp [κ]; ring] using
        (Real.hasDerivAt_cosh _).comp y h1
    simp only [kuznetsovMaDenom_apply]
    exact (((hasDerivAt_const y (2 * Real.cos (omg * t))).fun_sub
      (hc.const_mul (2 * ν))).congr_deriv (by ring)).ofReal_comp
  have hd_ψx (y : ℝ) : HasDerivAt (fun z ↦ kuznetsovMaBreather ν z t)
      (((2 * ν * κ * Real.sinh (κ * y) : ℝ) : ℂ) * N / (kuznetsovMaDenom ν y t : ℂ) ^ 2 * E) y := by
    rw [show (fun z ↦ kuznetsovMaBreather ν z t) =
      fun z ↦ (N * (kuznetsovMaDenom ν z t : ℂ)⁻¹ - 1) * E from funext fun z ↦ by
        dsimp [N, A, c, s, omg, p, E]; rw [kuznetsovMaBreather_apply, div_eq_mul_inv]]
    exact (((((hd_Dx y).inv (kuznetsovMaDenom_cast_ne_zero hν y t)).const_mul N).sub_const
      1).mul_const E).congr_deriv (by push_cast; ring)
  have hd_ψxx : HasDerivAt (deriv (fun z ↦ kuznetsovMaBreather ν z t))
      (((N * ((2 * ν * κ ^ 2 * C : ℝ) : ℂ) * (D : ℂ) +
          2 * N * ((-2 * ν * κ * S : ℝ) : ℂ) ^ 2) / (D : ℂ) ^ 3) * E) x := by
    rw [funext fun y ↦ (hd_ψx y).deriv]
    have h1 : HasDerivAt (fun y : ℝ ↦ κ * y) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    have hr : HasDerivAt (fun y : ℝ ↦ 2 * ν * κ * Real.sinh (κ * y)) (2 * ν * κ ^ 2 * C) x :=
      (((Real.hasDerivAt_sinh (κ * x)).comp x h1).const_mul (2 * ν * κ)).congr_deriv
        (by dsimp [C]; ring)
    have hs : HasDerivAt (fun y : ℝ ↦ ((2 * ν * κ * Real.sinh (κ * y) : ℝ) : ℂ) * N)
        (((2 * ν * κ ^ 2 * C : ℝ) : ℂ) * N) x := hr.ofReal_comp.mul_const N
    have hD2 : HasDerivAt (fun y : ℝ ↦ (kuznetsovMaDenom ν y t : ℂ) ^ 2)
        (2 * (D : ℂ) * ((-2 * ν * κ * S : ℝ) : ℂ)) x :=
      ((hd_Dx x).fun_pow 2).congr_deriv (by dsimp [D, S]; ring)
    refine ((hs.fun_div hD2 (pow_ne_zero 2 hDc_ne)).mul_const E).congr_deriv ?_
    change (((2 * ν * κ ^ 2 * C : ℝ) : ℂ) * N * (D : ℂ) ^ 2 -
        ((2 * ν * κ * S : ℝ) : ℂ) * N * (2 * (D : ℂ) * ((-2 * ν * κ * S : ℝ) : ℂ))) /
      ((D : ℂ) ^ 2) ^ 2 * E = _
    push_cast; field_simp [hDc_ne]; ring
  rw [hd_ψt.deriv, hd_ψxx.deriv, norm_sq_kuznetsovMaBreather hν x t,
    show kuznetsovMaBreather ν x t = (N / (D : ℂ) - 1) * E from rfl]
  have hp2 : p ^ 2 = 4 * (ν ^ 2 - 1) := breatherP_sq hν.le
  have hκ2 : κ ^ 2 = 2 * (ν ^ 2 - 1) := by
    dsimp [κ]; rw [div_pow, Real.sq_sqrt (by norm_num), hp2]; ring
  have homg_eq : omg = p * ν := rfl
  have hD_eq : D = 2 * c - 2 * ν * C := by
    dsimp [D, c, C, κ, p, omg]
    rw [kuznetsovMaDenom_apply, show breatherP ν * x / Real.sqrt 2 = breatherP ν / Real.sqrt 2 * x
      by ring]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (omg * t)
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (κ * x)
  let Re_lhs : ℝ := 2 * p * ν * (p * ν * c) * D ^ 2 + B * (-2 * p * ν * s) * D - (A - D) * D ^ 2 +
    A * (2 * ν * κ ^ 2 * C) * D + 2 * A * (-2 * ν * κ * S) ^ 2 + ((A - D) ^ 2 + B ^ 2) * (A - D)
  let Im_lhs : ℝ := (p ^ 2 * (p * ν) * s * D - A * (-2 * p * ν * s)) * D - B * D ^ 2 +
    B * (2 * ν * κ ^ 2 * C) * D + 2 * B * (-2 * ν * κ * S) ^ 2 + ((A - D) ^ 2 + B ^ 2) * B
  have hRe : Re_lhs = 0 := by
    dsimp only [Re_lhs, A, B]; rw [hD_eq]
    linear_combination
      (-4 * ν * p ^ 2 * c ^ 2 * C - 8 * ν ^ 2 * p ^ 2 * c * S ^ 2 +
          4 * ν ^ 2 * p ^ 2 * c * C ^ 2) * hκ2 + (-4 * ν ^ 2 * p ^ 4 * c) * hcs +
        (-16 * ν ^ 2 * p ^ 2 * c + 16 * ν ^ 4 * p ^ 2 * c) * hCS +
        (-2 * p ^ 2 * c ^ 3 - p ^ 4 * c ^ 3 + 6 * ν * p ^ 2 * c ^ 2 * C -
          4 * ν ^ 2 * p ^ 2 * c) * hp2
  have hIm : Im_lhs = 0 := by
    dsimp only [Im_lhs, A, B]; rw [hD_eq]
    linear_combination
      (-8 * ν ^ 2 * p * c * s * C - 16 * ν ^ 3 * p * s * S ^ 2 +
          8 * ν ^ 3 * p * s * C ^ 2) * hκ2 + (-8 * ν ^ 3 * p ^ 3 * s) * hcs +
        (-32 * ν ^ 3 * p * s + 32 * ν ^ 5 * p * s) * hCS +
        (-2 * ν * p ^ 3 * c ^ 2 * s + 4 * ν ^ 2 * p * c * s * C - 8 * ν ^ 3 * p * s +
          4 * ν ^ 3 * p * s * C ^ 2) * hp2
  let Num : ℂ := Complex.I * (((((p ^ 2 * omg * s : ℝ) : ℂ) -
        2 * Complex.I * (p : ℂ) * (ν : ℂ) * ((omg * c : ℝ) : ℂ)) * (D : ℂ) -
      N * ((-2 * omg * s : ℝ) : ℂ)) * (D : ℂ) + (N - (D : ℂ)) * (Complex.I * (D : ℂ) ^ 2)) +
    (N * ((2 * ν * κ ^ 2 * C : ℝ) : ℂ) * (D : ℂ) + 2 * N * ((-2 * ν * κ * S : ℝ) : ℂ) ^ 2) +
    ((((A - D) ^ 2 + B ^ 2 : ℝ) : ℂ) * (N - (D : ℂ)))
  have hzero : Num = 0 := by
    have hlhs : Num = (Re_lhs : ℂ) + (Im_lhs : ℂ) * Complex.I := by
      have hN_eq : N = (A : ℂ) + (B : ℂ) * Complex.I := by dsimp only [N, B]; push_cast; ring
      dsimp only [Num]; rw [hN_eq, homg_eq]; dsimp only [Re_lhs, Im_lhs]; push_cast
      linear_combination
        ((-2 * (p : ℂ) ^ 2 * (ν : ℂ) ^ 2 * (c : ℂ) * (D : ℂ) ^ 2 +
            2 * (p : ℂ) * (ν : ℂ) * (s : ℂ) * (B : ℂ) * (D : ℂ) +
            ((A : ℂ) - (D : ℂ)) * (D : ℂ) ^ 2) + (B : ℂ) * (D : ℂ) ^ 2 * Complex.I) * Complex.I_sq
    rw [hlhs, hRe, hIm]; simp
  have hfactor : Complex.I * ((((((p ^ 2 * omg * s : ℝ) : ℂ) -
            2 * Complex.I * (p : ℂ) * (ν : ℂ) * ((omg * c : ℝ) : ℂ)) * (D : ℂ) -
          N * ((-2 * omg * s : ℝ) : ℂ)) / (D : ℂ) ^ 2) * E + (N / (D : ℂ) - 1) * (Complex.I * E)) +
      (((N * ((2 * ν * κ ^ 2 * C : ℝ) : ℂ) * (D : ℂ) +
          2 * N * ((-2 * ν * κ * S : ℝ) : ℂ) ^ 2) / (D : ℂ) ^ 3) * E) +
      (((((A - D) ^ 2 + B ^ 2) / D ^ 2 : ℝ) : ℂ) * ((N / (D : ℂ) - 1) * E)) =
      Num / (D : ℂ) ^ 3 * E := by
    dsimp only [Num]; push_cast; field_simp [hDc_ne]
  change _ = (0 : ℂ)
  dsimp only [A, B, D] at hfactor hzero ⊢
  rw [hfactor, hzero, zero_div, zero_mul]

/-- Benchmark-domain non-vacuity witness for `kuznetsovMaBreather`: at `ν = 2 ∈ [1.5, 3.5]`,
`(x, t) = (0, 0) ∈ [-1, 1] × [0, 5]`, the denominator is strictly negative (`-2`), the breather
evaluates to `5` (`‖ψ(0, 0)‖ = 5 ≠ 0`), and the focusing cubic NLS equation holds. -/
theorem kuznetsovMaBreather_benchmark_witness :
    (2 : ℝ) ∈ Set.Icc (3 / 2) (7 / 2) ∧
      (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 ∧
      kuznetsovMaDenom 2 0 0 = -2 ∧
      kuznetsovMaBreather 2 0 0 = 5 ∧
      Complex.I * deriv (fun s ↦ kuznetsovMaBreather 2 0 s) 0 +
        deriv (deriv (fun y ↦ kuznetsovMaBreather 2 y 0)) 0 +
        ((‖kuznetsovMaBreather 2 0 0‖ ^ 2 : ℝ) : ℂ) * kuznetsovMaBreather 2 0 0 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_,
    kuznetsovMaBreather_nls_eq (by norm_num : (1 : ℝ) < 2) 0 0⟩
  · rw [kuznetsovMaDenom_apply]; norm_num
  · rw [kuznetsovMaBreather_apply, kuznetsovMaDenom_apply, breatherP_sq (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num

end Papers.arxiv_2205_10573

end
