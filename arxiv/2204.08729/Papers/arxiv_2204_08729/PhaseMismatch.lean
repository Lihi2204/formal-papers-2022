module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Curves, Phase Mismatch `thetaPlus`, and Interval Endpoints

Supporting analysis for Section 3 of Kapica and Zawiski, *Conditions for asymptotic stability of
first order scalar differential-difference equation with complex coefficients*, `arXiv:2204.08729`
(2022-10-24).

## Main declarations

* Boundary curves `gammaPlus` and `gammaMinus` (`\label{eq:stability_of_complex_poly_gamma+_path}`,
  `\label{eq:stability_of_complex_poly_gamma-_path}`), their norms, conjugation symmetry, polar
  representations, and imaginary-axis characteristic roots.
* Level-modulus vertical amplitude `yAmp` and monotone phase-mismatch function `thetaPlus`,
  together with `hasDerivAt_thetaPlus`, `strictAntiOn_thetaPlus`, `x = 0` evaluations, and polar
  characteristic-root equivalences.
* Existence and one-sided limits of the level-modulus endpoints (`exists_rightEndpoint`,
  `tendsto_thetaPlus_nhdsLT_zero`, `exists_leftEndpoint_of_witness`,
  `exists_leftWitness_of_lt_or_critical`, `tendsto_thetaPlus_nhdsGT_pi`,
  `radicand_pos_on_Ioc_zero_a`).

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - `\label{eq:stability_of_complex_poly_gamma+_path}`,
    `\label{eq:stability_of_complex_poly_gamma-_path}` (L376-382): `gammaPlus`, `gammaMinus`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2204_08729

private theorem sq_mul_exp_neg (r x τ : ℝ) :
    (r * Real.exp (-x * τ)) ^ 2 = r ^ 2 * Real.exp (-2 * x * τ) := by
  rw [mul_pow, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (-x * τ) = -2 * x * τ := by push_cast; ring
  rw [h2]

/-! ### 1. Boundary Curves $\gamma_+$ and $\gamma_-$ -/

section BoundaryCurves

/-- Upper boundary spiral curve
$\gamma_+(w) = \exp(i \sqrt{w^2 - a^2} \tau)(-a + i \sqrt{w^2 - a^2})$
(`\label{eq:stability_of_complex_poly_gamma+_path}`). -/
noncomputable def gammaPlus (τ a w : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
    ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2))

/-- Lower boundary spiral curve
$\gamma_-(w) = \exp(-i \sqrt{w^2 - a^2} \tau)(-a - i \sqrt{w^2 - a^2})$
(`\label{eq:stability_of_complex_poly_gamma-_path}`). -/
noncomputable def gammaMinus (τ a w : ℝ) : ℂ :=
  Complex.exp (-Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
    ((-a : ℂ) - Complex.I * Real.sqrt (w ^ 2 - a ^ 2))

/-- Definitional unfolding of `gammaPlus`. -/
theorem gammaPlus_def (τ a : ℝ) :
    gammaPlus τ a = fun w ↦
      Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
        ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  unfold gammaPlus; rfl

/-- Pointwise evaluation of `gammaPlus`. -/
@[simp, grind =]
theorem gammaPlus_apply (τ a w : ℝ) :
    gammaPlus τ a w =
      Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
        ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  unfold gammaPlus; rfl

/-- Definitional unfolding of `gammaMinus`. -/
theorem gammaMinus_def (τ a : ℝ) :
    gammaMinus τ a = fun w ↦
      Complex.exp (-Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
        ((-a : ℂ) - Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  unfold gammaMinus; rfl

/-- Pointwise evaluation of `gammaMinus`. -/
@[simp, grind =]
theorem gammaMinus_apply (τ a w : ℝ) :
    gammaMinus τ a w =
      Complex.exp (-Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
        ((-a : ℂ) - Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  unfold gammaMinus; rfl

/-- Conjugation symmetry between `gammaPlus` and `gammaMinus`. -/
theorem gammaPlus_conj_eq_gammaMinus (τ a w : ℝ) :
    starRingEnd ℂ (gammaPlus τ a w) = gammaMinus τ a w := by
  rw [gammaPlus_apply, gammaMinus_apply, map_mul, ← Complex.exp_conj]
  simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

/-- Conjugation symmetry from `gammaMinus` to `gammaPlus`. -/
theorem gammaMinus_conj_eq_gammaPlus (τ a w : ℝ) :
    starRingEnd ℂ (gammaMinus τ a w) = gammaPlus τ a w := by
  rw [← gammaPlus_conj_eq_gammaMinus, Complex.conj_conj]

/-- Modulus of `gammaPlus τ a w` is `w` for `|a| ≤ w`. -/
theorem norm_gammaPlus {τ a w : ℝ} (hw : |a| ≤ w) : ‖gammaPlus τ a w‖ = w := by
  have hw0 : 0 ≤ w := (abs_nonneg a).trans hw
  have hsq : a ^ 2 ≤ w ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg a]) hw
  have hsub : 0 ≤ w ^ 2 - a ^ 2 := sub_nonneg.mpr hsq
  have hexp_eq : Complex.I * (Real.sqrt (w ^ 2 - a ^ 2) : ℂ) * (τ : ℂ) =
      ((Real.sqrt (w ^ 2 - a ^ 2) * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [gammaPlus_apply, norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_def]
  have hns : Complex.normSq ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) = w ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
      Complex.add_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add]
    calc
      -a * -a + (-0 + Real.sqrt (w ^ 2 - a ^ 2)) * (-0 + Real.sqrt (w ^ 2 - a ^ 2))
        = a ^ 2 + Real.sqrt (w ^ 2 - a ^ 2) ^ 2 := by ring
      _ = w ^ 2 := by rw [Real.sq_sqrt hsub]; ring
  rw [hns, Real.sqrt_sq hw0]

/-- Modulus of `gammaMinus τ a w` is `w` for `|a| ≤ w`. -/
theorem norm_gammaMinus {τ a w : ℝ} (hw : |a| ≤ w) : ‖gammaMinus τ a w‖ = w := by
  rw [← gammaPlus_conj_eq_gammaMinus, Complex.norm_conj, norm_gammaPlus hw]

/-- `i * √(w² - a²)` is a characteristic root at `η = gammaPlus τ a w`. -/
theorem isCharRoot_gammaPlus (τ a w : ℝ) :
    isCharRoot a (gammaPlus τ a w) τ (Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  rw [isCharRoot_iff, charFun_apply, gammaPlus_apply]
  have hexp :
      Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
        Complex.exp (-(Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) * τ) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ +
          -(Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) * τ = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc
    Complex.I * Real.sqrt (w ^ 2 - a ^ 2) - (a : ℂ) -
        Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
          ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) *
          Complex.exp (-(Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) * τ)
      = Complex.I * Real.sqrt (w ^ 2 - a ^ 2) - (a : ℂ) -
          ((-a : ℂ) + Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) *
            (Complex.exp (Complex.I * Real.sqrt (w ^ 2 - a ^ 2) * τ) *
              Complex.exp (-(Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) * τ)) := by ring
    _ = 0 := by rw [hexp, mul_one]; ring

/-- `-i * √(w² - a²)` is a characteristic root at `η = gammaMinus τ a w`. -/
theorem isCharRoot_gammaMinus (τ a w : ℝ) :
    isCharRoot a (gammaMinus τ a w) τ (-Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) := by
  have h := (isCharRoot_conj_iff (a : ℂ) (gammaPlus τ a w) τ
    (Complex.I * Real.sqrt (w ^ 2 - a ^ 2))).mpr (isCharRoot_gammaPlus τ a w)
  have hs : starRingEnd ℂ (Complex.I * Real.sqrt (w ^ 2 - a ^ 2)) =
      -Complex.I * Real.sqrt (w ^ 2 - a ^ 2) := by
    simp [map_mul]
  rw [Complex.conj_ofReal, gammaPlus_conj_eq_gammaMinus, hs] at h
  exact h

private theorem complex_of_cos_sin {x y w α : ℝ} (hw : w ≠ 0)
    (hcos : Real.cos α = x / w) (hsin : Real.sin α = y / w) :
    (x : ℂ) + Complex.I * (y : ℂ) = (w : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, add_zero,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [hcos]; field_simp [hw]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, add_zero, zero_add, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, mul_zero]
    rw [hsin]; field_simp [hw]

/-- Polar representation of `gammaPlus τ a w` when `a < 0` and `|a| ≤ w`. -/
theorem gammaPlus_eq_polar_neg {τ a w : ℝ} (ha : a < 0) (hw : |a| ≤ w) :
    gammaPlus τ a w =
      (w : ℂ) * Complex.exp ((deltaGammaPosNeg τ a w : ℂ) * Complex.I) := by
  set s := Real.sqrt (w ^ 2 - a ^ 2)
  have hw0 : 0 < w := lt_of_lt_of_le (abs_pos.mpr ha.ne) hw
  have hsub : 0 ≤ w ^ 2 - a ^ 2 := by
    have : a ^ 2 ≤ w ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg a]) hw
    linarith
  have hs_sq : s ^ 2 = w ^ 2 - a ^ 2 := Real.sq_sqrt hsub
  set α := Real.arctan (-(1 / a) * s)
  have hsqrt : Real.sqrt (1 + (-(1 / a) * s) ^ 2) = w / (-a) := by
    have hsq : 1 + (-(1 / a) * s) ^ 2 = (w / (-a)) ^ 2 := by
      rw [mul_pow, hs_sq]; field_simp [ha.ne]; ring
    rw [hsq, Real.sqrt_sq (div_pos hw0 (neg_pos.mpr ha)).le]
  have hfac : (-a : ℂ) + Complex.I * (s : ℂ) =
      (w : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_neg]
    exact complex_of_cos_sin hw0.ne'
      (by dsimp [α]; rw [Real.cos_arctan, hsqrt]; field_simp [ha.ne, hw0.ne'])
      (by dsimp [α]; rw [Real.sin_arctan, hsqrt]; field_simp [ha.ne, hw0.ne'])
  rw [gammaPlus_apply]
  change Complex.exp (Complex.I * (s : ℂ) * (τ : ℂ)) * ((-a : ℂ) + Complex.I * (s : ℂ)) = _
  rw [hfac]
  have hexp_l : Complex.I * (s : ℂ) * (τ : ℂ) = ((τ * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hdg : ((τ * s + α : ℝ) : ℂ) = (deltaGammaPosNeg τ a w : ℂ) := by
    rw [deltaGammaPosNeg_apply, argFunNeg_apply]
  rw [hexp_l, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hdg]

/-- Polar representation of `gammaPlus τ 0 w` when `0 ≤ w`. -/
theorem gammaPlus_eq_polar_zero {τ w : ℝ} (hw : 0 ≤ w) :
    gammaPlus τ 0 w =
      (w : ℂ) * Complex.exp (((τ * w + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hs : Real.sqrt (w ^ 2 - 0 ^ 2) = w := by simp [hw]
  have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp
  rw [gammaPlus_apply, hs]
  have h1 : (-(0 : ℂ) + Complex.I * (w : ℂ)) =
      (w : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    calc
      (-(0 : ℂ) + Complex.I * (w : ℂ)) = (w : ℂ) * Complex.I := by ring
      _ = (w : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by rw [← hI]
  have hexp_l : Complex.I * (w : ℂ) * (τ : ℂ) = ((τ * w : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [Complex.ofReal_zero]
  rw [h1, hexp_l, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Polar representation of `gammaPlus τ a w` when `0 < a` and `a ≤ w`. -/
theorem gammaPlus_eq_polar_pos {τ a w : ℝ} (ha : 0 < a) (hw : a ≤ w) :
    gammaPlus τ a w =
      (w : ℂ) * Complex.exp ((deltaGammaPosPos τ a w : ℂ) * Complex.I) := by
  set s := Real.sqrt (w ^ 2 - a ^ 2)
  have hw0 : 0 < w := lt_of_lt_of_le ha hw
  have hsub : 0 ≤ w ^ 2 - a ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = w ^ 2 - a ^ 2 := Real.sq_sqrt hsub
  set β := Real.arctan (-(1 / a) * s)
  have hsqrt : Real.sqrt (1 + (-(1 / a) * s) ^ 2) = w / a := by
    have hsq : 1 + (-(1 / a) * s) ^ 2 = (w / a) ^ 2 := by
      rw [mul_pow, hs_sq]; field_simp [ha.ne']; ring
    rw [hsq, Real.sqrt_sq (div_pos hw0 ha).le]
  have hfac : (-a : ℂ) + Complex.I * (s : ℂ) =
      (w : ℂ) * Complex.exp (((β + Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_neg]
    exact complex_of_cos_sin hw0.ne'
      (by
        rw [Real.cos_add_pi]; dsimp [β]
        rw [Real.cos_arctan, hsqrt]; field_simp [ha.ne', hw0.ne'])
      (by
        rw [Real.sin_add_pi]; dsimp [β]
        rw [Real.sin_arctan, hsqrt]; field_simp [ha.ne', hw0.ne'])
  rw [gammaPlus_apply]
  change Complex.exp (Complex.I * (s : ℂ) * (τ : ℂ)) * ((-a : ℂ) + Complex.I * (s : ℂ)) = _
  rw [hfac]
  have hexp_l : Complex.I * (s : ℂ) * (τ : ℂ) = ((τ * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hdg : ((τ * s + (β + Real.pi) : ℝ) : ℂ) = (deltaGammaPosPos τ a w : ℂ) := by
    rw [deltaGammaPosPos_apply, argFunNeg_apply]; dsimp [β, s]; congr 1; ring
  rw [hexp_l, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hdg]

end BoundaryCurves

/-! ### 2. Level-Modulus Amplitude `yAmp` and Phase Mismatch `thetaPlus` -/

section PhaseMismatch

/-- Vertical amplitude $y(x) = \sqrt{\|\eta\|^2 e^{-2x\tau} - (x - a)^2}$ along the
level-modulus curve $|s - a| = \|\eta\| e^{-x\tau}$. -/
noncomputable def yAmp (τ a ηNorm x : ℝ) : ℝ :=
  Real.sqrt (ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)

/-- Phase mismatch function
$\theta_+(x) = \tau y(x) + \frac{\pi}{2} - \arctan\!\left(\frac{x - a}{y(x)}\right)$
along the level-modulus curve. -/
noncomputable def thetaPlus (τ a ηNorm x : ℝ) : ℝ :=
  τ * yAmp τ a ηNorm x + Real.pi / 2 - Real.arctan ((x - a) / yAmp τ a ηNorm x)

/-- Definitional unfolding of `yAmp`. -/
theorem yAmp_def (τ a ηNorm : ℝ) :
    yAmp τ a ηNorm = fun x ↦ Real.sqrt (ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) := by
  unfold yAmp; rfl

/-- Pointwise evaluation of `yAmp`. -/
@[simp, grind =]
theorem yAmp_apply (τ a ηNorm x : ℝ) :
    yAmp τ a ηNorm x = Real.sqrt (ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) := by
  unfold yAmp; rfl

/-- Definitional unfolding of `thetaPlus`. -/
theorem thetaPlus_def (τ a ηNorm : ℝ) :
    thetaPlus τ a ηNorm =
      fun x ↦ τ * yAmp τ a ηNorm x + Real.pi / 2 - Real.arctan ((x - a) / yAmp τ a ηNorm x) := by
  unfold thetaPlus; rfl

/-- Pointwise evaluation of `thetaPlus`. -/
@[simp, grind =]
theorem thetaPlus_apply (τ a ηNorm x : ℝ) :
    thetaPlus τ a ηNorm x =
      τ * yAmp τ a ηNorm x + Real.pi / 2 - Real.arctan ((x - a) / yAmp τ a ηNorm x) := by
  unfold thetaPlus; rfl

private theorem yAmp_pos {τ a ηNorm x : ℝ}
    (h : 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    0 < yAmp τ a ηNorm x := by
  rw [yAmp_apply]
  exact Real.sqrt_pos.mpr h

private theorem sq_sub_add_yAmp_sq {τ a ηNorm x : ℝ}
    (h : 0 ≤ ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    (x - a) ^ 2 + yAmp τ a ηNorm x ^ 2 = ηNorm ^ 2 * Real.exp (-2 * x * τ) := by
  rw [yAmp_apply, Real.sq_sqrt h]
  ring

private theorem hasDerivAt_yAmp {τ a ηNorm x : ℝ}
    (h : 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    HasDerivAt (yAmp τ a ηNorm)
      ((-τ * (ηNorm ^ 2 * Real.exp (-2 * x * τ)) - (x - a)) / yAmp τ a ηNorm x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ ηNorm ^ 2 * Real.exp (-2 * t * τ))
      (ηNorm ^ 2 * (Real.exp (-2 * x * τ) * (-2 * τ))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t * τ) (-2 * τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).mul_const τ
    exact (Real.hasDerivAt_exp _).comp x hlin |>.const_mul (ηNorm ^ 2)
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (x - a) ^ 1 * 1) x :=
    ((hasDerivAt_id x).sub_const a).pow 2
  have hrad := hexp.sub hsq
  have hsqrt := (Real.hasDerivAt_sqrt h.ne').comp x hrad
  have hy : yAmp τ a ηNorm x ≠ 0 := (yAmp_pos h).ne'
  have heq : yAmp τ a ηNorm =ᶠ[𝓝 x]
      (fun u : ℝ ↦ Real.sqrt (ηNorm ^ 2 * Real.exp (-2 * u * τ) - (u - a) ^ 2)) :=
    Filter.Eventually.of_forall (yAmp_apply τ a ηNorm)
  refine (hsqrt.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← yAmp_apply]
  field_simp [hy]

/-- Derivative of `thetaPlus τ a ηNorm` wherever `ηNorm² e^(-2xτ) - (x - a)² > 0`. -/
theorem hasDerivAt_thetaPlus {τ a ηNorm x : ℝ}
    (h : 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    HasDerivAt (thetaPlus τ a ηNorm)
      (-(((τ * (x - a) + 1) ^ 2 + τ ^ 2 * yAmp τ a ηNorm x ^ 2) / yAmp τ a ηNorm x)) x := by
  set y := yAmp τ a ηNorm x
  have hy : 0 < y := yAmp_pos h
  have hy' := hasDerivAt_yAmp h
  have hnum : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
  have hquot := hnum.div hy' hy.ne'
  have harctan := (Real.hasDerivAt_arctan ((x - a) / y)).comp x hquot
  have hsub := ((hy'.const_mul τ).add_const (Real.pi / 2)).sub harctan
  have heq : thetaPlus τ a ηNorm =ᶠ[𝓝 x]
      (fun t : ℝ ↦ τ * yAmp τ a ηNorm t + Real.pi / 2 -
        Real.arctan ((t - a) / yAmp τ a ηNorm t)) :=
    Filter.Eventually.of_forall (thetaPlus_apply τ a ηNorm)
  refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
  have hsum_sq : (x - a) ^ 2 + y ^ 2 = ηNorm ^ 2 * Real.exp (-2 * x * τ) :=
    sq_sub_add_yAmp_sq h.le
  have hden : 1 + ((x - a) / y) ^ 2 ≠ 0 := by positivity
  change τ * ((-τ * (ηNorm ^ 2 * Real.exp (-2 * x * τ)) - (x - a)) / y) -
      1 / (1 + ((x - a) / y) ^ 2) *
        ((1 * y - (x - a) * ((-τ * (ηNorm ^ 2 * Real.exp (-2 * x * τ)) - (x - a)) / y)) / y ^ 2) =
    -(((τ * (x - a) + 1) ^ 2 + τ ^ 2 * y ^ 2) / y)
  rw [← hsum_sq]
  have hden2 : y ^ 2 + (x - a) ^ 2 ≠ 0 := by positivity
  field_simp [hy.ne', hden, hden2]
  ring

/-- `thetaPlus τ a ηNorm` is strictly antitone on any convex set where the amplitude radicand is
strictly positive. -/
theorem strictAntiOn_thetaPlus {τ a ηNorm : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hpos : ∀ x ∈ S, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    StrictAntiOn (thetaPlus τ a ηNorm) S := by
  apply strictAntiOn_of_deriv_neg hS
  · intro x hx
    exact (hasDerivAt_thetaPlus (hpos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hxS : x ∈ S := interior_subset hx
    rw [(hasDerivAt_thetaPlus (hpos x hxS)).deriv]
    have hy : 0 < yAmp τ a ηNorm x := yAmp_pos (hpos x hxS)
    have hnum : 0 < (τ * (x - a) + 1) ^ 2 + τ ^ 2 * yAmp τ a ηNorm x ^ 2 := by
      by_cases hτ0 : τ = 0
      · subst hτ0; norm_num
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sq_pos_of_ne_zero hτ0) (sq_pos_of_pos hy))
    exact neg_neg_of_pos (div_pos hnum hy)

/-- `thetaPlus τ a ηNorm x > 0` whenever `0 ≤ τ` and the amplitude radicand is positive. -/
theorem thetaPlus_pos {τ a ηNorm x : ℝ} (hτ : 0 ≤ τ)
    (h : 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    0 < thetaPlus τ a ηNorm x := by
  rw [thetaPlus_apply]
  have hy : 0 ≤ τ * yAmp τ a ηNorm x := mul_nonneg hτ (yAmp_pos h).le
  have harctan : Real.arctan ((x - a) / yAmp τ a ηNorm x) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  linarith

/-- Continuity of `thetaPlus τ a ηNorm` on any set where the radicand is positive. -/
theorem continuousOn_thetaPlus {τ a ηNorm : ℝ} {S : Set ℝ}
    (hpos : ∀ x ∈ S, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    ContinuousOn (thetaPlus τ a ηNorm) S :=
  fun x hx ↦ (hasDerivAt_thetaPlus (hpos x hx)).continuousAt.continuousWithinAt

/-- Value of `thetaPlus τ a ηNorm 0` for `a < 0` and `|a| < ηNorm`. -/
theorem thetaPlus_zero_of_neg {τ a ηNorm : ℝ} (ha : a < 0) (hnorm : |a| < ηNorm) :
    thetaPlus τ a ηNorm 0 = deltaGammaPosNeg τ a ηNorm := by
  have hsub : 0 < ηNorm ^ 2 - a ^ 2 := by
    have hsq : |a| ^ 2 < ηNorm ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hnorm
    simpa [sq_abs] using hsq
  have hy_eq : yAmp τ a ηNorm 0 = Real.sqrt (ηNorm ^ 2 - a ^ 2) := by simp [yAmp_apply]
  have hy_pos : 0 < Real.sqrt (ηNorm ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hsub
  have harctan : Real.pi / 2 - Real.arctan ((-a) / Real.sqrt (ηNorm ^ 2 - a ^ 2)) =
      Real.arctan (-(1 / a) * Real.sqrt (ηNorm ^ 2 - a ^ 2)) := by
    have hinv := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hy_pos)
    rw [inv_div] at hinv
    have harg : Real.sqrt (ηNorm ^ 2 - a ^ 2) / (-a) =
        -(1 / a) * Real.sqrt (ηNorm ^ 2 - a ^ 2) := by field_simp [ha.ne]
    rw [harg] at hinv
    linarith
  rw [thetaPlus_apply, zero_sub, hy_eq, deltaGammaPosNeg_apply, argFunNeg_apply]
  linarith [harctan]

/-- Value of `thetaPlus τ 0 ηNorm 0` for `0 < ηNorm`. -/
theorem thetaPlus_zero_of_zero {τ ηNorm : ℝ} (hnorm : 0 < ηNorm) :
    thetaPlus τ 0 ηNorm 0 = τ * ηNorm + Real.pi / 2 := by
  rw [thetaPlus_apply, yAmp_apply]
  simp [hnorm.le]

/-- Value of `thetaPlus τ a ηNorm 0` for `0 < a` and `a < ηNorm`. -/
theorem thetaPlus_zero_of_pos {τ a ηNorm : ℝ} (ha : 0 < a) (hnorm : a < ηNorm) :
    thetaPlus τ a ηNorm 0 = deltaGammaPosPos τ a ηNorm := by
  have hsub : 0 < ηNorm ^ 2 - a ^ 2 := by nlinarith
  have hy_eq : yAmp τ a ηNorm 0 = Real.sqrt (ηNorm ^ 2 - a ^ 2) := by simp [yAmp_apply]
  have hy_pos : 0 < Real.sqrt (ηNorm ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hsub
  have harctan : Real.pi / 2 - Real.arctan ((-a) / Real.sqrt (ηNorm ^ 2 - a ^ 2)) =
      Real.arctan (-(1 / a) * Real.sqrt (ηNorm ^ 2 - a ^ 2)) + Real.pi := by
    have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hy_pos)
    rw [inv_div] at hinv
    have harg : Real.sqrt (ηNorm ^ 2 - a ^ 2) / (-a) =
        -(1 / a) * Real.sqrt (ηNorm ^ 2 - a ^ 2) := by field_simp [ha.ne']
    rw [harg] at hinv
    linarith
  rw [thetaPlus_apply, zero_sub, hy_eq, deltaGammaPosPos_apply, argFunNeg_apply]
  linarith [harctan]

private theorem polar_shift_eq {τ a ηNorm x : ℝ} (hη : 0 < ηNorm)
    (h : 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    ((x - a : ℝ) : ℂ) + Complex.I * (yAmp τ a ηNorm x : ℂ) =
      ((ηNorm * Real.exp (-x * τ) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 2 - Real.arctan ((x - a) / yAmp τ a ηNorm x) : ℝ) : ℂ) *
          Complex.I) := by
  set y := yAmp τ a ηNorm x
  set r := ηNorm * Real.exp (-x * τ)
  set t := (x - a) / y
  have hy : 0 < y := yAmp_pos h
  have hr : 0 < r := mul_pos hη (Real.exp_pos _)
  have hr_sq : r ^ 2 = (x - a) ^ 2 + y ^ 2 := by
    dsimp [r]; rw [sq_mul_exp_neg, sq_sub_add_yAmp_sq h.le]
  have hsqrt : Real.sqrt (1 + t ^ 2) = r / y := by
    have hsq : 1 + t ^ 2 = (r / y) ^ 2 := by
      dsimp [t]
      conv_lhs => rw [div_pow]
      conv_rhs => rw [div_pow, hr_sq]
      field_simp [hy.ne']
      ring
    rw [hsq, Real.sqrt_sq (div_pos hr hy).le]
  exact complex_of_cos_sin hr.ne'
    (by
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsqrt]
      dsimp [t]
      field_simp [hy.ne', hr.ne'])
    (by
      rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsqrt]
      field_simp [hy.ne', hr.ne'])

private theorem isCharRoot_upper_iff_exists_int {τ a : ℝ} {η : ℂ} (hη : η ≠ 0) {x : ℝ}
    (h : 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    isCharRoot a η τ ((x : ℂ) + Complex.I * (yAmp τ a ‖η‖ x : ℂ)) ↔
      ∃ k : ℤ, thetaPlus τ a ‖η‖ x = η.arg + 2 * k * Real.pi := by
  set y := yAmp τ a ‖η‖ x
  set r := ‖η‖ * Real.exp (-x * τ)
  set φ := Real.pi / 2 - Real.arctan ((x - a) / y)
  have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hr_pos : 0 < r := mul_pos hnorm_pos (Real.exp_pos _)
  have hs_sub : (x : ℂ) + Complex.I * (y : ℂ) - (a : ℂ) =
      (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    calc
      (x : ℂ) + Complex.I * (y : ℂ) - (a : ℂ)
        = ((x - a : ℝ) : ℂ) + Complex.I * (y : ℂ) := by push_cast; ring
      _ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := polar_shift_eq hnorm_pos h
  have hrhs :
      η * Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)) * (τ : ℂ)) =
        (r : ℂ) * Complex.exp (((η.arg - τ * y : ℝ) : ℂ) * Complex.I) := by
    calc
      η * Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)) * (τ : ℂ))
        = ((‖η‖ : ℂ) * Complex.exp ((η.arg : ℂ) * Complex.I)) *
            Complex.exp (((-x * τ : ℝ) : ℂ) + ((-(τ * y) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I η]; congr 2; push_cast; ring
      _ = ((‖η‖ : ℂ) * Complex.exp ((-x * τ : ℝ) : ℂ)) *
            (Complex.exp ((η.arg : ℂ) * Complex.I) *
              Complex.exp (((-(τ * y) : ℝ) : ℂ) * Complex.I)) := by rw [Complex.exp_add]; ring
      _ = (r : ℂ) * Complex.exp (((η.arg - τ * y : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          · dsimp [r]; push_cast; rfl
          · congr 1; push_cast; ring
  rw [isCharRoot_iff, charFun_apply, sub_eq_zero, hs_sub, hrhs]
  rw [mul_right_inj' (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  have hexp_iff :
      Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp (((η.arg - τ * y : ℝ) : ℂ) * Complex.I) ↔
        Complex.exp ((thetaPlus τ a ‖η‖ x : ℂ) * Complex.I) =
          Complex.exp ((η.arg : ℂ) * Complex.I) := by
    have hθ : φ + τ * y = thetaPlus τ a ‖η‖ x := by dsimp [φ, y]; rw [thetaPlus_apply]; ring
    have hL : (φ : ℂ) * Complex.I + ((τ * y : ℝ) : ℂ) * Complex.I =
        (thetaPlus τ a ‖η‖ x : ℂ) * Complex.I := by rw [← add_mul, ← Complex.ofReal_add, hθ]
    have hR : ((η.arg - τ * y : ℝ) : ℂ) * Complex.I + ((τ * y : ℝ) : ℂ) * Complex.I =
        (η.arg : ℂ) * Complex.I := by rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel]
    have hL' : (thetaPlus τ a ‖η‖ x : ℂ) * Complex.I + ((-(τ * y) : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I := by
      rw [← add_mul, ← Complex.ofReal_add, ← hθ, add_neg_cancel_right]
    have hR' : (η.arg : ℂ) * Complex.I + ((-(τ * y) : ℝ) : ℂ) * Complex.I =
        ((η.arg - τ * y : ℝ) : ℂ) * Complex.I := by
      rw [← add_mul, ← Complex.ofReal_add, sub_eq_add_neg]
    constructor <;> intro hE
    · have h1 := congrArg (· * Complex.exp (((τ * y : ℝ) : ℂ) * Complex.I)) hE
      simp only [← Complex.exp_add] at h1; rwa [hL, hR] at h1
    · have h1 := congrArg (· * Complex.exp (((-(τ * y) : ℝ) : ℂ) * Complex.I)) hE
      simp only [← Complex.exp_add] at h1; rwa [hL', hR'] at h1
  rw [hexp_iff, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have hrw : (k : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrw] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one] at him
    linarith
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    calc
      (thetaPlus τ a ‖η‖ x : ℂ) * Complex.I
        = ((η.arg + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by rw [hk]
      _ = (η.arg : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring

/-- Polar sufficiency: equality `thetaPlus τ a ‖η‖ x = η.arg` produces a characteristic root
`x + i * yAmp τ a ‖η‖ x`. -/
theorem isCharRoot_of_thetaPlus_eq {τ a : ℝ} {η : ℂ} (hη : η ≠ 0) {x : ℝ}
    (h : 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)
    (heq : thetaPlus τ a ‖η‖ x = η.arg) :
    isCharRoot a η τ ((x : ℂ) + Complex.I * (yAmp τ a ‖η‖ x : ℂ)) :=
  (isCharRoot_upper_iff_exists_int hη h).mpr ⟨0, by rw [heq]; simp⟩

/-- Polar necessity for upper-half-plane roots (`0 < s.im`). -/
theorem thetaPlus_eq_of_isCharRoot {τ a : ℝ} {η s : ℂ} (hη : η ≠ 0) (hs_im : 0 < s.im)
    (hs_root : isCharRoot a η τ s) :
    0 < ‖η‖ ^ 2 * Real.exp (-2 * s.re * τ) - (s.re - a) ^ 2 ∧
      s.im = yAmp τ a ‖η‖ s.re ∧
      ∃ k : ℤ, thetaPlus τ a ‖η‖ s.re = η.arg + 2 * k * Real.pi := by
  have hs_eq : s - (a : ℂ) = η * Complex.exp (-s * (τ : ℂ)) := by
    rw [isCharRoot_iff, charFun_apply, sub_eq_zero] at hs_root; exact hs_root
  have hnorm_sq : (s.re - a) ^ 2 + s.im ^ 2 = ‖η‖ ^ 2 * Real.exp (-2 * s.re * τ) := by
    have hnorm : ‖s - (a : ℂ)‖ = ‖η‖ * Real.exp (-s.re * τ) := by
      rw [hs_eq, norm_mul, Complex.norm_exp]; simp [Complex.mul_re, Complex.neg_re]
    have h1 : ‖s - (a : ℂ)‖ ^ 2 = (s.re - a) ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnorm, sq_mul_exp_neg] at h1
    exact h1.symm
  have hrad : 0 < ‖η‖ ^ 2 * Real.exp (-2 * s.re * τ) - (s.re - a) ^ 2 := by
    have hdiff : ‖η‖ ^ 2 * Real.exp (-2 * s.re * τ) - (s.re - a) ^ 2 = s.im ^ 2 := by linarith
    rw [hdiff]; exact sq_pos_of_pos hs_im
  have hy_eq : s.im = yAmp τ a ‖η‖ s.re := by
    rw [yAmp_apply]
    have hdiff : ‖η‖ ^ 2 * Real.exp (-2 * s.re * τ) - (s.re - a) ^ 2 = s.im ^ 2 := by linarith
    rw [hdiff, Real.sqrt_sq hs_im.le]
  have hs_split : s = (s.re : ℂ) + Complex.I * (yAmp τ a ‖η‖ s.re : ℂ) := by
    rw [← hy_eq]; apply Complex.ext <;> simp
  rw [hs_split] at hs_root
  exact ⟨hrad, hy_eq, (isCharRoot_upper_iff_exists_int hη hrad).mp hs_root⟩

end PhaseMismatch

/-! ### 3. Level-Modulus Interval Endpoints and Limits -/

section Endpoints

/-- Existence of the right endpoint $x_R > \max(a, 0)$ where
$x_R - a = \eta_{\mathrm{norm}} e^{-x_R \tau}$, whenever
`max a 0 - a < ηNorm * exp(-max a 0 * τ)`. -/
theorem exists_rightEndpoint {τ a ηNorm : ℝ} (hτ : 0 ≤ τ) (hη : 0 < ηNorm)
    (hm : max a 0 - a < ηNorm * Real.exp (-max a 0 * τ)) :
    ∃ xR : ℝ, max a 0 < xR ∧ xR - a = ηNorm * Real.exp (-xR * τ) ∧
      (∀ x ∈ Ico (max a 0) xR, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) := by
  set m := max a 0
  let h : ℝ → ℝ := fun x ↦ x - a - ηNorm * Real.exp (-x * τ)
  have hm_neg : h m < 0 := by dsimp [h]; linarith
  set B := m + ηNorm + 1
  have hm_lt_B : m < B := by dsimp [B]; linarith
  have hB_nonneg : 0 ≤ B := le_trans (le_max_right a 0) hm_lt_B.le
  have hB_pos : 0 < h B := by
    dsimp [h, B]
    have hexp_le : Real.exp (-(m + ηNorm + 1) * τ) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hma : 0 ≤ m - a := sub_nonneg.mpr (le_max_left a 0)
    nlinarith
  have hcont : Continuous h := by dsimp [h]; fun_prop
  obtain ⟨xR, hxR_mem, hxR_eq⟩ :=
    intermediate_value_Icc hm_lt_B.le hcont.continuousOn ⟨hm_neg.le, hB_pos.le⟩
  have hxR_gt : m < xR := by
    rcases eq_or_lt_of_le hxR_mem.1 with heq | hlt
    · rw [← heq] at hxR_eq; exact absurd hxR_eq hm_neg.ne
    · exact hlt
  have hmono : StrictMono h := by
    intro x₁ x₂ hlt; dsimp [h]
    have hexp : Real.exp (-x₂ * τ) ≤ Real.exp (-x₁ * τ) := by rw [Real.exp_le_exp]; nlinarith
    nlinarith
  refine ⟨xR, hxR_gt, by dsimp [h] at hxR_eq; linarith, fun x hx ↦ ?_⟩
  have hx_lt : h x < h xR := hmono hx.2
  rw [hxR_eq] at hx_lt
  have hxm : 0 ≤ x - a := by linarith [hx.1, le_max_left a 0]
  have hx_bound : x - a < ηNorm * Real.exp (-x * τ) := by dsimp [h] at hx_lt; linarith
  have hsq : (x - a) ^ 2 < (ηNorm * Real.exp (-x * τ)) ^ 2 := sq_lt_sq' (by linarith) hx_bound
  rw [sq_mul_exp_neg] at hsq
  linarith

private theorem continuous_yAmp (τ a ηNorm : ℝ) : Continuous (yAmp τ a ηNorm) := by
  have hfn : yAmp τ a ηNorm =
      fun x ↦ Real.sqrt (ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) := by
    funext x; simp [yAmp_apply]
  rw [hfn]
  fun_prop

/-- Left limit $\lim_{x \to x_R^-} \theta_+(x) = 0$ at a right endpoint $x_R > a$. -/
theorem tendsto_thetaPlus_nhdsLT_zero {τ a ηNorm xR : ℝ} (ha : a < xR)
    (hxR : xR - a = ηNorm * Real.exp (-xR * τ))
    (hpos : ∀ᶠ x in 𝓝[<] xR, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    Tendsto (thetaPlus τ a ηNorm) (𝓝[<] xR) (𝓝 0) := by
  have hy_tend : Tendsto (yAmp τ a ηNorm) (𝓝[<] xR) (𝓝 0) := by
    have hyR : yAmp τ a ηNorm xR = 0 := by
      rw [yAmp_apply, ← sq_mul_exp_neg, ← hxR, sub_self, Real.sqrt_zero]
    rw [← hyR]
    exact ((continuous_yAmp τ a ηNorm).tendsto xR).mono_left nhdsWithin_le_nhds
  have hy_gt : Tendsto (yAmp τ a ηNorm) (𝓝[<] xR) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
      (hpos.mono fun _ hx ↦ yAmp_pos hx)
  have hinv : Tendsto (fun x ↦ (yAmp τ a ηNorm x)⁻¹) (𝓝[<] xR) atTop :=
    tendsto_inv_nhdsGT_zero.comp hy_gt
  have hnum : Tendsto (fun x : ℝ ↦ x - a) (𝓝[<] xR) (𝓝 (xR - a)) :=
    ((continuous_id.sub continuous_const).tendsto xR).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun x ↦ (x - a) / yAmp τ a ηNorm x) (𝓝[<] xR) atTop := by
    simp_rw [div_eq_mul_inv]; exact hnum.pos_mul_atTop (sub_pos.mpr ha) hinv
  have harctan : Tendsto (fun x ↦ Real.arctan ((x - a) / yAmp τ a ηNorm x))
      (𝓝[<] xR) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hquot
  have hres : Tendsto (thetaPlus τ a ηNorm) (𝓝[<] xR)
      (𝓝 (τ * 0 + Real.pi / 2 - Real.pi / 2)) := by
    have hfn : thetaPlus τ a ηNorm =
        fun x ↦ τ * yAmp τ a ηNorm x + Real.pi / 2 -
          Real.arctan ((x - a) / yAmp τ a ηNorm x) := by funext x; simp [thetaPlus_apply]
    rw [hfn]
    exact ((tendsto_const_nhds.mul hy_tend).add tendsto_const_nhds).sub harctan
  simpa using hres

/-- Existence of a left endpoint $x_L \in (0, a)$ where
$a - x_L = \eta_{\mathrm{norm}} e^{-x_L \tau}$ whenever $(a - t_0) \ge \eta_{\mathrm{norm}}
e^{-t_0 \tau}$ for some $t_0 \in (0, a)$. -/
theorem exists_leftEndpoint_of_witness {τ a ηNorm t₀ : ℝ} (_ha : 0 < a) (hη : 0 < ηNorm)
    (ht₀ : t₀ ∈ Ioo 0 a) (hg : 0 ≤ (a - t₀) - ηNorm * Real.exp (-t₀ * τ)) :
    ∃ xL ∈ Ioo 0 a, a - xL = ηNorm * Real.exp (-xL * τ) ∧
      (∀ x ∈ Ioo xL a, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ (a - x) - ηNorm * Real.exp (-x * τ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  set S : Set ℝ := {x ∈ Icc t₀ a | 0 ≤ g x}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀.2.le⟩, hg⟩
  have hS_bdd : BddAbove S := ⟨a, fun _ hx ↦ hx.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
  set xL := sSup S
  have hxL_mem : xL ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hga_neg : g a < 0 := by dsimp [g]; have := mul_pos hη (Real.exp_pos (-a * τ)); linarith
  have hxL_lt_a : xL < a := by
    rcases eq_or_lt_of_le hxL_mem.1.2 with heq | hlt
    · have := hxL_mem.2; rw [heq] at this; linarith
    · exact hlt
  have hxL_pos : 0 < xL := lt_of_lt_of_le ht₀.1 hxL_mem.1.1
  have hright_neg : ∀ x ∈ Ioo xL a, g x < 0 := by
    intro x hx; by_contra hge; push Not at hge
    have := le_csSup hS_bdd ⟨⟨hxL_mem.1.1.trans hx.1.le, hx.2.le⟩, hge⟩
    linarith [hx.1]
  have hxL_zero : g xL = 0 := by
    rcases eq_or_lt_of_le hxL_mem.2 with heq | hpos
    · exact heq.symm
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hg_cont.continuousAt.eventually (eventually_gt_nhds hpos))
      set y := min ((xL + a) / 2) (xL + δ / 2)
      have hy_gt : xL < y := lt_min (by linarith) (by linarith)
      have hy_lt : y < a := min_lt_of_left_lt (by linarith)
      have hy_dist : dist y xL < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
        have : y ≤ xL + δ / 2 := min_le_right _ _
        linarith
      have := hball hy_dist; have := hright_neg y ⟨hy_gt, hy_lt⟩; linarith
  refine ⟨xL, ⟨hxL_pos, hxL_lt_a⟩, by dsimp [g] at hxL_zero; linarith, fun x hx ↦ ?_⟩
  have hx_neg := hright_neg x hx
  have hax : 0 < a - x := sub_pos.mpr hx.2
  have hlt : a - x < ηNorm * Real.exp (-x * τ) := by dsimp [g] at hx_neg; linarith
  have hsq : (a - x) ^ 2 < (ηNorm * Real.exp (-x * τ)) ^ 2 := sq_lt_sq' (by linarith) hlt
  rw [sq_mul_exp_neg] at hsq
  have hxa : (x - a) ^ 2 = (a - x) ^ 2 := by ring
  linarith

/-- Existence of $t_0 \in (0, a)$ with $(a - t_0) \ge \eta_{\mathrm{norm}} e^{-t_0 \tau}$ when
either `0 < ηNorm < a` or `1 / τ < a ∧ ηNorm = a`. -/
theorem exists_leftWitness_of_lt_or_critical {τ a ηNorm : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (_hη : 0 < ηNorm) (hcase : ηNorm < a ∨ (1 / τ < a ∧ ηNorm = a)) :
    ∃ t₀ ∈ Ioo 0 a, 0 ≤ (a - t₀) - ηNorm * Real.exp (-t₀ * τ) := by
  let g : ℝ → ℝ := fun x ↦ (a - x) - ηNorm * Real.exp (-x * τ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  rcases hcase with hlt | ⟨hat, heq⟩
  · have hg0 : 0 < g 0 := by dsimp [g]; simp; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hg_cont.continuousAt.eventually (eventually_gt_nhds hg0))
    set t₀ := min (a / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
    have hdist : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      have : t₀ ≤ δ / 2 := min_le_right _ _
      linarith
    exact ⟨t₀, ⟨ht₀_pos, min_lt_of_left_lt (by linarith)⟩, (hball hdist).le⟩
  · subst heq
    have hd0 : HasDerivAt g (τ * ηNorm - 1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ηNorm - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub ηNorm
      have h2 : HasDerivAt (fun x : ℝ ↦ ηNorm * Real.exp (-x * τ)) (-τ * ηNorm) 0 := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -x * τ) (-τ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const τ
        simpa [mul_comm] using ((Real.hasDerivAt_exp _).comp 0 hlin).const_mul ηNorm
      have hsub := h1.sub h2
      have hval : (-1 : ℝ) - -τ * ηNorm = τ * ηNorm - 1 := by ring
      rw [hval] at hsub; exact hsub
    have hslope : 0 < τ * ηNorm - 1 := by have := (div_lt_iff₀ hτ).mp hat; linarith
    have hts_pos : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (τ * ηNorm - 1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    obtain ⟨t₀, ht₀_slope, ht₀_mem⟩ :=
      ((hts_pos.eventually (eventually_gt_nhds hslope)).and (Ioo_mem_nhdsGT ha)).exists
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    have ht₀_gt : 0 < g t₀ := by
      rw [slope_def_field, sub_zero, hg0, sub_zero, div_pos_iff] at ht₀_slope
      rcases ht₀_slope with ⟨hpos, _⟩ | ⟨_, hneg⟩
      · exact hpos
      · linarith [ht₀_mem.1]
    exact ⟨t₀, ht₀_mem, ht₀_gt.le⟩

/-- Right limit $\lim_{x \to x_L^+} \theta_+(x) = \pi$ at any left endpoint $x_L < a$ with
$a - x_L = \eta_{\mathrm{norm}} e^{-x_L \tau}$. -/
theorem tendsto_thetaPlus_nhdsGT_pi {τ a ηNorm xL : ℝ} (ha : xL < a)
    (hxL : a - xL = ηNorm * Real.exp (-xL * τ))
    (hpos : ∀ᶠ x in 𝓝[>] xL, 0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    Tendsto (thetaPlus τ a ηNorm) (𝓝[>] xL) (𝓝 Real.pi) := by
  have hy_tend : Tendsto (yAmp τ a ηNorm) (𝓝[>] xL) (𝓝 0) := by
    have hyL : yAmp τ a ηNorm xL = 0 := by
      have h1 : (xL - a) ^ 2 = (a - xL) ^ 2 := by ring
      rw [yAmp_apply, h1, ← sq_mul_exp_neg, ← hxL, sub_self, Real.sqrt_zero]
    rw [← hyL]
    exact ((continuous_yAmp τ a ηNorm).tendsto xL).mono_left nhdsWithin_le_nhds
  have hy_gt : Tendsto (yAmp τ a ηNorm) (𝓝[>] xL) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
      (hpos.mono fun _ hx ↦ yAmp_pos hx)
  have hinv : Tendsto (fun x ↦ (yAmp τ a ηNorm x)⁻¹) (𝓝[>] xL) atTop :=
    tendsto_inv_nhdsGT_zero.comp hy_gt
  have hnum : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] xL) (𝓝 (xL - a)) :=
    ((continuous_id.sub continuous_const).tendsto xL).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun x ↦ (x - a) / yAmp τ a ηNorm x) (𝓝[>] xL) atBot := by
    simp_rw [div_eq_mul_inv]; exact hnum.neg_mul_atTop (sub_neg.mpr ha) hinv
  have harctan : Tendsto (fun x ↦ Real.arctan ((x - a) / yAmp τ a ηNorm x))
      (𝓝[>] xL) (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hquot
  have hres : Tendsto (thetaPlus τ a ηNorm) (𝓝[>] xL)
      (𝓝 (τ * 0 + Real.pi / 2 - -(Real.pi / 2))) := by
    have hfn : thetaPlus τ a ηNorm =
        fun x ↦ τ * yAmp τ a ηNorm x + Real.pi / 2 -
          Real.arctan ((x - a) / yAmp τ a ηNorm x) := by funext x; simp [thetaPlus_apply]
    rw [hfn]
    exact ((tendsto_const_nhds.mul hy_tend).add tendsto_const_nhds).sub harctan
  have hpi : τ * 0 + Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  rwa [hpi] at hres

/-- For `0 < τ`, `0 < a ≤ 1 / τ`, and `a ≤ ηNorm`, the amplitude radicand is strictly positive
on `(0, a]`. -/
theorem radicand_pos_on_Ioc_zero_a {τ a ηNorm x : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (hat : a ≤ 1 / τ) (hη : a ≤ ηNorm) (hx : x ∈ Ioc 0 a) :
    0 < ηNorm ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2 := by
  have haτ : a * τ ≤ 1 := (le_div_iff₀ hτ).mp hat
  have hexp_gt : 1 - x * τ < Real.exp (-x * τ) := by
    have hne : -x * τ ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero hx.1.ne' hτ.ne')
    linarith [Real.add_one_lt_exp hne]
  have hlt : a - x < ηNorm * Real.exp (-x * τ) := by
    calc
      a - x ≤ a - a * τ * x := by nlinarith [hx.1]
      _ = a * (1 - x * τ) := by ring
      _ < a * Real.exp (-x * τ) := mul_lt_mul_of_pos_left hexp_gt ha
      _ ≤ ηNorm * Real.exp (-x * τ) := mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le
  have hax : 0 ≤ a - x := sub_nonneg.mpr hx.2
  have hsq : (a - x) ^ 2 < (ηNorm * Real.exp (-x * τ)) ^ 2 := sq_lt_sq' (by linarith) hlt
  rw [sq_mul_exp_neg] at hsq
  have hxa : (x - a) ^ 2 = (a - x) ^ 2 := by ring
  linarith

end Endpoints

end Papers.arxiv_2204_08729
