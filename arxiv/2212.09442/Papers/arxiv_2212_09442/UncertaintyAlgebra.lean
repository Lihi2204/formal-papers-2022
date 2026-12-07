module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v3), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.SchrodingerField
public import Mathlib.Algebra.Lie.Sl2

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uncertainty `sl₂(ℝ)` Algebra and Generalized Width Coordinates on `𝓢(ℝ, ℂ)`

Formalization of the first half of the uncertainty algebra in Section 5
(`QuantumUncertainty-reboot.tex:822-855`, `866-880`) of Etera R. Livine, *"Quantum Uncertainty as
an Intrinsic Clock"* (`arXiv:2212.09442v3`):

* Canonical field Poisson brackets among position, momentum, quadratic moments, and dilation
  `{expX, expP}`, `{expX2, expP2}`, `{expD, expX2}`, `{expD, expP2}` (`schrodingerPoisson_*`).
* Closed `sl₂(ℝ)` Lie algebra of quadratic expectation observables (`QuadSchwartzObs`,
  `isSl2Triple_quadSchwartzObs`).
* Generalized width coordinates `(schwartzWidthAlpha, schwartzWidthBeta)` with canonical bracket
  `{α, β} = 1` on normalized wavepackets (`schrodingerPoisson_schwartzWidthAlpha_beta`).
-/

public section

namespace Papers.arxiv_2212_09442

open MeasureTheory Filter
open scoped SchwartzMap Topology

/-! ### 1. Moment Integration-by-Parts Helpers and Uncertainty `sl₂(ℝ)` Algebra -/

private lemma su_conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma su_mul_int (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f x * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) f g).integrable

private lemma su_conj_int (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) :=
  su_mul_int (f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)) g

private lemma su_xPow_tg (n : ℕ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.HasTemperateGrowth.id'.pow n)

private noncomputable def suXPowS (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) ψ

private lemma suXPowS_apply (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    suXPowS n ψ x = ((x ^ n : ℝ) : ℂ) * ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg n) ψ x

private lemma su_xPow_normSq_int (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ x ^ n * ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ x ^ n * ‖ψ x‖ ^ 2) =
      fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * suXPowS n ψ x).re from
    funext fun x ↦ by rw [suXPowS_apply, mul_left_comm, su_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]]
  exact (su_conj_int ψ (suXPowS n ψ)).re

private lemma su_xPow_re_conj_deriv_int (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ x ^ n * (starRingEnd ℂ (f x) * deriv f x).re) := by
  have hi : Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) *
      suXPowS n (SchwartzMap.derivCLM ℂ ℂ f) x) :=
    su_conj_int f (suXPowS n (SchwartzMap.derivCLM ℂ ℂ f))
  refine hi.re.congr (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [RCLike.re_to_complex, suXPowS_apply, SchwartzMap.derivCLM_apply ℂ f x, mul_left_comm,
    Complex.re_ofReal_mul]

private lemma su_xPow_im_conj_deriv_int (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ x ^ n * (starRingEnd ℂ (f x) * deriv f x).im) := by
  have hi : Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) *
      suXPowS n (SchwartzMap.derivCLM ℂ ℂ f) x) :=
    su_conj_int f (suXPowS n (SchwartzMap.derivCLM ℂ ℂ f))
  refine hi.im.congr (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [RCLike.im_to_complex, suXPowS_apply, SchwartzMap.derivCLM_apply ℂ f x, mul_left_comm,
    Complex.im_ofReal_mul]

private lemma su_xPow_re_conj_deriv (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    2 * ∫ x : ℝ, x ^ (n + 1) * (starRingEnd ℂ (f x) * deriv f x).re =
      -((n + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ n * ‖f x‖ ^ 2 := by
  let fbar : 𝓢(ℝ, ℂ) := f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let g : 𝓢(ℝ, ℂ) := suXPowS (n + 1) f
  have hfbar (x : ℝ) : fbar x = starRingEnd ℂ (f x) := by
    simp [fbar, SchwartzMap.postcompCLM_apply]
  have hdfbar (x : ℝ) : deriv fbar x = starRingEnd ℂ (deriv f x) := by
    rw [show (⇑fbar) = ⇑Complex.conjCLE ∘ ⇑f from funext hfbar,
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv]; rfl
  have hdg (x : ℝ) : deriv g x =
      ((((n + 1 : ℕ) : ℝ) * x ^ n : ℝ) : ℂ) * f x + ((x ^ (n + 1) : ℝ) : ℂ) * deriv f x := by
    have hd : HasDerivAt (fun y : ℝ ↦ ((y ^ (n + 1) : ℝ) : ℂ) * f y)
        (((((n + 1 : ℕ) : ℝ) * x ^ n : ℝ) : ℂ) * f x + ((x ^ (n + 1) : ℝ) : ℂ) * deriv f x)
        x := by
      convert (((hasDerivAt_pow (n + 1) x).ofReal_comp).mul (f.hasDerivAt x)) using 1
      simp only [Nat.add_one_sub_one, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow]
    rw [show (⇑g) = fun y : ℝ ↦ ((y ^ (n + 1) : ℝ) : ℂ) * f y from funext (suXPowS_apply (n + 1) f),
      hd.deriv]
  have hi1 : Integrable (fun x : ℝ ↦ fbar x * deriv g x) :=
    (su_mul_int fbar (SchwartzMap.derivCLM ℂ ℂ g)).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
  have hi2 : Integrable (fun x : ℝ ↦ deriv fbar x * g x) :=
    (su_mul_int (SchwartzMap.derivCLM ℂ ℂ fbar) g).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
  have hibp := congrArg Complex.re (SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fbar g)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi1, Complex.neg_re,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi2] at hibp
  have hlhs (x : ℝ) : (fbar x * deriv g x).re =
      ((n + 1 : ℕ) : ℝ) * (x ^ n * ‖f x‖ ^ 2) +
        x ^ (n + 1) * (starRingEnd ℂ (f x) * deriv f x).re := by
    rw [hfbar, hdg, mul_add, Complex.add_re, mul_left_comm, su_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_left_comm (starRingEnd ℂ (f x)), Complex.re_ofReal_mul]; ring
  have hrhs (x : ℝ) : (deriv fbar x * g x).re =
      x ^ (n + 1) * (starRingEnd ℂ (f x) * deriv f x).re := by
    rw [hdfbar, show g x = ((x ^ (n + 1) : ℝ) : ℂ) * f x from suXPowS_apply (n + 1) f x,
      show starRingEnd ℂ (deriv f x) * (((x ^ (n + 1) : ℝ) : ℂ) * f x) =
        ((x ^ (n + 1) : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (f x) * deriv f x) by
        rw [map_mul, Complex.conj_conj]; ring,
      Complex.re_ofReal_mul, Complex.conj_re]
  simp_rw [Complex.reCLM_apply, hlhs, hrhs] at hibp
  rw [integral_add ((su_xPow_normSq_int n f).const_mul ((n + 1 : ℕ) : ℝ))
      (su_xPow_re_conj_deriv_int (n + 1) f), MeasureTheory.integral_const_mul] at hibp
  linarith

private lemma su_xPow_im_conj_deriv2 (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, x ^ (k + 1) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).im =
      -((k + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ k * (starRingEnd ℂ (ψ x) * deriv ψ x).im := by
  let f : 𝓢(ℝ, ℂ) := (suXPowS (k + 1) ψ).postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
  have hf (x : ℝ) : f x = ((x ^ (k + 1) : ℝ) : ℂ) * starRingEnd ℂ (ψ x) := by
    simp only [f, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, suXPowS_apply, map_mul, Complex.conj_ofReal]
  have hdf (x : ℝ) : deriv f x =
      ((((k + 1 : ℕ) : ℝ) * x ^ k : ℝ) : ℂ) * starRingEnd ℂ (ψ x) +
        ((x ^ (k + 1) : ℝ) : ℂ) * starRingEnd ℂ (deriv ψ x) := by
    have hd : HasDerivAt (fun y : ℝ ↦ ((y ^ (k + 1) : ℝ) : ℂ) * starRingEnd ℂ (ψ y))
        (((((k + 1 : ℕ) : ℝ) * x ^ k : ℝ) : ℂ) * starRingEnd ℂ (ψ x) +
          ((x ^ (k + 1) : ℝ) : ℂ) * starRingEnd ℂ (deriv ψ x)) x := by
      have hc : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (ψ y)) (starRingEnd ℂ (deriv ψ x)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (ψ.hasDerivAt x)
      convert (((hasDerivAt_pow (k + 1) x).ofReal_comp).mul hc) using 1
      simp only [Nat.add_one_sub_one, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow]
    rw [show (⇑f) = fun y : ℝ ↦ ((y ^ (k + 1) : ℝ) : ℂ) * starRingEnd ℂ (ψ y) from funext hf,
      hd.deriv]
  have hi1 : Integrable (fun x : ℝ ↦ f x * deriv g x) :=
    (su_mul_int f (SchwartzMap.derivCLM ℂ ℂ g)).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
  have hi2 : Integrable (fun x : ℝ ↦ deriv f x * g x) :=
    (su_mul_int (SchwartzMap.derivCLM ℂ ℂ f) g).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
  have hibp := congrArg Complex.im (SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g)
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi1, Complex.neg_im,
    ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi2] at hibp
  have hlhs (x : ℝ) : (f x * deriv g x).im =
      x ^ (k + 1) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).im := by
    rw [hf, show deriv g x = deriv (deriv ψ) x from by
        rw [show ⇑g = deriv ψ from funext (SchwartzMap.derivCLM_apply ℂ ψ)],
      mul_assoc, Complex.im_ofReal_mul]
  have hrhs (x : ℝ) : (deriv f x * g x).im =
      ((k + 1 : ℕ) : ℝ) * (x ^ k * (starRingEnd ℂ (ψ x) * deriv ψ x).im) := by
    rw [hdf, show g x = deriv ψ x from SchwartzMap.derivCLM_apply ℂ ψ x, add_mul, Complex.add_im,
      mul_assoc ((((k + 1 : ℕ) : ℝ) * x ^ k : ℝ) : ℂ), Complex.im_ofReal_mul,
      mul_assoc ((x ^ (k + 1) : ℝ) : ℂ), Complex.im_ofReal_mul, su_conj_mul_self,
      Complex.ofReal_im, mul_zero, add_zero, mul_assoc]
  simp_rw [Complex.imCLM_apply, hlhs, hrhs] at hibp
  rw [MeasureTheory.integral_const_mul] at hibp; linarith

private lemma su_hbar_im_conj_deriv_eq_expP (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * deriv ψ x).im = expP ħ ψ := by
  have hi : Integrable (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * deriv ψ x) :=
    (su_conj_int ψ (SchwartzMap.derivCLM ℂ ℂ ψ)).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ ψ x])
  have hrhs : (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv ψ x).re =
      ∫ x : ℝ, (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re := by
    rw [← MeasureTheory.integral_const_mul (-Complex.I * (ħ : ℂ)), ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hi.const_mul (-Complex.I * (ħ : ℂ)))]; rfl
  rw [expP_apply, hrhs]
  have hpt (x : ℝ) : (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re =
      ħ * (starRingEnd ℂ (ψ x) * deriv ψ x).im := by
    rw [Complex.mul_re, neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [hpt, MeasureTheory.integral_const_mul]

private lemma su_hbar_x_im_conj_deriv_eq_expD (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ħ * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im = expD ħ ψ := by
  have hi : Integrable (fun x : ℝ ↦ (x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) :=
    (su_conj_int ψ (suXPowS 1 (SchwartzMap.derivCLM ℂ ℂ ψ))).congr
      (ae_of_all _ fun x ↦ by
        dsimp only; rw [suXPowS_apply, SchwartzMap.derivCLM_apply ℂ ψ x, pow_one]; ring)
  have h1 : Integrable (fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) +
      starRingEnd ℂ (ψ x) * ψ x) :=
    (hi.const_mul (2 : ℂ)).fun_add (su_conj_int ψ ψ)
  have h2 : Integrable (fun x : ℝ ↦
      (-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x))) :=
    (h1.const_mul (-Complex.I * (ħ : ℂ) / 2)).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hrhs : ((-Complex.I * (ħ : ℂ) / 2) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)).re =
      ∫ x : ℝ, ((-Complex.I * (ħ : ℂ) / 2) *
        (starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x))).re := by
    rw [← MeasureTheory.integral_const_mul (-Complex.I * (ħ : ℂ) / 2), ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm h2]; rfl
  have hpt (x : ℝ) : ((-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) *
      (2 * (x : ℂ) * deriv ψ x + ψ x))).re =
      ħ * (x * (starRingEnd ℂ (ψ x) * deriv ψ x).im) := by
    have hid : (-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) *
        (2 * (x : ℂ) * deriv ψ x + ψ x)) =
        ((ħ * x : ℝ) : ℂ) * (-Complex.I * (starRingEnd ℂ (ψ x) * deriv ψ x)) +
          Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_add, su_conj_mul_self]; push_cast; ring
    have hI0 : (Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hid, Complex.add_re, hI0, add_zero, Complex.re_ofReal_mul]
    simp [Complex.mul_re]; ring
  rw [expD_apply, hrhs]; simp_rw [hpt, MeasureTheory.integral_const_mul]

/-- Canonical field Poisson bracket `{expX, expP ħ} = normSqIntegral ψ`. -/
theorem schrodingerPoisson_expX_expP {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX (expP ħ) ψ = normSqIntegral ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expX hħ ψ)
    (isSchrodingerHamVFAt_expP hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(Complex.I / (ħ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ) x) *
      (-SchwartzMap.derivCLM ℂ ℂ ψ) x).im =
      -(ħ⁻¹) * (x ^ 1 * (starRingEnd ℂ (ψ x) * deriv ψ x).re) := by
    change (starRingEnd ℂ (-(Complex.I / (ħ : ℂ)) * (SchwartzMap.smulLeftCLM ℂ
      (fun y : ℝ ↦ (y : ℂ)) ψ x)) * -(SchwartzMap.derivCLM ℂ ℂ ψ x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply ℂ ψ x, smul_eq_mul]
    calc _ = (((-(ħ⁻¹) * x : ℝ) : ℂ) *
            (Complex.I * (starRingEnd ℂ (ψ x) * deriv ψ x))).im := by
          congr 1; simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
          push_cast; ring
      _ = _ := by
          rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im, pow_one]; ring
  simp_rw [hpt, MeasureTheory.integral_const_mul]
  have hibp := su_xPow_re_conj_deriv 0 ψ
  simp only [pow_zero, one_mul, zero_add, Nat.cast_one] at hibp
  have hibp' : ∫ x : ℝ, x ^ 1 * (starRingEnd ℂ (ψ x) * deriv ψ x).re =
      -(1 / 2 : ℝ) * normSqIntegral ψ := by
    rw [normSqIntegral_apply]; linarith
  rw [hibp', show 2 * ħ * (-(ħ⁻¹) * (-(1 / 2 : ℝ) * normSqIntegral ψ)) =
    (ħ / ħ) * normSqIntegral ψ by ring, div_self hħ, one_mul]

/-- Canonical field Poisson bracket `{expX, expP2 ħ} = 2 * expP ħ ψ`. -/
theorem schrodingerPoisson_expX_expP2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX (expP2 ħ) ψ = 2 * expP ħ ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expX hħ ψ)
    (isSchrodingerHamVFAt_expP2 hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(Complex.I / (ħ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ) x) *
      ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ
        (SchwartzMap.derivCLM ℂ ℂ ψ)) x).im =
      -(x ^ 1 * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).im) := by
    change (starRingEnd ℂ (-(Complex.I / (ħ : ℂ)) * (SchwartzMap.smulLeftCLM ℂ
      (fun y : ℝ ↦ (y : ℂ)) ψ x)) * ((Complex.I * (ħ : ℂ)) *
        SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x,
      show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
        funext (SchwartzMap.derivCLM_apply ℂ ψ), smul_eq_mul]
    calc _ = (((-x : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x)).im := by
          congr 1; simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal,
            neg_div, neg_neg]
          calc (Complex.I / (ħ : ℂ)) * ((x : ℂ) * starRingEnd ℂ (ψ x)) *
                (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x)
              = (Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) * (x : ℂ) *
                  (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) := by ring
            _ = _ := by
                rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; push_cast; ring
      _ = _ := by rw [Complex.im_ofReal_mul, pow_one]; ring
  simp_rw [hpt, MeasureTheory.integral_neg]
  have hibp := su_xPow_im_conj_deriv2 0 ψ
  simp only [pow_zero, one_mul, zero_add, Nat.cast_one] at hibp
  rw [hibp, show -(-1 * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * deriv ψ x).im) =
      ∫ x : ℝ, (starRingEnd ℂ (ψ x) * deriv ψ x).im by ring,
    ← su_hbar_im_conj_deriv_eq_expP ħ ψ]; ring

/-- Canonical field Poisson bracket `{expX2, expP ħ} = 2 * expX ψ`. -/
theorem schrodingerPoisson_expX2_expP {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX2 (expP ħ) ψ = 2 * expX ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expX2 hħ ψ)
    (isSchrodingerHamVFAt_expP hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(Complex.I / (ħ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x) *
      (-SchwartzMap.derivCLM ℂ ℂ ψ) x).im =
      -(ħ⁻¹) * (x ^ 2 * (starRingEnd ℂ (ψ x) * deriv ψ x).re) := by
    change (starRingEnd ℂ (-(Complex.I / (ħ : ℂ)) * (SchwartzMap.smulLeftCLM ℂ
      (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ x)) * -(SchwartzMap.derivCLM ℂ ℂ ψ x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg 2), SchwartzMap.derivCLM_apply ℂ ψ x,
      smul_eq_mul]
    calc _ = (((-(ħ⁻¹) * x ^ 2 : ℝ) : ℂ) *
            (Complex.I * (starRingEnd ℂ (ψ x) * deriv ψ x))).im := by
          congr 1; simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
          push_cast; ring
      _ = _ := by rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  simp_rw [hpt, MeasureTheory.integral_const_mul]
  have hibp := su_xPow_re_conj_deriv 1 ψ
  simp only [Nat.reduceAdd, pow_one, Nat.cast_ofNat] at hibp
  have hibp' : ∫ x : ℝ, x ^ 2 * (starRingEnd ℂ (ψ x) * deriv ψ x).re = -expX ψ := by
    rw [expX_apply]; linarith
  rw [hibp', show 2 * ħ * (-(ħ⁻¹) * -expX ψ) = (ħ / ħ) * (2 * expX ψ) by ring,
    div_self hħ, one_mul]

/-- Field Poisson bracket `{expX2, expX} = 0`. -/
theorem schrodingerPoisson_expX2_expX {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX2 expX ψ = 0 := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expX2 hħ ψ)
    (isSchrodingerHamVFAt_expX hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(Complex.I / (ħ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x) *
      (-(Complex.I / (ħ : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ) x).im = 0 := by
    change (starRingEnd ℂ (-(Complex.I / (ħ : ℂ)) * (SchwartzMap.smulLeftCLM ℂ
      (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ x)) * (-(Complex.I / (ħ : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ x))).im = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg 2),
      SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul,
      smul_eq_mul]
    calc _ = (((x ^ 3 / ħ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)).im := by
          congr 1; simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal,
            neg_div, neg_neg]
          calc (Complex.I / (ħ : ℂ)) * (((x ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ x)) *
                (-(Complex.I / (ħ : ℂ)) * ((x : ℂ) * ψ x))
              = -(Complex.I * Complex.I) * ((x : ℂ) ^ 3 / (ħ : ℂ) ^ 2 *
                  (starRingEnd ℂ (ψ x) * ψ x)) := by push_cast; ring
            _ = _ := by rw [Complex.I_mul_I, su_conj_mul_self]; push_cast; ring
      _ = 0 := Complex.ofReal_im _
  simp_rw [hpt, MeasureTheory.integral_zero, mul_zero]

/-- Canonical field Poisson bracket `{expD ħ, expX} = -expX ψ`. -/
theorem schrodingerPoisson_expD_expX {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expD ħ) expX ψ = -expX ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expD hħ ψ)
    (isSchrodingerHamVFAt_expX hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) + (1 / 2 : ℝ) • ψ)) x) *
      (-(Complex.I / (ħ : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ) x).im =
      ħ⁻¹ * (x ^ 2 * (starRingEnd ℂ (ψ x) * deriv ψ x).re + (1 / 2 : ℝ) * (x * ‖ψ x‖ ^ 2)) := by
    change (starRingEnd ℂ (-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) x + ((1 / 2 : ℝ) : ℂ) * ψ x)) *
      (-(Complex.I / (ħ : ℂ)) *
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) ψ x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply ℂ ψ x, smul_eq_mul, smul_eq_mul]
    calc _ = (((ħ⁻¹ * x ^ 2 : ℝ) : ℂ) *
            (Complex.I * starRingEnd ℂ (starRingEnd ℂ (ψ x) * deriv ψ x)) +
          Complex.I * ((ħ⁻¹ * ((1 / 2 : ℝ) * (x * ‖ψ x‖ ^ 2)) : ℝ) : ℂ)).im := by
          congr 1; simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj,
            neg_mul, add_mul]
          rw [mul_comm (ψ x) (starRingEnd ℂ (deriv ψ x))]
          have h1 : starRingEnd ℂ (ψ x) * ψ x = ((‖ψ x‖ : ℂ) ^ 2) := by
            rw [su_conj_mul_self, Complex.ofReal_pow]
          push_cast; linear_combination
            ((ħ : ℂ)⁻¹ * (1 / 2 : ℂ) * (x : ℂ) * Complex.I) * h1
      _ = _ := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.mul_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
          ring
  simp_rw [hpt, MeasureTheory.integral_const_mul]
  have hexp_int : Integrable (fun x : ℝ ↦ x * ‖ψ x‖ ^ 2) :=
    (su_xPow_normSq_int 1 ψ).congr (ae_of_all _ fun x ↦ by dsimp only; rw [pow_one])
  rw [integral_add (su_xPow_re_conj_deriv_int 2 ψ) (hexp_int.const_mul (1 / 2 : ℝ)),
    MeasureTheory.integral_const_mul]
  have hibp := su_xPow_re_conj_deriv 1 ψ
  simp only [Nat.reduceAdd, pow_one, Nat.cast_ofNat] at hibp
  have hibp' : ∫ x : ℝ, x ^ 2 * (starRingEnd ℂ (ψ x) * deriv ψ x).re = -expX ψ := by
    rw [expX_apply]; linarith
  have hexp : ∫ x : ℝ, x * ‖ψ x‖ ^ 2 = expX ψ := by rw [expX_apply]
  rw [hibp', hexp, show 2 * ħ * (ħ⁻¹ * (-expX ψ + (1 / 2 : ℝ) * expX ψ)) =
    (ħ / ħ) * (-expX ψ) by ring, div_self hħ, one_mul]

/-- Canonical field Poisson bracket `{expD ħ, expP ħ} = expP ħ ψ`. -/
theorem schrodingerPoisson_expD_expP {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expD ħ) (expP ħ) ψ = expP ħ ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expD hħ ψ)
    (isSchrodingerHamVFAt_expP hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) + (1 / 2 : ℝ) • ψ)) x) *
      (-SchwartzMap.derivCLM ℂ ℂ ψ) x).im =
      (1 / 2 : ℝ) * (starRingEnd ℂ (ψ x) * deriv ψ x).im := by
    change (starRingEnd ℂ (-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) x + ((1 / 2 : ℝ) : ℂ) * ψ x)) *
      -(SchwartzMap.derivCLM ℂ ℂ ψ x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply ℂ ψ x, smul_eq_mul]
    calc _ = (((x * ‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) +
            ((1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).im := by
          congr 1; simp only [map_neg, map_add, map_mul, Complex.conj_ofReal]
          rw [neg_mul_neg, add_mul, mul_assoc, su_conj_mul_self]; push_cast; ring
      _ = _ := by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  simp_rw [hpt, MeasureTheory.integral_const_mul, ← su_hbar_im_conj_deriv_eq_expP ħ ψ]; ring

/-- Uncertainty `sl₂(ℝ)` bracket `{expX2, expP2 ħ} = 4 * expD ħ ψ`. -/
theorem schrodingerPoisson_expX2_expP2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX2 (expP2 ħ) ψ = 4 * expD ħ ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expX2 hħ ψ)
    (isSchrodingerHamVFAt_expP2 hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(Complex.I / (ħ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x) *
      ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ
        (SchwartzMap.derivCLM ℂ ℂ ψ)) x).im =
      -(x ^ 2 * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).im) := by
    change (starRingEnd ℂ (-(Complex.I / (ħ : ℂ)) * (SchwartzMap.smulLeftCLM ℂ
      (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ x)) * ((Complex.I * (ħ : ℂ)) *
        SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg 2),
      SchwartzMap.derivCLM_apply ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x,
      show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
        funext (SchwartzMap.derivCLM_apply ℂ ψ), smul_eq_mul]
    calc _ = (((-(x ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x)).im := by
          congr 1; simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal,
            neg_div, neg_neg]
          calc (Complex.I / (ħ : ℂ)) * (((x ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ x)) *
                (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x)
              = (Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) * ((x ^ 2 : ℝ) : ℂ) *
                  (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) := by ring
            _ = _ := by
                rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; push_cast; ring
      _ = _ := by rw [Complex.im_ofReal_mul]; ring
  simp_rw [hpt, MeasureTheory.integral_neg]
  have hibp := su_xPow_im_conj_deriv2 1 ψ
  simp only [Nat.reduceAdd, pow_one, Nat.cast_ofNat] at hibp
  rw [hibp, show -(-2 * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im) =
      2 * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im by ring,
    show 2 * ħ * (2 * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im) =
      4 * (ħ * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im) by ring,
    su_hbar_x_im_conj_deriv_eq_expD ħ ψ]

/-- Uncertainty `sl₂(ℝ)` bracket `{expD ħ, expX2} = -2 * expX2 ψ`. -/
theorem schrodingerPoisson_expD_expX2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expD ħ) expX2 ψ = -2 * expX2 ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expD hħ ψ)
    (isSchrodingerHamVFAt_expX2 hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) + (1 / 2 : ℝ) • ψ)) x) *
      (-(Complex.I / (ħ : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x).im =
      ħ⁻¹ * (x ^ 3 * (starRingEnd ℂ (ψ x) * deriv ψ x).re +
        (1 / 2 : ℝ) * (x ^ 2 * ‖ψ x‖ ^ 2)) := by
    change (starRingEnd ℂ (-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) x + ((1 / 2 : ℝ) : ℂ) * ψ x)) *
      (-(Complex.I / (ħ : ℂ)) *
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg 2),
      SchwartzMap.derivCLM_apply ℂ ψ x, smul_eq_mul, smul_eq_mul]
    calc _ = (((ħ⁻¹ * x ^ 3 : ℝ) : ℂ) *
            (Complex.I * starRingEnd ℂ (starRingEnd ℂ (ψ x) * deriv ψ x)) +
          Complex.I * ((ħ⁻¹ * ((1 / 2 : ℝ) * (x ^ 2 * ‖ψ x‖ ^ 2)) : ℝ) : ℂ)).im := by
          congr 1; simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj,
            neg_mul, add_mul]
          rw [mul_comm (ψ x) (starRingEnd ℂ (deriv ψ x))]
          have h1 : starRingEnd ℂ (ψ x) * ψ x = ((‖ψ x‖ : ℂ) ^ 2) := by
            rw [su_conj_mul_self, Complex.ofReal_pow]
          push_cast; linear_combination
            ((ħ : ℂ)⁻¹ * (1 / 2 : ℂ) * (x : ℂ) ^ 2 * Complex.I) * h1
      _ = _ := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.mul_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
          ring
  simp_rw [hpt, MeasureTheory.integral_const_mul,
    integral_add (su_xPow_re_conj_deriv_int 3 ψ) ((su_xPow_normSq_int 2 ψ).const_mul (1 / 2 : ℝ)),
    MeasureTheory.integral_const_mul]
  have hibp := su_xPow_re_conj_deriv 2 ψ
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at hibp
  have hibp' : ∫ x : ℝ, x ^ 3 * (starRingEnd ℂ (ψ x) * deriv ψ x).re =
      -(3 / 2 : ℝ) * expX2 ψ := by
    rw [expX2_apply]; linarith
  have hexp : ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 = expX2 ψ := by rw [expX2_apply]
  rw [hibp', hexp, show 2 * ħ * (ħ⁻¹ * (-(3 / 2 : ℝ) * expX2 ψ + (1 / 2 : ℝ) * expX2 ψ)) =
    (ħ / ħ) * (-2 * expX2 ψ) by ring, div_self hħ, one_mul]

/-- Uncertainty `sl₂(ℝ)` bracket `{expD ħ, expP2 ħ} = 2 * expP2 ħ ψ`. -/
theorem schrodingerPoisson_expD_expP2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expD ħ) (expP2 ħ) ψ = 2 * expP2 ħ ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (isSchrodingerHamVFAt_expD hħ ψ)
    (isSchrodingerHamVFAt_expP2 hħ ψ), schrodingerSymplecticForm_apply]
  have hpt (x : ℝ) : (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) + (1 / 2 : ℝ) • ψ)) x) *
      ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ
        (SchwartzMap.derivCLM ℂ ℂ ψ)) x).im =
      -ħ * (x ^ 1 * (starRingEnd ℂ (deriv ψ x) * deriv (deriv ψ) x).re +
        (1 / 2 : ℝ) * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).re) := by
    change (starRingEnd ℂ (-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ))
      (SchwartzMap.derivCLM ℂ ℂ ψ) x + ((1 / 2 : ℝ) : ℂ) * ψ x)) * ((Complex.I * (ħ : ℂ)) *
        SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)).im = _
    rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x,
      SchwartzMap.derivCLM_apply ℂ ψ x,
      show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
        funext (SchwartzMap.derivCLM_apply ℂ ψ), smul_eq_mul]
    have hI (z : ℂ) : (Complex.I * z).im = z.re := by simp [Complex.mul_im]
    calc _ = (((-ħ * x : ℝ) : ℂ) *
            (Complex.I * (starRingEnd ℂ (deriv ψ x) * deriv (deriv ψ) x)) +
          ((-ħ * (1 / 2 : ℝ) : ℝ) : ℂ) *
            (Complex.I * (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x))).im := by
          congr 1; simp only [map_neg, map_add, map_mul, Complex.conj_ofReal]
          push_cast; ring
      _ = _ := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hI, hI, pow_one]; ring
  let dψ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
  have hi1 : Integrable (fun x : ℝ ↦ x ^ 1 * (starRingEnd ℂ (deriv ψ x) * deriv (deriv ψ) x).re) :=
    (su_xPow_re_conj_deriv_int 1 dψ).congr (ae_of_all _ fun x ↦ by
      dsimp only [dψ]; rw [SchwartzMap.derivCLM_apply ℂ ψ x,
        show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
          funext (SchwartzMap.derivCLM_apply ℂ ψ)])
  have hi2 : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).re) :=
    ((su_conj_int ψ (SchwartzMap.derivCLM ℂ ℂ dψ)).congr (ae_of_all _ fun x ↦ by
      dsimp only [dψ]; rw [SchwartzMap.derivCLM_apply ℂ _ x,
        show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
          funext (SchwartzMap.derivCLM_apply ℂ ψ)])).re
  simp_rw [hpt, MeasureTheory.integral_const_mul, integral_add hi1 (hi2.const_mul (1 / 2 : ℝ)),
    MeasureTheory.integral_const_mul]
  have hibp1 := su_xPow_re_conj_deriv 0 dψ
  simp only [pow_zero, one_mul, zero_add, Nat.cast_one, dψ] at hibp1
  have hibp1_eq : (∫ x : ℝ, x ^ 1 * (starRingEnd ℂ (deriv ψ x) * deriv (deriv ψ) x).re) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2 := by
    have heqL : (fun x : ℝ ↦ x ^ 1 * (starRingEnd ℂ (deriv ψ x) * deriv (deriv ψ) x).re) =
        fun x : ℝ ↦ x ^ 1 * (starRingEnd ℂ (SchwartzMap.derivCLM ℂ ℂ ψ x) *
          deriv (SchwartzMap.derivCLM ℂ ℂ ψ) x).re := funext fun x ↦ by
      rw [SchwartzMap.derivCLM_apply ℂ ψ x, show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
        funext (SchwartzMap.derivCLM_apply ℂ ψ)]
    have heqR : (fun x : ℝ ↦ ‖SchwartzMap.derivCLM ℂ ℂ ψ x‖ ^ 2) = fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2 :=
      funext fun x ↦ by rw [SchwartzMap.derivCLM_apply ℂ ψ x]
    rw [heqL]; linarith [heqR ▸ hibp1]
  have hibp2 : (∫ x : ℝ, (starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).re) =
      -∫ x : ℝ, ‖deriv ψ x‖ ^ 2 := by
    have hc : ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv (deriv ψ) x =
        -∫ x : ℝ, starRingEnd ℂ (deriv ψ x) * deriv ψ x := by
      let ψbar : 𝓢(ℝ, ℂ) := ψ.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      have hψbar (x : ℝ) : ψbar x = starRingEnd ℂ (ψ x) := by
        simp [ψbar, SchwartzMap.postcompCLM_apply]
      have hdψbar (x : ℝ) : deriv ψbar x = starRingEnd ℂ (deriv ψ x) := by
        rw [show (⇑ψbar) = ⇑Complex.conjCLE ∘ ⇑ψ from funext hψbar,
          (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (ψ.hasDerivAt x)).deriv]; rfl
      have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul ψbar dψ
      simp_rw [hψbar, hdψbar, show deriv dψ = deriv (deriv ψ) from by
        rw [show ⇑dψ = deriv ψ from funext (SchwartzMap.derivCLM_apply ℂ ψ)],
        show ∀ x, dψ x = deriv ψ x from SchwartzMap.derivCLM_apply ℂ ψ] at h
      exact h
    have hi_lhs : Integrable (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) :=
      (su_conj_int ψ (SchwartzMap.derivCLM ℂ ℂ dψ)).congr (ae_of_all _ fun x ↦ by
        dsimp only [dψ]; rw [SchwartzMap.derivCLM_apply ℂ _ x,
          show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
            funext (SchwartzMap.derivCLM_apply ℂ ψ)])
    have hi_rhs : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv ψ x) * deriv ψ x) :=
      (su_conj_int dψ dψ).congr (ae_of_all _ fun x ↦ by
        dsimp only [dψ]; rw [SchwartzMap.derivCLM_apply ℂ ψ x])
    have hre := congrArg Complex.re hc
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_lhs, Complex.neg_re,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_rhs] at hre
    simp_rw [Complex.reCLM_apply, su_conj_mul_self, Complex.ofReal_re] at hre
    exact hre
  rw [hibp1_eq, hibp2, expP2_apply]; ring

private lemma schrodingerPoisson_quad_eval {ħ : ℝ} (hħ : ħ ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ
        (fun η ↦ a₁ * expX2 η + b₁ * expP2 ħ η + c₁ * expD ħ η)
        (fun η ↦ a₂ * expX2 η + b₂ * expP2 ħ η + c₂ * expD ħ η) ψ =
      (2 * a₁ * c₂ - 2 * c₁ * a₂) * expX2 ψ + (2 * c₁ * b₂ - 2 * b₁ * c₂) * expP2 ħ ψ +
        (4 * a₁ * b₂ - 4 * b₁ * a₂) * expD ħ ψ := by
  have hx := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp := isSchrodingerHamVFAt_expP2 hħ ψ
  have hd := isSchrodingerHamVFAt_expD hħ ψ
  have hL1 := hx.const_mul hħ a₁
  have hL2 := hp.const_mul hħ b₁
  have hL3 := hd.const_mul hħ c₁
  have hR1 := hx.const_mul hħ a₂
  have hR2 := hp.const_mul hħ b₂
  have hR3 := hd.const_mul hħ c₂
  have hR12 := hR1.add hħ hR2; have hR123 := hR12.add hħ hR3
  have hL12 := hL1.add hħ hL2
  rw [schrodingerPoisson_add_left hħ hL12 hL3 hR123,
    schrodingerPoisson_add_left hħ hL1 hL2 hR123,
    schrodingerPoisson_add_right hħ hL1 hR12 hR3,
    schrodingerPoisson_add_right hħ hL1 hR1 hR2,
    schrodingerPoisson_add_right hħ hL2 hR12 hR3,
    schrodingerPoisson_add_right hħ hL2 hR1 hR2,
    schrodingerPoisson_add_right hħ hL3 hR12 hR3,
    schrodingerPoisson_add_right hħ hL3 hR1 hR2,
    schrodingerPoisson_const_mul_left hħ a₁ hx hR1,
    schrodingerPoisson_const_mul_left hħ a₁ hx hR2,
    schrodingerPoisson_const_mul_left hħ a₁ hx hR3,
    schrodingerPoisson_const_mul_left hħ b₁ hp hR1,
    schrodingerPoisson_const_mul_left hħ b₁ hp hR2,
    schrodingerPoisson_const_mul_left hħ b₁ hp hR3,
    schrodingerPoisson_const_mul_left hħ c₁ hd hR1,
    schrodingerPoisson_const_mul_left hħ c₁ hd hR2,
    schrodingerPoisson_const_mul_left hħ c₁ hd hR3,
    schrodingerPoisson_const_mul_right hħ a₂ hx hx,
    schrodingerPoisson_const_mul_right hħ b₂ hx hp,
    schrodingerPoisson_const_mul_right hħ c₂ hx hd,
    schrodingerPoisson_const_mul_right hħ a₂ hp hx,
    schrodingerPoisson_const_mul_right hħ b₂ hp hp,
    schrodingerPoisson_const_mul_right hħ c₂ hp hd,
    schrodingerPoisson_const_mul_right hħ a₂ hd hx,
    schrodingerPoisson_const_mul_right hħ b₂ hd hp,
    schrodingerPoisson_const_mul_right hħ c₂ hd hd]
  have hPX : schrodingerPoisson ħ hħ (expP2 ħ) expX2 ψ = -4 * expD ħ ψ := by
    rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_expX2_expP2]; ring
  have hXD : schrodingerPoisson ħ hħ expX2 (expD ħ) ψ = 2 * expX2 ψ := by
    rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_expD_expX2]; ring
  have hPD : schrodingerPoisson ħ hħ (expP2 ħ) (expD ħ) ψ = -2 * expP2 ħ ψ := by
    rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_expD_expP2]; ring
  rw [schrodingerPoisson_self, schrodingerPoisson_self, schrodingerPoisson_self,
    schrodingerPoisson_expX2_expP2, hPX, hXD, hPD,
    schrodingerPoisson_expD_expX2, schrodingerPoisson_expD_expP2]; ring

/-- Quadratic expectation observables `span_ℝ {expX2, expP2 ħ, expD ħ}` on `𝓢(ℝ, ℂ)` equipped
with the field Poisson bracket `schrodingerPoisson ħ hħ`. -/
structure QuadSchwartzObs (ħ : ℝ) (hħ : ħ ≠ 0) where
  /-- Underlying Schwartz-space observable functional. -/
  toFun : 𝓢(ℝ, ℂ) → ℝ
  /-- Witness that the observable is a linear combination of `expX2`, `expP2 ħ`, and `expD ħ`. -/
  exists_coeffs : ∃ a b c : ℝ, toFun = fun ψ ↦ a * expX2 ψ + b * expP2 ħ ψ + c * expD ħ ψ

/-- `FunLike` instance viewing `QuadSchwartzObs ħ hħ` as real-valued observables on `𝓢(ℝ, ℂ)`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : FunLike (QuadSchwartzObs ħ hħ) 𝓢(ℝ, ℂ) ℝ where
  coe F := F.toFun
  coe_injective := fun F G h ↦ by cases F; cases G; simpa using h

/-- Extensionality for `QuadSchwartzObs`. -/
@[ext] theorem QuadSchwartzObs.ext {ħ : ℝ} {hħ : ħ ≠ 0} {F G : QuadSchwartzObs ħ hħ}
    (h : ∀ ψ : 𝓢(ℝ, ℂ), F ψ = G ψ) : F = G :=
  DFunLike.ext F G h

/-- Zero observable in `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : Zero (QuadSchwartzObs ħ hħ) where
  zero := ⟨0, 0, 0, 0, by ext ψ; simp⟩

/-- Addition of observables in `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : Add (QuadSchwartzObs ħ hħ) where
  add F G := ⟨F.toFun + G.toFun, let ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs
    let ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by ext ψ; simp [hF, hG]; ring⟩⟩

/-- Negation of observables in `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : Neg (QuadSchwartzObs ħ hħ) where
  neg F := ⟨-F.toFun,
    let ⟨a, b, c, hF⟩ := F.exists_coeffs; ⟨-a, -b, -c, by ext ψ; simp [hF]; ring⟩⟩

/-- Subtraction of observables in `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : Sub (QuadSchwartzObs ħ hħ) where
  sub F G := ⟨F.toFun - G.toFun, let ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs
    let ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    ⟨a₁ - a₂, b₁ - b₂, c₁ - c₂, by ext ψ; simp [hF, hG]; ring⟩⟩

/-- Real scalar multiplication on `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : SMul ℝ (QuadSchwartzObs ħ hħ) where
  smul r F := ⟨r • F.toFun,
    let ⟨a, b, c, hF⟩ := F.exists_coeffs; ⟨r * a, r * b, r * c, by ext ψ; simp [hF]; ring⟩⟩

/-- Evaluation of zero in `QuadSchwartzObs`. -/
@[simp] theorem QuadSchwartzObs.zero_apply {ħ : ℝ} {hħ : ħ ≠ 0} (ψ : 𝓢(ℝ, ℂ)) :
    (0 : QuadSchwartzObs ħ hħ) ψ = 0 := by rfl

/-- Evaluation of addition in `QuadSchwartzObs`. -/
@[simp] theorem QuadSchwartzObs.add_apply {ħ : ℝ} {hħ : ħ ≠ 0} (F G : QuadSchwartzObs ħ hħ)
    (ψ : 𝓢(ℝ, ℂ)) : (F + G) ψ = F ψ + G ψ := by rfl

/-- Evaluation of negation in `QuadSchwartzObs`. -/
@[simp] theorem QuadSchwartzObs.neg_apply {ħ : ℝ} {hħ : ħ ≠ 0} (F : QuadSchwartzObs ħ hħ)
    (ψ : 𝓢(ℝ, ℂ)) : (-F) ψ = -F ψ := by rfl

/-- Evaluation of subtraction in `QuadSchwartzObs`. -/
@[simp] theorem QuadSchwartzObs.sub_apply {ħ : ℝ} {hħ : ħ ≠ 0} (F G : QuadSchwartzObs ħ hħ)
    (ψ : 𝓢(ℝ, ℂ)) : (F - G) ψ = F ψ - G ψ := by rfl

/-- Evaluation of scalar multiplication in `QuadSchwartzObs`. -/
@[simp] theorem QuadSchwartzObs.smul_apply {ħ : ℝ} {hħ : ħ ≠ 0} (r : ℝ)
    (F : QuadSchwartzObs ħ hħ) (ψ : 𝓢(ℝ, ℂ)) : (r • F) ψ = r * F ψ := by rfl

/-- Additive commutative group structure on `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : AddCommGroup (QuadSchwartzObs ħ hħ) :=
  { add_assoc := fun _ _ _ ↦ by ext ψ; simp [add_assoc],
    zero_add := fun _ ↦ by ext ψ; simp, add_zero := fun _ ↦ by ext ψ; simp,
    nsmul := nsmulRec, zsmul := zsmulRec, neg_add_cancel := fun _ ↦ by ext ψ; simp,
    add_comm := fun _ _ ↦ by ext ψ; simp [add_comm],
    sub_eq_add_neg := fun _ _ ↦ by ext ψ; simp [sub_eq_add_neg] }

/-- Real module structure on `QuadSchwartzObs`. -/
instance {ħ : ℝ} (hħ : ħ ≠ 0) : Module ℝ (QuadSchwartzObs ħ hħ) :=
  { one_smul := fun _ ↦ by ext ψ; simp, mul_smul := fun _ _ _ ↦ by ext ψ; simp [mul_assoc],
    smul_zero := fun _ ↦ by ext ψ; simp, smul_add := fun _ _ _ ↦ by ext ψ; simp [mul_add],
    add_smul := fun _ _ _ ↦ by ext ψ; simp [add_mul], zero_smul := fun _ ↦ by ext ψ; simp }

/-- Poisson bracket instance on `QuadSchwartzObs`. -/
noncomputable instance {ħ : ℝ} (hħ : ħ ≠ 0) : Bracket (QuadSchwartzObs ħ hħ) (QuadSchwartzObs ħ hħ)
    where
  bracket F G := ⟨schrodingerPoisson ħ hħ F G, by
    obtain ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs; obtain ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    refine ⟨2 * a₁ * c₂ - 2 * c₁ * a₂, 2 * c₁ * b₂ - 2 * b₁ * c₂, 4 * a₁ * b₂ - 4 * b₁ * a₂, ?_⟩
    ext ψ; change schrodingerPoisson ħ hħ F.toFun G.toFun ψ = _
    rw [hF, hG]; exact schrodingerPoisson_quad_eval hħ a₁ b₁ c₁ a₂ b₂ c₂ ψ⟩

/-- The Lie bracket in `QuadSchwartzObs` equals `schrodingerPoisson`. -/
@[simp] theorem QuadSchwartzObs.lie_apply {ħ : ℝ} {hħ : ħ ≠ 0} (F G : QuadSchwartzObs ħ hħ)
    (ψ : 𝓢(ℝ, ℂ)) : ⁅F, G⁆ ψ = schrodingerPoisson ħ hħ F G ψ := by rfl

private lemma quadSchwartz_bracket_eq {ħ : ℝ} {hħ : ħ ≠ 0} {u v : QuadSchwartzObs ħ hħ}
    {a b c a' b' c' : ℝ}
    (hu : u.toFun = fun ψ ↦ a * expX2 ψ + b * expP2 ħ ψ + c * expD ħ ψ)
    (hv : v.toFun = fun ψ ↦ a' * expX2 ψ + b' * expP2 ħ ψ + c' * expD ħ ψ) :
    ⁅u, v⁆.toFun = fun ψ ↦ (2 * a * c' - 2 * c * a') * expX2 ψ +
      (2 * c * b' - 2 * b * c') * expP2 ħ ψ + (4 * a * b' - 4 * b * a') * expD ħ ψ := by
  ext ψ; change schrodingerPoisson ħ hħ u.toFun v.toFun ψ = _
  rw [hu, hv]; exact schrodingerPoisson_quad_eval hħ a b c a' b' c' ψ

private lemma lieRing_quadSchwartz_aux {ħ : ℝ} {hħ : ħ ≠ 0} (F G H : QuadSchwartzObs ħ hħ) :
    ⁅F + G, H⁆ = ⁅F, H⁆ + ⁅G, H⁆ ∧ ⁅F, G + H⁆ = ⁅F, G⁆ + ⁅F, H⁆ ∧
      ⁅F, ⁅G, H⁆⁆ = ⁅⁅F, G⁆, H⁆ + ⁅G, ⁅F, H⁆⁆ := by
  obtain ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs; obtain ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
  obtain ⟨a₃, b₃, c₃, hH⟩ := H.exists_coeffs
  have hFG : (F + G).toFun = fun ψ ↦ (a₁ + a₂) * expX2 ψ + (b₁ + b₂) * expP2 ħ ψ +
      (c₁ + c₂) * expD ħ ψ := by ext ψ; change F.toFun ψ + G.toFun ψ = _; rw [hF, hG]; ring
  have hGH : (G + H).toFun = fun ψ ↦ (a₂ + a₃) * expX2 ψ + (b₂ + b₃) * expP2 ħ ψ +
      (c₂ + c₃) * expD ħ ψ := by ext ψ; change G.toFun ψ + H.toFun ψ = _; rw [hG, hH]; ring
  refine ⟨?_, ?_, ?_⟩ <;> ext ψ
  · change ⁅F + G, H⁆.toFun ψ = ⁅F, H⁆.toFun ψ + ⁅G, H⁆.toFun ψ
    rw [quadSchwartz_bracket_eq hFG hH, quadSchwartz_bracket_eq hF hH,
      quadSchwartz_bracket_eq hG hH]; ring
  · change ⁅F, G + H⁆.toFun ψ = ⁅F, G⁆.toFun ψ + ⁅F, H⁆.toFun ψ
    rw [quadSchwartz_bracket_eq hF hGH, quadSchwartz_bracket_eq hF hG,
      quadSchwartz_bracket_eq hF hH]; ring
  · change ⁅F, ⁅G, H⁆⁆.toFun ψ = ⁅⁅F, G⁆, H⁆.toFun ψ + ⁅G, ⁅F, H⁆⁆.toFun ψ
    rw [quadSchwartz_bracket_eq hF (quadSchwartz_bracket_eq hG hH),
      quadSchwartz_bracket_eq (quadSchwartz_bracket_eq hF hG) hH,
      quadSchwartz_bracket_eq hG (quadSchwartz_bracket_eq hF hH)]; ring

/-- Lie ring structure on `QuadSchwartzObs`. -/
noncomputable instance {ħ : ℝ} (hħ : ħ ≠ 0) : LieRing (QuadSchwartzObs ħ hħ) where
  add_lie F G H := by exact (lieRing_quadSchwartz_aux F G H).1
  lie_add F G H := by exact (lieRing_quadSchwartz_aux F G H).2.1
  lie_self F := by ext ψ; simp [schrodingerPoisson_self]
  leibniz_lie F G H := by exact (lieRing_quadSchwartz_aux F G H).2.2

/-- Real Lie algebra structure on `QuadSchwartzObs`. -/
noncomputable instance {ħ : ℝ} (hħ : ħ ≠ 0) : LieAlgebra ℝ (QuadSchwartzObs ħ hħ) where
  lie_smul r F G := by
    obtain ⟨a₁, b₁, c₁, hF⟩ := F.exists_coeffs; obtain ⟨a₂, b₂, c₂, hG⟩ := G.exists_coeffs
    ext ψ; change ⁅F, r • G⁆.toFun ψ = r * ⁅F, G⁆.toFun ψ
    have hrG : (r • G).toFun = fun η ↦ (r * a₂) * expX2 η + (r * b₂) * expP2 ħ η +
        (r * c₂) * expD ħ η := by ext η; change r * G.toFun η = _; rw [hG]; ring
    rw [quadSchwartz_bracket_eq hF hrG, quadSchwartz_bracket_eq hF hG]; ring

/-- Quadratic `expX2` element in `QuadSchwartzObs`. -/
noncomputable def quadObsX2 {ħ : ℝ} (hħ : ħ ≠ 0) : QuadSchwartzObs ħ hħ :=
  ⟨expX2, 1, 0, 0, by ext ψ; ring⟩

/-- Quadratic `expP2` element in `QuadSchwartzObs`. -/
noncomputable def quadObsP2 {ħ : ℝ} (hħ : ħ ≠ 0) : QuadSchwartzObs ħ hħ :=
  ⟨expP2 ħ, 0, 1, 0, by ext ψ; ring⟩

/-- Quadratic `expD` element in `QuadSchwartzObs`. -/
noncomputable def quadObsD {ħ : ℝ} (hħ : ħ ≠ 0) : QuadSchwartzObs ħ hħ :=
  ⟨expD ħ, 0, 0, 1, by ext ψ; ring⟩

/-- The Schrödinger field Hamiltonian `schrodingerFieldHam ħ m ω_t` realized as an element of
the `sl₂(ℝ)` uncertainty Lie algebra `QuadSchwartzObs ħ hħ`. -/
noncomputable def schrodingerFieldHamQuad {ħ : ℝ} (hħ : ħ ≠ 0) (m ω_t : ℝ) :
    QuadSchwartzObs ħ hħ :=
  ⟨schrodingerFieldHam ħ m ω_t, (1 / 2 : ℝ) * m * ω_t ^ 2, 1 / (2 * m), 0, by
    ext ψ; rw [schrodingerFieldHam_eq_exp]; ring⟩

/-- Pointwise evaluation of `schrodingerFieldHamQuad`. -/
@[simp]
theorem schrodingerFieldHamQuad_apply {ħ : ℝ} (hħ : ħ ≠ 0) (m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerFieldHamQuad hħ m ω_t ψ = schrodingerFieldHam ħ m ω_t ψ := by
  rfl

/-- Uncertainty `sl₂(ℝ)` triple in `QuadSchwartzObs ħ hħ`:
`h = expD ħ`, `e = (1 / 2) • expP2 ħ`, `f = -(1 / 2) • expX2` satisfy `IsSl2Triple h e f`. -/
theorem isSl2Triple_quadSchwartzObs {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsSl2Triple (quadObsD hħ) ((1 / 2 : ℝ) • quadObsP2 hħ) (-(1 / 2 : ℝ) • quadObsX2 hħ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    let ψ := gaussianWavepacket ħ (gaussianNormFactor 1) 0 1 1 1 0 one_pos
    have hD : quadObsD hħ ψ = 1 := by
      change expD ħ ψ = 1; simpa [ψ] using expD_gaussianWavepacket hħ 0 1 1 one_pos 0
    have hz : quadObsD hħ ψ = 0 := by rw [h0]; rfl
    linarith
  · ext ψ; change ⁅(1 / 2 : ℝ) • quadObsP2 hħ, -(1 / 2 : ℝ) • quadObsX2 hħ⁆.toFun ψ = expD ħ ψ
    have he : ((1 / 2 : ℝ) • quadObsP2 hħ).toFun = fun η ↦ 0 * expX2 η + (1 / 2 : ℝ) * expP2 ħ η +
        0 * expD ħ η := by ext η; change (1 / 2 : ℝ) * expP2 ħ η = _; ring
    have hf : (-(1 / 2 : ℝ) • quadObsX2 hħ).toFun = fun η ↦ -(1 / 2 : ℝ) * expX2 η +
        0 * expP2 ħ η + 0 * expD ħ η := by ext η; change -(1 / 2 : ℝ) * expX2 η = _; ring
    rw [quadSchwartz_bracket_eq he hf]; ring
  · ext ψ
    change ⁅quadObsD hħ, (1 / 2 : ℝ) • quadObsP2 hħ⁆.toFun ψ =
      (2 • ((1 / 2 : ℝ) • quadObsP2 hħ)).toFun ψ
    have hd : (quadObsD hħ).toFun = fun η ↦ 0 * expX2 η + 0 * expP2 ħ η + 1 * expD ħ η := by
      ext η; change expD ħ η = _; ring
    have he : ((1 / 2 : ℝ) • quadObsP2 hħ).toFun = fun η ↦ 0 * expX2 η + (1 / 2 : ℝ) * expP2 ħ η +
        0 * expD ħ η := by ext η; change (1 / 2 : ℝ) * expP2 ħ η = _; ring
    rw [quadSchwartz_bracket_eq hd he, two_smul]
    change _ = (1 / 2 : ℝ) * expP2 ħ ψ + (1 / 2 : ℝ) * expP2 ħ ψ; ring
  · ext ψ
    change ⁅quadObsD hħ, -(1 / 2 : ℝ) • quadObsX2 hħ⁆.toFun ψ =
      (-(2 • (-(1 / 2 : ℝ) • quadObsX2 hħ))).toFun ψ
    have hd : (quadObsD hħ).toFun = fun η ↦ 0 * expX2 η + 0 * expP2 ħ η + 1 * expD ħ η := by
      ext η; change expD ħ η = _; ring
    have hf : (-(1 / 2 : ℝ) • quadObsX2 hħ).toFun = fun η ↦ -(1 / 2 : ℝ) * expX2 η +
        0 * expP2 ħ η + 0 * expD ħ η := by ext η; change -(1 / 2 : ℝ) * expX2 η = _; ring
    rw [quadSchwartz_bracket_eq hd hf, two_smul]
    change _ = -(-(1 / 2 : ℝ) * expX2 ψ + -(1 / 2 : ℝ) * expX2 ψ); ring

/-! ### 2. Generalized Width Coordinates `(α, β)` and Canonical Bracket `{α, β} = 1` -/

/-- Strict positivity of `expVarX ψ` for any normalized `ψ : 𝓢(ℝ, ℂ)`. -/
theorem expVarX_pos_of_normSqIntegral_eq_one {ψ : 𝓢(ℝ, ℂ)}
    (hnorm : normSqIntegral ψ = 1) : 0 < expVarX ψ := by
  have hunc := robertsonSchrodinger_uncertainty 1 ψ hnorm
  have hprod : 0 < expVarX ψ * expVarP 1 ψ := by
    have hħ2 : (0 : ℝ) < 1 ^ 2 / 4 := by positivity
    linarith [sq_nonneg (expD 1 ψ - expX ψ * expP 1 ψ)]
  by_contra hle; push Not at hle
  have hex : expVarX ψ ≤ 0 := hle
  have h0 : 0 ≤ expVarP 1 ψ := by
    have hheis := heisenberg_uncertainty 1 ψ hnorm
    by_contra hP; push Not at hP
    rw [Real.sqrt_eq_zero_of_nonpos hex, Real.sqrt_eq_zero_of_nonpos hP.le, mul_zero] at hheis
    norm_num at hheis
  exact hprod.not_ge (mul_nonpos_of_nonpos_of_nonneg hex h0)

/-- Strict positivity of `schwartzWidthAlpha ψ` for any normalized `ψ : 𝓢(ℝ, ℂ)`. -/
theorem schwartzWidthAlpha_pos_of_normSqIntegral_eq_one {ψ : 𝓢(ℝ, ℂ)}
    (hnorm : normSqIntegral ψ = 1) : 0 < schwartzWidthAlpha ψ := by
  rw [schwartzWidthAlpha_apply]
  exact Real.sqrt_pos.mpr (expVarX_pos_of_normSqIntegral_eq_one hnorm)

/-- On a normalized Gaussian wavepacket, `schwartzWidthAlpha` equals `α`. -/
theorem schwartzWidthAlpha_gaussianWavepacket (ħ γ q p : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    schwartzWidthAlpha (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = α := by
  rw [schwartzWidthAlpha_apply, expVarX_gaussianWavepacket, Real.sqrt_sq hα.le]

/-- On a normalized Gaussian wavepacket with `ħ ≠ 0`, `schwartzWidthBeta` equals `β`. -/
theorem schwartzWidthBeta_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    schwartzWidthBeta ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = β := by
  rw [schwartzWidthBeta_apply, expD_gaussianWavepacket hħ, expX_gaussianWavepacket,
    expP_gaussianWavepacket hħ, schwartzWidthAlpha_gaussianWavepacket]
  field_simp [hα.ne']; ring

/-- General Poisson bracket of the unnormalized width coordinates `schwartzWidthAlpha` and
`schwartzWidthBeta ħ` when `0 < expVarX ψ`: `{α, β}[ψ] = 1 + (normSqIntegral ψ - 1) * ...`. -/
theorem schrodingerPoisson_schwartzWidthAlpha_beta_unnormalized {ħ : ℝ} (hħ : ħ ≠ 0)
    {ψ : 𝓢(ℝ, ℂ)} (hvar : 0 < expVarX ψ) :
    schrodingerPoisson ħ hħ schwartzWidthAlpha (schwartzWidthBeta ħ) ψ =
      1 + (normSqIntegral ψ - 1) * (expX ψ) ^ 2 / expVarX ψ := by
  have hU_vf := (isSchrodingerHamVFAt_expX2 hħ ψ).sub hħ
    ((isSchrodingerHamVFAt_expX hħ ψ).comp_real hħ (hasDerivAt_pow 2 (expX ψ)))
  have hU_eq : (fun η ↦ expX2 η - expX η ^ 2) = expVarX := funext fun η ↦ (expVarX_apply η).symm
  rw [hU_eq] at hU_vf
  have hV_vf := (isSchrodingerHamVFAt_expD hħ ψ).sub hħ
    ((isSchrodingerHamVFAt_expX hħ ψ).mul hħ (isSchrodingerHamVFAt_expP hħ ψ))
  have hα_pos : 0 < schwartzWidthAlpha ψ := by
    rw [schwartzWidthAlpha_apply]; exact Real.sqrt_pos.mpr hvar
  have hα_vf := hU_vf.comp_real hħ (Real.hasDerivAt_sqrt hvar.ne')
  rw [show (fun η ↦ Real.sqrt (expVarX η)) = schwartzWidthAlpha from
    (funext schwartzWidthAlpha_apply).symm] at hα_vf
  have hα_inv_vf := hα_vf.comp_real hħ (hasDerivAt_inv hα_pos.ne')
  let V : 𝓢(ℝ, ℂ) → ℝ := fun η ↦ expD ħ η - expX η * expP ħ η
  have hβ_eq : (fun η ↦ V η * (schwartzWidthAlpha η)⁻¹) = schwartzWidthBeta ħ := funext fun η ↦ by
    simp only [V, schwartzWidthBeta_apply, div_eq_mul_inv]
  have hβ_split := schrodingerPoisson_mul_right hħ hα_vf hV_vf hα_inv_vf
  rw [hβ_eq, schrodingerPoisson_comp_right hħ (hasDerivAt_inv hα_pos.ne') hα_vf hα_vf,
    schrodingerPoisson_self] at hβ_split
  simp only [mul_zero, zero_add] at hβ_split
  rw [hβ_split, show schwartzWidthAlpha = fun η ↦ Real.sqrt (expVarX η) from
      funext schwartzWidthAlpha_apply,
    schrodingerPoisson_comp_left hħ (Real.hasDerivAt_sqrt hvar.ne') hU_vf hV_vf]
  have hUV : schrodingerPoisson ħ hħ expVarX V ψ =
      2 * expVarX ψ + 2 * (normSqIntegral ψ - 1) * (expX ψ) ^ 2 := by
    have hx := isSchrodingerHamVFAt_expX hħ ψ
    have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
    have hp := isSchrodingerHamVFAt_expP hħ ψ
    have hd := isSchrodingerHamVFAt_expD hħ ψ
    have hxp := hx.mul hħ hp
    have hx_sq := hx.comp_real hħ (hasDerivAt_pow 2 (expX ψ))
    rw [show expVarX = fun η ↦ expX2 η - expX η ^ 2 from funext expVarX_apply]
    rw [schrodingerPoisson_sub_left hħ hx2 hx_sq hV_vf,
      schrodingerPoisson_comp_left hħ (hasDerivAt_pow 2 (expX ψ)) hx hV_vf]
    dsimp only [V]
    rw [schrodingerPoisson_sub_right hħ hx2 hd hxp,
      schrodingerPoisson_sub_right hħ hx hd hxp,
      schrodingerPoisson_mul_right hħ hx2 hx hp,
      schrodingerPoisson_mul_right hħ hx hx hp,
      schrodingerPoisson_self, mul_zero, add_zero]
    have hXD : schrodingerPoisson ħ hħ expX2 (expD ħ) ψ = 2 * expX2 ψ := by
      rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_expD_expX2]; ring
    have hxD : schrodingerPoisson ħ hħ expX (expD ħ) ψ = expX ψ := by
      rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_expD_expX]; ring
    rw [hXD, schrodingerPoisson_expX2_expX, schrodingerPoisson_expX2_expP,
      hxD, schrodingerPoisson_expX_expP]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [hUV, ← schwartzWidthAlpha_apply]
  field_simp [hα_pos.ne', hvar.ne']
  rw [schwartzWidthAlpha_apply, Real.mul_self_sqrt hvar.le]

/-- Canonical Poisson bracket `{schwartzWidthAlpha, schwartzWidthBeta ħ} = 1` for every
normalized Schwartz wavepacket `ψ : 𝓢(ℝ, ℂ)` whenever `ħ ≠ 0`. -/
theorem schrodingerPoisson_schwartzWidthAlpha_beta {ħ : ℝ} (hħ : ħ ≠ 0) {ψ : 𝓢(ℝ, ℂ)}
    (hnorm : normSqIntegral ψ = 1) :
    schrodingerPoisson ħ hħ schwartzWidthAlpha (schwartzWidthBeta ħ) ψ = 1 := by
  rw [schrodingerPoisson_schwartzWidthAlpha_beta_unnormalized hħ
      (expVarX_pos_of_normSqIntegral_eq_one hnorm), hnorm]
  simp

end Papers.arxiv_2212_09442
