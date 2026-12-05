module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.ErrataOneSoliton
public import Papers.arxiv_2208_03199.ErrataReduced
public import Papers.arxiv_2208_03199.ErrataTwoSoliton
public import Papers.arxiv_2208_03199.TripleBounceScattering
public import Papers.arxiv_2208_03199.TwoSolitonModuli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Two-Soliton Reduced-Potential, Appendix A Discrepancies, and Joint Intended-Domain Witness

Formal standard-Lean-axiom counterexamples for Discrepancies 10–12 (,
, , and the missing `2\pi i` contour factor in Appendix A) of
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 263, 458, 487, and
506), re-exporting Discrepancies 1–9 from `ErrataReduced`, `ErrataOneSoliton`, and
`ErrataTwoSoliton`, together with the joint intended-domain non-vacuity witness across the paper.

## Main declarations

- **Section 3.4 reduced-potential integrand square discrepancy**:
  `erratum_VVred_missing_square_pointwise`, `erratum_VVred_missing_square_integral`.
- **Appendix A asymptotic phase & contour `2\pi i` discrepancies**:
  `erratum_appendixA_asymptotic_phase_G`, `erratum_appendixA_asymptotic_phase_W`,
  `erratum_appendixA_contour_two_pi_I`.
- **Joint intended-domain non-vacuity witness**:
  `arxiv_2208_03199_joint_intended_domain_witness`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 263, 458, 487,
and 506), as well as benchmark witnesses across Sections 3.1–3.7.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Private analytic helpers -/

private lemma cosh_half_pi_I_add_err (y : ℝ) :
    Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) = I * (Real.sinh y : ℂ) := by
  rw [Complex.cosh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma sinh_half_pi_I_add_err (y : ℝ) :
    Complex.sinh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) = I * (Real.cosh y : ℂ) := by
  rw [Complex.sinh_add, mul_comm I, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma abs_one_ne_arcosh_two : |(1 : ℝ)| ≠ Real.arcosh 2 := by
  rw [abs_one]
  intro h
  have hcosh := congrArg Real.cosh h
  rw [Real.cosh_arcosh (by norm_num)] at hcosh
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc_lt : Real.cosh 1 < 2 := by rw [Real.cosh_eq]; linarith
  linarith

private lemma real_cosh_ge_half_exp_abs_err (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x := by
  have hpos : 0 < Real.exp (-|x|) := Real.exp_pos _
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith

private lemma integrable_exp_neg_abs_err (a : ℝ) (ha : 0 < a) :
    Integrable fun x : ℝ ↦ Real.exp (-a * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma integrable_of_norm_le_const_exp_err {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (C a : ℝ) (ha : 0 < a)
    (hle : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) : Integrable f :=
  ((integrable_exp_neg_abs_err a ha).const_mul C).mono' hf
    (Eventually.of_forall fun x ↦ hle x)

private lemma integrable_twoSolitonPotentialIntegrand_half_pi {k : ℝ} (hk : 0 < k) :
    Integrable fun x : ℝ ↦ twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x : ℂ) := by
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hcont : Continuous fun x : ℝ ↦ twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x : ℂ) := by
    simp_rw [twoSolitonPotentialIntegrand_apply]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
    have hden := twoSolitonDenom_ne_zero_of_real (u := 1) hk.ne' hsin x
    rw [twoSolitonDenomFactor_apply] at hden
    simp only [Complex.ofReal_one] at hden ⊢
    rw [show (2 + Complex.cosh ((1 : ℂ) - ((k : ℂ) * (x : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ)))) ^ 2 *
          ((Real.cosh 1 : ℂ) -
            Complex.cosh ((k : ℂ) * (x : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ))) ^ 2 *
          (2 + Complex.cosh ((1 : ℂ) + ((k : ℂ) * (x : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ)))) ^ 2 =
        ((2 + Complex.cosh ((1 : ℂ) - ((k : ℂ) * (x : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ)))) *
          ((Real.cosh 1 : ℂ) -
            Complex.cosh ((k : ℂ) * (x : ℂ) + I * ((Real.pi / 2 : ℝ) : ℂ))) *
          (2 + Complex.cosh ((1 : ℂ) + ((k : ℂ) * (x : ℂ) +
            I * ((Real.pi / 2 : ℝ) : ℂ))))) ^ 2 by ring]
    exact pow_ne_zero 2 hden
  obtain ⟨R₀, C₀, hR₀, _, hbd⟩ := norm_twoSolitonPotentialIntegrand_strip_le 1 k (Real.pi / 2) hk
  have hcomp : IsCompact (Icc (-R₀) R₀) := isCompact_Icc
  obtain ⟨x₀, _, hx0⟩ := hcomp.exists_isMaxOn ⟨0, by linarith, by linarith⟩
    hcont.norm.continuousOn
  refine integrable_of_norm_le_const_exp_err hcont.aestronglyMeasurable
    (max C₀ (‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x₀ : ℂ)‖ * Real.exp (2 * k * R₀)))
    (2 * k) (by positivity) fun x ↦ ?_
  by_cases hx : R₀ ≤ |x|
  · have h := hbd x 0 hx
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [show (-2 : ℝ) * k * |x| = -(2 * k) * |x| by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hxI : x ∈ Icc (-R₀) R₀ := abs_le.mp (le_of_not_ge hx)
    have hmax := hx0 hxI
    have h1 : 1 ≤ Real.exp (2 * k * R₀ + -(2 * k) * |x|) :=
      Real.one_le_exp (by nlinarith [abs_le.mpr hxI])
    calc ‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x : ℂ)‖
        ≤ ‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x₀ : ℂ)‖ * 1 := by
          rw [mul_one]; exact hmax
      _ ≤ ‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x₀ : ℂ)‖ *
            Real.exp (2 * k * R₀ + -(2 * k) * |x|) := by
          gcongr
      _ = (‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x₀ : ℂ)‖ * Real.exp (2 * k * R₀)) *
            Real.exp (-(2 * k) * |x|) := by rw [Real.exp_add]; ring
      _ ≤ max C₀ (‖twoSolitonPotentialIntegrand 1 k (Real.pi / 2) (x₀ : ℂ)‖ *
              Real.exp (2 * k * R₀)) * Real.exp (-(2 * k) * |x|) := by
          gcongr; exact le_max_right _ _

/-! ### Discrepancy 10 (, `NHModuli.tex:263`: missing square in `\partial_x \phi`) -/

/-- Pointwise counterexample to the missing square on `\partial_x \phi^{(2)}` in
(`NHModuli.tex:263`): at `(k = 1, \beta = \pi/2, x = 0, u = 1)`, the printed integrand has strictly
positive imaginary part whereas `twoSolitonPotentialIntegrand 1 1 (\pi/2) 0` is purely real. -/
theorem erratum_VVred_missing_square_pointwise :
    let printedDensity :=
      (1 / 2 : ℂ) * deriv (fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1) 0 +
        bulloughDoddPotential (phiTwoSuperposPlus 1 (Real.pi / 2) 0 1)
    0 < printedDensity.im ∧
      (twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) 0).im = 0 ∧
      printedDensity ≠ twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) 0 := by
  intro printedDensity
  set C : ℝ := Real.cosh 1
  have hcw0 : Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ)) = 0 := by
    simpa using cosh_half_pi_I_add_err 0
  have hsw0 : Complex.sinh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ)) = I := by
    simpa using sinh_half_pi_I_add_err 0
  have hR0 : 1 + (3 + 6 * (C : ℂ) *
      Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ))) /
      ((C : ℂ) - Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ))) ^ 2 =
      ((1 + 3 / C ^ 2 : ℝ) : ℂ) := by
    rw [hcw0]; push_cast; ring
  have hpos : (0 : ℝ) < 1 + 3 / C ^ 2 := by positivity
  have hsl : 1 + (3 + 6 * (C : ℂ) *
      Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ))) /
      ((C : ℂ) - Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane := by
    rw [hR0, Complex.mem_slitPlane_iff]
    left; rw [Complex.ofReal_re]; exact hpos
  have hden : twoSolitonDenomFactor 1 1 (Real.pi / 2) 0 ≠ 0 :=
    twoSolitonDenom_ne_zero_of_real one_ne_zero (by simp) 0
  have hW_real : (twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) 0).im = 0 := by
    rw [twoSolitonPotentialIntegrand_apply]
    simp only [Complex.ofReal_one]
    have hcw : Complex.cosh ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
      simpa [add_comm] using hcw0
    have hsw : Complex.sinh ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      simpa [add_comm] using hsw0
    have hc1m : Complex.cosh ((1 : ℂ) - ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ))) =
        -I * (Real.sinh 1 : ℂ) := by
      rw [show (1 : ℂ) - ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ)) =
          -(I * ((Real.pi / 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ)) by push_cast; ring,
        Complex.cosh_neg, cosh_half_pi_I_add_err, Real.sinh_neg, Complex.ofReal_neg]
      ring
    have hc1p : Complex.cosh ((1 : ℂ) + ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ))) =
        I * (Real.sinh 1 : ℂ) := by
      rw [show (1 : ℂ) + ((1 : ℂ) * 0 + I * ((Real.pi / 2 : ℝ) : ℂ)) =
          I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) by push_cast; ring,
        cosh_half_pi_I_add_err]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    rw [hcw, hsw, hc1m, hc1p,
      show (2 + -I * (Real.sinh 1 : ℂ)) ^ 2 * ((C : ℂ) - 0) ^ 2 * (2 + I * (Real.sinh 1 : ℂ)) ^ 2 =
        (((4 + Real.sinh 1 ^ 2) ^ 2 * C ^ 2 : ℝ) : ℂ) by
        rw [sub_zero,
          show (2 + -I * (Real.sinh 1 : ℂ)) ^ 2 * (C : ℂ) ^ 2 * (2 + I * (Real.sinh 1 : ℂ)) ^ 2 =
            (4 - I ^ 2 * (Real.sinh 1 : ℂ) ^ 2) ^ 2 * (C : ℂ) ^ 2 by ring,
          hI2]
        push_cast; ring,
      show (18 * (1 : ℂ) ^ 2 * I ^ 2 * (1 + (C : ℂ) * ((C : ℂ) + 0)) ^ 2 +
        (27 / 2 : ℂ) * (1 + 2 * (C : ℂ) * 0) ^ 2 * (2 + ((C : ℂ) + 0) ^ 2)) =
        ((-18 * (1 + C ^ 2) ^ 2 + (27 / 2 : ℝ) * (2 + C ^ 2) : ℝ) : ℂ) by
        push_cast; rw [hI2]; ring,
      ← Complex.ofReal_div, Complex.ofReal_im]
  have hpot_real : (bulloughDoddPotential (phiTwoSuperposPlus 1 (Real.pi / 2) 0 1)).im = 0 := by
    rw [phiTwoSuperposPlus_apply, show (Real.cosh 1 : ℂ) = (C : ℂ) from rfl,
      hR0, ← Complex.ofReal_log hpos.le, bulloughDoddPotential_apply]
    simp [Complex.exp_im]
  have hdx_direct_pos :
      0 < (deriv (fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1) 0).im := by
    let wf : ℝ → ℂ := fun y ↦ I * ((Real.pi / 2 : ℝ) : ℂ) + ((y : ℝ) : ℂ)
    let Rf : ℝ → ℂ := fun y ↦ 1 + (3 + 6 * (C : ℂ) * Complex.cosh (wf y)) /
      ((C : ℂ) - Complex.cosh (wf y)) ^ 2
    have hwa : ∀ y : ℝ, HasDerivAt wf 1 y := fun y ↦ by
      simpa [wf] using ((hasDerivAt_id y).ofReal_comp).const_add (I * ((Real.pi / 2 : ℝ) : ℂ))
    have hc_d : HasDerivAt (fun y ↦ Complex.cosh (wf y)) I 0 := by
      have hc_d' := (Complex.hasDerivAt_cosh (wf 0)).comp 0 (hwa 0)
      dsimp only [Function.comp_def] at hc_d'
      refine hc_d'.congr_deriv ?_
      have hsw' : Complex.sinh (wf 0) = I := by simpa [wf] using hsw0
      rw [hsw', mul_one]
    have hden0 : (C : ℂ) - Complex.cosh (wf 0) ≠ 0 := by
      rw [show wf 0 = I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ) by simp [wf],
        hcw0, sub_zero]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne'
    have hfn : (fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1) =
        fun y ↦ Complex.log (Rf y) := by
      ext y; simp [phiTwoSuperposPlus_apply, Rf, wf, C]
    have hsl' : Rf 0 ∈ Complex.slitPlane := by simpa [Rf, wf, C] using hsl
    have hd_num : HasDerivAt (fun y ↦ 3 + 6 * (C : ℂ) * Complex.cosh (wf y))
        (6 * (C : ℂ) * I) 0 := by
      simpa [mul_assoc] using (hc_d.const_mul (6 * (C : ℂ))).const_add 3
    have hd_den : HasDerivAt (fun y ↦ ((C : ℂ) - Complex.cosh (wf y)) ^ 2)
        (-2 * (C : ℂ) * I) 0 := by
      have hsub : HasDerivAt (fun y ↦ (C : ℂ) - Complex.cosh (wf y)) (-I) 0 :=
        hc_d.const_sub (C : ℂ)
      refine (hsub.fun_pow 2).congr_deriv ?_
      rw [show Complex.cosh (wf 0) = 0 by simpa [wf] using hcw0]
      simp
    have hRf_d : HasDerivAt Rf
        (((6 * (C : ℂ) * I) * (C : ℂ) ^ 2 - 3 * (-2 * (C : ℂ) * I)) / ((C : ℂ) ^ 2) ^ 2) 0 := by
      have hd := (hd_num.fun_div hd_den (pow_ne_zero 2 hden0)).const_add 1
      refine hd.congr_deriv ?_
      rw [show Complex.cosh (wf 0) = 0 by simpa [wf] using hcw0]
      simp [sub_zero]
    have hlog := (Complex.hasDerivAt_log hsl').comp 0 hRf_d
    dsimp only [Function.comp_def] at hlog
    rw [hfn, hlog.deriv, show Rf 0 = ((1 + 3 / C ^ 2 : ℝ) : ℂ) by simpa [Rf, wf, C] using hR0]
    have hid : ((1 + 3 / C ^ 2 : ℝ) : ℂ)⁻¹ *
        (((6 * (C : ℂ) * I) * (C : ℂ) ^ 2 - 3 * (-2 * (C : ℂ) * I)) / ((C : ℂ) ^ 2) ^ 2) =
        I * ((6 * (C ^ 2 + 1) / (C * (C ^ 2 + 3)) : ℝ) : ℂ) := by
      have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne'
      have hC3 : (C : ℂ) ^ 2 + 3 ≠ 0 := by
        exact_mod_cast (by positivity : 0 < C ^ 2 + 3).ne'
      have h13 : (1 + 3 / C ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast; field_simp [hCne, hC3, h13]; ring
    rw [hid]
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul]
    have hC0 : 0 < C := Real.cosh_pos 1; positivity
  have him_pd : printedDensity.im =
      (1 / 2 : ℝ) * (deriv (fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1) 0).im := by
    dsimp [printedDensity]; rw [hpot_real, add_zero]; norm_num [mul_im]
  have him_pos : 0 < printedDensity.im := by rw [him_pd]; linarith
  exact ⟨him_pos, hW_real, fun h ↦ him_pos.ne' (by rw [h, hW_real])⟩

/-- Global integral counterexample to the missing square in  (`NHModuli.tex:263`):
at `k = 1`, `\beta = \pi/2`, `u = 1`, the real part of the printed integral equals
`twoSolitonPotentialSubleading 1`, whereas the true reduced potential equals
`twoSolitonPotentialClosed 1 1 = twoSolitonPotentialLeading 1 + twoSolitonPotentialSubleading 1`
with `twoSolitonPotentialLeading 1 < -6`. -/
theorem erratum_VVred_missing_square_integral :
    ∫ x : ℝ, ((1 / 2 : ℂ) * deriv (fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1) x +
        bulloughDoddPotential (phiTwoSuperposPlus 1 (Real.pi / 2) x 1)) ≠
      (twoSolitonPotentialClosed 1 1 : ℂ) := by
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  set C : ℝ := Real.cosh 1
  have hC1 : 1 ≤ C := Real.one_le_cosh 1
  let φ₁ : ℝ → ℂ := fun y ↦ phiTwoSuperposPlus 1 (Real.pi / 2) y 1
  let D : ℝ → ℂ := fun x ↦
    6 * I * (Real.cosh x : ℂ) * (((1 + C ^ 2 : ℝ) : ℂ) + I * ((C * Real.sinh x : ℝ) : ℂ)) /
      (((C : ℂ) - I * (Real.sinh x : ℂ)) *
        (((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) + I * ((4 * C * Real.sinh x : ℝ) : ℂ)))
  have hA_lb : ∀ x : ℝ, Real.cosh x ≤ ‖(C : ℂ) - I * (Real.sinh x : ℂ)‖ := fun x ↦ by
    rw [show (C : ℂ) - I * (Real.sinh x : ℂ) =
        (C : ℂ) + ((-Real.sinh x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_add_mul_I]
    rw [← Real.sqrt_sq (Real.cosh_pos x).le]
    refine Real.sqrt_le_sqrt ?_
    have hcs : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    rw [hcs, neg_sq]; linarith
  have hB_lb : ∀ x : ℝ, Real.cosh x ^ 2 ≤
      ‖(((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) + I * ((4 * C * Real.sinh x : ℝ) : ℂ))‖ :=
    fun x ↦ by
      rw [show I * ((4 * C * Real.sinh x : ℝ) : ℂ) = ((4 * C * Real.sinh x : ℝ) : ℂ) * I by ring,
        Complex.norm_add_mul_I, ← Real.sqrt_sq (sq_nonneg (Real.cosh x))]
      refine Real.sqrt_le_sqrt ?_
      have hcs : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
      have hC2 : 1 ≤ C ^ 2 := by nlinarith
      rw [hcs]
      have hdiff : (C ^ 2 + 3 - Real.sinh x ^ 2) ^ 2 + (4 * C * Real.sinh x) ^ 2 -
          (1 + Real.sinh x ^ 2) ^ 2 =
          ((C ^ 2 + 3) ^ 2 - 1) + (14 * C ^ 2 - 8) * Real.sinh x ^ 2 := by ring
      have hp1 : 0 ≤ (C ^ 2 + 3) ^ 2 - 1 := by nlinarith
      have hp2 : 0 ≤ (14 * C ^ 2 - 8) * Real.sinh x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  have hden_ne : ∀ x : ℝ, ((C : ℂ) - I * (Real.sinh x : ℂ)) *
      (((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) + I * ((4 * C * Real.sinh x : ℝ) : ℂ)) ≠ 0 :=
    fun x h0 ↦ by
      have hnorm : Real.cosh x ^ 3 ≤ ‖((C : ℂ) - I * (Real.sinh x : ℂ)) *
          (((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) +
            I * ((4 * C * Real.sinh x : ℝ) : ℂ))‖ := by
        rw [norm_mul, pow_succ']
        exact mul_le_mul (hA_lb x) (hB_lb x) (sq_nonneg _) (norm_nonneg _)
      rw [h0, norm_zero] at hnorm
      linarith [pow_pos (Real.cosh_pos x) 3]
  have hD_bd : ∀ x : ℝ, ‖D x‖ ≤ 12 * (1 + C ^ 2 + C) * Real.exp (-|x|) := fun x ↦ by
    have hch : 0 < Real.cosh x := Real.cosh_pos x
    have hsh_le : |Real.sinh x| ≤ Real.cosh x := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hch.le]
      exact Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq x])
    have hnum_fac : ‖((1 + C ^ 2 : ℝ) : ℂ) + I * ((C * Real.sinh x : ℝ) : ℂ)‖ ≤
        (1 + C ^ 2 + C) * Real.cosh x := by
      calc ‖((1 + C ^ 2 : ℝ) : ℂ) + I * ((C * Real.sinh x : ℝ) : ℂ)‖
          ≤ ‖((1 + C ^ 2 : ℝ) : ℂ)‖ + ‖I * ((C * Real.sinh x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = (1 + C ^ 2) + C * |Real.sinh x| := by
            rw [norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_I, one_mul,
              norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ (1 + C ^ 2) * Real.cosh x + C * Real.cosh x := by
            nlinarith [Real.one_le_cosh x]
        _ = (1 + C ^ 2 + C) * Real.cosh x := by ring
    have hnum_bd : ‖6 * I * (Real.cosh x : ℂ) *
        (((1 + C ^ 2 : ℝ) : ℂ) + I * ((C * Real.sinh x : ℝ) : ℂ))‖ ≤
        6 * (1 + C ^ 2 + C) * Real.cosh x ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hch.le]
      calc 6 * Real.cosh x * ‖((1 + C ^ 2 : ℝ) : ℂ) + I * ((C * Real.sinh x : ℝ) : ℂ)‖
          ≤ 6 * Real.cosh x * ((1 + C ^ 2 + C) * Real.cosh x) := by gcongr
        _ = 6 * (1 + C ^ 2 + C) * Real.cosh x ^ 2 := by ring
    have hden_bd : Real.cosh x * Real.cosh x ^ 2 ≤
        ‖((C : ℂ) - I * (Real.sinh x : ℂ)) *
          (((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) + I * ((4 * C * Real.sinh x : ℝ) : ℂ))‖ := by
      rw [norm_mul]
      exact mul_le_mul (hA_lb x) (hB_lb x) (sq_nonneg _) (norm_nonneg _)
    rw [show D x = _ from rfl, norm_div]
    calc _ ≤ (6 * (1 + C ^ 2 + C) * Real.cosh x ^ 2) / (Real.cosh x * Real.cosh x ^ 2) :=
          div_le_div₀ (by positivity) hnum_bd (by positivity) hden_bd
      _ = 6 * (1 + C ^ 2 + C) / Real.cosh x := by
          field_simp [hch.ne']
      _ ≤ 6 * (1 + C ^ 2 + C) / (Real.exp |x| / 2) := by
          have hexp_ge := real_cosh_ge_half_exp_abs_err x
          gcongr
      _ = 12 * (1 + C ^ 2 + C) * Real.exp (-|x|) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos |x|).ne']; ring
  have hD_cont : Continuous D := by
    simp_rw [D]; exact Continuous.div (by fun_prop) (by fun_prop) hden_ne
  have hD_int : Integrable D :=
    integrable_of_norm_le_const_exp_err hD_cont.aestronglyMeasurable
      (12 * (1 + C ^ 2 + C)) 1 one_pos fun x ↦ by simpa using hD_bd x
  have hD_sq_int : Integrable fun x : ℝ ↦ (D x) ^ 2 := by
    refine integrable_of_norm_le_const_exp_err (hD_cont.pow 2).aestronglyMeasurable
      ((12 * (1 + C ^ 2 + C)) ^ 2) 2 (by norm_num) fun x ↦ ?_
    rw [norm_pow]
    calc ‖D x‖ ^ 2 ≤ (12 * (1 + C ^ 2 + C) * Real.exp (-|x|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hD_bd x) 2
      _ = (12 * (1 + C ^ 2 + C)) ^ 2 * Real.exp (-2 * |x|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hφ₁_hasDeriv : ∀ x : ℝ,
      1 + (3 + 6 * (C : ℂ) * Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * x : ℝ) : ℂ))) /
        ((C : ℂ) - Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * x : ℝ) : ℂ))) ^ 2 ∈
        Complex.slitPlane →
      HasDerivAt φ₁ (D x) x := fun x hsl ↦ by
    let z : ℝ → ℂ := fun y ↦ I * (Real.sinh y : ℂ)
    have hz_d : HasDerivAt z (I * (Real.cosh x : ℂ)) x :=
      ((Real.hasDerivAt_sinh x).ofReal_comp).const_mul I
    let R : ℝ → ℂ := fun y ↦ 1 + (3 + 6 * (C : ℂ) * z y) / ((C : ℂ) - z y) ^ 2
    have hR_eq : ∀ y : ℝ, R y =
        1 + (3 + 6 * (C : ℂ) * Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * y : ℝ) : ℂ))) /
          ((C : ℂ) - Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * y : ℝ) : ℂ))) ^ 2 :=
      fun y ↦ by simp only [R, z, one_mul, cosh_half_pi_I_add_err]
    have hφ_eq : φ₁ = fun y ↦ Complex.log (R y) := funext fun y ↦ by
      simp only [φ₁, phiTwoSuperposPlus_apply, hR_eq, C]
    have hA : (C : ℂ) - z x ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [z, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, sub_zero, zero_re] at hre
      linarith [Real.cosh_pos 1]
    have hB : ((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) +
        I * ((4 * C * Real.sinh x : ℝ) : ℂ) ≠ 0 :=
      right_ne_zero_of_mul (hden_ne x)
    have hRx : R x = (((C ^ 2 + 3 - Real.sinh x ^ 2 : ℝ) : ℂ) +
        I * ((4 * C * Real.sinh x : ℝ) : ℂ)) / ((C : ℂ) - z x) ^ 2 := by
      dsimp only [R, z]; rw [one_add_div (pow_ne_zero 2 hA)]
      congr 1
      rw [show ((C : ℂ) - I * (Real.sinh x : ℂ)) ^ 2 + (3 + 6 * (C : ℂ) * (I * (Real.sinh x : ℂ))) =
          (C : ℂ) ^ 2 + 3 + I ^ 2 * (Real.sinh x : ℂ) ^ 2 + 4 * (C : ℂ) * I * (Real.sinh x : ℂ) by
          ring,
        Complex.I_sq]
      push_cast; simp only [← Complex.ofReal_sinh]; ring
    have hR_d : HasDerivAt R
        (((6 * (C : ℂ) * (I * (Real.cosh x : ℂ))) * ((C : ℂ) - z x) ^ 2 -
            (3 + 6 * (C : ℂ) * z x) * (2 * ((C : ℂ) - z x) * -(I * (Real.cosh x : ℂ)))) /
          (((C : ℂ) - z x) ^ 2) ^ 2) x := by
      have hnum := (hz_d.const_mul (6 * (C : ℂ))).const_add 3
      have hden := (hz_d.const_sub (C : ℂ)).fun_pow 2
      exact (hnum.fun_div hden (pow_ne_zero 2 hA)).const_add 1 |>.congr_deriv (by ring)
    have hlog := (Complex.hasDerivAt_log (hR_eq x ▸ hsl)).comp x hR_d
    dsimp only [Function.comp_def] at hlog
    refine (hφ_eq ▸ hlog).congr_deriv ?_
    rw [hRx, inv_div]; dsimp only [z] at hA; dsimp only [D, z]
    field_simp [hA, hB]
    push_cast; simp only [← Complex.ofReal_sinh]; ring
  have hae_d1 : deriv φ₁ =ᵐ[volume] D := by
    filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := 1) (k := 1) (β := Real.pi / 2)
      one_pos hsin] with x hx
    exact (hφ₁_hasDeriv x hx).deriv
  have hae_d2 : (fun x : ℝ ↦ deriv (fun y ↦ phiTwoSuperposPlus 2 (Real.pi / 2) y 1) x) =ᵐ[volume]
      fun x : ℝ ↦ 2 * D (2 * x) := by
    filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := 1) (k := 2) (β := Real.pi / 2)
      (by norm_num) hsin] with x hx
    have hsl2 : 1 + (3 + 6 * (C : ℂ) *
        Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (2 * x) : ℝ) : ℂ))) /
        ((C : ℂ) - Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (2 * x) : ℝ) : ℂ))) ^ 2 ∈
        Complex.slitPlane := by
      simpa only [one_mul, show (2 * x : ℝ) = (2 : ℝ) * x by rfl] using hx
    have hfn2 : (fun y : ℝ ↦ phiTwoSuperposPlus 2 (Real.pi / 2) y 1) = fun y : ℝ ↦ φ₁ (2 * y) :=
      funext fun y ↦ by simp only [φ₁, phiTwoSuperposPlus_apply, one_mul]
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hcomp := (hφ₁_hasDeriv (2 * x) hsl2).scomp x h2x
    dsimp only [Function.comp_def] at hcomp
    rw [hfn2, hcomp.deriv, Complex.real_smul]; norm_num
  have hf₁_int : Integrable fun x : ℝ ↦ (1 / 2 : ℂ) * deriv φ₁ x :=
    (hD_int.congr hae_d1.symm).const_mul (1 / 2 : ℂ)
  have hsq₁_int : Integrable fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv φ₁ x) ^ 2 :=
    ((hD_sq_int.congr (hae_d1.symm.mono fun x hx ↦ by dsimp only; rw [hx])).const_mul (1 / 2 : ℂ))
  have hW1_int := integrable_twoSolitonPotentialIntegrand_half_pi (k := 1) one_pos
  have hW2_int := integrable_twoSolitonPotentialIntegrand_half_pi (k := 2) (by norm_num)
  let v₁ : ℝ → ℂ := fun x ↦ bulloughDoddPotential (φ₁ x)
  have hv₁_ae : v₁ =ᵐ[volume] fun x : ℝ ↦
      twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ) -
        (1 / 2 : ℂ) * (deriv φ₁ x) ^ 2 := by
    filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := 1) (k := 1) (β := Real.pi / 2)
      one_pos hsin] with x hx
    have hpd := potentialDensity_phiTwoSuperposPlus (k := 1) (β := Real.pi / 2) (x := x) (u := 1)
      hx (twoSolitonDenom_ne_zero_of_real one_ne_zero hsin x)
    exact eq_sub_of_add_eq' hpd
  have hv₁_int : Integrable v₁ := (hW1_int.sub hsq₁_int).congr hv₁_ae.symm
  have hW1_eq : ∫ x : ℝ, twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ) =
      (1 / 2 : ℂ) * (∫ x : ℝ, (D x) ^ 2) + ∫ x : ℝ, v₁ x := by
    have hae : (fun x : ℝ ↦ twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ)) =ᵐ[volume]
        fun x : ℝ ↦ (1 / 2 : ℂ) * (D x) ^ 2 + v₁ x := by
      filter_upwards [hae_d1, hv₁_ae] with x hx1 hx2
      rw [hx2, hx1]; ring
    rw [integral_congr_ae hae, integral_add (hD_sq_int.const_mul _) hv₁_int, integral_const_mul]
  have hW2_eq : ∫ x : ℝ, twoSolitonPotentialIntegrand 1 2 (Real.pi / 2) (x : ℂ) =
      (∫ x : ℝ, (D x) ^ 2) + (1 / 2 : ℂ) * ∫ x : ℝ, v₁ x := by
    have hae : (fun x : ℝ ↦ twoSolitonPotentialIntegrand 1 2 (Real.pi / 2) (x : ℂ)) =ᵐ[volume]
        fun x : ℝ ↦ 2 * (D (2 * x)) ^ 2 + v₁ (2 * x) := by
      filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := 1) (k := 2) (β := Real.pi / 2)
        (by norm_num) hsin, hae_d2] with x hx hdx
      have hpd := potentialDensity_phiTwoSuperposPlus (k := 2) (β := Real.pi / 2) (x := x) (u := 1)
        hx (twoSolitonDenom_ne_zero_of_real (by norm_num) hsin x)
      have hphi2 : phiTwoSuperposPlus 2 (Real.pi / 2) x 1 = φ₁ (2 * x) := by
        simp only [φ₁, phiTwoSuperposPlus_apply, one_mul]
      rw [← hpd, hdx, hphi2]; dsimp [v₁]; ring
    have hcomp_D : Integrable fun x : ℝ ↦ 2 * (D (2 * x)) ^ 2 :=
      (hD_sq_int.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2
    have hcomp_v : Integrable fun x : ℝ ↦ v₁ (2 * x) :=
      hv₁_int.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    rw [integral_congr_ae hae, integral_add hcomp_D hcomp_v, integral_const_mul,
      Measure.integral_comp_mul_left (fun y ↦ (D y) ^ 2) 2,
      Measure.integral_comp_mul_left v₁ 2, Complex.real_smul, Complex.real_smul]
    norm_num; ring
  have hc1 := integral_twoSolitonPotentialIntegrand_eq_closed (u := 1) (k := 1)
    (β := Real.pi / 2) one_pos one_ne_zero abs_one_ne_arcosh_two hsin
  have hc2 := integral_twoSolitonPotentialIntegrand_eq_closed (u := 1) (k := 2)
    (β := Real.pi / 2) (by norm_num) one_ne_zero abs_one_ne_arcosh_two hsin
  have hv₁_val : ∫ x : ℝ, v₁ x = (twoSolitonPotentialSubleading 1 : ℂ) := by
    have hcomb : (3 / 2 : ℂ) * ∫ x : ℝ, v₁ x =
        (3 / 2 : ℂ) * (twoSolitonPotentialSubleading 1 : ℂ) := by
      have hL :
          2 * (∫ x : ℝ, twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ)) -
            ∫ x : ℝ, twoSolitonPotentialIntegrand 1 2 (Real.pi / 2) (x : ℂ) =
          (3 / 2 : ℂ) * ∫ x : ℝ, v₁ x := by
        linear_combination 2 * hW1_eq - hW2_eq
      rw [hc1, hc2, twoSolitonPotentialClosed_eq_leading_add_subleading 1 one_ne_zero,
        twoSolitonPotentialClosed_eq_leading_add_subleading 1 (by norm_num : (2 : ℝ) ≠ 0)] at hL
      push_cast at hL
      linear_combination -hL
    exact mul_left_cancel₀ (by norm_num : (3 / 2 : ℂ) ≠ 0) hcomb
  have hD_odd : ∀ x : ℝ, (D (-x)).re = -(D x).re := fun x ↦ by
    have hconj : D (-x) = -starRingEnd ℂ (D x) := by
      dsimp only [D]
      simp only [Real.cosh_neg, Real.sinh_neg, neg_sq, map_div₀, map_mul, map_sub, map_add,
        map_ofNat, conj_I, conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    rw [hconj, neg_re, conj_re]
  have hD_re_zero : (∫ x : ℝ, D x).re = 0 := by
    have h1 : (∫ x : ℝ, D x).re = ∫ x : ℝ, (D x).re := by
      simpa using (Complex.reCLM.integral_comp_comm hD_int).symm
    have h2 : ∫ x : ℝ, (D (-x)).re = ∫ x : ℝ, (D x).re :=
      integral_neg_eq_self (fun x : ℝ ↦ (D x).re) volume
    have h3 : ∫ x : ℝ, (D (-x)).re = -∫ x : ℝ, (D x).re := by
      simp_rw [hD_odd, integral_neg]
    linarith [h1, h2, h3]
  have hf₁_re_zero : (∫ x : ℝ, (1 / 2 : ℂ) * deriv φ₁ x).re = 0 := by
    rw [integral_congr_ae (hae_d1.mono fun x hx ↦ by rw [hx]), integral_const_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, hD_re_zero, mul_zero]
  have hre_lhs :
      (∫ x : ℝ, ((1 / 2 : ℂ) * deriv φ₁ x + bulloughDoddPotential (φ₁ x))).re =
        twoSolitonPotentialSubleading 1 := by
    rw [integral_add hf₁_int hv₁_int, add_re, hf₁_re_zero, zero_add, hv₁_val, ofReal_re]
  have hlead := (twoSolitonPotentialLeading_bounds (u := 1) one_ne_zero
    abs_one_ne_arcosh_two).2
  intro heq
  have hre := congrArg Complex.re heq
  change (∫ x : ℝ, ((1 / 2 : ℂ) * deriv φ₁ x + bulloughDoddPotential (φ₁ x))).re =
    (twoSolitonPotentialClosed 1 1 : ℂ).re at hre
  rw [hre_lhs, ofReal_re, twoSolitonPotentialClosed_eq_leading_add_subleading 1 one_ne_zero] at hre
  linarith [hlead]

/-! ### Discrepancy 11 ( and , `NHModuli.tex:458, 506`) -/

/-- Counterexample to the asymptotic phase sign `e^{-2|kx| \pm i 2\beta}` in
(`NHModuli.tex:458`): for `u = 1`, `k = 1`, `\beta = \pi/4`,
`e^{2 x} G(x) \to -144 \sinh^2 1 \cdot i` as `x \to +\infty` (matching `e^{-2|kx| \mp 2 i \beta}`),
and `e^{-2 x} G(x) \to +144 \sinh^2 1 \cdot i` as `x \to -\infty`. -/
theorem erratum_appendixA_asymptotic_phase_G :
    let β : ℝ := Real.pi / 4
    Tendsto (fun x : ℝ ↦ Complex.exp ((2 * 1 * x : ℝ) : ℂ) *
        twoSolitonMetricIntegrand 1 1 β (x : ℂ))
      atTop (nhds (-144 * (Real.sinh 1 : ℂ) ^ 2 * I)) ∧
      ¬ Tendsto (fun x : ℝ ↦ Complex.exp ((2 * 1 * x : ℝ) : ℂ) *
          twoSolitonMetricIntegrand 1 1 β (x : ℂ))
        atTop (nhds (144 * (Real.sinh 1 : ℂ) ^ 2 * Complex.exp (2 * I * (β : ℂ)))) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp ((-2 * 1 * x : ℝ) : ℂ) *
          twoSolitonMetricIntegrand 1 1 β (x : ℂ))
        atBot (nhds (144 * (Real.sinh 1 : ℂ) ^ 2 * I)) ∧
      ¬ Tendsto (fun x : ℝ ↦ Complex.exp ((-2 * 1 * x : ℝ) : ℂ) *
          twoSolitonMetricIntegrand 1 1 β (x : ℂ))
        atBot (nhds (144 * (Real.sinh 1 : ℂ) ^ 2 * Complex.exp (-2 * I * (β : ℂ)))) := by
  intro β
  have hpi2p : Complex.exp (2 * I * (β : ℂ)) = I := by
    rw [show 2 * I * (β : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by
        dsimp [β]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hpi2n : Complex.exp (-2 * I * (β : ℂ)) = -I := by
    rw [show -2 * I * (β : ℂ) = -(2 * I * (β : ℂ)) by ring, Complex.exp_neg, hpi2p, inv_I]
  have htop := tendsto_exp_mul_twoSolitonMetricIntegrand_atTop 1 1 β one_pos
  have hbot := tendsto_exp_mul_twoSolitonMetricIntegrand_atBot 1 1 β one_pos
  rw [hpi2n] at htop
  rw [hpi2p] at hbot
  have htop' : Tendsto (fun x : ℝ ↦ Complex.exp ((2 * 1 * x : ℝ) : ℂ) *
      twoSolitonMetricIntegrand 1 1 β (x : ℂ))
      atTop (nhds (-144 * (Real.sinh 1 : ℂ) ^ 2 * I)) := by
    simpa [mul_assoc, mul_neg] using htop
  have hbot' : Tendsto (fun x : ℝ ↦ Complex.exp ((-2 * 1 * x : ℝ) : ℂ) *
      twoSolitonMetricIntegrand 1 1 β (x : ℂ))
      atBot (nhds (144 * (Real.sinh 1 : ℂ) ^ 2 * I)) := by
    simpa [mul_assoc] using hbot
  refine ⟨htop', fun hbad ↦ ?_, hbot', fun hbad ↦ ?_⟩
  · have heq := tendsto_nhds_unique htop' hbad
    rw [hpi2p, ← Complex.ofReal_pow,
      show (-144 : ℂ) * (Real.sinh 1 ^ 2 : ℝ) * I =
        ((-144 * Real.sinh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      show (144 : ℂ) * (Real.sinh 1 ^ 2 : ℝ) * I =
        ((144 * Real.sinh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring] at heq
    have him := congrArg Complex.im heq
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    have hs2 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_eq_zero.not.mpr one_ne_zero)
    linarith
  · have heq := tendsto_nhds_unique hbot' hbad
    rw [hpi2n, ← Complex.ofReal_pow,
      show (144 : ℂ) * (Real.sinh 1 ^ 2 : ℝ) * I =
        ((144 * Real.sinh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      show (144 : ℂ) * (Real.sinh 1 ^ 2 : ℝ) * -I =
        ((-144 * Real.sinh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring] at heq
    have him := congrArg Complex.im heq
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    have hs2 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_eq_zero.not.mpr one_ne_zero)
    linarith

/-- Counterexample to the asymptotic phase sign `e^{-2|kx| \pm i 2\beta}` in
(`NHModuli.tex:506`): for `u = 1`, `k = 1`, `\beta = \pi/4`,
`e^{2 x} W(x) \to -288 \cosh^2 1 \cdot i` as `x \to +\infty` (matching `e^{-2|kx| \mp 2 i \beta}`),
and `e^{-2 x} W(x) \to +288 \cosh^2 1 \cdot i` as `x \to -\infty`. -/
theorem erratum_appendixA_asymptotic_phase_W :
    let β : ℝ := Real.pi / 4
    Tendsto (fun x : ℝ ↦ Complex.exp ((2 * 1 * x : ℝ) : ℂ) *
        twoSolitonPotentialIntegrand 1 1 β (x : ℂ))
      atTop (nhds (-288 * (Real.cosh 1 : ℂ) ^ 2 * I)) ∧
      ¬ Tendsto (fun x : ℝ ↦ Complex.exp ((2 * 1 * x : ℝ) : ℂ) *
          twoSolitonPotentialIntegrand 1 1 β (x : ℂ))
        atTop (nhds (72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 : ℂ) ^ 2 *
          Complex.exp (2 * I * (β : ℂ)))) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp ((-2 * 1 * x : ℝ) : ℂ) *
          twoSolitonPotentialIntegrand 1 1 β (x : ℂ))
        atBot (nhds (288 * (Real.cosh 1 : ℂ) ^ 2 * I)) ∧
      ¬ Tendsto (fun x : ℝ ↦ Complex.exp ((-2 * 1 * x : ℝ) : ℂ) *
          twoSolitonPotentialIntegrand 1 1 β (x : ℂ))
        atBot (nhds (72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 : ℂ) ^ 2 *
          Complex.exp (-2 * I * (β : ℂ)))) := by
  intro β
  have hpi2p : Complex.exp (2 * I * (β : ℂ)) = I := by
    rw [show 2 * I * (β : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by
        dsimp [β]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hpi2n : Complex.exp (-2 * I * (β : ℂ)) = -I := by
    rw [show -2 * I * (β : ℂ) = -(2 * I * (β : ℂ)) by ring, Complex.exp_neg, hpi2p, inv_I]
  have htop := tendsto_exp_mul_twoSolitonPotentialIntegrand_atTop 1 1 β one_pos
  have hbot := tendsto_exp_mul_twoSolitonPotentialIntegrand_atBot 1 1 β one_pos
  rw [Complex.ofReal_one] at htop hbot
  rw [hpi2n, show 72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 : ℂ) ^ 2 * (-I) =
    -288 * (Real.cosh 1 : ℂ) ^ 2 * I by ring] at htop
  rw [hpi2p, show 72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 : ℂ) ^ 2 * I =
    288 * (Real.cosh 1 : ℂ) ^ 2 * I by ring] at hbot
  have hch2 : 0 < Real.cosh 1 ^ 2 := sq_pos_of_ne_zero (Real.cosh_pos 1).ne'
  refine ⟨htop, fun hbad ↦ ?_, hbot, fun hbad ↦ ?_⟩
  · have heq := tendsto_nhds_unique htop hbad
    rw [hpi2p, ← Complex.ofReal_pow,
      show (-288 : ℂ) * (Real.cosh 1 ^ 2 : ℝ) * I =
        ((-288 * Real.cosh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      show 72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 ^ 2 : ℝ) * I =
        ((288 * Real.cosh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring] at heq
    have him := congrArg Complex.im heq
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    linarith
  · have heq := tendsto_nhds_unique hbot hbad
    rw [hpi2n, ← Complex.ofReal_pow,
      show (288 : ℂ) * (Real.cosh 1 ^ 2 : ℝ) * I =
        ((288 * Real.cosh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      show 72 * ((1 : ℂ) ^ 2 + 3) * (Real.cosh 1 ^ 2 : ℝ) * -I =
        ((-288 * Real.cosh 1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring] at heq
    have him := congrArg Complex.im heq
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    linarith

/-! ### Discrepancy 12 (`NHModuli.tex:487`: missing `2\pi i` factor in Appendix A) -/

/-- Counterexample to `2\pi i \sum \mathrm{Res}\,\tilde{G} = -\frac{1}{k}\int G` in Appendix A
(`NHModuli.tex:487`): at `u = 1`, `k = 1`, `\beta = \pi/2`, the residue sum equals
`-g(1, 1) > 0` (`-(1/k)\int G`), so multiplying by `2\pi i` produces a nonzero purely imaginary
quantity `-2\pi i \, g(1, 1)` (`\mathrm{im} > 0`) that differs from `-\frac{1}{k}\int G`
(and analogously for `W`). -/
theorem erratum_appendixA_contour_two_pi_I :
    let S_G := ∑ j : Fin 6,
      TauCeti.Contour.residue (fun z ↦ z * twoSolitonMetricIntegrand 1 1 (Real.pi / 2) z)
        (twoSolitonStripPole 1 1 (Real.pi / 2) j 0)
    let S_W := ∑ j : Fin 6,
      TauCeti.Contour.residue (fun z ↦ z * twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) z)
        (twoSolitonStripPole 1 1 (Real.pi / 2) j 0)
    S_G = -(twoSolitonMetricClosed 1 1 : ℂ) ∧
      (2 * (Real.pi : ℂ) * I) * S_G =
        -(2 * (Real.pi : ℂ) * I / (1 : ℂ)) *
          ∫ x : ℝ, twoSolitonMetricIntegrand 1 1 (Real.pi / 2) (x : ℂ) ∧
      (2 * (Real.pi : ℂ) * I) * S_G ≠
        -(1 / (1 : ℂ)) * ∫ x : ℝ, twoSolitonMetricIntegrand 1 1 (Real.pi / 2) (x : ℂ) ∧
      (2 * (Real.pi : ℂ) * I) * S_W ≠
        -(1 / (1 : ℂ)) * ∫ x : ℝ, twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ) := by
  intro S_G S_W
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hSG : S_G = -(twoSolitonMetricClosed 1 1 : ℂ) := by
    have h := neg_mul_sum_residue_twoSolitonMetricIntegrand (u := 1) (k := 1) one_ne_zero
      one_ne_zero abs_one_ne_arcosh_two (Real.pi / 2)
    simpa [S_G] using congrArg Neg.neg h
  have hSW : S_W = -(twoSolitonPotentialClosed 1 1 : ℂ) := by
    have h := neg_mul_sum_residue_twoSolitonPotentialIntegrand (u := 1) (k := 1) one_ne_zero
      one_ne_zero abs_one_ne_arcosh_two (Real.pi / 2)
    simpa [S_W] using congrArg Neg.neg h
  have hIG : ∫ x : ℝ, twoSolitonMetricIntegrand 1 1 (Real.pi / 2) (x : ℂ) =
      (twoSolitonMetricClosed 1 1 : ℂ) :=
    integral_twoSolitonMetricIntegrand_eq_closed one_pos one_ne_zero abs_one_ne_arcosh_two hsin
  have hIW : ∫ x : ℝ, twoSolitonPotentialIntegrand 1 1 (Real.pi / 2) (x : ℂ) =
      (twoSolitonPotentialClosed 1 1 : ℂ) :=
    integral_twoSolitonPotentialIntegrand_eq_closed one_pos one_ne_zero abs_one_ne_arcosh_two hsin
  have hg_lt := twoSolitonMetricClosed_lt_zero (u := 1) (k := 1) one_pos one_ne_zero
    abs_one_ne_arcosh_two
  have hW_lt := twoSolitonPotentialClosed_lt_zero (u := 1) (k := 1) one_pos one_ne_zero
    abs_one_ne_arcosh_two
  refine ⟨hSG, ?_, ?_, ?_⟩
  · rw [hSG, hIG]; ring
  · rw [hSG, hIG]
    intro h
    rw [show 2 * (Real.pi : ℂ) * I * -(twoSolitonMetricClosed 1 1 : ℂ) =
        ((-(2 * Real.pi * twoSolitonMetricClosed 1 1) : ℝ) : ℂ) * I by push_cast; ring,
      show -(1 / (1 : ℂ)) * (twoSolitonMetricClosed 1 1 : ℂ) =
        ((-twoSolitonMetricClosed 1 1 : ℝ) : ℂ) by push_cast; ring] at h
    have him := congrArg Complex.im h
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    nlinarith [Real.pi_pos, hg_lt]
  · rw [hSW, hIW]
    intro h
    rw [show 2 * (Real.pi : ℂ) * I * -(twoSolitonPotentialClosed 1 1 : ℂ) =
        ((-(2 * Real.pi * twoSolitonPotentialClosed 1 1) : ℝ) : ℂ) * I by push_cast; ring,
      show -(1 / (1 : ℂ)) * (twoSolitonPotentialClosed 1 1 : ℂ) =
        ((-twoSolitonPotentialClosed 1 1 : ℝ) : ℂ) by push_cast; ring] at h
    have him := congrArg Complex.im h
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at him
    nlinarith [Real.pi_pos, hW_lt]

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-vacuity intended-domain witness combining non-degenerate benchmark instances across
all major theorems of `arXiv:2208.03199v1`: Type-I moduli, energies, expectations & reduced EL,
Type-II non-resonant 2D complex-moduli metric & degeneracy, two-soliton closed-form contour
moduli metric & potential, strict negativity & scattering/binding crossover, Hirota exact
two-soliton specialization & initial regime, dark double-peakon triple-bounce vs smeared regimes,
and asymptotic time-delay / spatial displacement extraction. -/
theorem arxiv_2208_03199_joint_intended_domain_witness :
    let b₀ : ℝ := Real.pi / 2
    let k : ℝ := 2
    let β_r : ℝ := 1
    let ab : Fin 2 → ℝ := ![0, 1]
    (moduliMetric1D (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) 0 =
        -((2 * √3 : ℝ) : ℂ) ∧
      reducedPotential1D bulloughDoddPotential
          (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) 0 = -((6 * √3 : ℝ) : ℂ) ∧
      fieldEnergy bulloughDoddPotential (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) 0 = -12 ∧
      oneSolitonComplex2DMetric.det = 0 ∧
      TauCeti.eulerLagrange1D (reducedLagrangian1D (fun _ ↦ -2 * √3) (fun _ ↦ -6 * √3))
        (fun s ↦ √(k ^ 2 - 3) * s + β_r) 0 = 0) ∧
    (moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ab = complexModuliMetricMinus ∧
      complexModuliMetricMinus.det = 0) ∧
    (moduliMetric1D (phiTwoSuperposPlus 1 b₀) 1 = (twoSolitonMetricClosed 1 1 : ℂ) ∧
      reducedPotential1D bulloughDoddPotential (phiTwoSuperposPlus 1 b₀) 1 =
        (twoSolitonPotentialClosed 1 1 : ℂ) ∧
      twoSolitonMetricClosed 1 1 < 0 ∧
      twoSolitonPotentialClosed 1 1 < 0 ∧
      (-6 * 1 - 18 / 1 : ℝ) < -12 * 1 + (-12 + √3 * Real.arcosh 2) / 1 ∧
      (-12 * (7 / 5 : ℝ) + (-12 + √3 * Real.arcosh 2) / (7 / 5)) <
        -6 * (7 / 5 : ℝ) - 18 / (7 / 5)) ∧
    (phiTwoExact ((√3 / 3 : ℝ) : ℂ) ((3 / √3 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) 0 0 =
        phiTwoDegenerate 3 1 0 0 ∧
      exactModulus 3 0 = Real.arcosh (paramP 3) ∧
      deriv (exactModulus 3) 0 = 0) ∧
    (tripleBounceModulusMinus (1 / 2) 1 (tripleBounceTurningTime (1 / 2)) <
        tripleBounceModulusMinus (1 / 2) 1 0 ∧
      tripleBounceModulusMinus (3 / 2) 1 0 < tripleBounceModulusMinus (3 / 2) 1 1) ∧
    ((√(waveNumberFromKappa 3 ^ 2 - 3) / waveNumberFromKappa 3) * timeDelay 3 1 =
        spatialDisplacement 3 1 ∧
      Tendsto (fun t : ℝ ↦
          (2 / waveNumberFromKappa 3) * exactModulus 3 t -
            (onePeakonModulusPlus (waveNumberFromKappa 3) t -
              onePeakonModulusMinus (waveNumberFromKappa 3) t))
        atTop (𝓝 (spatialDisplacement 3 1))) := by
  intro b₀ k β_r ab
  have h1 := oneSolitonModuli_benchmark_witness
  have hsin : Real.sin b₀ ≠ 0 := by simp [b₀]
  have h3_lo : √3 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3_hi : (3 : ℝ) ≤ 7 / 2 := by norm_num
  have hP3 : 1 < paramP 3 :=
    one_lt_paramP_of_sqrt_three_lt_abs (by rw [abs_of_pos (by norm_num)]; exact h3_lo)
  have hden3 : paramP 3 * Real.cosh ((3 / (2 * 3) - 3 / 2) * 0) -
      Real.cosh ((3 / (2 * 3) + 3 / 2) * 0 + paramBeta 3 1) ≠ 0 := by
    have hposP : 0 < paramP 3 := lt_trans zero_lt_one hP3
    have hbeta : paramBeta 3 1 = Real.log (paramP 3) := by
      rw [paramBeta_apply, one_pow, div_one, Real.log_pow]; push_cast; ring
    have hc_log : Real.cosh (Real.log (paramP 3)) = (paramP 3 + (paramP 3)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hposP]
    simp only [mul_zero, zero_add, Real.cosh_zero, mul_one]
    rw [hbeta, hc_log]
    have hdiff : paramP 3 - (paramP 3 + (paramP 3)⁻¹) / 2 =
        (paramP 3 ^ 2 - 1) / (2 * paramP 3) := by
      field_simp [hposP.ne']; ring
    rw [hdiff]
    exact ne_of_gt (div_pos (by nlinarith) (by positivity))
  have hinit := exactModulus_initial_regime h3_lo h3_hi
  obtain ⟨htb0, htb_lt, htb_q⟩ := tripleBounce_regime_half
  obtain ⟨hsm0, hsm_lt, hsm_q⟩ := tripleBounce_smeared_regime_three_halves
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.2.2, oneSolitonReducedEL_exact_sol k β_r 0⟩,
    ⟨moduliMetric_phiComplexTwoModuliMinus one_ne_zero one_ne_zero
        complexTwoModuliMinus_nonresonant_witness, det_complexModuliMetricMinus⟩,
    ⟨moduliMetric1D_phiTwoSuperposPlus_eq_closed one_pos one_ne_zero abs_one_ne_arcosh_two hsin,
      reducedPotential1D_phiTwoSuperposPlus_eq_closed one_pos one_ne_zero abs_one_ne_arcosh_two
        hsin,
      twoSolitonMetricClosed_lt_zero one_pos one_ne_zero abs_one_ne_arcosh_two,
      twoSolitonPotentialClosed_lt_zero one_pos one_ne_zero abs_one_ne_arcosh_two,
      scattering_witness_one, binding_witness_seven_fifths⟩,
    ⟨phiTwoExact_eq_phiTwoDegenerate_bright (by norm_num) (by norm_num) one_ne_zero
        (by rw [div_one]; exact lt_trans zero_lt_one hP3) hden3,
      hinit.1, hinit.2.1⟩,
    ⟨tripleBounceModulusMinus_turningTime_lt_zero htb0 htb_lt htb_q 1,
      tripleBounceModulusMinus_smeared_zero_lt hsm0 hsm_lt hsm_q.le 1 one_ne_zero⟩,
    ⟨velocity_mul_timeDelay_eq_spatialDisplacement (by norm_num) h3_lo.ne'
        (by linarith [Real.sqrt_nonneg 3]) 1,
      tendsto_moduli_spatialDisplacement_atTop h3_lo⟩⟩

end Papers.arxiv_2208_03199
