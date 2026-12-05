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

public import Papers.arxiv_2208_03199.TwoSolitonModuli

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2208_03199.OneSoliton

/-!
# Statement Discrepancies: Two-Soliton Metric Second-Derivative Formula

Formal standard-Lean-axiom pointwise and global counterexamples for Discrepancy 9 (,
`NHModuli.tex:255`) and Discrepancy 14 (, `NHModuli.tex:331`).

## Main declarations

- `erratum_g2_second_deriv_pointwise`
- `erratum_g2_second_deriv_integral`
- `erratum_twosolsp_dark_sign`

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 255 and 331).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Private analytic helpers -/

private lemma cosh_half_pi_I_add_zero (y : ℝ) :
    Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) = I * (Real.sinh y : ℂ) := by
  rw [Complex.cosh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma integrable_exp_neg_abs_1 (a : ℝ) (ha : 0 < a) :
    Integrable fun x : ℝ ↦ Real.exp (-a * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma integrable_of_norm_le_const_exp_1 {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (C a : ℝ) (ha : 0 < a)
    (hle : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) : Integrable f :=
  ((integrable_exp_neg_abs_1 a ha).const_mul C).mono' hf
    (Eventually.of_forall fun x ↦ hle x)

/-! ### Discrepancy 9 (, `NHModuli.tex:255`: `\partial_u^2 \phi_+^{(2)}`) -/

/-- Pointwise counterexample to `\partial^2 \phi^{(2)} / \partial u^2 = G(x)` (,
`NHModuli.tex:255`): at `k = 1`, `\beta = \pi/2`, `x = 0`, `u = 0`,
`\partial_u^2 \phi_+^{(2)}(0, 0) = -3/2 \neq 0 = (\partial_u \phi_+^{(2)}(0, 0))^2 = G(0)`. -/
theorem erratum_g2_second_deriv_pointwise :
    deriv (fun v ↦ deriv (phiTwoSuperposPlus 1 (Real.pi / 2) 0) v) 0 = (-3 / 2 : ℂ) ∧
      (deriv (fun v ↦ phiTwoSuperposPlus 1 (Real.pi / 2) 0 v) 0) ^ 2 = 0 ∧
      twoSolitonMetricIntegrand 0 1 (Real.pi / 2) 0 = 0 ∧
      deriv (fun v ↦ deriv (phiTwoSuperposPlus 1 (Real.pi / 2) 0) v) 0 ≠
        (deriv (fun v ↦ phiTwoSuperposPlus 1 (Real.pi / 2) 0 v) 0) ^ 2 := by
  have hc0 : Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 * (0 : ℝ) : ℝ) : ℂ)) = 0 := by
    simpa using cosh_half_pi_I_add_zero 0
  have hfn : (fun v : ℝ ↦ phiTwoSuperposPlus 1 (Real.pi / 2) 0 v) =
      fun v : ℝ ↦ Complex.log (((Real.cosh v ^ 2 + 3 : ℝ) : ℂ)) -
        2 * Complex.log ((Real.cosh v : ℂ)) := by
    ext v
    rw [phiTwoSuperposPlus_apply, hc0, mul_zero, add_zero, sub_zero]
    have hpos1 : (0 : ℝ) < Real.cosh v ^ 2 + 3 := by positivity
    have hpos2 : (0 : ℝ) < Real.cosh v := Real.cosh_pos v
    have h1 : 1 + (3 : ℂ) / (Real.cosh v : ℂ) ^ 2 =
        (((Real.cosh v ^ 2 + 3) / Real.cosh v ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by field_simp [hpos2.ne'] :
        (1 : ℝ) + 3 / Real.cosh v ^ 2 = (Real.cosh v ^ 2 + 3) / Real.cosh v ^ 2)
    rw [h1, ← Complex.ofReal_log (div_nonneg hpos1.le (sq_nonneg _)),
      Real.log_div hpos1.ne' (pow_ne_zero 2 hpos2.ne'), Real.log_pow,
      ← Complex.ofReal_log hpos1.le, ← Complex.ofReal_log hpos2.le]
    push_cast; ring
  have hd1 : deriv (fun v ↦ phiTwoSuperposPlus 1 (Real.pi / 2) 0 v) =
      fun v : ℝ ↦ ((2 * Real.cosh v * Real.sinh v / (Real.cosh v ^ 2 + 3) -
        2 * Real.sinh v / Real.cosh v : ℝ) : ℂ) := by
    ext v; rw [hfn]
    have hpos1 : (0 : ℝ) < Real.cosh v ^ 2 + 3 := by positivity
    have hpos2 : (0 : ℝ) < Real.cosh v := Real.cosh_pos v
    have hc_d : HasDerivAt (fun r : ℝ ↦ (Real.cosh r : ℂ)) (Real.sinh v : ℂ) v := by
      simpa [← Complex.ofReal_sinh] using (Real.hasDerivAt_cosh v).ofReal_comp
    have hd_num : HasDerivAt (fun r : ℝ ↦ ((Real.cosh r ^ 2 + 3 : ℝ) : ℂ))
        ((2 * Real.cosh v * Real.sinh v : ℝ) : ℂ) v := by
      have h := (((Real.hasDerivAt_cosh v).pow 2).add_const 3).ofReal_comp
      refine h.congr_deriv ?_; push_cast; ring
    have hsl1 : (((Real.cosh v ^ 2 + 3 : ℝ) : ℂ)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.ofReal_re] using hpos1))
    have hsl2 : ((Real.cosh v : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.ofReal_re] using hpos2))
    have hsub := ((Complex.hasDerivAt_log hsl1).comp v hd_num).fun_sub
      (((Complex.hasDerivAt_log hsl2).comp v hc_d).const_mul 2)
    dsimp only [Function.comp_def] at hsub
    rw [hsub.deriv]
    push_cast; field_simp [hpos1.ne', hpos2.ne']
  have hd1_0 : deriv (fun v ↦ phiTwoSuperposPlus 1 (Real.pi / 2) 0 v) 0 = 0 := by
    rw [hd1]; simp
  have hd2_0 : deriv (fun v ↦ deriv (phiTwoSuperposPlus 1 (Real.pi / 2) 0) v) 0 = (-3 / 2 : ℂ) := by
    rw [hd1]
    have h_a : HasDerivAt (fun v : ℝ ↦ 2 * Real.cosh v * Real.sinh v / (Real.cosh v ^ 2 + 3))
        (1 / 2) 0 := by
      have hnum : HasDerivAt (fun v : ℝ ↦ 2 * Real.cosh v * Real.sinh v) 2 0 := by
        simpa [Real.cosh_zero, Real.sinh_zero] using
          ((Real.hasDerivAt_cosh 0).const_mul 2).fun_mul (Real.hasDerivAt_sinh 0)
      have hden : HasDerivAt (fun v : ℝ ↦ Real.cosh v ^ 2 + 3) 0 0 := by
        simpa [Real.cosh_zero, Real.sinh_zero] using ((Real.hasDerivAt_cosh 0).pow 2).add_const 3
      simpa [Real.cosh_zero] using (hnum.fun_div hden (by norm_num)).congr_deriv (by norm_num)
    have h_b : HasDerivAt (fun v : ℝ ↦ 2 * Real.sinh v / Real.cosh v) 2 0 := by
      have hnum : HasDerivAt (fun v : ℝ ↦ 2 * Real.sinh v) 2 0 := by
        simpa [Real.cosh_zero] using (Real.hasDerivAt_sinh 0).const_mul 2
      simpa [Real.cosh_zero, Real.sinh_zero] using
        (hnum.fun_div (Real.hasDerivAt_cosh 0) (by norm_num)).congr_deriv (by norm_num)
    have hof := ((h_a.fun_sub h_b).ofReal_comp).congr_deriv
      (by norm_num : ((1 / 2 - 2 : ℝ) : ℂ) = -3 / 2)
    simpa [Function.comp_def] using hof.deriv
  have hG0 : twoSolitonMetricIntegrand 0 1 (Real.pi / 2) 0 = 0 := by
    simp [twoSolitonMetricIntegrand_apply]
  refine ⟨hd2_0, by rw [hd1_0]; norm_num, hG0, ?_⟩
  rw [hd2_0, hd1_0]; norm_num

private lemma twoSoliton_u_deriv_factor {k β x u : ℝ}
    (hslit : 1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh u : ℂ) - Complex.cosh (I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2 ∈
      Complex.slitPlane)
    (hden : twoSolitonDenomFactor u k β (x : ℂ) ≠ 0) :
    let w : ℂ := I * (β : ℂ) + ((k * x : ℝ) : ℂ)
    deriv (fun v ↦ phiTwoSuperposPlus k β x v) u =
      oneSolitonLogDeriv 1 (w + (u : ℂ)) - oneSolitonLogDeriv 1 (w - (u : ℂ)) := by
  intro w
  have hden' := hden
  rw [twoSolitonDenomFactor_apply, show (k : ℂ) * (x : ℂ) + I * (β : ℂ) = w by
    dsimp [w]; push_cast; ring] at hden'
  have h2m := left_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have hcu := right_ne_zero_of_mul (left_ne_zero_of_mul hden')
  have h2p := right_ne_zero_of_mul hden'
  have hch_d : HasDerivAt (fun v : ℝ ↦ (Real.cosh v : ℂ)) (Real.sinh u : ℂ) u := by
    simpa [← Complex.ofReal_sinh] using (Real.hasDerivAt_cosh u).ofReal_comp
  have hnum_d := ((hch_d.const_mul 6).mul_const (Complex.cosh w)).const_add 3
  have hden_d : HasDerivAt (fun v : ℝ ↦ ((Real.cosh v : ℂ) - Complex.cosh w) ^ 2)
      (2 * ((Real.cosh u : ℂ) - Complex.cosh w) * (Real.sinh u : ℂ)) u := by
    simpa using (hch_d.sub_const (Complex.cosh w)).fun_pow 2
  have hphi_d := (Complex.hasDerivAt_log hslit).comp u
    ((hnum_d.fun_div hden_d (pow_ne_zero 2 hcu)).const_add 1)
  have hphi_eq : (fun v ↦ phiTwoSuperposPlus k β x v) =
      Complex.log ∘ fun v : ℝ ↦ 1 + (3 + 6 * (Real.cosh v : ℂ) * Complex.cosh w) /
        ((Real.cosh v : ℂ) - Complex.cosh w) ^ 2 := by
    ext v; simp [phiTwoSuperposPlus_apply, w]
  have hR_eq : 1 + (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) /
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 =
      (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) /
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    have hm : (2 + Complex.cosh ((u : ℂ) - w)) * (2 + Complex.cosh ((u : ℂ) + w)) =
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 +
          (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) := by
      rw [Complex.cosh_sub (u : ℂ) w, Complex.cosh_add (u : ℂ) w, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
      have hu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
        norm_cast; linarith [Real.cosh_sq_sub_sinh_sq u]
      have hw : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := Complex.sinh_sq w
      linear_combination -Complex.sinh w ^ 2 * hu + (1 - (Real.cosh u : ℂ) ^ 2) * hw
    rw [one_add_div (pow_ne_zero 2 hcu), hm]
  have hp_num : (Complex.cosh (w + (u : ℂ)) - 1) * (Complex.cosh (w - (u : ℂ)) - 1) =
      ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 := by
    rw [Complex.cosh_add w (u : ℂ), Complex.cosh_sub w (u : ℂ), ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    have hu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
      norm_cast; linarith [Real.cosh_sq_sub_sinh_sq u]
    have hw : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := Complex.sinh_sq w
    linear_combination -(Real.sinh u : ℂ) ^ 2 * hw + (1 - Complex.cosh w ^ 2) * hu
  have hcw1 : Complex.cosh (w + (u : ℂ)) - 1 ≠ 0 := by
    intro h0; apply hcu
    exact sq_eq_zero_iff.mp (by rw [← hp_num, h0, zero_mul])
  have hcw2 : Complex.cosh (w - (u : ℂ)) - 1 ≠ 0 := by
    intro h0; apply hcu
    exact sq_eq_zero_iff.mp (by rw [← hp_num, h0, mul_zero])
  have hcw1' : Complex.cosh (w + (u : ℂ)) + 2 ≠ 0 := by
    rwa [show w + (u : ℂ) = (u : ℂ) + w by ring, add_comm]
  have hcw2' : Complex.cosh (w - (u : ℂ)) + 2 ≠ 0 := by
    rw [show w - (u : ℂ) = -((u : ℂ) - w) by ring, Complex.cosh_neg, add_comm]; exact h2m
  rw [hphi_eq, hphi_d.deriv, hR_eq, oneSolitonLogDeriv_apply, oneSolitonLogDeriv_apply]
  have hlhs : ((2 + Complex.cosh ((u : ℂ) - w)) *
      (2 + Complex.cosh ((u : ℂ) + w)) / ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2)⁻¹ *
      ((6 * (Real.sinh u : ℂ) * Complex.cosh w *
        ((Real.cosh u : ℂ) - Complex.cosh w) ^ 2 -
        (3 + 6 * (Real.cosh u : ℂ) * Complex.cosh w) *
          (2 * ((Real.cosh u : ℂ) - Complex.cosh w) * (Real.sinh u : ℂ))) /
        (((Real.cosh u : ℂ) - Complex.cosh w) ^ 2) ^ 2) =
      -6 * (Real.sinh u : ℂ) *
        ((Real.cosh u : ℂ) * Complex.cosh w + Complex.cosh w ^ 2 + 1) /
        ((2 + Complex.cosh ((u : ℂ) - w)) * ((Real.cosh u : ℂ) - Complex.cosh w) *
          (2 + Complex.cosh ((u : ℂ) + w))) := by
    field_simp [hcu, h2m, h2p]; ring
  rw [hlhs]
  rw [show (2 + Complex.cosh ((u : ℂ) - w)) * ((Real.cosh u : ℂ) - Complex.cosh w) *
      (2 + Complex.cosh ((u : ℂ) + w)) =
      (Complex.cosh (w + (u : ℂ)) + 2) * (Complex.cosh (w - (u : ℂ)) + 2) *
        ((Real.cosh u : ℂ) - Complex.cosh w) by
    rw [show w - (u : ℂ) = -((u : ℂ) - w) by ring, Complex.cosh_neg,
      show w + (u : ℂ) = (u : ℂ) + w by ring]; ring]
  have hm_num : Complex.sinh (w + (u : ℂ)) * ((Complex.cosh (w - (u : ℂ)) + 2) *
        (Complex.cosh (w - (u : ℂ)) - 1)) -
      Complex.sinh (w - (u : ℂ)) * ((Complex.cosh (w + (u : ℂ)) + 2) *
        (Complex.cosh (w + (u : ℂ)) - 1)) =
      2 * (Real.sinh u : ℂ) * ((Real.cosh u : ℂ) - Complex.cosh w) *
        ((Real.cosh u : ℂ) * Complex.cosh w + Complex.cosh w ^ 2 + 1) := by
    rw [Complex.cosh_add w (u : ℂ), Complex.cosh_sub w (u : ℂ),
      Complex.sinh_add w (u : ℂ), Complex.sinh_sub w (u : ℂ),
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    have hu2 : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
      norm_cast; linarith [Real.cosh_sq_sub_sinh_sq u]
    have hw2 : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := Complex.sinh_sq w
    have hu3 : (Real.sinh u : ℂ) ^ 3 = (Real.sinh u : ℂ) * ((Real.cosh u : ℂ) ^ 2 - 1) := by
      calc (Real.sinh u : ℂ) ^ 3 = (Real.sinh u : ℂ) * (Real.sinh u : ℂ) ^ 2 := by ring
        _ = (Real.sinh u : ℂ) * ((Real.cosh u : ℂ) ^ 2 - 1) := by rw [hu2]
    ring_nf
    simp only [hw2, hu3]
    ring
  have hdiff_eq : (-3 * (1 : ℂ) * Complex.sinh (w + (u : ℂ)) /
      ((Complex.cosh (w + (u : ℂ)) + 2 * 1) * (Complex.cosh (w + (u : ℂ)) - 1)) -
      -3 * 1 * Complex.sinh (w - (u : ℂ)) /
        ((Complex.cosh (w - (u : ℂ)) + 2 * 1) * (Complex.cosh (w - (u : ℂ)) - 1))) =
      (-3 * (Complex.sinh (w + (u : ℂ)) * ((Complex.cosh (w - (u : ℂ)) + 2) *
          (Complex.cosh (w - (u : ℂ)) - 1)) -
        Complex.sinh (w - (u : ℂ)) * ((Complex.cosh (w + (u : ℂ)) + 2) *
          (Complex.cosh (w + (u : ℂ)) - 1)))) /
      ((Complex.cosh (w + (u : ℂ)) + 2) * (Complex.cosh (w - (u : ℂ)) + 2) *
        ((Complex.cosh (w + (u : ℂ)) - 1) * (Complex.cosh (w - (u : ℂ)) - 1))) := by
    field_simp [hcw1, hcw2, hcw1', hcw2']; ring
  rw [hdiff_eq, hm_num, hp_num]
  field_simp [hcu, hcw1', hcw2']
  ring

private lemma oneSolitonLogDeriv_hasDerivAt_strip {z : ℂ} (hz : z.im ∈ Ioo 0 Real.pi) :
    HasDerivAt (oneSolitonLogDeriv 1)
      ((1 / 3 : ℂ) * (phiOneRatioPlus z - (phiOneRatioPlus z)⁻¹ ^ 2)) z := by
  have hc1 : Complex.cosh z - 1 ≠ 0 := cosh_sub_one_ne_zero_of_im_mem_Ioo hz
  have hc2 : Complex.cosh z + 2 ≠ 0 := cosh_add_two_ne_zero_of_im_mem_Ioo hz
  have hfn : oneSolitonLogDeriv 1 =ᶠ[𝓝 z] fun w : ℂ ↦
      -3 * Complex.sinh w / ((Complex.cosh w + 2) * (Complex.cosh w - 1)) :=
    Eventually.of_forall fun w ↦ by rw [oneSolitonLogDeriv_apply]; ring
  have hd_num : HasDerivAt (fun w : ℂ ↦ -3 * Complex.sinh w) (-3 * Complex.cosh z) z :=
    (Complex.hasDerivAt_sinh z).const_mul (-3)
  have hd_den : HasDerivAt (fun w : ℂ ↦ (Complex.cosh w + 2) * (Complex.cosh w - 1))
      (Complex.sinh z * (Complex.cosh z - 1) + (Complex.cosh z + 2) * Complex.sinh z) z :=
    ((Complex.hasDerivAt_cosh z).add_const 2).mul ((Complex.hasDerivAt_cosh z).sub_const 1)
  refine (hd_num.div hd_den (mul_ne_zero hc2 hc1)).congr_of_eventuallyEq hfn |>.congr_deriv ?_
  rw [phiOneRatioPlus_apply, inv_div, div_pow]
  field_simp [hc1, hc2]
  linear_combination -9 * (1 + 2 * Complex.cosh z) * Complex.cosh_sq_sub_sinh_sq z

private lemma norm_oneSolitonLogDeriv_strip_decay {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      ‖oneSolitonLogDeriv 1 ((x : ℂ) + I * (β : ℂ))‖ ≤ C * Real.exp (-|x|) ∧
      ‖(1 / 3 : ℂ) * (phiOneRatioPlus ((x : ℂ) + I * (β : ℂ)) -
          (phiOneRatioPlus ((x : ℂ) + I * (β : ℂ)))⁻¹ ^ 2)‖ ≤ C * Real.exp (-|x|) := by
  have hmin : ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ x : ℝ, R₀ ≤ |x| →
      Real.exp |x| / 8 ≤ ‖Complex.cosh ((x : ℂ) + I * (β : ℂ)) + 2‖ ∧
      Real.exp |x| / 8 ≤ ‖Complex.cosh ((x : ℂ) + I * (β : ℂ)) - 1‖ ∧
      ‖Complex.sinh ((x : ℂ) + I * (β : ℂ))‖ ≤ Real.exp |x| ∧
      ‖Complex.cosh ((x : ℂ) + I * (β : ℂ))‖ ≤ Real.exp |x| := by
    refine ⟨4, le_rfl, fun x hx ↦ ?_⟩
    set z : ℂ := (x : ℂ) + I * (β : ℂ)
    have hexp4 : 16 ≤ Real.exp |x| := by
      have hp := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 4
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp.trans (Real.exp_le_exp.mpr hx)
    have hzre : z.re = x := by simp [z]
    have hsh : ‖Complex.sinh z‖ ≤ Real.exp |x| := by
      have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
      rw [← Complex.two_sinh, norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.norm_exp,
        neg_re, hzre] at h
      linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
    have hch_ub : ‖Complex.cosh z‖ ≤ Real.exp |x| := by
      have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
      rw [← Complex.two_cosh, norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.norm_exp,
        neg_re, hzre] at h
      linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
    have hch_lb : Real.exp |x| / 4 ≤ ‖Complex.cosh z‖ := by
      have hinv : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
      have h2ch : 2 * ‖Complex.cosh z‖ = ‖Complex.exp z + Complex.exp (-z)‖ := by
        rw [← Complex.two_cosh, norm_mul, Complex.norm_ofNat]
      have hdiff : Real.exp |x| - Real.exp (-|x|) ≤ 2 * ‖Complex.cosh z‖ := by
        rw [h2ch]
        rcases le_total 0 x with h | h
        · have hn := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
          rw [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.norm_exp, neg_re, hzre] at hn
          rwa [abs_of_nonneg h]
        · have hn := norm_sub_norm_le (Complex.exp (-z)) (-Complex.exp z)
          rw [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.norm_exp, neg_re, hzre,
            add_comm] at hn
          rwa [abs_of_nonpos h, neg_neg]
      linarith
    have hclb : ∀ a : ℂ, ‖a‖ ≤ 2 → Real.exp |x| / 8 ≤ ‖Complex.cosh z + a‖ := fun a ha ↦ by
      have h := norm_sub_norm_le (Complex.cosh z) (-a)
      rw [sub_neg_eq_add, norm_neg] at h
      linarith
    exact ⟨hclb 2 (by norm_num),
      by simpa [sub_eq_add_neg] using hclb (-1) (by norm_num), hsh, hch_ub⟩
  obtain ⟨R₀, hR₀, hbd⟩ := hmin
  let f₁ : ℝ → ℂ := fun x ↦ oneSolitonLogDeriv 1 ((x : ℂ) + I * (β : ℂ))
  let f₂ : ℝ → ℂ := fun x ↦ (1 / 3 : ℂ) * (phiOneRatioPlus ((x : ℂ) + I * (β : ℂ)) -
    (phiOneRatioPlus ((x : ℂ) + I * (β : ℂ)))⁻¹ ^ 2)
  have hc1_im : ∀ x : ℝ, Complex.cosh ((x : ℂ) + I * (β : ℂ)) - 1 ≠ 0 := fun x ↦
    cosh_sub_one_ne_zero_of_im_mem_Ioo (by simpa using hβ)
  have hc2_im : ∀ x : ℝ, Complex.cosh ((x : ℂ) + I * (β : ℂ)) + 2 ≠ 0 := fun x ↦
    cosh_add_two_ne_zero_of_im_mem_Ioo (by simpa using hβ)
  have hf1_cont : Continuous f₁ := by
    simp_rw [f₁, oneSolitonLogDeriv_apply]
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      mul_ne_zero (by simpa only [mul_one] using hc2_im x) (hc1_im x)
  have hf2_cont : Continuous f₂ := by
    simp_rw [f₂, phiOneRatioPlus_apply, inv_div]
    refine Continuous.const_mul (Continuous.sub ?_ (Continuous.pow ?_ 2)) _
    · exact Continuous.div (by fun_prop) (by fun_prop) hc1_im
    · exact Continuous.div (by fun_prop) (by fun_prop) hc2_im
  have hcomp : IsCompact (Icc (-R₀) R₀) := isCompact_Icc
  obtain ⟨x₁, _, hx1⟩ := hcomp.exists_isMaxOn ⟨0, by linarith, by linarith⟩
    hf1_cont.norm.continuousOn
  obtain ⟨x₂, _, hx2⟩ := hcomp.exists_isMaxOn ⟨0, by linarith, by linarith⟩
    hf2_cont.norm.continuousOn
  let M₀ : ℝ := max (‖f₁ x₁‖ * Real.exp R₀) (‖f₂ x₂‖ * Real.exp R₀)
  refine ⟨max 6000 M₀, by positivity, fun x ↦ ?_⟩
  by_cases hx : R₀ ≤ |x|
  · obtain ⟨h2, h1, hsh, hch⟩ := hbd x hx
    have hexp_pos : 0 < Real.exp |x| := Real.exp_pos _
    have hexp1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have hnorm1 : ‖f₁ x‖ ≤ 192 * Real.exp (-|x|) := by
      rw [show f₁ x = -3 * (1 : ℂ) * Complex.sinh ((x : ℂ) + I * (β : ℂ)) /
          ((Complex.cosh ((x : ℂ) + I * (β : ℂ)) + 2) *
            (Complex.cosh ((x : ℂ) + I * (β : ℂ)) - 1)) by
          simp [f₁, oneSolitonLogDeriv_apply], norm_div,
        show ‖-3 * (1 : ℂ) * Complex.sinh ((x : ℂ) + I * (β : ℂ))‖ =
          3 * ‖Complex.sinh ((x : ℂ) + I * (β : ℂ))‖ by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_one, mul_one], norm_mul]
      calc 3 * ‖Complex.sinh ((x : ℂ) + I * (β : ℂ))‖ /
            (‖Complex.cosh ((x : ℂ) + I * (β : ℂ)) + 2‖ *
              ‖Complex.cosh ((x : ℂ) + I * (β : ℂ)) - 1‖)
          ≤ 3 * Real.exp |x| / ((Real.exp |x| / 8) * (Real.exp |x| / 8)) := by
            gcongr
        _ = 192 * Real.exp (-|x|) := by rw [Real.exp_neg]; field_simp [hexp_pos.ne']; ring
    have hnorm2 : ‖f₂ x‖ ≤ 6000 * Real.exp (-|x|) := by
      set C := Complex.cosh ((x : ℂ) + I * (β : ℂ))
      have hrew : f₂ x = (3 * (C ^ 2 + C + 1)) / ((C + 2) ^ 2 * (C - 1)) := by
        dsimp [f₂]
        rw [phiOneRatioPlus_apply, inv_div, div_pow,
          show Complex.cosh ((x : ℂ) + I * (β : ℂ)) = C from rfl]
        field_simp [show C - 1 ≠ 0 from hc1_im x, show C + 2 ≠ 0 from hc2_im x]
        ring
      have hnum : ‖3 * (C ^ 2 + C + 1)‖ ≤ 9 * Real.exp |x| ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]
        have htri : ‖C ^ 2 + C + 1‖ ≤ ‖C‖ ^ 2 + ‖C‖ + 1 := by
          calc ‖C ^ 2 + C + 1‖ ≤ ‖C ^ 2 + C‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖C ^ 2‖ + ‖C‖ + 1 := by rw [norm_one]; gcongr; exact norm_add_le _ _
            _ = ‖C‖ ^ 2 + ‖C‖ + 1 := by rw [norm_pow]
        have hC2 : ‖C‖ ^ 2 ≤ Real.exp |x| ^ 2 := by nlinarith [norm_nonneg C]
        have hsum : ‖C‖ ^ 2 + ‖C‖ + 1 ≤ 3 * Real.exp |x| ^ 2 := by nlinarith [hexp1, hC2]
        linarith
      have hden : (Real.exp |x| / 8) ^ 3 ≤ ‖(C + 2) ^ 2 * (C - 1)‖ := by
        rw [norm_mul, norm_pow,
          show (Real.exp |x| / 8) ^ 3 = (Real.exp |x| / 8) ^ 2 * (Real.exp |x| / 8) by ring]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) h1 (by positivity) (by positivity)
      rw [hrew, norm_div]
      calc ‖3 * (C ^ 2 + C + 1)‖ / ‖(C + 2) ^ 2 * (C - 1)‖
          ≤ (9 * Real.exp |x| ^ 2) / (Real.exp |x| / 8) ^ 3 := div_le_div₀ (by positivity)
            hnum (pow_pos (div_pos hexp_pos (by norm_num)) 3) hden
        _ = 4608 * Real.exp (-|x|) := by rw [Real.exp_neg]; field_simp [hexp_pos.ne']; ring
        _ ≤ 6000 * Real.exp (-|x|) := by nlinarith [Real.exp_pos (-|x|)]
    exact ⟨le_trans hnorm1 (mul_le_mul_of_nonneg_right (by linarith [le_max_left 6000 M₀])
        (Real.exp_pos _).le),
      le_trans hnorm2 (mul_le_mul_of_nonneg_right (le_max_left 6000 M₀) (Real.exp_pos _).le)⟩
  · have hxI : x ∈ Icc (-R₀) R₀ := abs_le.mp (le_of_not_ge hx)
    have hexp_le : Real.exp |x| ≤ Real.exp R₀ := Real.exp_le_exp.mpr (abs_le.mpr hxI)
    have h1x : ‖f₁ x‖ ≤ ‖f₁ x₁‖ * Real.exp R₀ * Real.exp (-|x|) := by
      have hm : ‖f₁ x‖ ≤ ‖f₁ x₁‖ := hx1 hxI
      rw [mul_assoc, ← Real.exp_add]
      calc ‖f₁ x‖ ≤ ‖f₁ x₁‖ * 1 := by linarith
        _ ≤ ‖f₁ x₁‖ * Real.exp (R₀ + -|x|) := by
            gcongr; exact Real.one_le_exp (by linarith [abs_le.mpr hxI])
    have h2x : ‖f₂ x‖ ≤ ‖f₂ x₂‖ * Real.exp R₀ * Real.exp (-|x|) := by
      have hm : ‖f₂ x‖ ≤ ‖f₂ x₂‖ := hx2 hxI
      rw [mul_assoc, ← Real.exp_add]
      calc ‖f₂ x‖ ≤ ‖f₂ x₂‖ * 1 := by linarith
        _ ≤ ‖f₂ x₂‖ * Real.exp (R₀ + -|x|) := by
            gcongr; exact Real.one_le_exp (by linarith [abs_le.mpr hxI])
    have hM : ‖f₁ x₁‖ * Real.exp R₀ ≤ max 6000 M₀ ∧
        ‖f₂ x₂‖ * Real.exp R₀ ≤ max 6000 M₀ :=
      ⟨le_trans (le_max_left _ _) (le_max_right _ _),
       le_trans (le_max_right _ _) (le_max_right _ _)⟩
    exact ⟨le_trans h1x (mul_le_mul_of_nonneg_right hM.1 (Real.exp_pos _).le),
      le_trans h2x (mul_le_mul_of_nonneg_right hM.2 (Real.exp_pos _).le)⟩

/-- Global integral counterexample to  (`NHModuli.tex:255`): for all `0 < k`,
`\beta \in (0, \pi)`, `u \neq 0`, and `|u| \neq \mathrm{arcosh}\,2`, the second-derivative
integral `\int_{-\infty}^\infty \partial_u^2 \phi_+^{(2)}(x, u)\,dx` vanishes identically (`0`),
whereas the true moduli metric `moduliMetric1D (phiTwoSuperposPlus k \beta) u = g(u, k) < 0`. -/
theorem erratum_g2_second_deriv_integral {k β u : ℝ} (hk : 0 < k) (hβ : β ∈ Ioo 0 Real.pi)
    (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    ∫ x : ℝ, deriv (fun v ↦ deriv (phiTwoSuperposPlus k β x) v) u = 0 ∧
      moduliMetric1D (phiTwoSuperposPlus k β) u = (twoSolitonMetricClosed u k : ℂ) ∧
      twoSolitonMetricClosed u k < 0 ∧
      ∫ x : ℝ, deriv (fun v ↦ deriv (phiTwoSuperposPlus k β x) v) u ≠
        moduliMetric1D (phiTwoSuperposPlus k β) u := by
  have hsin : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
  have hm := moduliMetric1D_phiTwoSuperposPlus_eq_closed hk hu0 hua hsin
  have hlt := twoSolitonMetricClosed_lt_zero hk hu0 hua
  let L : ℂ → ℂ := oneSolitonLogDeriv 1
  let dL : ℂ → ℂ := fun z ↦ (1 / 3 : ℂ) * (phiOneRatioPlus z - (phiOneRatioPlus z)⁻¹ ^ 2)
  let F : ℝ → ℂ := fun x ↦
    L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) +
      L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ))
  let F' : ℝ → ℂ := fun x ↦
    (k : ℂ) * (dL (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) +
      dL (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)))
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have him1 : (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)).im ∈ Ioo 0 Real.pi := by
      simpa using hβ
    have him2 : (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)).im ∈ Ioo 0 Real.pi := by
      simpa using hβ
    have h1 : HasDerivAt (fun y : ℝ ↦ I * (β : ℂ) + ((k * y : ℝ) : ℂ) + (u : ℂ)) (k : ℂ) x := by
      simpa [Complex.ofReal_mul] using
        ((((hasDerivAt_id x).ofReal_comp).const_mul (k : ℂ)).const_add
          (I * (β : ℂ))).add_const (u : ℂ)
    have h2 : HasDerivAt (fun y : ℝ ↦ I * (β : ℂ) + ((k * y : ℝ) : ℂ) - (u : ℂ)) (k : ℂ) x := by
      simpa [Complex.ofReal_mul] using
        ((((hasDerivAt_id x).ofReal_comp).const_mul (k : ℂ)).const_add
          (I * (β : ℂ))).sub_const (u : ℂ)
    have ha := (oneSolitonLogDeriv_hasDerivAt_strip him1).comp x h1
    have hb := (oneSolitonLogDeriv_hasDerivAt_strip him2).comp x h2
    refine (ha.add hb).congr_deriv ?_
    dsimp only [F', dL]; ring
  obtain ⟨C, hC, hdec⟩ := norm_oneSolitonLogDeriv_strip_decay hβ
  have hL_lim : ∀ a : ℝ, Tendsto (fun x : ℝ ↦ L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (a : ℂ)))
      atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (a : ℂ))) atBot (𝓝 0) :=
    fun a ↦ by
      have harg : ∀ x : ℝ, I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (a : ℂ) =
          ((k * x + a : ℝ) : ℂ) + I * (β : ℂ) := fun x ↦ by push_cast; ring
      have htop : Tendsto (fun x : ℝ ↦ C * Real.exp (-|k * x + a|)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun x : ℝ ↦ -(k * x + a)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            ((Tendsto.const_mul_atTop hk
              (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)).atTop_add
              (tendsto_const_nhds (x := a)))
        have h0 := (Real.tendsto_exp_atBot.comp hlin).const_mul C
        rw [mul_zero] at h0
        refine h0.congr' ?_
        filter_upwards
          [((Tendsto.const_mul_atTop hk
            (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)).atTop_add
            (tendsto_const_nhds (x := a))).eventually_ge_atTop (0 : ℝ)] with x hx
        change 0 ≤ k * x + a at hx
        dsimp only [Function.comp_def]; rw [abs_of_nonneg hx]
      have hbot : Tendsto (fun x : ℝ ↦ C * Real.exp (-|k * x + a|)) atBot (𝓝 0) := by
        have hlin : Tendsto (fun x : ℝ ↦ k * x + a) atBot atBot :=
          (Tendsto.const_mul_atBot hk
            (tendsto_id : Tendsto (fun x : ℝ ↦ x) atBot atBot)).atBot_add
            (tendsto_const_nhds (x := a))
        have h0 := (Real.tendsto_exp_atBot.comp hlin).const_mul C
        rw [mul_zero] at h0
        refine h0.congr' ?_
        filter_upwards
          [((Tendsto.const_mul_atBot hk
            (tendsto_id : Tendsto (fun x : ℝ ↦ x) atBot atBot)).atBot_add
            (tendsto_const_nhds (x := a))).eventually_le_atBot (0 : ℝ)] with x hx
        change k * x + a ≤ 0 at hx
        dsimp only [Function.comp_def]; rw [abs_of_nonpos hx, neg_neg]
      exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun x ↦ by rw [harg x]; exact (hdec (k * x + a)).1) htop),
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun x ↦ by rw [harg x]; exact (hdec (k * x + a)).1) hbot)⟩
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 := (hL_lim u).1; have h2 := (hL_lim (-u)).1
    simpa [F, sub_eq_add_neg] using h1.add h2
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h1 := (hL_lim u).2; have h2 := (hL_lim (-u)).2
    simpa [F, sub_eq_add_neg] using h1.add h2
  have hF'_int : Integrable F' := by
    have hb : Integrable fun y : ℝ ↦ dL ((y : ℂ) + I * (β : ℂ)) :=
      integrable_of_norm_le_const_exp_1 (Continuous.aestronglyMeasurable (by
        simp_rw [dL, phiOneRatioPlus_apply, inv_div]
        refine Continuous.const_mul (Continuous.sub
          (Continuous.div (by fun_prop) (by fun_prop) fun y ↦
            cosh_sub_one_ne_zero_of_im_mem_Ioo (by simpa using hβ))
          (Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun y ↦
            cosh_add_two_ne_zero_of_im_mem_Ioo (by simpa using hβ)) 2)) _))
        C 1 one_pos fun y ↦ by dsimp only [dL]; rw [neg_mul, one_mul]; exact (hdec y).2
    have h1 : Integrable fun x : ℝ ↦ dL (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)) :=
      ((hb.comp_add_right u).comp_mul_left' hk.ne').congr (Eventually.of_forall fun x ↦ by
        dsimp only; congr 1; push_cast; ring)
    have h2 : Integrable fun x : ℝ ↦ dL (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)) :=
      ((hb.comp_add_right (-u)).comp_mul_left' hk.ne').congr (Eventually.of_forall fun x ↦ by
        dsimp only; congr 1; push_cast; ring)
    exact (h1.add h2).const_mul (k : ℂ)
  have hF'_zero : ∫ x : ℝ, F' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int hF_bot hF_top
    simpa using h
  have hae_eq : (fun x : ℝ ↦ deriv (fun v ↦ deriv (phiTwoSuperposPlus k β x) v) u) =ᵐ[volume]
      fun x : ℝ ↦ (k : ℂ)⁻¹ * F' x := by
    filter_upwards [ae_slitPlane_twoSolitonRatioPlus (u := u) hk hsin] with x hx
    let R_v : ℝ → ℂ := fun v ↦ 1 + (3 + 6 * (Real.cosh v : ℂ) *
        Complex.cosh (I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
      ((Real.cosh v : ℂ) - Complex.cosh (I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2
    have hden_v_cont : Continuous fun v : ℝ ↦ twoSolitonDenomFactor v k β (x : ℂ) := by
      simp_rw [twoSolitonDenomFactor_apply]; fun_prop
    have hden_u : twoSolitonDenomFactor u k β (x : ℂ) ≠ 0 :=
      twoSolitonDenom_ne_zero_of_real hk.ne' hsin x
    have hden_near : ∀ᶠ v in 𝓝 u, twoSolitonDenomFactor v k β (x : ℂ) ≠ 0 :=
      hden_v_cont.continuousAt.eventually_ne hden_u
    have hR_cont : ContinuousAt R_v u := by
      have hcu : (Real.cosh u : ℂ) - Complex.cosh (I * (β : ℂ) + ((k * x : ℝ) : ℂ)) ≠ 0 :=
        (twoSolitonRatioPlus_ne_zero_of_real (u := u) hk.ne' hsin x).1
      simp only [R_v]; fun_prop (disch := exact pow_ne_zero 2 hcu)
    have hR_near : ∀ᶠ v in 𝓝 u, R_v v ∈ Complex.slitPlane :=
      hR_cont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hx)
    have hev : (fun v ↦ deriv (phiTwoSuperposPlus k β x) v) =ᶠ[𝓝 u] fun v : ℝ ↦
        L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (v : ℂ)) -
          L (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (v : ℂ)) := by
      filter_upwards [hR_near, hden_near] with v hvR hvden
      exact twoSoliton_u_deriv_factor hvR hvden
    have him1 : (I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (u : ℂ)).im ∈ Ioo 0 Real.pi := by
      simpa using hβ
    have him2 : (I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (u : ℂ)).im ∈ Ioo 0 Real.pi := by
      simpa using hβ
    have h1 : HasDerivAt (fun v : ℝ ↦ I * (β : ℂ) + ((k * x : ℝ) : ℂ) + (v : ℂ)) 1 u := by
      simpa using ((hasDerivAt_id u).ofReal_comp).const_add (I * (β : ℂ) + ((k * x : ℝ) : ℂ))
    have h2 : HasDerivAt (fun v : ℝ ↦ I * (β : ℂ) + ((k * x : ℝ) : ℂ) - (v : ℂ)) (-1) u := by
      simpa using (((hasDerivAt_id u).ofReal_comp).const_sub
        (I * (β : ℂ) + ((k * x : ℝ) : ℂ))).congr_deriv (by simp)
    have hd_rhs := ((oneSolitonLogDeriv_hasDerivAt_strip him1).comp u h1).fun_sub
      ((oneSolitonLogDeriv_hasDerivAt_strip him2).comp u h2)
    dsimp only [Function.comp_def] at hd_rhs
    dsimp only [L] at hev
    rw [hev.deriv_eq, hd_rhs.deriv]
    dsimp only [F', dL]
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hkC]; ring
  have hint0 : ∫ x : ℝ, deriv (fun v ↦ deriv (phiTwoSuperposPlus k β x) v) u = 0 := by
    rw [integral_congr_ae hae_eq, integral_const_mul, hF'_zero, mul_zero]
  refine ⟨hint0, hm, hlt, ?_⟩
  rw [hint0, hm]
  exact Ne.symm (Complex.ofReal_ne_zero.mpr hlt.ne)

/-! ### Discrepancy 14 (, `NHModuli.tex:331`: dark-regime `c_1, c_2` sign) -/

/-- Counterexample to the literal specialization `c_1 = c_2 = -\lambda` in
(`NHModuli.tex:331`) when `P(\kappa) / \lambda < 0`: at Fig. 4(b)'s dark double-peakon
parameters `(\kappa, \lambda) = (1/2, 1)` and `(x, t) = (0, 0)`, `P(1/2) / 1 < 0`,
the printed specialization `c_1 = c_2 = -1` yields `\tau_0 / \tau_1 = 26677/144 > 1`,
disagreeing with Eq. (3.27) (`phiTwoDegenerateRatio (1/2) 1 0 0 = 523972693/2289239716 < 1`
and `phiTwoExact ≠ phiTwoDegenerate`), whereas `c_1 = c_2 = +\lambda = 1` recovers Eq. (3.27)
identically. -/
theorem erratum_twosolsp_dark_sign :
    let κ : ℝ := 1 / 2
    let lam : ℝ := 1
    let a₁ : ℂ := ((√3 / κ : ℝ) : ℂ)
    let a₂ : ℂ := ((κ / √3 : ℝ) : ℂ)
    paramP κ / lam < 0 ∧
      tauZero a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 /
          tauOne a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 = ((26677 / 144 : ℝ) : ℂ) ∧
      phiTwoDegenerateRatio κ lam 0 0 = 523972693 / 2289239716 ∧
      tauZero a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 /
          tauOne a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 ≠
        (phiTwoDegenerateRatio κ lam 0 0 : ℂ) ∧
      phiTwoExact a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 ≠ phiTwoDegenerate κ lam 0 0 ∧
      tauZero a₁ a₂ (lam : ℂ) (lam : ℂ) 0 0 / tauOne a₁ a₂ (lam : ℂ) (lam : ℂ) 0 0 =
        (phiTwoDegenerateRatio κ lam 0 0 : ℂ) ∧
      phiTwoExact a₁ a₂ (lam : ℂ) (lam : ℂ) 0 0 = phiTwoDegenerate κ lam 0 0 := by
  intro κ lam a₁ a₂
  have hκ_abs : |κ| < √3 := by
    rw [show |κ| = (1 / 2 : ℝ) by norm_num [κ],
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hP_lt : paramP κ < -1 := paramP_lt_neg_one_of_abs_lt_sqrt_three (by norm_num [κ]) hκ_abs
  have hP_neg : paramP κ / lam < 0 := by dsimp [lam]; linarith
  have hP_ne : paramP κ ≠ 0 := by linarith
  have hr_ne : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr2 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hprod : a₁ * a₂ = 1 := by dsimp [a₁, a₂, κ]; push_cast; field_simp [hr_ne]
  have ha1_2 : a₁ ^ 2 = 12 := by
    dsimp [a₁, κ]; push_cast; ring_nf; rw [hr2]; norm_num
  have ha2_2 : a₂ ^ 2 = 1 / 12 := by
    dsimp [a₂, κ]; push_cast; field_simp [hr_ne]; rw [hr2]; norm_num
  have ha1_4 : a₁ ^ 4 = 144 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, ha1_2]; norm_num
  have ha2_4 : a₂ ^ 4 = 1 / 144 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, ha2_2]; norm_num
  have hA_val : (a₁ - a₂) ^ 2 * (a₁ ^ 2 - a₁ * a₂ + a₂ ^ 2) /
      ((a₁ + a₂) ^ 2 * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2)) = (16093 / 26533 : ℂ) := by
    rw [sub_sq, add_sq, ha1_2, ha2_2]; simp only [mul_assoc, hprod]; norm_num
  have hB0_val : (2 * a₁ ^ 4 - a₁ ^ 2 * a₂ ^ 2 + 2 * a₂ ^ 4) /
      ((a₁ + a₂) ^ 2 * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2)) = (41330 / 26533 : ℂ) := by
    rw [add_sq, ha1_4, ha2_4, ha1_2, ha2_2]; simp only [mul_assoc, hprod]; norm_num
  have hB1_val : (a₁ ^ 4 + 4 * a₁ ^ 2 * a₂ ^ 2 + a₂ ^ 4) /
      ((a₁ + a₂) ^ 2 * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2)) = (21313 / 26533 : ℂ) := by
    rw [add_sq, ha1_4, ha2_4, ha1_2, ha2_2]; simp only [mul_assoc, hprod]; norm_num
  have hbad_ratio : tauZero a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 /
      tauOne a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 = ((26677 / 144 : ℝ) : ℂ) := by
    rw [tauZero_apply, tauOne_apply,
      show solitonGamma a₁ 0 0 = 0 by simp [solitonGamma_apply],
      show solitonGamma a₂ 0 0 = 0 by simp [solitonGamma_apply],
      Complex.exp_zero, hA_val, hB0_val, hB1_val]
    norm_num [lam]
  have hP2 : paramP κ ^ 2 = 26533 / 16093 := by
    rw [paramP_apply, div_pow, mul_pow, mul_pow, Real.sq_sqrt (kappa_quartic_add_pos κ).le,
      Real.sq_sqrt (kappa_quartic_sub_pos κ).le]
    norm_num [κ]
  have hQ : paramQ κ = 507 / 133 := by rw [paramQ_apply]; norm_num [κ]
  have hbeta : paramBeta κ lam = Real.log (-paramP κ) := by
    rw [paramBeta_apply, show lam = 1 by rfl, one_pow, div_one,
      show paramP κ ^ 2 = (-paramP κ) ^ 2 by ring, Real.log_pow]
    push_cast; ring
  have hcosh_beta : Real.cosh (paramBeta κ lam) = -(paramP κ + (paramP κ)⁻¹) / 2 := by
    rw [hbeta, Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith)]; ring
  have hgood_ratio : phiTwoDegenerateRatio κ lam 0 0 = 523972693 / 2289239716 := by
    rw [phiTwoDegenerateRatio_apply]
    simp only [mul_zero, zero_add, Real.cosh_zero, mul_one]
    rw [hcosh_beta, hQ]
    have hprod_P : paramP κ * (-(paramP κ + (paramP κ)⁻¹) / 2) = -(paramP κ ^ 2 + 1) / 2 := by
      field_simp [hP_ne]
    have hden_P : (paramP κ - (-(paramP κ + (paramP κ)⁻¹) / 2)) ^ 2 =
        (3 * paramP κ ^ 2 + 1) ^ 2 / (4 * paramP κ ^ 2) := by
      field_simp [hP_ne]; ring
    rw [mul_assoc 6, hprod_P, hden_P, hP2]
    norm_num
  have hratio_ne : tauZero a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 /
      tauOne a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 ≠
      (phiTwoDegenerateRatio κ lam 0 0 : ℂ) := by
    rw [hbad_ratio, hgood_ratio]
    norm_num
  have hphi_ne : phiTwoExact a₁ a₂ ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) 0 0 ≠
      phiTwoDegenerate κ lam 0 0 := by
    intro h
    have hexp := congrArg Complex.exp h
    rw [phiTwoExact_apply, phiTwoDegenerate_apply, hbad_ratio, hgood_ratio,
      Complex.exp_log (by norm_num), Complex.exp_log (by norm_num)] at hexp
    norm_num at hexp
  have hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * 0) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * 0 + paramBeta κ lam) ≠ 0 := by
    simp only [mul_zero, zero_add, Real.cosh_zero, mul_one]
    linarith [Real.one_le_cosh (paramBeta κ lam)]
  exact ⟨hP_neg, hbad_ratio, hgood_ratio, hratio_ne, hphi_ne,
    tauZero_div_tauOne_eq_phiTwoDegenerateRatio_dark (by norm_num [κ]) (by norm_num [κ])
      (by norm_num [lam]) hP_neg hden,
    phiTwoExact_eq_phiTwoDegenerate_dark (by norm_num [κ]) (by norm_num [κ])
      (by norm_num [lam]) hP_neg hden⟩

end Papers.arxiv_2208_03199
