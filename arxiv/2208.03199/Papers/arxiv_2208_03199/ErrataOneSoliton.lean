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

public import Papers.arxiv_2208_03199.ComplexModuli
public import Papers.arxiv_2208_03199.OneSolitonModuli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Statement Discrepancies: Type-II Complex Moduli, Dyson Map & Zero-Mode Potential

Formal standard-Lean-axiom counterexamples and repair checks for Discrepancies 5–8 and 13 in
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 144, 191, 207, 215–218,
and 234).

## Main declarations

- `erratum_darkDoublePeakon_outer_regime_neg_k`
- `erratum_typeII_static_neg_branch`
- `erratum_complexModuliMetricMinus_sign`
- `erratum_dysonScale_channel_b_angle`
- `erratum_zeroModePotentialMinus_cosh_sinh`

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 144, 191, 207, 215–218,
and 234).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter Set
open scoped Real Topology

/-! ### Discrepancy 13 (`NHModuli.tex:144`: outer-interval ordering for `k < -\sqrt{3}`) -/

/-- Counterexample to the literal outer-interval ordering `x < x_+ \lor x > x_-` for
`\varphi_I^-(x, t)` in Section 3.1 (`NHModuli.tex:144`) when `k < -\sqrt{3}`: at `\beta = 0`,
`k = -2` (`|k| > \sqrt{3}`), `t = 0`, and `x = 0`, the poles satisfy `x_- < 0 < x_+`, so the
literal printed condition `x < x_+ \lor x > x_-` holds even though
`\varphi_I^-(0, 0) = \ln(-1/2)` has nonzero imaginary part `\pi`, whereas the repaired condition
`x < x_- \lor x_+ < x` (`phiOneMinus_ofReal_im_eq_zero_of_neg`) gives real values such as at
`x = 1`. -/
theorem erratum_darkDoublePeakon_outer_regime_neg_k :
    let β : ℝ := 0
    let k : ℝ := -2
    let t : ℝ := 0
    let x : ℝ := 0
    √3 < |k| ∧
      darkDoublePeakonPoleMinus β k t < x ∧
      x < darkDoublePeakonPolePlus β k t ∧
      (x < darkDoublePeakonPolePlus β k t ∨ darkDoublePeakonPoleMinus β k t < x) ∧
      phiOneMinus (β : ℂ) k x t = Complex.log (-1 / 2 : ℂ) ∧
      (phiOneMinus (β : ℂ) k x t).im = Real.pi ∧
      (phiOneMinus (β : ℂ) k x t).im ≠ 0 ∧
      (phiOneMinus (β : ℂ) k 1 t).im = 0 := by
  intro β k t x
  have hk_abs : √3 < |k| := by
    rw [show |k| = 2 by norm_num [k], ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm_lt : darkDoublePeakonPoleMinus β k t < x := by
    rw [darkDoublePeakonPoleMinus_apply]
    simp only [β, k, t, x, mul_zero, add_zero, zero_sub, neg_neg]
    linarith [Real.arcosh_two_pos]
  have hx_lt : x < darkDoublePeakonPolePlus β k t := by
    rw [darkDoublePeakonPolePlus_apply]
    simp only [β, k, t, x, mul_zero, add_zero, zero_add]
    linarith [Real.arcosh_two_pos]
  have hval : phiOneMinus (β : ℂ) k x t = Complex.log (-1 / 2 : ℂ) := by
    rw [phiOneMinus_apply, phiOneArg_apply, phiOneRatioMinus_apply]
    norm_num [β, k, t, x]
  have him : (phiOneMinus (β : ℂ) k x t).im = Real.pi := by
    rw [hval, Complex.log_im, Complex.arg_eq_pi_iff]
    norm_num
  have hcosh2 : 2 < Real.cosh 2 := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : 4 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have he_neg2 : 0 < Real.exp (-2) := Real.exp_pos _
    rw [Real.cosh_eq]; linarith
  have harc_lt : Real.arcosh 2 < 2 := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hmono := Real.strictMonoOn_cosh_Ici (by norm_num) Real.arcosh_two_pos.le hlt
      rw [Real.cosh_arcosh (by norm_num)] at hmono
      linarith
    · rw [heq, Real.cosh_arcosh (by norm_num)] at hcosh2
      linarith
  have hre_1 : (phiOneMinus (β : ℂ) k 1 t).im = 0 := by
    refine phiOneMinus_ofReal_im_eq_zero_of_neg (by norm_num [k]) (Or.inr ?_)
    rw [darkDoublePeakonPolePlus_apply]
    simp only [β, k, t, mul_zero, add_zero, zero_add]
    linarith
  exact ⟨hk_abs, hm_lt, hx_lt, Or.inl hx_lt, hval, him, by rw [him]; exact Real.pi_ne_zero, hre_1⟩

/-! ### Discrepancy 5 (, `NHModuli.tex:191`) -/

/-- Counterexample to the negative-branch static limit `k_s = -\sqrt{3}\omega^2` in
 (`NHModuli.tex:191`): `k_s^2 + 3\omega^{-1} = -3\sqrt{3}i \neq 0`, and
`\varphi_{II}^-(1, 0)|_{k = -\sqrt{3}\omega^2, \nu = 0} \neq \phi_{II}^-(1, 0)`, whereas
`k_s = \sqrt{3}\omega^{-2}` solves `k_s^2 + 3\omega^{-1} = 0` and recovers `\phi_{II}^-(1, 0)`. -/
theorem erratum_typeII_static_neg_branch :
    let ks_printed : ℂ := -((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ))
    let ks_repaired : ℂ := (√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)
    ks_printed ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) = -3 * (√3 : ℂ) * I ∧
      ks_printed ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) ≠ 0 ∧
      ks_repaired ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) = 0 ∧
      phiComplexOneMinus 1 ks_printed 0 1 0 ≠ phiComplexOneStaticMinus 1 0 ∧
      phiComplexOneMinus 1 ks_repaired 0 1 0 = phiComplexOneStaticMinus 1 0 := by
  intro ks_printed ks_repaired
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hω_rect : sixthRootOmega = (1 / 2 : ℂ) + ((√3 / 2 : ℝ) : ℂ) * I := by
    have hmul_w : sixthRootOmega = -sixthRootOmega ^ (-2 : ℤ) := by
      rw [zpow_neg, show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ 2 by rfl]
      have hinv : (sixthRootOmega ^ 2)⁻¹ = -sixthRootOmega := by
        apply inv_eq_of_mul_eq_one_right
        calc sixthRootOmega ^ 2 * -sixthRootOmega = -(sixthRootOmega ^ 3) := by ring
          _ = 1 := by rw [sixthRootOmega_pow_three]; ring
      rw [hinv, neg_neg]
    rw [hmul_w, sixthRootOmega_zpow_neg_two_eq_rect]; ring
  have hwinv : sixthRootOmega ^ (-1 : ℤ) = -sixthRootOmega ^ (2 : ℤ) := by
    rw [zpow_neg_one, show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ 2 by rfl]
    apply inv_eq_of_mul_eq_one_right
    calc sixthRootOmega * -(sixthRootOmega ^ 2) = -(sixthRootOmega ^ 3) := by ring
      _ = 1 := by rw [sixthRootOmega_pow_three]; ring
  have hw4 : (sixthRootOmega ^ (2 : ℤ)) ^ 2 = -sixthRootOmega := by
    have heq : (sixthRootOmega ^ (2 : ℤ)) ^ 2 = sixthRootOmega ^ (-2 : ℤ) := by
      rw [sixthRootOmega_zpow_two_eq_rect, sixthRootOmega_zpow_neg_two_eq_rect]
      push_cast; ring_nf; rw [Complex.I_sq, h3sq]; ring
    rw [heq, sixthRootOmega_zpow_neg_two_eq_rect, hω_rect]; ring
  have hdisp_pr : ks_printed ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) = -3 * (√3 : ℂ) * I := by
    dsimp [ks_printed]
    rw [neg_sq, mul_pow, h3sq, hw4, hwinv, sixthRootOmega_zpow_two_eq_rect, hω_rect]
    push_cast; ring
  have hdisp_pr_ne : ks_printed ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) ≠ 0 := by
    rw [hdisp_pr]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity)))
      I_ne_zero
  have hdisp_rep : ks_repaired ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ) = 0 := by
    have hw_neg4 : (sixthRootOmega ^ (-2 : ℤ)) ^ 2 = sixthRootOmega ^ (2 : ℤ) := by
      rw [sixthRootOmega_zpow_two_eq_rect, sixthRootOmega_zpow_neg_two_eq_rect]
      push_cast; ring_nf; rw [Complex.I_sq, h3sq]; ring
    dsimp [ks_repaired]
    rw [mul_pow, h3sq, hw_neg4, hwinv]; ring
  have harg_val : ((√3 * 1 : ℝ) : ℂ) * halfSixthRootOmegaMinus - 0 =
      ((√3 : ℂ) * halfSixthRootOmegaMinus) := by push_cast; ring
  have hcos_im : 0 < (Complex.cos ((√3 : ℂ) * halfSixthRootOmegaMinus)).im := by
    have hhalf_rect : halfSixthRootOmegaMinus = ((√3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * I := by
      rw [halfSixthRootOmegaMinus_def, show -I * Real.pi / 6 = ((-Real.pi / 6 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_six, Real.sin_pi_div_six]; push_cast; ring
    have hz : (√3 : ℂ) * halfSixthRootOmegaMinus = (3 / 2 : ℂ) - ((√3 / 2 : ℝ) : ℂ) * I := by
      rw [hhalf_rect, mul_sub, ← mul_assoc,
        show (√3 : ℂ) * ((√3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by
          rw [show ((√3 / 2 : ℝ) : ℂ) = (√3 : ℂ) / 2 by push_cast; rfl, ← mul_div_assoc,
            ← sq, h3sq]]
      push_cast; ring
    rw [hz, show (3 / 2 : ℂ) - ((√3 / 2 : ℝ) : ℂ) * I =
        ((3 / 2 : ℝ) : ℂ) + ((-(√3 / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_im, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
      add_zero, I_re, I_im, mul_one, Real.sinh_neg, Real.cosh_neg]
    have hsin_pos : 0 < Real.sin (3 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsh_pos : 0 < Real.sinh (√3 / 2) :=
      Real.sinh_pos_iff.mpr (by positivity)
    nlinarith
  have hcos_ne : Complex.cos (((√3 * 1 : ℝ) : ℂ) * halfSixthRootOmegaMinus - 0) + 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [harg_val] at him; simp only [add_im, one_im, add_zero, zero_im] at him; linarith
  have hrep_eq : phiComplexOneMinus 1 ks_repaired 0 1 0 = phiComplexOneStaticMinus 1 0 := by
    simpa [ks_repaired] using phiComplexOneMinus_eq_staticMinus (u := 0) (x := 1) (t := 0) hcos_ne
  have hne : phiComplexOneMinus 1 ks_printed 0 1 0 ≠ phiComplexOneStaticMinus 1 0 := by
    rw [← hrep_eq]
    set z₁ : ℂ := Complex.exp ks_printed
    set z₂ : ℂ := Complex.exp ks_repaired
    have hz1_re_im : ks_printed = ((√3 / 2 : ℝ) : ℂ) - (3 / 2 : ℂ) * I := by
      dsimp [ks_printed]
      rw [sixthRootOmega_zpow_two_eq_rect, mul_add, ← mul_assoc,
        show (√3 : ℂ) * ((√3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by
          rw [show ((√3 / 2 : ℝ) : ℂ) = (√3 : ℂ) / 2 by push_cast; rfl, ← mul_div_assoc,
            ← sq, h3sq]]
      push_cast; ring
    have hz2_re_im : ks_repaired = -((√3 / 2 : ℝ) : ℂ) - (3 / 2 : ℂ) * I := by
      dsimp [ks_repaired]
      rw [sixthRootOmega_zpow_neg_two_eq_rect, mul_sub, ← mul_assoc,
        show (√3 : ℂ) * ((√3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by
          rw [show ((√3 / 2 : ℝ) : ℂ) = (√3 : ℂ) / 2 by push_cast; rfl, ← mul_div_assoc,
            ← sq, h3sq]]
      push_cast; ring
    have hz1_norm_gt : 1 < ‖z₁‖ := by
      dsimp [z₁]; rw [hz1_re_im, Complex.norm_exp]; simp [Real.one_lt_exp_iff]
    have hz2_norm_lt : ‖z₂‖ < 1 := by
      dsimp [z₂]; rw [hz2_re_im, Complex.norm_exp]; simp [Real.exp_lt_one_iff]
    have h1z1 : 1 + z₁ ≠ 0 := fun h0 ↦
      hz1_norm_gt.ne' (by rw [show z₁ = -1 by linear_combination h0, norm_neg, norm_one])
    have h1z2 : 1 + z₂ ≠ 0 := fun h0 ↦
      hz2_norm_lt.ne (by rw [show z₂ = -1 by linear_combination h0, norm_neg, norm_one])
    have hq1_ne : 1 - 6 * z₁ / (1 + z₁) ^ 2 ≠ 0 := by
      rw [show 1 - 6 * z₁ / (1 + z₁) ^ 2 = (z₁ ^ 2 - 4 * z₁ + 1) / (1 + z₁) ^ 2 by
        field_simp [h1z1]; ring]
      refine div_ne_zero (fun hq ↦ ?_) (pow_ne_zero 2 h1z1)
      have hcos_p : z₁ + z₁⁻¹ = 4 := by
        have hz1_ne : z₁ ≠ 0 := Complex.exp_ne_zero _
        field_simp [hz1_ne]; linear_combination hq
      have him_s : (z₁ + z₁⁻¹).im = 0 := by rw [hcos_p]; simp
      have hz1_inv : z₁⁻¹ = Complex.exp (-((√3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * I) := by
        dsimp [z₁]; rw [← Complex.exp_neg, hz1_re_im]; congr 1; ring
      have him_val : (z₁ + z₁⁻¹).im =
          -(Real.exp (√3 / 2) - Real.exp (-(√3 / 2))) * Real.sin (3 / 2) := by
        rw [hz1_inv]; dsimp [z₁]; rw [hz1_re_im,
          show ((√3 / 2 : ℝ) : ℂ) - (3 / 2 : ℂ) * I =
            ((√3 / 2 : ℝ) : ℂ) + ((-3 / 2 : ℝ) : ℂ) * I by push_cast; ring,
          show -((√3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * I =
            ((-(√3 / 2) : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.sin_neg, Real.cos_neg,
          Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, add_zero, zero_add, mul_zero]
        ring
      rw [him_val] at him_s
      have hsin_pos : 0 < Real.sin (3 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hexp_gt : Real.exp (-(√3 / 2)) < Real.exp (√3 / 2) :=
        Real.exp_lt_exp.mpr (by linarith [show (0 : ℝ) < √3 / 2 by positivity])
      nlinarith
    have hq2_ne : 1 - 6 * z₂ / (1 + z₂) ^ 2 ≠ 0 := by
      rw [show 1 - 6 * z₂ / (1 + z₂) ^ 2 = (z₂ ^ 2 - 4 * z₂ + 1) / (1 + z₂) ^ 2 by
        field_simp [h1z2]; ring]
      refine div_ne_zero (fun hq ↦ ?_) (pow_ne_zero 2 h1z2)
      have hz2_ne : z₂ ≠ 0 := Complex.exp_ne_zero _
      have hcos_p : z₂ + z₂⁻¹ = 4 := by field_simp [hz2_ne]; linear_combination hq
      have him_s : (z₂ + z₂⁻¹).im = 0 := by rw [hcos_p]; simp
      have hz2_inv : z₂⁻¹ = Complex.exp (((√3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * I) := by
        dsimp [z₂]; rw [← Complex.exp_neg, hz2_re_im]; congr 1; ring
      have him_val : (z₂ + z₂⁻¹).im =
          (Real.exp (√3 / 2) - Real.exp (-(√3 / 2))) * Real.sin (3 / 2) := by
        rw [hz2_inv]; dsimp [z₂]; rw [hz2_re_im,
          show -((√3 / 2 : ℝ) : ℂ) - (3 / 2 : ℂ) * I =
            ((-(√3 / 2) : ℝ) : ℂ) + ((-3 / 2 : ℝ) : ℂ) * I by push_cast; ring,
          show ((√3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * I =
            ((√3 / 2 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.sin_neg, Real.cos_neg,
          Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, add_zero, zero_add, mul_zero]
        ring
      rw [him_val] at him_s
      have hsin_pos : 0 < Real.sin (3 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hexp_gt : Real.exp (-(√3 / 2)) < Real.exp (√3 / 2) :=
        Real.exp_lt_exp.mpr (by linarith [show (0 : ℝ) < √3 / 2 by positivity])
      nlinarith
    intro hlog
    have hexp := congrArg Complex.exp hlog
    rw [phiComplexOneMinus_apply, phiComplexOneMinus_apply] at hexp
    simp only [zero_mul, zero_add, Complex.ofReal_one, mul_one, one_mul] at hexp
    rw [Complex.exp_log (mul_ne_zero (zpow_ne_zero 2 sixthRootOmega_ne_zero) hq1_ne),
      Complex.exp_log (mul_ne_zero (zpow_ne_zero 2 sixthRootOmega_ne_zero) hq2_ne)] at hexp
    have hq_eq : z₁ / (1 + z₁) ^ 2 = z₂ / (1 + z₂) ^ 2 := by
      have h1 := mul_left_cancel₀ (zpow_ne_zero 2 sixthRootOmega_ne_zero) hexp
      exact mul_left_cancel₀ (by norm_num : (-6 : ℂ) ≠ 0) (by linear_combination h1)
    have hcross : (z₁ - z₂) * (z₁ * z₂ - 1) = 0 := by
      have hm := (div_eq_div_iff (pow_ne_zero 2 h1z1) (pow_ne_zero 2 h1z2)).mp hq_eq
      linear_combination -hm
    rcases mul_eq_zero.mp hcross with hsub | hprod
    · have : ‖z₁‖ = ‖z₂‖ := by rw [show z₁ = z₂ by linear_combination hsub]
      linarith
    · have hzm : z₁ * z₂ = 1 := by linear_combination hprod
      have hexp_prod : Complex.exp (ks_printed + ks_repaired) = 1 := by
        simpa [z₁, z₂, ← Complex.exp_add] using hzm
      have hsum_k : ks_printed + ks_repaired = -3 * I := by
        rw [hz1_re_im, hz2_re_im]; ring
      rw [hsum_k, Complex.exp_eq_one_iff] at hexp_prod
      obtain ⟨m, hm⟩ := hexp_prod
      rw [show (-3 : ℂ) * I = ((-3 : ℝ) : ℂ) * I by push_cast; ring,
        show (m : ℂ) * (2 * (Real.pi : ℂ) * I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by
          push_cast; ring] at hm
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero] at him
      have hpi3 := Real.pi_gt_three
      rcases le_or_gt 0 m with hm0 | hm0
      · have hge : 0 ≤ (m : ℝ) * (2 * Real.pi) :=
          mul_nonneg (by exact_mod_cast hm0) (by positivity)
        linarith
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
        have hle : (m : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
        linarith
  exact ⟨hdisp_pr, hdisp_pr_ne, hdisp_rep, hne, hrep_eq⟩

/-! ### Discrepancy 6 (`NHModuli.tex:207`: off-diagonal signs in `g^-`) -/

/-- Counterexample to the printed off-diagonal signs in `g^-` (`NHModuli.tex:207`): the true
target metric `moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1]` has positive
off-diagonal entry `+2\sqrt{3}\omega^{-5/2}`, disagreeing with `printedComplexModuliMetricMinus`. -/
theorem erratum_complexModuliMetricMinus_sign :
    printedComplexModuliMetricMinus 0 1 ≠
        moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1] 0 1 ∧
      printedComplexModuliMetricMinus 1 0 ≠
        moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1] 1 0 ∧
      printedComplexModuliMetricMinus ≠
        moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1] := by
  have hm := moduliMetric_phiComplexTwoModuliMinus (β₀ := 1) (β₁ := 1) (ab := ![0, 1])
    one_ne_zero one_ne_zero complexTwoModuliMinus_nonresonant_witness
  have h5_ne : halfSixthRootOmegaMinus ^ (5 : ℕ) ≠ 0 := by
    rw [halfSixthRootOmegaMinus_def]
    exact pow_ne_zero 5 (Complex.exp_ne_zero _)
  have h01 : printedComplexModuliMetricMinus 0 1 ≠
      moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1] 0 1 := by
    rw [hm, printedComplexModuliMetricMinus_01, complexModuliMetricMinus_01]
    intro h
    have h0 : ((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) = 0 := by
      linear_combination -h / 2
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) h5_ne h0
  have h10 : printedComplexModuliMetricMinus 1 0 ≠
      moduliMetric 2 (phiComplexTwoModuliMinus 1 1) ![0, 1] 1 0 := by
    rw [hm, printedComplexModuliMetricMinus_10, complexModuliMetricMinus_10]
    intro h
    have h0 : ((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) = 0 := by
      linear_combination -h / 2
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) h5_ne h0
  exact ⟨h01, h10, fun hmat ↦ h01 (congrFun (congrFun hmat 0) 1)⟩

/-! ### Discrepancy 7 (`NHModuli.tex:215–218`: Dyson map `\eta_b^\pm` angle) -/

/-- Counterexample to `\theta = \mp 2\pi/3` in the `b`-channel Dyson conjugation
(`NHModuli.tex:215–218`): on `\psi(z) = z^2`, the printed angles yield `+2\sqrt{3} \neq
-2\sqrt{3}` (`-\sqrt{3}\hat{p}^2` vs `+\sqrt{3}\hat{p}^2`), whereas `\theta = \mp \pi/6` gives
`+\sqrt{3}\hat{p}^2`. -/
theorem erratum_dysonScale_channel_b_angle :
    let ψ : ℂ → ℂ := fun z ↦ z ^ 2
    dysonScale (2 / 3 * Real.pi)
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega) (dysonScale (-(2 / 3 * Real.pi)) ψ)) 0 ≠
        quadDiffOp (√3 : ℂ) ψ 0 ∧
      dysonScale (-(2 / 3 * Real.pi))
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (-1 : ℤ))
          (dysonScale (2 / 3 * Real.pi) ψ)) 0 ≠
        quadDiffOp (√3 : ℂ) ψ 0 ∧
      dysonScale (1 / 6 * Real.pi)
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega) (dysonScale (-(1 / 6 * Real.pi)) ψ)) 0 =
        quadDiffOp (√3 : ℂ) ψ 0 ∧
      dysonScale (-(1 / 6 * Real.pi))
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (-1 : ℤ))
          (dysonScale (1 / 6 * Real.pi) ψ)) 0 =
        quadDiffOp (√3 : ℂ) ψ 0 := by
  intro ψ
  have hψ : ContDiff ℂ 2 ψ := contDiff_id.pow 2
  have hd2 : deriv (deriv ψ) 0 = 2 := by
    have hd1 : deriv ψ = fun z : ℂ ↦ 2 * z := funext fun z ↦ by
      simp [ψ]
    rw [hd1]
    exact (((hasDerivAt_id (0 : ℂ)).const_mul 2).congr_deriv (mul_one 2)).deriv
  have hpos_v : quadDiffOp (√3 : ℂ) ψ 0 = -(2 * √3 : ℝ) := by
    rw [quadDiffOp_apply, hd2]; push_cast; ring
  have hneg_v : quadDiffOp (-(√3 : ℂ)) ψ 0 = (2 * √3 : ℝ) := by
    rw [quadDiffOp_apply, hd2]; push_cast; ring
  have hne : ((2 * √3 : ℝ) : ℂ) ≠ -((2 * √3 : ℝ) : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [ofReal_re, neg_re] at hre
    linarith [show (0 : ℝ) < √3 by positivity]
  refine ⟨?_, ?_, dysonScale_channel_b_repaired_plus hψ 0,
    dysonScale_channel_b_repaired_minus hψ 0⟩
  · rw [dysonScale_channel_b_printed_plus hψ 0, hneg_v, hpos_v]; exact hne
  · rw [dysonScale_channel_b_printed_minus hψ 0, hneg_v, hpos_v]; exact hne

/-! ### Discrepancy 8 (, `NHModuli.tex:234`: `\cosh^4` vs `\sinh^4` in `V^-(x)`) -/

/-- Counterexample to `\sinh^4` in `V^-(x)` (, `NHModuli.tex:234`): at `\beta = i\pi/3`
and `x = 0`, `printedZeroModePotentialMinus` equals `-7/9 \neq 1 = zeroModePotentialMinus`, and
`zeroModeMinus` is not a zero eigenmode of `printedZeroModePotentialMinus`. -/
theorem erratum_zeroModePotentialMinus_cosh_sinh :
    let β : ℂ := I * ((Real.pi / 3 : ℝ) : ℂ)
    printedZeroModePotentialMinus β 0 = (-7 / 9 : ℂ) ∧
      zeroModePotentialMinus β 0 = 1 ∧
      sturmLiouvillePotential (fun y ↦ phiOneStaticMinus y β) 0 = 1 ∧
      printedZeroModePotentialMinus β 0 ≠ zeroModePotentialMinus β 0 ∧
      ¬ IsSturmLiouvilleEigenmode (printedZeroModePotentialMinus β) 0 (zeroModeMinus β) := by
  intro β
  have hβ_im : β.im ∈ Ioo 0 Real.pi := by
    simp only [β, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc_z : Complex.cosh (β + ((√3 * (0 : ℝ) : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    simp only [β, mul_zero, Complex.ofReal_zero, add_zero, mul_comm I, Complex.cosh_mul_I,
      ← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
  have hc_h : Complex.cosh ((β + ((√3 * (0 : ℝ) : ℝ) : ℂ)) / 2) = ((√3 / 2 : ℝ) : ℂ) := by
    simp only [β, mul_zero, Complex.ofReal_zero, add_zero,
      show I * ((Real.pi / 3 : ℝ) : ℂ) / 2 = ((Real.pi / 6 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_six]
  have hs_h : Complex.sinh ((β + ((√3 * (0 : ℝ) : ℝ) : ℂ)) / 2) = (1 / 2 : ℂ) * I := by
    simp only [β, mul_zero, Complex.ofReal_zero, add_zero,
      show I * ((Real.pi / 3 : ℝ) : ℂ) / 2 = ((Real.pi / 6 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_six]; norm_num
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hpr : printedZeroModePotentialMinus β 0 = (-7 / 9 : ℂ) := by
    rw [printedZeroModePotentialMinus_apply, hc_z, hs_h]
    have hI4 : (I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
    rw [mul_pow, hI4]; norm_num
  have hrep : zeroModePotentialMinus β 0 = 1 := by
    rw [zeroModePotentialMinus_apply, hc_z, hc_h]
    have h4 : (((√3 / 2 : ℝ) : ℂ)) ^ 4 = (9 / 16 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        show (((√3 / 2 : ℝ) : ℂ)) ^ 2 = (3 / 4 : ℂ) by
          rw [show ((√3 / 2 : ℝ) : ℂ) = (√3 : ℂ) / 2 by push_cast; rfl, div_pow, h3sq]; norm_num]
      norm_num
    rw [h4]; norm_num
  have hsl : sturmLiouvillePotential (fun y ↦ phiOneStaticMinus y β) 0 = 1 := by
    rw [sturmLiouvillePotential_phiOneStaticMinus
      (by rw [hc_z]; norm_num) (by rw [hc_z]; norm_num), hrep]
  have hne : printedZeroModePotentialMinus β 0 ≠ zeroModePotentialMinus β 0 := by
    rw [hpr, hrep]; norm_num
  have hnot_eig :
      ¬ IsSturmLiouvilleEigenmode (printedZeroModePotentialMinus β) 0 (zeroModeMinus β) := by
    intro heig
    have htrue := (isSturmLiouvilleEigenmode_iff _ _ _).mp
      (isSturmLiouvilleEigenmode_zeroModeMinus hβ_im) 0
    have hbad := (isSturmLiouvilleEigenmode_iff _ _ _).mp heig 0
    have hdiff : (printedZeroModePotentialMinus β 0 - zeroModePotentialMinus β 0) *
        zeroModeMinus β 0 = 0 := by linear_combination hbad - htrue
    have hzm_ne : zeroModeMinus β 0 ≠ 0 := by
      rw [zeroModeMinus_apply, hc_z, Complex.tanh_eq_sinh_div_cosh, hs_h, hc_h]
      intro h0
      have hden : (2 - (1 / 2 : ℂ)) ≠ 0 := by norm_num
      have hnum : -3 * ((1 / 2 : ℂ) * I / ((√3 / 2 : ℝ) : ℂ)) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden
      have hnum1 : (1 / 2 : ℂ) * I / ((√3 / 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (by norm_num)
      have h3_ne : ((√3 / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).ne'
      have hnum' : (1 / 2 : ℂ) * I = 0 := (div_eq_zero_iff.mp hnum1).resolve_right h3_ne
      exact mul_ne_zero (by norm_num) I_ne_zero hnum'
    have hpot_eq := (mul_eq_zero.mp hdiff).resolve_right hzm_ne
    exact hne (sub_eq_zero.mp hpot_eq)
  exact ⟨hpr, hrep, hsl, hne, hnot_eig⟩

end Papers.arxiv_2208_03199
