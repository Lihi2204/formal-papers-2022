module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.ShellDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Molavian-Jazi–Laneman Single-Shell Output Density Upper Bound (`n = 1, 2, 3`)

This module proves the non-asymptotic Molavian-Jazi–Laneman single-shell output density upper bound
(`main.tex:670`, citing `[MolavianJazi.2015, Appendix B]`) for small blocklengths `n = 1, 2, 3`
with sharpened leading constant `12 < 27 √(π / 8)`.

## Main declarations

- `shellOutputDensity_one_le`: upper bound in dimension `n = 1`.
- `shellOutputDensity_two_le`: upper bound in dimension `n = 2`.
- `shellOutputDensity_three_le`: upper bound in dimension `n = 3`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix C.2 (`\eqref{eq:shell_output_approx_concatenated}`, `main.tex:668–672`):
  small-dimension cases of `P_{Y^n}(y^n) ≤ P_{out,shell}(n, gP, ‖y^n‖^2 / n)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2202_02110

private lemma two_mul_add_one_sub_sqrt_le_one {α : ℝ} (hα : 0 ≤ α) :
    2 * α + 1 - Real.sqrt (1 + 4 * α ^ 2) ≤ 1 := by
  have hsq : 2 * α ≤ Real.sqrt (1 + 4 * α ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * α)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  Real.exp_one_lt_d9.trans (by norm_num)

private lemma exp_three_halves_lt_nine_halves : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
  have h1 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; ring
  have hpow : Real.exp 1 ^ 3 < (9 / 2 : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hlt : Real.exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 hpos (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 3 < (9 / 2 : ℝ) ^ 2 by norm_num]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private lemma intervalIntegral_exp_mul_le {c a b : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (c * x) ≤ Real.exp (c * b) / c := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := ((Real.hasDerivAt_exp (c * x)).comp x h1).div_const c
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hc.ne'] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hnonneg : 0 ≤ Real.exp (c * a) / c := by positivity
  linarith [sub_div (Real.exp (c * b)) (Real.exp (c * a)) c]

private lemma shellParam_setup {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0 ≤ t) :
    0 ≤ Real.sqrt (Q * t) ∧
    1 ≤ Real.sqrt (1 + 4 * Q * t) ∧
    0 < Real.sqrt (1 + 4 * Q * t) ∧
    Q * t = Real.sqrt (Q * t) ^ 2 ∧
    Real.sqrt (1 + 4 * Q * t) = Real.sqrt (1 + 4 * Real.sqrt (Q * t) ^ 2) := by
  have hQt : 0 ≤ Q * t := mul_nonneg hQ ht
  have hQt_eq : Q * t = Real.sqrt (Q * t) ^ 2 := (Real.sq_sqrt hQt).symm
  have hr_ge : 1 ≤ Real.sqrt (1 + 4 * Q * t) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨Real.sqrt_nonneg _, hr_ge, by linarith, hQt_eq, ?_⟩
  conv_lhs => rw [mul_assoc 4 Q t, hQt_eq]

/-- Single-shell output density upper bound in dimension `n = 1` with constant `12`. -/
theorem shellOutputDensity_one_le {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P)
    (y : EuclideanSpace ℝ (Fin 1)) :
    shellOutputDensity 1 g P y ≤ pOutShellWithConst 12 1 (g * P) (‖y‖ ^ 2 / 1) := by
  set Q : ℝ := g * P
  set t : ℝ := ‖y‖ ^ 2 / 1
  have hQ : 0 ≤ Q := mul_nonneg hg.le hP
  have ht : 0 ≤ t := by positivity
  obtain ⟨hα, hr_ge, hr_pos, hQt_eq, hr_eq⟩ := shellParam_setup hQ ht
  set α : ℝ := Real.sqrt (Q * t)
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hα_arg : Real.sqrt (1 * (g * P)) * ‖y‖ = α := by
    dsimp only [α, Q, t]
    conv_lhs =>
      rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hpref : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 + 1 * (g * P)) / 2) =
      (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) * Real.exp (-((1 : ℕ) : ℝ) * (t + Q) / 2) := by
    simp only [Nat.cast_one, t, Q, div_one, one_mul]
    congr 2; ring
  rw [shellOutputDensity_one_eq hg.le hP y, hpref, hα_arg,
    pOutShellWithConst_eq_factor 12 1 hQ ht]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcosh_le : Real.cosh α ≤ Real.exp (1 / 2 : ℝ) * Real.exp ((r - 1) / 2) := by
    have hcos_exp : Real.cosh α ≤ Real.exp α := by
      rw [Real.cosh_eq]
      have hexp_neg : Real.exp (-α) ≤ Real.exp α := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hexp_shift : Real.exp α ≤ Real.exp (1 / 2 + (r - 1) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h2 := two_mul_add_one_sub_sqrt_le_one hα
      rw [← hr_eq] at h2
      linarith
    rw [Real.exp_add] at hexp_shift
    exact hcos_exp.trans hexp_shift
  have hr_lb : (1 / Real.sqrt 2 : ℝ) ≤
      ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-((1 : ℕ) : ℝ) / 2) := by
    have h1r : 0 < (1 + r) / 2 := by linarith
    have hpow : ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-((1 : ℕ) : ℝ) / 2) =
        Real.sqrt ((1 + r) / (2 * r)) := by
      have hpos_lhs :
          0 ≤ ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-((1 : ℕ) : ℝ) / 2) := by
        positivity
      rw [← Real.sqrt_sq hpos_lhs, mul_pow, div_pow, mul_pow, Real.sq_sqrt hr_pos.le,
        Nat.cast_one, neg_div, Real.rpow_neg h1r.le, inv_pow, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt h1r.le]
      congr 1
      field_simp [(by linarith : 1 + r ≠ 0), hr_pos.ne']
    rw [hpow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, div_le_div_iff₀ zero_lt_two (by positivity)]
    linarith
  have hconst : Real.exp (1 / 2 : ℝ) ≤ 12 * (1 / Real.sqrt 2) := by
    have hsq_exp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
    have hs2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have h2 : 2 ≤ 12 * (1 / Real.sqrt 2) := by
      rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      linarith
    linarith
  have hexp_eq : ((1 : ℕ) : ℝ) * (r - 1) / 2 = (r - 1) / 2 := by simp
  rw [hexp_eq]
  calc Real.cosh α ≤ Real.exp (1 / 2 : ℝ) * Real.exp ((r - 1) / 2) := hcosh_le
    _ ≤ (12 * (1 / Real.sqrt 2)) * Real.exp ((r - 1) / 2) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    _ ≤ (12 * (((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-((1 : ℕ) : ℝ) / 2))) *
          Real.exp ((r - 1) / 2) := by gcongr
    _ = _ := by ring

/-- Single-shell output density upper bound in dimension `n = 2` with constant `12`. -/
theorem shellOutputDensity_two_le {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P)
    (y : EuclideanSpace ℝ (Fin 2)) :
    shellOutputDensity 2 g P y ≤ pOutShellWithConst 12 2 (g * P) (‖y‖ ^ 2 / 2) := by
  set Q : ℝ := g * P
  set t : ℝ := ‖y‖ ^ 2 / 2
  have hQ : 0 ≤ Q := mul_nonneg hg.le hP
  have ht : 0 ≤ t := by positivity
  obtain ⟨hα, hr_ge, hr_pos, hQt_eq, hr_eq⟩ := shellParam_setup hQ ht
  set α : ℝ := Real.sqrt (Q * t)
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hgamma2 : Real.Gamma ((2 : ℝ) / 2) /
      (Real.sqrt Real.pi * Real.Gamma (((2 : ℝ) - 1) / 2)) = 1 / Real.pi := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
      show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    rw [hpi]
  have hbeta := integral_Ioo_one_sub_sq_rpow (le_refl 2)
  rw [Nat.cast_ofNat, hgamma2, show ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num] at hbeta
  have hint_val : ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi := by
    have := congrArg (Real.pi * ·) hbeta.1
    field_simp [Real.pi_ne_zero] at this
    exact this
  have hbeta_int : IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo (-1) 1) :=
    hbeta.2
  rw [shellOutputDensity_ge_two_eq_integral_Ioo (le_refl 2) hg.le hP y,
    pOutShellWithConst_eq_factor 12 2 hQ ht]
  rw [Nat.cast_ofNat, hgamma2, show ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrhs_eq :
      12 * ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-(2 : ℝ) / 2) *
          Real.exp ((2 : ℝ) * (r - 1) / 2) =
        (12 / Real.sqrt r) * Real.exp (r - 1) := by
    have h1r_ne : 1 + r ≠ 0 := by linarith
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, inv_div,
      show (2 : ℝ) * (r - 1) / 2 = r - 1 by ring]
    field_simp [h1r_ne, (Real.sqrt_pos.mpr hr_pos).ne']
  rw [hrhs_eq]
  have hf_int : IntegrableOn
      (fun s : ℝ ↦ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s)) (Ioo (-1) 1) := by
    refine (hbeta_int.const_mul (Real.exp (2 * α))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnn : 0 ≤ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    have hexp : Real.exp (2 * α * s) ≤ Real.exp (2 * α) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    nlinarith
  rcases le_or_gt α 1 with hα_le | hα_gt
  · have hint_le : (∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s)) ≤ Real.pi * Real.exp (2 * α) := by
      calc (∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s))
          ≤ ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α) :=
            setIntegral_mono_on hf_int (hbeta_int.mul_const _) measurableSet_Ioo fun s hs ↦ by
              have hnn : 0 ≤ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) hnn
        _ = (∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) * Real.exp (2 * α) :=
            integral_mul_const _ _
        _ = Real.pi * Real.exp (2 * α) := by rw [hint_val]
    have hexp_le : Real.exp (2 * α) ≤ 3 * Real.exp (r - 1) := by
      have h2 := two_mul_add_one_sub_sqrt_le_one hα
      rw [← hr_eq] at h2
      calc Real.exp (2 * α) ≤ Real.exp (1 + (r - 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (r - 1) := Real.exp_add 1 (r - 1)
        _ ≤ 3 * Real.exp (r - 1) :=
            mul_le_mul_of_nonneg_right exp_one_lt_three.le (Real.exp_pos _).le
    have hr_lt : Real.sqrt r < 2 := by
      have hr4 : r < 4 := by
        have hsq : r ^ 2 = 1 + 4 * α ^ 2 := by rw [hr_eq, Real.sq_sqrt (by positivity)]
        nlinarith [hα, hα_le]
      nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg r]
    have hcoeff : 3 ≤ 12 / Real.sqrt r := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hr_pos)]
      linarith
    calc (1 / Real.pi) *
          ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s)
        ≤ (1 / Real.pi) * (Real.pi * Real.exp (2 * α)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Real.exp (2 * α) := by field_simp [Real.pi_ne_zero]
      _ ≤ 3 * Real.exp (r - 1) := hexp_le
      _ ≤ (12 / Real.sqrt r) * Real.exp (r - 1) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  · set s₀ : ℝ := 1 - 1 / (2 * α)
    have hs₀_gt : 1 / 2 < s₀ := by
      have : 1 / (2 * α) < 1 / 2 := div_lt_div_of_pos_left one_pos zero_lt_two (by linarith)
      dsimp only [s₀]; linarith
    have hs₀_lt : s₀ < 1 := by
      have : 0 < 1 / (2 * α) := by positivity
      dsimp only [s₀]; linarith
    let M₁ : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun s ↦ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)))
    let M₂ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun s ↦ Real.sqrt (2 * α) * Real.exp (2 * α * s))
    let M₃ : ℝ → ℝ := (Ioc s₀ 1).indicator (fun s ↦ (1 - s) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α))
    have hM₁_int : Integrable M₁ volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hbeta_int
    have hM₂_int : Integrable M₂ volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
            Ioc_subset_Icc_self)
    have hM₃_base_ii : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ))) volume s₀ 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume (1 - 1) (1 - s₀) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h1 := h0.comp_sub_left 1
      rw [sub_sub_cancel, sub_sub_cancel] at h1
      exact h1.symm
    have hM₃_int : Integrable M₃ volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_lt.le).mp hM₃_base_ii).mul_const _)
    have hpt : ∀ s ∈ Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s) ≤ M₁ s + M₂ s + M₃ s := by
      intro s hs
      have hM₁_nn : 0 ≤ M₁ s := by
        dsimp only [M₁]
        exact indicator_nonneg (fun (_ : ℝ) (hx : _ ∈ Ioo (-1 : ℝ) 1) ↦
          Real.rpow_nonneg (by nlinarith only [hx.1, hx.2]) _) s
      have hM₂_nn : 0 ≤ M₂ s := by
        dsimp only [M₂]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      have hM₃_nn : 0 ≤ M₃ s := by
        dsimp only [M₃]
        exact indicator_nonneg (fun (_ : ℝ) (hx : _ ∈ Ioc s₀ 1) ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _) (Real.exp_pos _).le) s
      by_cases hs_le0 : s ≤ 0
      · have hexp1 : Real.exp (2 * α * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hα, hs_le0])
        have h1 : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s) ≤ M₁ s := by
          dsimp only [M₁]
          rw [indicator_of_mem hs]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (by nlinarith only [hs.1, hs.2]) _) hexp1
        linarith only [h1, hM₂_nn, hM₃_nn]
      · push Not at hs_le0
        by_cases hs_le_s0 : s ≤ s₀
        · have h1ms : 1 / (2 * α) ≤ 1 - s ^ 2 := by
            have : 1 / (2 * α) ≤ 1 - s := by dsimp only [s₀] at hs_le_s0; linarith only [hs_le_s0]
            nlinarith only [this, hs_le0, hs.2]
          have hpow : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 * α) := by
            rw [Real.rpow_neg (by nlinarith only [hs.1, hs.2]), ← Real.sqrt_eq_rpow,
              show Real.sqrt (2 * α) = (Real.sqrt (1 / (2 * α)))⁻¹ by
                rw [one_div, Real.sqrt_inv, inv_inv]]
            exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt h1ms)
          have hs_mem₂ : s ∈ Ioc (0 : ℝ) 1 := ⟨hs_le0, hs.2.le⟩
          have h2 : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s) ≤ M₂ s := by
            dsimp only [M₂]
            rw [indicator_of_mem hs_mem₂]
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          linarith only [h2, hM₁_nn, hM₃_nn]
        · push Not at hs_le_s0
          have h1ms : 1 - s ≤ 1 - s ^ 2 := by nlinarith only [hs.2, hs_le0]
          have hpow : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by nlinarith only [hs.1, hs.2]),
              Real.rpow_neg (sub_nonneg.mpr hs.2.le),
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
            exact inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)) (Real.sqrt_le_sqrt h1ms)
          have hexp : Real.exp (2 * α * s) ≤ Real.exp (2 * α) :=
            Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hs.2.le)
          have hs_mem₃ : s ∈ Ioc s₀ 1 := ⟨hs_le_s0, hs.2.le⟩
          have h3 : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s) ≤ M₃ s := by
            dsimp only [M₃]
            rw [indicator_of_mem hs_mem₃]
            exact mul_le_mul hpow hexp (Real.exp_pos _).le
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          linarith only [h3, hM₁_nn, hM₂_nn]
    have hsum_int : Integrable (fun s ↦ M₁ s + M₂ s + M₃ s) volume :=
      (hM₁_int.add hM₂_int).add hM₃_int
    have hM₁_val : ∫ s : ℝ, M₁ s = Real.pi := by
      dsimp only [M₁]
      rw [integral_indicator measurableSet_Ioo, hint_val]
    have hM₂_le : ∫ s : ℝ, M₂ s ≤ Real.exp (2 * α) / Real.sqrt (2 * α) := by
      dsimp only [M₂]
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      have hint := intervalIntegral_exp_mul_le (a := 0) (b := 1) (by linarith : 0 < 2 * α)
      rw [mul_one] at hint
      calc Real.sqrt (2 * α) * ∫ s in (0 : ℝ)..1, Real.exp (2 * α * s)
          ≤ Real.sqrt (2 * α) * (Real.exp (2 * α) / (2 * α)) :=
            mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)
        _ = Real.exp (2 * α) / Real.sqrt (2 * α) := by
            rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne']
            calc Real.sqrt (2 * α) * (Real.exp (2 * α) / (2 * α)) * Real.sqrt (2 * α)
                = Real.exp (2 * α) * ((Real.sqrt (2 * α) * Real.sqrt (2 * α)) / (2 * α)) := by
                  ring
              _ = Real.exp (2 * α) := by
                  rw [Real.mul_self_sqrt (by positivity), div_self (by positivity), mul_one]
    have hM₃_val : ∫ s : ℝ, M₃ s = Real.sqrt (2 / α) * Real.exp (2 * α) := by
      dsimp only [M₃]
      rw [integral_indicator measurableSet_Ioc, integral_mul_const,
        ← intervalIntegral.integral_of_le hs₀_lt.le,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1,
        sub_self, show (1 - s₀) = 1 / (2 * α) by dsimp only [s₀]; ring,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero,
        div_div_eq_mul_div, div_one, mul_comm _ (2 : ℝ)]
      have h2 : (2 : ℝ) * Real.sqrt (1 / (2 * α)) = Real.sqrt (2 / α) := by
        have hpos_lhs : 0 ≤ (2 : ℝ) * Real.sqrt (1 / (2 * α)) := by positivity
        rw [← Real.sqrt_sq hpos_lhs, mul_pow, Real.sq_sqrt (by positivity)]
        congr 1; field_simp
      rw [h2]
    have hpi_le : Real.pi ≤ Real.exp (2 * α) / Real.sqrt α := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsqrt_le : Real.sqrt α ≤ α := by
        nlinarith only [sq_nonneg (Real.sqrt α - 1), Real.sq_sqrt hα, Real.sqrt_nonneg α, hα_gt]
      have hsum_exp : 1 + 2 * α + (2 * α) ^ 2 / 2 ≤ Real.exp (2 * α) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * α) 3
        simpa [Finset.sum_range_succ, Nat.factorial] using h
      have hpi_a : Real.pi * Real.sqrt α ≤ 4 * α :=
        mul_le_mul (le_of_lt Real.pi_lt_four) hsqrt_le (Real.sqrt_nonneg _) zero_le_four
      have h4a : 4 * α ≤ 1 + 2 * α + (2 * α) ^ 2 / 2 := by
        nlinarith only [sq_nonneg (α - 1)]
      linarith only [hpi_a, h4a, hsum_exp]
    have hM₂_le' : Real.exp (2 * α) / Real.sqrt (2 * α) ≤ Real.exp (2 * α) / Real.sqrt α :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith only [hα_gt]))
    have hM₃_le' : Real.sqrt (2 / α) * Real.exp (2 * α) ≤
        (3 / 2 : ℝ) * (Real.exp (2 * α) / Real.sqrt α) := by
      rw [Real.sqrt_div zero_le_two, show Real.sqrt 2 / Real.sqrt α * Real.exp (2 * α) =
          Real.sqrt 2 * (Real.exp (2 * α) / Real.sqrt α) by ring]
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
        nlinarith only [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hint_total : (∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s)) ≤
        (7 / 2 : ℝ) * (Real.exp (2 * α) / Real.sqrt α) := by
      calc (∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s))
          ≤ ∫ s in Ioo (-1 : ℝ) 1, (M₁ s + M₂ s + M₃ s) :=
            setIntegral_mono_on hf_int hsum_int.integrableOn measurableSet_Ioo hpt
        _ ≤ ∫ s : ℝ, (M₁ s + M₂ s + M₃ s) :=
            setIntegral_le_integral hsum_int
              (Eventually.of_forall fun s ↦ by
                have h1 : 0 ≤ M₁ s := by
                  dsimp only [M₁]
                  exact indicator_nonneg (fun (_ : ℝ) (hx : _ ∈ Ioo (-1 : ℝ) 1) ↦
                    Real.rpow_nonneg (by nlinarith only [hx.1, hx.2]) _) s
                have h2 : 0 ≤ M₂ s := by
                  dsimp only [M₂]
                  exact indicator_nonneg (fun _ _ ↦ by positivity) s
                have h3 : 0 ≤ M₃ s := by
                  dsimp only [M₃]
                  exact indicator_nonneg (fun (_ : ℝ) (hx : _ ∈ Ioc s₀ 1) ↦
                    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _) (Real.exp_pos _).le) s
                exact add_nonneg (add_nonneg h1 h2) h3)
        _ = (∫ s : ℝ, M₁ s) + (∫ s : ℝ, M₂ s) + (∫ s : ℝ, M₃ s) := by
            have h12 : (∫ s : ℝ, M₁ s + M₂ s + M₃ s) =
                (∫ s : ℝ, M₁ s + M₂ s) + ∫ s : ℝ, M₃ s :=
              integral_add (hM₁_int.add hM₂_int) hM₃_int
            have h1 : (∫ s : ℝ, M₁ s + M₂ s) = (∫ s : ℝ, M₁ s) + ∫ s : ℝ, M₂ s :=
              integral_add hM₁_int hM₂_int
            rw [h12, h1]
        _ ≤ Real.pi + Real.exp (2 * α) / Real.sqrt (2 * α) +
              Real.sqrt (2 / α) * Real.exp (2 * α) := by linarith only [hM₁_val, hM₂_le, hM₃_val]
        _ ≤ (7 / 2 : ℝ) * (Real.exp (2 * α) / Real.sqrt α) := by
            linarith only [hpi_le, hM₂_le', hM₃_le']
    have hexp_le : Real.exp (2 * α) ≤ 3 * Real.exp (r - 1) := by
      have h2 := two_mul_add_one_sub_sqrt_le_one hα
      rw [← hr_eq] at h2
      calc Real.exp (2 * α) ≤ Real.exp (1 + (r - 1)) := Real.exp_le_exp.mpr (by linarith only [h2])
        _ = Real.exp 1 * Real.exp (r - 1) := Real.exp_add 1 (r - 1)
        _ ≤ 3 * Real.exp (r - 1) :=
            mul_le_mul_of_nonneg_right exp_one_lt_three.le (Real.exp_pos _).le
    have hr_lt : Real.sqrt r < 2 * Real.sqrt α := by
      have hr3 : r < 3 * α := by
        rw [hr_eq, ← Real.sqrt_sq (by linarith only [hα_gt] : 0 ≤ 3 * α)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hα_gt])
      have hs3 : Real.sqrt 3 < 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      have hsr : Real.sqrt r < Real.sqrt (3 * α) := Real.sqrt_lt_sqrt hr_pos.le hr3
      rw [Real.sqrt_mul (by norm_num)] at hsr
      nlinarith only [hsr, hs3, Real.sqrt_pos.mpr (by linarith only [hα_gt] : 0 < α)]
    have hinv_a : 1 / Real.sqrt α ≤ 2 / Real.sqrt r := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hα_gt])) (Real.sqrt_pos.mpr hr_pos)]
      linarith only [hr_lt]
    have hpi_inv : 1 / Real.pi ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (le_of_lt Real.pi_gt_three)
    calc (1 / Real.pi) *
          ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * α * s)
        ≤ (1 / Real.pi) * ((7 / 2 : ℝ) * (Real.exp (2 * α) / Real.sqrt α)) :=
          mul_le_mul_of_nonneg_left hint_total (by positivity)
      _ ≤ (1 / 3 : ℝ) * ((7 / 2 : ℝ) * (Real.exp (2 * α) * (1 / Real.sqrt α))) := by
          rw [div_eq_mul_one_div (Real.exp (2 * α))]
          exact mul_le_mul_of_nonneg_right hpi_inv (by positivity)
      _ ≤ (1 / 3 : ℝ) * ((7 / 2 : ℝ) * ((3 * Real.exp (r - 1)) * (2 / Real.sqrt r))) := by
          gcongr
      _ = (7 / Real.sqrt r) * Real.exp (r - 1) := by ring
      _ ≤ (12 / Real.sqrt r) * Real.exp (r - 1) := by gcongr; norm_num

/-- Single-shell output density upper bound in dimension `n = 3` with constant `12`. -/
theorem shellOutputDensity_three_le {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P)
    (y : EuclideanSpace ℝ (Fin 3)) :
    shellOutputDensity 3 g P y ≤ pOutShellWithConst 12 3 (g * P) (‖y‖ ^ 2 / 3) := by
  set Q : ℝ := g * P
  set t : ℝ := ‖y‖ ^ 2 / 3
  obtain ⟨hα, hr_ge, hr_pos, hQt_eq, hr_eq⟩ :=
    shellParam_setup (mul_nonneg hg.le hP) (by positivity : 0 ≤ t)
  have hQ : 0 ≤ Q := mul_nonneg hg.le hP
  have ht : 0 ≤ t := by positivity
  set α : ℝ := Real.sqrt (Q * t)
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hgamma3 : Real.Gamma ((3 : ℝ) / 2) /
      (Real.sqrt Real.pi * Real.Gamma (((3 : ℝ) - 1) / 2)) = 1 / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [shellOutputDensity_ge_two_eq_integral_Ioo (by norm_num : 2 ≤ 3) hg.le hP y,
    pOutShellWithConst_eq_factor 12 3 hQ ht]
  rw [Nat.cast_ofNat, hgamma3, show ((3 : ℝ) - 3) / 2 = 0 by norm_num]
  simp only [Real.rpow_zero, one_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (1 / 2 : ℝ) * ∫ s in Ioo (-1 : ℝ) 1, Real.exp (3 * α * s) ≤
      12 * ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-(3 : ℝ) / 2) *
        Real.exp ((3 : ℝ) * (r - 1) / 2)
  have hrhs_eq :
      12 * ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-(3 : ℝ) / 2) *
          Real.exp ((3 : ℝ) * (r - 1) / 2) =
        (12 / (Real.sqrt r * Real.sqrt ((1 + r) / 2))) * Real.exp (3 * (r - 1) / 2) := by
    have h1r : 0 < (1 + r) / 2 := by linarith
    have hpow : ((1 + r) / 2) ^ (-(3 : ℝ) / 2) =
        ((1 + r) / 2)⁻¹ * (Real.sqrt ((1 + r) / 2))⁻¹ := by
      rw [show -(3 : ℝ) / 2 = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num, Real.rpow_add h1r,
        Real.rpow_neg_one, Real.rpow_neg h1r.le, ← Real.sqrt_eq_rpow]
    rw [hpow, show (3 : ℝ) * (r - 1) / 2 = 3 * (r - 1) / 2 by ring]
    field_simp [h1r.ne', (Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr h1r).ne']
  rw [hrhs_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h2α_le_r : 2 * α ≤ r := by
    rw [hr_eq, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * α)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hexp_le : Real.exp (3 * α) ≤ (9 / 2 : ℝ) * Real.exp (3 * (r - 1) / 2) := by
    calc Real.exp (3 * α) ≤ Real.exp (3 / 2 + 3 * (r - 1) / 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 / 2) * Real.exp (3 * (r - 1) / 2) := Real.exp_add _ _
      _ ≤ (9 / 2 : ℝ) * Real.exp (3 * (r - 1) / 2) :=
          mul_le_mul_of_nonneg_right exp_three_halves_lt_nine_halves.le (Real.exp_pos _).le
  rcases le_or_gt α 1 with hα_le | hα_gt
  · have hr_lt : r < 9 / 4 := by
      rw [hr_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hden_lt : Real.sqrt r * Real.sqrt ((1 + r) / 2) < 2 := by
      rw [← Real.sqrt_mul hr_pos.le]
      have hprod : r * ((1 + r) / 2) < 4 := by nlinarith
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r * ((1 + r) / 2)),
        Real.sqrt_nonneg (r * ((1 + r) / 2))]
    have hint_le : (∫ s in (-1 : ℝ)..1, Real.exp (3 * α * s)) ≤ 2 * Real.exp (3 * α) := by
      calc (∫ s in (-1 : ℝ)..1, Real.exp (3 * α * s))
          ≤ ∫ _s in (-1 : ℝ)..1, Real.exp (3 * α) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (intervalIntegrable_const) fun s hs ↦
                Real.exp_le_exp.mpr (by nlinarith [hs.2])
        _ = 2 * Real.exp (3 * α) := by simp; ring
    have hcoeff : (9 / 2 : ℝ) ≤ 12 / (Real.sqrt r * Real.sqrt ((1 + r) / 2)) := by
      rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_pos.mpr (by linarith)))]
      linarith
    calc (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, Real.exp (3 * α * s)
        ≤ (1 / 2 : ℝ) * (2 * Real.exp (3 * α)) := by gcongr
      _ = Real.exp (3 * α) := by ring
      _ ≤ (9 / 2 : ℝ) * Real.exp (3 * (r - 1) / 2) := hexp_le
      _ ≤ (12 / (Real.sqrt r * Real.sqrt ((1 + r) / 2))) * Real.exp (3 * (r - 1) / 2) := by gcongr
  · have hr_lt : r < (9 / 4) * α := by
      rw [hr_eq, ← Real.sqrt_sq (by linarith : 0 ≤ (9 / 4) * α)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hden_lt : Real.sqrt r * Real.sqrt ((1 + r) / 2) < 2 * α := by
      rw [← Real.sqrt_mul hr_pos.le]
      have hprod : r * ((1 + r) / 2) < 4 * α ^ 2 := by nlinarith
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r * ((1 + r) / 2)),
        Real.sqrt_nonneg (r * ((1 + r) / 2))]
    have hint_le : (∫ s in (-1 : ℝ)..1, Real.exp (3 * α * s)) ≤
        Real.exp (3 * α) / (3 * α) := by
      simpa [mul_one] using
        intervalIntegral_exp_mul_le (a := -1) (b := 1) (by linarith : 0 < 3 * α)
    have hcoeff : (3 / (4 * α) : ℝ) ≤ 12 / (Real.sqrt r * Real.sqrt ((1 + r) / 2)) := by
      rw [div_le_div_iff₀ (by positivity)
        (mul_pos (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_pos.mpr (by linarith)))]
      nlinarith
    calc (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, Real.exp (3 * α * s)
        ≤ (1 / 2 : ℝ) * (Real.exp (3 * α) / (3 * α)) := by gcongr
      _ = (1 / (6 * α)) * Real.exp (3 * α) := by ring
      _ ≤ (1 / (6 * α)) * ((9 / 2 : ℝ) * Real.exp (3 * (r - 1) / 2)) := by gcongr
      _ = (3 / (4 * α)) * Real.exp (3 * (r - 1) / 2) := by ring
      _ ≤ (12 / (Real.sqrt r * Real.sqrt ((1 + r) / 2))) * Real.exp (3 * (r - 1) / 2) := by gcongr

end Papers.arxiv_2202_02110
