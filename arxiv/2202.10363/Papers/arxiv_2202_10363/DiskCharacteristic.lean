module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.CampbellCharacteristic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum UcylA Disk Characteristic Function (`arXiv:2202.10363v1`, Section 3.1)

This module formalizes the continuum-azimuth and continuum-radius UcylA characteristic-function
derivations on a finite disk `‖z‖ ≤ Rmax` of Section 3.1 (`Content/CF.tex`, `subsec:UcylA`) for
Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense wireless networks in 5G and
beyond using stochastic geometry* (`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.pgUcylAContinuum`,
  `Papers.arxiv_2202_10363.psiUcylAContinuum`,
  `Papers.arxiv_2202_10363.continuum_prefactor_simplify`,
  `Papers.arxiv_2202_10363.charFun_losInterference_disk_eq_general`,
  `Papers.arxiv_2202_10363.charFun_losInterference_disk_eq_charFun_fading`,
  `Papers.arxiv_2202_10363.charFun_losInterference_disk_eq_psiUcylAContinuum`: repaired
  continuum UcylA characteristic function identities on a disk of radius `Rmax`
  (`eq:CFUcylA`, `eq:PGUcylAAssymptotic`) for general nonnegative fading and constant fading.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:UcylA`: `eq:CFUcylA`, `eq:PGUcylAAssymptotic`.

## Formalization Notes

- Section 3.1 errata counterexamples (`|ω|` vs `ω`, `-2π λ R_max²`, and non-Dirac fading moment
  separation) are formalized in `Papers.arxiv_2202_10363.UcylAErrata`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Repaired continuum UcylA characteristic function (`CF.tex:61`) -/

/-- Repaired continuum `P_G(ω)` (`CF.tex:61`, `eq:PGUcylAAssymptotic`) using `ω` inside
`exp(i ω ξ(r, φ))` instead of `|ω|`. -/
def pgUcylAContinuum (α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) : ℂ :=
  ((2 * b : ℝ) : ℂ) / ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) *
    ∫ r in (0 : ℝ)..Rmax,
      (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUcylAContinuum_def (α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) :
    pgUcylAContinuum α b h βSq Rmax G ω =
      ((2 * b : ℝ) : ℂ) / ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) *
        ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- Repaired continuum UcylA characteristic function (`CF.tex:44, 61`) on the disk `‖z‖ ≤ Rmax`. -/
def psiUcylAContinuum (lam α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylAContinuum α b h βSq Rmax G ω)

theorem psiUcylAContinuum_def (lam α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) :
    psiUcylAContinuum lam α b h βSq Rmax G ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylAContinuum α b h βSq Rmax G ω) := by
  rfl

private lemma circleMap_periodic_two_pi (c : ℂ) (r : ℝ) :
    Function.Periodic (fun φ : ℝ ↦ circleMap c r φ) (2 * Real.pi) := by
  intro φ
  simp only [circleMap]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]

/-- Cancellation identity relating the `cAlpha`-normalized `(1 - i sign ω tan(πα/2))` prefactor
to the continuum `2b / ((-i ω)^α Γ(-α))` prefactor (`CF.tex:61`) for every `ω ≠ 0`. -/
theorem continuum_prefactor_simplify {lam b : ℝ} (hb : 1 < b) {ω : ℝ} (hω : ω ≠ 0) :
    -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
        (((2 * b : ℝ) : ℂ) /
          ((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ)))) =
      ((2 * Real.pi * lam : ℝ) : ℂ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  have h_gam := neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hω
  have h_gam_ne : (-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) ≠ 0 := by
    rw [← neg_ne_zero, h_gam]
    have hre_ne : ((|ω| ^ α / (α * cAlpha α) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (div_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
          (mul_ne_zero hα0.ne' (cAlpha_ne_zero hα0 hα1)))
    have him_ne : 1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
      norm_num at hre
    exact mul_ne_zero hre_ne him_ne
  have h_eq1 :
      ((|ω| ^ α / cAlpha α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
        -((α : ℝ) : ℂ) * ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) := by
    calc
      ((|ω| ^ α / cAlpha α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))
          = (α : ℂ) * (((|ω| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
            push_cast
            field_simp [hα0.ne']
      _ = (α : ℂ) * -((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) := by
            rw [h_gam]
      _ = -((α : ℝ) : ℂ) * ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) := by
            ring
  have h_split_num : -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
      -((Real.pi * lam : ℝ) : ℂ) * (((|ω| ^ α / cAlpha α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
    push_cast
    ring
  rw [h_split_num, h_eq1]
  have hαb : α * b = 1 := inv_mul_cancel₀ hb0.ne'
  have hαbC : (α : ℂ) * (b : ℂ) = 1 := by exact_mod_cast hαb
  have h_cast_gam : ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) =
      (-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ)) := by
    simp [α]
  rw [h_cast_gam]
  calc
    -((Real.pi * lam : ℝ) : ℂ) *
          (-((α : ℝ) : ℂ) *
            ((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ)))) *
          (((2 * b : ℝ) : ℂ) /
            ((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ))))
        = ((Real.pi * lam : ℝ) : ℂ) * (2 * ((α : ℂ) * (b : ℂ))) *
            (((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ))) /
              ((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ)))) := by
          push_cast
          ring
    _ = ((2 * Real.pi * lam : ℝ) : ℂ) := by
          rw [hαbC, div_self (h_cast_gam ▸ h_gam_ne)]
          push_cast
          ring

private lemma disk_polar_fubini_shift (b h βSq Rmax ω : ℝ) {G : ℂ → ℝ} (hG : Measurable G) :
    (∫ r in (0 : ℝ)..Rmax,
      (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
    (∫ r in (0 : ℝ)..Rmax,
      (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) -
      ((Real.pi * Rmax ^ 2 : ℝ) : ℂ) := by
  have h_ang_eq : ∀ r : ℝ,
      (∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) -
        ((2 * Real.pi : ℝ) : ℂ) := by
    intro r
    have h_int_exp : IntervalIntegrable
        (fun φ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)))
        volume (-Real.pi) Real.pi := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
        (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun φ ↦ ?_)
      · exact (measurable_const.mul ((measurable_const.mul ((hG.comp
          (measurable_circleMap 0 r)).pow_const 2)).div measurable_const).complex_ofReal).cexp
      · dsimp only
        rw [show Complex.I * (ω : ℂ) *
              ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
            ((ω * (βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
              Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    rw [intervalIntegral.integral_sub h_int_exp intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have h_per : Function.Periodic
        (fun φ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)))
        (2 * Real.pi) := fun φ ↦ by
      dsimp only
      rw [show circleMap 0 r (φ + 2 * Real.pi) = circleMap 0 r φ from
        circleMap_periodic_two_pi 0 r φ]
    have h_shift := h_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h_shift
    rw [h_shift]
    push_cast
    ring
  have h_sub_in :
      (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      fun r : ℝ ↦ (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) -
        (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
    ext r
    rw [h_ang_eq r, mul_sub]
  have h_int_exp_r : IntervalIntegrable
      (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)))
      volume 0 Rmax := by
    have hm_exp : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 p.1 p.2) ^ 2 / (p.1 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
      have hm_circ : Measurable fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := by
        simp only [circleMap]
        fun_prop
      exact (measurable_const.mul ((measurable_const.mul ((hG.comp hm_circ).pow_const 2)).div
        (((measurable_fst.pow_const 2).add measurable_const).pow_const b)).complex_ofReal).cexp
    have hm_r : Measurable fun r : ℝ ↦ (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.measurable.mul ?_
      have heq : (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) =
          fun r : ℝ ↦ ∫ φ in Set.uIoc 0 (2 * Real.pi),
            Complex.exp (Complex.I * (ω : ℂ) *
              ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
        ext r
        rw [intervalIntegral.integral_of_le (by positivity), Set.uIoc_of_le (by positivity)]
      rw [heq]
      exact hm_exp.stronglyMeasurable.integral_prod_right.measurable
    refine IntervalIntegrable.mono_fun'
      ((continuous_abs.mul_const (2 * Real.pi)).intervalIntegrable 0 Rmax)
      hm_r.aestronglyMeasurable ?_
    filter_upwards with r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h_ang_bd : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ ≤
        2 * Real.pi := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun φ _ ↦ ?_).trans_eq
        ?_
      · rw [show Complex.I * (ω : ℂ) *
              ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
            ((ω * (βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
              Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · rw [sub_zero, abs_of_pos (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left h_ang_bd (abs_nonneg r)
  have h_int_lin : IntervalIntegrable
      (fun r : ℝ ↦ (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) volume 0 Rmax :=
    (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable 0 Rmax
  have h_area : (∫ r in (0 : ℝ)..Rmax, (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
      ((Real.pi * Rmax ^ 2 : ℝ) : ℂ) := by
    have hid : (fun r : ℝ ↦ (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        fun r ↦ ((r * (2 * Real.pi) : ℝ) : ℂ) := by
      ext r; push_cast; rfl
    rw [hid, intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      integral_id]
    push_cast
    ring
  rw [h_sub_in, intervalIntegral.integral_sub h_int_exp_r h_int_lin, h_area]

theorem disk_polar_exponent_eq {lam b h βSq Rmax ω : ℝ} (hb : 1 < b) (hω : ω ≠ 0)
    {G : ℂ → ℝ} (hG : Measurable G) :
    (lam : ℂ) * (∫ r in (0 : ℝ)..Rmax,
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      -((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) -
        ((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          pgUcylAContinuum b⁻¹ b h βSq Rmax G ω := by
  set α : ℝ := b⁻¹
  rw [disk_polar_fubini_shift b h βSq Rmax ω hG, pgUcylAContinuum_def]
  have h_factor := continuum_prefactor_simplify (lam := lam) hb hω
  have h_move_pi :
      (∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ r in (0 : ℝ)..Rmax,
            (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    ring
  rw [h_move_pi]
  have h_factor' :
      -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          (((2 * b : ℝ) : ℂ) /
            ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)))) =
        ((2 * Real.pi * lam : ℝ) : ℂ) := by
    simpa [α, Complex.ofReal_inv] using h_factor
  have h_cancel : ((2 * Real.pi * lam : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (lam : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  set I0 : ℂ := ∫ r in (0 : ℝ)..Rmax,
    (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))
  calc
    (lam : ℂ) * (I0 - ((Real.pi * Rmax ^ 2 : ℝ) : ℂ))
        = (lam : ℂ) * I0 - ((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = ((2 * Real.pi * lam : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I0 -
          ((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) := by rw [h_cancel]
    _ = (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          (((2 * b : ℝ) : ℂ) /
            ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))))) *
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I0 -
          ((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) := by rw [h_factor']
    _ = -((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) -
          ((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ((((2 * b : ℝ) : ℂ) /
              ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)))) *
              (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I0)) := by ring

/-- Repaired general-fading continuum UcylA characteristic function identity (`CF.tex:44, 61`) on
the finite disk `‖z‖ ≤ Rmax` under any nonnegative fading distribution `μβ` with finite
`b⁻¹`-moment. -/
theorem charFun_losInterference_disk_eq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h Rmax : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hR : 0 ≤ Rmax)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h G (ENNReal.ofReal Rmax))) ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              ∫ u : ℝ, pgUcylAContinuum b⁻¹ b h u Rmax G ω ∂μβ) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, ite_eq_left rfl]
    simp
  · rw [charFun_losInterference_disk_eq_polar hlam hb hP hint_β h hG hMG hR ω,
      ite_eq_right hω, ← Complex.exp_add]
    congr 1
    let c₂ : ℂ := ((2 * b : ℝ) : ℂ) /
      ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)))
    have hint_pg : Integrable (fun u : ℝ ↦ pgUcylAContinuum α b h u Rmax G ω) μβ := by
      have hm_r : Measurable fun p : ℝ × ℝ ↦ (p.2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (ω : ℂ) *
              ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
        have h_in_meas : Measurable fun p : ℝ × ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (ω : ℂ) *
              ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
          have heq : (fun p : ℝ × ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) =
              fun p : ℝ × ℝ ↦ ∫ φ in Set.uIoc 0 (2 * Real.pi),
                Complex.exp (Complex.I * (ω : ℂ) *
                  ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
            ext p
            rw [intervalIntegral.integral_of_le (by positivity), Set.uIoc_of_le (by positivity)]
          rw [heq]
          have hm_e : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
              ((q.1.1 * G (circleMap 0 q.1.2 q.2) ^ 2 / (q.1.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
            have hm_circ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ circleMap 0 q.1.2 q.2 := by
              simp only [circleMap]
              fun_prop
            have harg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
                q.1.1 * G (circleMap 0 q.1.2 q.2) ^ 2 / (q.1.2 ^ 2 + h ^ 2) ^ b :=
              ((measurable_fst.comp measurable_fst).mul ((hG.comp hm_circ).pow_const 2)).div
                ((((measurable_snd.comp measurable_fst).pow_const 2).add measurable_const).pow_const
                  b)
            exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp
          exact hm_e.stronglyMeasurable.integral_prod_right.measurable
        exact ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const).mul
          h_in_meas
      have hm_u : Measurable fun u : ℝ ↦ ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
        have heq : (fun u : ℝ ↦ ∫ r in (0 : ℝ)..Rmax,
            (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (ω : ℂ) *
                  ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) =
            fun u : ℝ ↦ ∫ r in Set.uIoc 0 Rmax,
              (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  Complex.exp (Complex.I * (ω : ℂ) *
                    ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
          ext u
          rw [intervalIntegral.integral_of_le hR, Set.uIoc_of_le hR]
        rw [heq]
        exact hm_r.stronglyMeasurable.integral_prod_right.measurable
      have hint_rad : Integrable (fun u : ℝ ↦ ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) μβ := by
        refine (integrable_const (Rmax ^ 2)).mono' hm_u.aestronglyMeasurable ?_
        filter_upwards with u
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Rmax)
          fun r hr ↦ ?_).trans ?_
        · rw [uIoc_of_le hR] at hr
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)]
          have h_ang_bd : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (ω : ℂ) *
                ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ ≤
              2 * Real.pi := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
              fun φ _ ↦ ?_).trans_eq ?_
            · rw [show Complex.I * (ω : ℂ) *
                    ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
                  ((ω * (u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
                    Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            · rw [sub_zero, abs_of_pos (by positivity), one_mul]
          calc
            r * (2 * Real.pi)⁻¹ *
                ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
                  Complex.exp (Complex.I * (ω : ℂ) *
                    ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖
                ≤ r * (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_left h_ang_bd
                (mul_nonneg hr.1.le (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)))
            _ = r := by field_simp [Real.pi_ne_zero]
            _ ≤ Rmax := hr.2
        · rw [sub_zero, abs_of_nonneg hR, sq]
      simpa only [pgUcylAContinuum_def] using hint_rad.const_mul c₂
    have h_ae : ∀ᵐ u ∂μβ,
        (lam : ℂ) * (∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) -
          ((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUcylAContinuum α b h u Rmax G ω := by
      filter_upwards [hμβ] with u hu
      rw [max_eq_left hu]
      simpa only [α, Complex.ofReal_inv] using disk_polar_exponent_eq (lam := lam) hb hω hG
    rw [← integral_const_mul, integral_congr_ae h_ae]
    have h_split :
        (∫ u : ℝ,
          (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) -
            ((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylAContinuum α b h u Rmax G ω) ∂μβ) =
        -((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ) -
          ((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ∫ u : ℝ, pgUcylAContinuum α b h u Rmax G ω ∂μβ := by
      rw [integral_sub (integrable_const _) (hint_pg.const_mul _), integral_const,
        Complex.real_smul, measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one,
        one_mul, integral_const_mul]
    rw [h_split]
    simp only [α]
    ring

/-- Finite-disk general-fading continuum UcylA characteristic function identity (`CF.tex:40, 61`)
expressing the `(r, φ)` integrand in terms of the fading characteristic function `charFun μβ`,
holding for **arbitrary** `b : ℝ` (including `b = 1` in `SystemModel.tex:14`), any nonnegative
fading distribution `μβ`, and any measurable gain `G`. -/
theorem charFun_losInterference_disk_eq_charFun_fading_of_finiteDisk {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h Rmax : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ Rmax)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    {G : ℂ → ℝ} (hG : Measurable G)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h G (ENNReal.ofReal Rmax))) ω =
      Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
        Complex.exp ((lam : ℂ) * ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            MeasureTheory.charFun μβ
              (ω * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b)) := by
  let _ := hP.isProbabilityMeasure
  rw [charFun_losInterference_disk_eq_polar_of_finiteDisk hlam b h hP hG hR ω, ← Complex.exp_add]
  congr 1
  have h_ae : ∀ᵐ u ∂μβ,
      (∫ r in (0 : ℝ)..Rmax,
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      (∫ r in (0 : ℝ)..Rmax,
        (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) -
        ((Real.pi * Rmax ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hμβ] with u hu
    rw [max_eq_left hu]
    exact disk_polar_fubini_shift b h u Rmax ω hG
  let F : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (ω : ℂ) *
      ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))
  have hF_meas : Measurable F := by
    refine (Complex.continuous_ofReal.measurable.comp measurable_snd).mul ?_
    have heq : (fun p : ℝ × ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) =
        fun p : ℝ × ℝ ↦ ∫ φ in Set.uIoc 0 (2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((p.1 * G (circleMap 0 p.2 φ) ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
      ext p
      rw [intervalIntegral.integral_of_le (by positivity), Set.uIoc_of_le (by positivity)]
    rw [heq]
    have hm_e : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
        ((q.1.1 * G (circleMap 0 q.1.2 q.2) ^ 2 / (q.1.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
      have hm_circ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ circleMap 0 q.1.2 q.2 := by
        simp only [circleMap]
        fun_prop
      have harg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          q.1.1 * G (circleMap 0 q.1.2 q.2) ^ 2 / (q.1.2 ^ 2 + h ^ 2) ^ b :=
        ((measurable_fst.comp measurable_fst).mul ((hG.comp hm_circ).pow_const 2)).div
          ((((measurable_snd.comp measurable_fst).pow_const 2).add measurable_const).pow_const b)
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp
    exact hm_e.stronglyMeasurable.integral_prod_right.measurable
  have hF_bd : ∀ u r : ℝ, r ∈ Ioc 0 Rmax → ‖F (u, r)‖ ≤ 2 * Real.pi * Rmax := by
    intro u r hr
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have h_ang_bd : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω : ℂ) *
          ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ ≤
        2 * Real.pi := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun φ _ ↦ ?_).trans_eq
        ?_
      · rw [show Complex.I * (ω : ℂ) *
              ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
            ((ω * (u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
              Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · rw [sub_zero, abs_of_pos (by positivity), one_mul]
    calc
      r * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω : ℂ) *
            ((u * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖
          ≤ Rmax * (2 * Real.pi) := mul_le_mul hr.2 h_ang_bd (norm_nonneg _) hR
      _ = 2 * Real.pi * Rmax := by ring
  have hF_prod : Integrable F (μβ.prod (volume.restrict (Ioc 0 Rmax))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 Rmax)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards with u
      refine (integrableOn_const (C := 2 * Real.pi * Rmax)
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hF_bd u r hr
    · refine (integrable_const (2 * Real.pi * Rmax * Rmax)).mono' ?_ ?_
      · exact (hF_meas.norm.stronglyMeasurable :
          StronglyMeasurable (Function.uncurry fun u r ↦ ‖F (u, r)‖)).integral_prod_right
            |>.aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have h_le : ∫ r in Ioc 0 Rmax, ‖F (u, r)‖ ≤
            ∫ _ in Ioc 0 Rmax, (2 * Real.pi * Rmax) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun r hr ↦ hF_bd u r hr
          · refine (integrableOn_const (C := 2 * Real.pi * Rmax)
              (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
              (hF_meas.norm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hF_bd u r hr
          · exact integrableOn_const
              (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hR] at h_le
        linarith
  have hF_int_u : Integrable (fun u : ℝ ↦ ∫ r in (0 : ℝ)..Rmax, F (u, r)) μβ := by
    simpa only [F, intervalIntegral.integral_of_le hR] using hF_prod.integral_prod_left
  have h_swap1 :
      (∫ u : ℝ, (∫ r in (0 : ℝ)..Rmax, F (u, r)) ∂μβ) =
        ∫ r in (0 : ℝ)..Rmax, (∫ u : ℝ, F (u, r) ∂μβ) := by
    simp_rw [intervalIntegral.integral_of_le hR]
    exact integral_integral_swap (f := fun u r ↦ F (u, r)) hF_prod
  have h_swap2 : ∀ r : ℝ,
      (∫ u : ℝ, F (u, r) ∂μβ) =
        (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          MeasureTheory.charFun μβ (ω * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) := by
    intro r
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    let E : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (ω : ℂ) *
      ((p.1 * G (circleMap 0 r p.2) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))
    have hE_meas : Measurable E := by
      have harg : Measurable fun p : ℝ × ℝ ↦
          p.1 * G (circleMap 0 r p.2) ^ 2 / (r ^ 2 + h ^ 2) ^ b :=
        (measurable_fst.mul ((hG.comp ((measurable_circleMap 0 r).comp measurable_snd)).pow_const
          2)).div measurable_const
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp
    have hE_prod : Integrable E (μβ.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (1 : ℝ)).mono' hE_meas.aestronglyMeasurable ?_
      filter_upwards with p
      dsimp only [E]
      rw [show Complex.I * (ω : ℂ) *
            ((p.1 * G (circleMap 0 r p.2) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
          ((ω * (p.1 * G (circleMap 0 r p.2) ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    change (∫ u : ℝ, (∫ φ in Ioc 0 (2 * Real.pi), E (u, φ)) ∂μβ) =
      ∫ φ in Ioc 0 (2 * Real.pi),
        MeasureTheory.charFun μβ (ω * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b)
    rw [integral_integral_swap (f := fun u φ ↦ E (u, φ)) hE_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    rw [MeasureTheory.charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [E]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae h_ae, integral_sub hF_int_u (integrable_const _), integral_const,
    Complex.real_smul, measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one,
    one_mul, h_swap1]
  have h_congr_r :
      (∫ r in (0 : ℝ)..Rmax, (∫ u : ℝ, F (u, r) ∂μβ)) =
        ∫ r in (0 : ℝ)..Rmax, (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          MeasureTheory.charFun μβ (ω * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b) :=
    intervalIntegral.integral_congr fun r _ ↦ h_swap2 r
  rw [h_congr_r, mul_sub]
  push_cast
  ring

/-- Campbell-Fubini continuum UcylA characteristic function identity (`CF.tex:40, 61`) expressing
the `(r, φ)` integrand in terms of the fading characteristic function `charFun μβ`. -/
theorem charFun_losInterference_disk_eq_charFun_fading {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h Rmax : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ Rmax)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    {G : ℂ → ℝ} (hG : Measurable G)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h G (ENNReal.ofReal Rmax))) ω =
      Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
        Complex.exp ((lam : ℂ) * ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            MeasureTheory.charFun μβ
              (ω * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b)) :=
  charFun_losInterference_disk_eq_charFun_fading_of_finiteDisk hlam hR hμβ hG hP ω

/-- Exact continuum UcylA characteristic function identity (`CF.tex:44, 61`, repaired) for any
bounded measurable array gain `G : ℂ → ℝ` (including `planarUcylAGain Nc Nv φ₀ θ₀ h`) on the
finite disk `‖z‖ ≤ Rmax` with constant fading `|β|² = βSq`. -/
theorem charFun_losInterference_disk_eq_psiUcylAContinuum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h βSq Rmax : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hβ : 0 ≤ βSq) (hR : 0 ≤ Rmax)
    {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h G (ENNReal.ofReal Rmax))) ω =
      psiUcylAContinuum lam b⁻¹ b h βSq Rmax G ω := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ α) (Measure.dirac βSq) :=
    integrable_dirac (by simp)
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, psiUcylAContinuum_def, ite_eq_left rfl]
    simp
  · rw [charFun_losInterference_disk_eq_polar hlam hb hP hint_β h hG hMG hR ω,
      psiUcylAContinuum_def, ite_eq_right hω, ← Complex.exp_add]
    congr 1
    rw [integral_dirac _ βSq, max_eq_left hβ, disk_polar_exponent_eq (lam := lam) hb hω hG]
    simp only [α]
    ring

end Papers.arxiv_2202_10363
