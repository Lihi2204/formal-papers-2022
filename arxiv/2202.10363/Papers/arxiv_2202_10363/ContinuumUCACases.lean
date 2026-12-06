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

public import Papers.arxiv_2202_10363.ArrayCases
public import Papers.arxiv_2202_10363.MultipathMRC

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Continuum UCA and Point Antenna Cases (`arXiv:2202.10363v1`, Section 3.2)

This module formalizes the continuum-azimuth UCA and single-element point antenna characteristic
functions for `h > 0` (for both general positive fading distributions and constant fading), the
`h → 0⁺` skewed-stable limit, and disproofs of the paper's `|ω|` sectored and point-antenna
formulas (`Content/CF.tex`, `subsec:SpecificCases`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.pgUCAContinuum`,
  `Papers.arxiv_2202_10363.pgUCAContinuum_eq_zero_two_pi`,
  `Papers.arxiv_2202_10363.psiUCAContinuum`,
  `Papers.arxiv_2202_10363.charFun_losInterference_ucaContinuum_eq_general`,
  `Papers.arxiv_2202_10363.charFun_losInterference_ucaContinuum_eq_psiUCAContinuum`:
  repaired continuum UCA characteristic functions for `h > 0` (`eq:CFUCA_h>0`,
  `eq:PGUCAAsymptotic`).
- `Papers.arxiv_2202_10363.psiPointAntenna`,
  `Papers.arxiv_2202_10363.charFun_losInterference_point_eq_general`,
  `Papers.arxiv_2202_10363.charFun_losInterference_point_eq_psiPointAntenna`,
  `Papers.arxiv_2202_10363.charFun_losInterference_pointGain_eq_psiPointAntenna`,
  `Papers.arxiv_2202_10363.tendsto_psiPointAntenna_zero_right`,
  `Papers.arxiv_2202_10363.erratum_cfPointAntenna_abs_omega_not_charFun`,
  `Papers.arxiv_2202_10363.erratum_pgUCASummation_abs_omega_not_charFun`:
  repaired point-antenna characteristic functions (`eq:CFpoint_antenna_h>0`), the `h → 0⁺` limit,
  and disproofs showing `1 < ‖·‖` for `|ω|` in `eq:PGUCASummation` and `eq:CFpoint_antenna_h>0`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:SpecificCases`: `eq:CFUCA_h>0`, `eq:PGUCASummation`,
  `eq:PGUCAAsymptotic`, `eq:CFpoint_antenna_h>0`.

## Formalization Notes

- `eq:PGUCASummation` (`CF.tex:113`), `eq:PGUCAAsymptotic` (`CF.tex:117`), and
  `eq:CFpoint_antenna_h>0` (`CF.tex:156`) write `|ω|` rather than `ω` inside `P(-α, -i ω ...)`;
  `erratum_cfPointAntenna_abs_omega_not_charFun` and `erratum_pgUCASummation_abs_omega_not_charFun`
  prove the `|ω|` formulas exceed `1` in modulus at `ω = -1` and cannot be characteristic
  functions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Continuum UCA characteristic function for `h > 0` (`eq:PGUCAAsymptotic`) -/

/-- Repaired continuum UCA `P_{G_c}(ω)` (`CF.tex:117`, `eq:PGUCAAsymptotic`) using `ω` inside
`P(-α, -i ω ...)` over `[-π, π]`. -/
def pgUCAContinuum (α b h βSq : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ((βSq ^ α / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ φ in (-Real.pi)..Real.pi,
      ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUCAContinuum_def (α b h βSq : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) :
    pgUCAContinuum α b h βSq Gc ω =
      ((βSq ^ α / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (-Real.pi)..Real.pi,
          ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- For `2π`-periodic `Gc`, `pgUCAContinuum` equals the `[0, 2π]` integral form of
`eq:PGUCAAsymptotic` (`CF.tex:117`). -/
theorem pgUCAContinuum_eq_zero_two_pi {Gc : ℝ → ℝ} (hper : Function.Periodic Gc (2 * Real.pi))
    (α b h βSq ω : ℝ) :
    pgUCAContinuum α b h βSq Gc ω =
      ((βSq ^ α / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  have hper_f : Function.Periodic (fun φ : ℝ ↦
      ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))) (2 * Real.pi) := fun φ ↦ by
    dsimp only
    rw [hper φ]
  have hshift := hper_f.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [pgUCAContinuum_def, hshift]

/-- Repaired continuum UCA characteristic function (`CF.tex:109, 117`, `eq:CFUCA_h>0`). -/
def psiUCAContinuum (lam α b h βSq : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        pgUCAContinuum α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiUCAContinuum_def (lam α b h βSq : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) :
    psiUCAContinuum lam α b h βSq Gc ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUCAContinuum α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

private lemma ucaContinuum_polar_fubini_r_phi {b h u ω : ℝ} (hb : 1 < b) (hu : 0 ≤ u)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG) :
    ((∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      ∫ φ in Ioc (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), (r : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∧
      Integrable (fun φ : ℝ ↦ ∫ r in Ioi (0 : ℝ), (r : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
        (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let F : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
    ((u * Gc p.2 ^ 2 / (p.1 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
  have hF_meas : Measurable F := by
    refine (Complex.continuous_ofReal.measurable.comp measurable_fst).mul ?_
    have harg : Measurable fun p : ℝ × ℝ ↦
        u * Gc p.2 ^ 2 / (p.1 ^ 2 + h ^ 2) ^ b :=
      (measurable_const.mul ((hGc.comp measurable_snd).pow_const 2)).div
        (((measurable_fst.pow_const 2).add measurable_const).pow_const b)
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp.sub
      measurable_const
  have hF_dom : IntegrableOn (fun r : ℝ ↦
      (r : ℝ) * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2) (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ ↦
        (r : ℝ) * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2) (Ioc 0 1) := by
      refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
        ((measurable_id.mul (((measurable_const.div (((measurable_id.pow_const 2).add
          measurable_const).pow_const b))).min measurable_const)).aestronglyMeasurable.restrict)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (le_min (by positivity) zero_le_two))]
      calc
        r * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2
            ≤ 1 * 2 :=
          mul_le_mul hr.2 (min_le_right _ _) (le_min (by positivity) zero_le_two) zero_le_one
        _ = 2 := one_mul 2
    have h2 : IntegrableOn (fun r : ℝ ↦
        (r : ℝ) * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1)
        one_pos).const_mul (|ω| * u * MG ^ 2)).mono'
        ((measurable_id.mul (((measurable_const.div (((measurable_id.pow_const 2).add
          measurable_const).pow_const b))).min measurable_const)).aestronglyMeasurable.restrict)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_of_nonneg (mul_nonneg hr0.le (le_min (by positivity) zero_le_two))]
      have hle_den : r ^ (2 * b) ≤ (r ^ 2 + h ^ 2) ^ b := by
        calc
          r ^ (2 * b) = (r ^ 2) ^ b := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; simp
          _ ≤ (r ^ 2 + h ^ 2) ^ b :=
            Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) hb0.le
      calc
        r * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2
            ≤ r * (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hr0.le
        _ ≤ r * (|ω| * u * MG ^ 2 / r ^ (2 * b)) := by gcongr
        _ = |ω| * u * MG ^ 2 * (r ^ (1 : ℝ) * r ^ (-(2 * b))) := by
          rw [div_eq_mul_inv, Real.rpow_neg hr0.le, Real.rpow_one]; ring
        _ = |ω| * u * MG ^ 2 * r ^ (1 - 2 * b) := by
          rw [← Real.rpow_add hr0, sub_eq_add_neg]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have hF_bd : ∀ r : ℝ, 0 < r → ∀ φ : ℝ,
      ‖F (r, φ)‖ ≤ r * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2 := by
    intro r hr φ
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have hz : (-Complex.I * (((ω * (u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))).re = 0 := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hmin := Complex.norm_exp_neg_sub_one_le_min hz.symm.le
    have harg : -(-Complex.I * (((ω * (u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))) =
        Complex.I * (ω : ℂ) * ((u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
      push_cast; ring
    have hθ : ‖-Complex.I * (((ω * (u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))‖ ≤
        |ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        ← mul_div_assoc, abs_div, abs_mul, abs_mul, abs_of_nonneg hu,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), ← mul_assoc]
      have hGsq : |Gc φ ^ 2| ≤ MG ^ 2 := by
        rw [abs_sq, ← sq_abs (Gc φ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMG φ) 2
      gcongr
    rw [harg] at hmin
    exact hmin.trans (min_le_min hθ le_rfl)
  have hF_prod : Integrable F
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      refine (integrableOn_const (C := 2 * r) (hs := by simp [Real.volume_Ioc])).mono'
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with φ
      exact (hF_bd r hr φ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le |>.trans_eq
        (mul_comm r 2))
    · refine (hF_dom.const_mul (2 * Real.pi)).mono' ?_ ?_
      · exact (hF_meas.norm.stronglyMeasurable :
          StronglyMeasurable (Function.uncurry fun r φ ↦ ‖F (r, φ)‖)).integral_prod_right
            |>.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have h_le : ∫ φ in Ioc (-Real.pi) Real.pi, ‖F (r, φ)‖ ≤
            ∫ _ in Ioc (-Real.pi) Real.pi,
              r * min (|ω| * u * MG ^ 2 / (r ^ 2 + h ^ 2) ^ b) 2 := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun φ _ ↦ hF_bd r hr φ
          · refine (integrableOn_const (C := 2 * r) (hs := by simp [Real.volume_Ioc])).mono'
              (hF_meas.norm.comp
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
            filter_upwards with φ
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (hF_bd r hr φ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
              |>.trans_eq (mul_comm r 2))
          · exact integrableOn_const (hs := by simp [Real.volume_Ioc])
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
          ← two_mul, ENNReal.toReal_ofReal (by positivity)] at h_le
        exact h_le
  have h_inner_eq : EqOn
      (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
      (fun r : ℝ ↦ ∫ φ in Ioc (-Real.pi) Real.pi, F (r, φ))
      (Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only [F]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have harg : Complex.arg (circleMap 0 r φ) = φ := by
      simpa [circleMap, Complex.exp_mul_I] using
        Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
    simp [azimuthArrayGain_def, harg]
  refine ⟨?_, hF_prod.integral_prod_right⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h_inner_eq]
  change (∫ r in Ioi (0 : ℝ), ∫ φ in Ioc (-Real.pi) Real.pi, F (r, φ)) = _
  exact integral_integral_swap (f := fun r φ ↦ F (r, φ)) hF_prod

private lemma ucaContinuum_polar_exponent_eq {lam b h u : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hu : 0 < u) {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hGc_ne : ∀ᵐ φ ∂volume.restrict (Ioc (-Real.pi) Real.pi), Gc φ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    (lam : ℂ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
        pgUCAContinuum b⁻¹ b h u Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  obtain ⟨h_swap, hint_phi⟩ := ucaContinuum_polar_fubini_r_phi hb hu.le hGc hMG
  have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
  have h_phi_ae : ∀ᵐ φ ∂volume.restrict (Ioc (-Real.pi) Real.pi),
      (∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        ((h ^ 2 / 2 : ℝ) : ℂ) -
          ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) := by
    filter_upwards [hGc_ne] with φ hφ_ne
    have h1 := integral_Ioi_polar_exp_sub_one hb hh hω hu hφ_ne
    rwa [← h_c] at h1
  have hint_rhs : Integrable (fun φ : ℝ ↦ ((h ^ 2 / 2 : ℝ) : ℂ) -
      ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    hint_phi.congr h_phi_ae
  have hint_main : Integrable (fun φ : ℝ ↦
      ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    have hdiff := (integrable_const ((h ^ 2 / 2 : ℝ) : ℂ)).sub hint_rhs
    exact hdiff.congr (ae_of_all _ fun φ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [h_swap, integral_congr_ae h_phi_ae,
    integral_sub (integrableOn_const (hs := by simp [Real.volume_Ioc])) hint_main]
  have h_c1 : (∫ _ in Ioc (-Real.pi) Real.pi, ((h ^ 2 / 2 : ℝ) : ℂ)) =
      ((2 * Real.pi * (h ^ 2 / 2) : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
      ← two_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  have h_c2 : (∫ φ in Ioc (-Real.pi) Real.pi,
      ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))) =
      (((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
      ∫ φ in Ioc (-Real.pi) Real.pi,
        ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    push_cast
    ring
  rw [h_c1, h_c2, pgUCAContinuum_def,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast [α]
  field_simp [hpi]
  ring

private lemma ucaContinuum_J_prod {b h : ℝ} (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (ω : ℝ) :
    let J : ℝ × ℝ → ℂ := fun p ↦ ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((max p.1 0 * Gc p.2 ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
    Integrable J (μβ.prod (volume.restrict (Ioc (-Real.pi) Real.pi))) ∧
      (∫ u : ℝ, (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∂μβ) =
        ∫ φ in Ioc (-Real.pi) Real.pi, (∫ u : ℝ, J (u, φ) ∂μβ) := by
  intro J
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hJ_meas : Measurable J := by
    have hm_e : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.2 : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((max q.1.1 0 * Gc q.1.2 ^ 2 / (q.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
      refine (Complex.continuous_ofReal.measurable.comp measurable_snd).mul ?_
      have harg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          max q.1.1 0 * Gc q.1.2 ^ 2 / (q.2 ^ 2 + h ^ 2) ^ b :=
        (((measurable_fst.comp measurable_fst).max measurable_const).mul
          ((hGc.comp (measurable_snd.comp measurable_fst)).pow_const 2)).div
          (((measurable_snd.pow_const 2).add measurable_const).pow_const b)
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp.sub
        measurable_const
    exact hm_e.stronglyMeasurable.integral_prod_right.measurable
  let MG0 : ℝ := |MG|
  have hGc_MG0 : ∀ φ, |Gc φ| ≤ MG0 := fun φ ↦ (hMG φ).trans (le_abs_self MG)
  let G0 : ℂ → ℝ := fun _ ↦ MG0
  have hG0_bd : ∀ z, |G0 z| ≤ MG0 := fun _ ↦ le_of_eq (abs_of_nonneg (abs_nonneg MG))
  have hk_int : Integrable (fun p : ℂ × ℝ ↦ min |pathLossKernel b h G0 ⊤ p| 1)
      ((volume : Measure ℂ).prod μβ) := by
    have hk1 := integrable_min_pathLossKernel (lam := 1) zero_le_one hb hint_β h measurable_const
      hG0_bd ⊤
    rw [planarMarkedIntensity_def, ENNReal.ofReal_one, one_smul] at hk1
    exact hk1
  let B : ℝ → ℝ := fun u ↦ ∫ z : ℂ, min |pathLossKernel b h G0 ⊤ (z, u)| 1 ∂volume
  have hB_int : Integrable B μβ := hk_int.integral_prod_right
  have h_dom_int : ∀ u : ℝ, IntegrableOn (fun r : ℝ ↦
      (r : ℝ) * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1) (Ioi 0) := by
    intro u
    have h1 : IntegrableOn (fun r : ℝ ↦
        (r : ℝ) * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1) (Ioc 0 1) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
        ((measurable_id.mul (((measurable_const.div (((measurable_id.pow_const 2).add
          measurable_const).pow_const b))).min measurable_const)).aestronglyMeasurable.restrict)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (le_min (by positivity) zero_le_one))]
      calc
        r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1 ≤ 1 * 1 :=
          mul_le_mul hr.2 (min_le_right _ _) (le_min (by positivity) zero_le_one) zero_le_one
        _ = 1 := one_mul 1
    have h2 : IntegrableOn (fun r : ℝ ↦
        (r : ℝ) * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1)
        one_pos).const_mul (max u 0 * MG0 ^ 2)).mono'
        ((measurable_id.mul (((measurable_const.div (((measurable_id.pow_const 2).add
          measurable_const).pow_const b))).min measurable_const)).aestronglyMeasurable.restrict)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_of_nonneg (mul_nonneg hr0.le (le_min (by positivity) zero_le_one))]
      have hle_den : r ^ (2 * b) ≤ (r ^ 2 + h ^ 2) ^ b := by
        calc
          r ^ (2 * b) = (r ^ 2) ^ b := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; simp
          _ ≤ (r ^ 2 + h ^ 2) ^ b :=
            Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) hb0.le
      calc
        r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1
            ≤ r * (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hr0.le
        _ ≤ r * (max u 0 * MG0 ^ 2 / r ^ (2 * b)) := by gcongr
        _ = max u 0 * MG0 ^ 2 * (r ^ (1 : ℝ) * r ^ (-(2 * b))) := by
          rw [div_eq_mul_inv, Real.rpow_neg hr0.le, Real.rpow_one]; ring
        _ = max u 0 * MG0 ^ 2 * r ^ (1 - 2 * b) := by
          rw [← Real.rpow_add hr0, sub_eq_add_neg]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have h_min_scale : ∀ x : ℝ, 0 ≤ x → min (|ω| * x) 2 ≤ max |ω| 2 * min x 1 := by
    intro x hx
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    · rw [min_eq_right hx1, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  have hB_u_bd : ∀ᵐ u ∂μβ, ∀ φ : ℝ, ‖J (u, φ)‖ ≤ (max |ω| 2 / (2 * Real.pi)) * B u := by
    filter_upwards [hk_int.prod_left_ae] with u hu_int φ
    have hB_eq : B u = (2 * Real.pi) *
        ∫ r in Ioi (0 : ℝ), r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1 := by
      dsimp only [B]
      rw [hu_int.integral_eq_integral_circleMap 0]
      have h_congr : EqOn
          (fun r : ℝ ↦ r • ∫ ψ in (-Real.pi)..Real.pi,
            min |pathLossKernel b h G0 ⊤ (circleMap 0 r ψ, u)| 1)
          (fun r : ℝ ↦ (2 * Real.pi) * (r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1))
          (Ioi 0) := by
        intro r _
        dsimp only
        have h_cst : ∀ ψ : ℝ,
            min |pathLossKernel b h G0 ⊤ (circleMap 0 r ψ, u)| 1 =
              min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1 := fun ψ ↦ by
          have hnn : 0 ≤ max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b := by positivity
          simp [pathLossKernel_def, G0, norm_circleMap_zero, abs_of_nonneg hnn]
        simp_rw [h_cst, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_const_mul]
    have hJ_le : ‖J (u, φ)‖ ≤ max |ω| 2 *
        ∫ r in Ioi (0 : ℝ), r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_polar_exp_sub_one hb).norm
        ((h_dom_int u).const_mul (max |ω| 2)) measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        mul_left_comm (max |ω| 2) r]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have hz : (-Complex.I * (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))).re =
          0 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hmin := Complex.norm_exp_neg_sub_one_le_min hz.symm.le
      have harg : -(-Complex.I * (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))) =
          Complex.I * (ω : ℂ) * ((max u 0 * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
        push_cast; ring
      have hθ : ‖-Complex.I * (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))‖ ≤
          |ω| * (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_div, abs_mul, abs_of_nonneg (le_max_right u 0),
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        have hGsq : |Gc φ ^ 2| ≤ MG0 ^ 2 := by
          rw [abs_sq, ← sq_abs (Gc φ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hGc_MG0 φ) 2
        gcongr
      rw [harg] at hmin
      exact (hmin.trans (min_le_min hθ le_rfl)).trans (h_min_scale _ (by positivity))
    rw [hB_eq]
    calc
      ‖J (u, φ)‖ ≤ max |ω| 2 *
          ∫ r in Ioi (0 : ℝ), r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1 := hJ_le
      _ = (max |ω| 2 / (2 * Real.pi)) * ((2 * Real.pi) *
          ∫ r in Ioi (0 : ℝ), r * min (max u 0 * MG0 ^ 2 / (r ^ 2 + h ^ 2) ^ b) 1) := by
        field_simp [Real.pi_ne_zero]
  have hJ_prod : Integrable J (μβ.prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    rw [integrable_prod_iff hJ_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hB_u_bd] with u hu
      refine (integrableOn_const (C := (max |ω| 2 / (2 * Real.pi)) * B u)
        (hs := by simp [Real.volume_Ioc])).mono'
        (hJ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with φ
      exact hu φ
    · refine (hB_int.const_mul (max |ω| 2)).mono' ?_ ?_
      · exact (hJ_meas.norm.stronglyMeasurable :
          StronglyMeasurable (Function.uncurry fun u φ ↦ ‖J (u, φ)‖)).integral_prod_right
            |>.aestronglyMeasurable
      · filter_upwards [hB_u_bd] with u hu
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have h_le : ∫ φ in Ioc (-Real.pi) Real.pi, ‖J (u, φ)‖ ≤
            ∫ _ in Ioc (-Real.pi) Real.pi, (max |ω| 2 / (2 * Real.pi)) * B u := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun φ _ ↦ hu φ
          refine (integrableOn_const (C := (max |ω| 2 / (2 * Real.pi)) * B u)
            (hs := by simp [Real.volume_Ioc])).mono'
            (hJ_meas.norm.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with φ
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hu φ
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
          ← two_mul, ENNReal.toReal_ofReal (by positivity)] at h_le
        refine h_le.trans_eq ?_
        field_simp [Real.pi_ne_zero]
  have h_u_swap_eq : ∀ᵐ u ∂μβ,
      (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        ∫ φ in Ioc (-Real.pi) Real.pi, J (u, φ) := by
    filter_upwards [hμβ] with u hu
    have h_fub := (ucaContinuum_polar_fubini_r_phi (h := h) (ω := ω) hb hu hGc hMG).1
    simpa only [J, max_eq_left hu] using h_fub
  refine ⟨hJ_prod, ?_⟩
  calc
    (∫ u : ℝ, (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∂μβ)
        = ∫ u : ℝ, (∫ φ in Ioc (-Real.pi) Real.pi, J (u, φ)) ∂μβ :=
      integral_congr_ae h_u_swap_eq
    _ = ∫ φ in Ioc (-Real.pi) Real.pi, (∫ u : ℝ, J (u, φ) ∂μβ) :=
      integral_integral_swap (f := fun u φ ↦ J (u, φ)) hJ_prod

/-- Repaired general-fading continuum UCA characteristic function (`CF.tex:109, 117`,
`eq:CFUCA_h>0`, `eq:PGUCAAsymptotic`) under any fading distribution `μβ` supported on `(0, ∞)`
with finite `b⁻¹`-moment. -/
theorem charFun_losInterference_ucaContinuum_eq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 < u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hGc_ne : ∀ᵐ φ ∂volume.restrict (Ioc (-Real.pi) Real.pi), Gc φ ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (-Real.pi)..Real.pi,
              ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                ∫ u : ℝ, ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  let _ := hP.isProbabilityMeasure
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hI_meas := measurable_losInterference hP.measurable b h (measurable_azimuthArrayGain hGc) ⊤
    have h0 : P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤) = Measure.dirac 0 := by
      have hc := fun t ↦ charFun_losInterference_top_eq_polar (le_rfl) hb hP hint_β h
        (measurable_azimuthArrayGain hGc) (abs_azimuthArrayGain_le hMG) t
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [hc t, MeasureTheory.charFun_dirac]
      simp
    simp [h0, MeasureTheory.charFun_dirac]
  · have hb0 : 0 < b := zero_lt_one.trans hb
    set α : ℝ := b⁻¹
    have hα0 : 0 < α := inv_pos.mpr hb0
    have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
    have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
    have hG_meas := measurable_azimuthArrayGain hGc
    have hG_bd := abs_azimuthArrayGain_le hMG
    rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β h hG_meas hG_bd ω]
    congr 1
    let J : ℝ × ℝ → ℂ := fun p ↦ ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((max p.1 0 * Gc p.2 ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
    obtain ⟨hJ_prod, hJ_swap⟩ :=
      ucaContinuum_J_prod (h := h) hb (hμβ.mono fun _ hu ↦ hu.le) hint_β hGc hMG ω
    rw [hJ_swap]
    have h_phi_ae : ∀ᵐ φ ∂volume.restrict (Ioc (-Real.pi) Real.pi),
        (∫ u : ℝ, J (u, φ) ∂μβ) =
          ((h ^ 2 / 2 : ℝ) : ℂ) -
            ((1 / (2 * cAlpha α) * |ω| ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ := by
      filter_upwards [hGc_ne] with φ hφ_ne
      have hint_u : Integrable (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))) μβ := by
        have h1 := integrable_u_rpow_regularizedLowerGamma hb hh hω hφ_ne hμβ hint_β
        rwa [← h_c] at h1
      have h_u_ae : ∀ᵐ u ∂μβ, J (u, φ) =
          ((h ^ 2 / 2 : ℝ) : ℂ) -
            ((1 / (2 * cAlpha α) * |ω| ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ))) := by
        filter_upwards [hμβ] with u hu
        dsimp only [J]
        rw [max_eq_left hu.le]
        have h1 := integral_Ioi_polar_exp_sub_one hb hh hω hu hφ_ne
        rw [← h_c] at h1
        rw [h1]
        simp only [α]
        push_cast
        ring
      rw [integral_congr_ae h_u_ae, integral_sub (integrable_const _) (hint_u.const_mul _),
        integral_const, Complex.real_smul, measureReal_def, measure_univ, ENNReal.toReal_one,
        Complex.ofReal_one, one_mul, integral_const_mul]
    have hint_phi : Integrable (fun φ : ℝ ↦ ∫ u : ℝ, J (u, φ) ∂μβ)
        (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      hJ_prod.integral_prod_right
    have hint_rhs : Integrable (fun φ : ℝ ↦
        ((h ^ 2 / 2 : ℝ) : ℂ) -
          ((1 / (2 * cAlpha α) * |ω| ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)
        (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      hint_phi.congr h_phi_ae
    have hint_main : Integrable (fun φ : ℝ ↦
        ((1 / (2 * cAlpha α) * |ω| ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)
        (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
      have hdiff := (integrable_const ((h ^ 2 / 2 : ℝ) : ℂ)).sub hint_rhs
      exact hdiff.congr (ae_of_all _ fun φ ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [integral_congr_ae h_phi_ae,
      integral_sub (integrableOn_const (hs := by simp [Real.volume_Ioc])) hint_main]
    have h_c1 : (∫ _ in Ioc (-Real.pi) Real.pi, ((h ^ 2 / 2 : ℝ) : ℂ)) =
        ((2 * Real.pi * (h ^ 2 / 2) : ℝ) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
        ← two_mul, ENNReal.toReal_ofReal (by positivity)]
      push_cast
      ring
    have h_c2 : (∫ φ in Ioc (-Real.pi) Real.pi,
        ((1 / (2 * cAlpha α) * |ω| ^ α * |Gc φ| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) =
        (((1 / (2 * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
        ∫ φ in Ioc (-Real.pi) Real.pi, ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
          ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
      push_cast
      ring
    rw [h_c1, h_c2,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast [α]
    field_simp [hpi]
    ring

/-- Repaired continuum UCA characteristic function identity (`CF.tex:109, 117`, `eq:CFUCA_h>0`,
`eq:PGUCAAsymptotic`) for bounded measurable `Gc` a.e. nonzero on `(-π, π]` and constant fading
`|β|² = βSq > 0`. -/
theorem charFun_losInterference_ucaContinuum_eq_psiUCAContinuum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h βSq : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hGc_ne : ∀ᵐ φ ∂volume.restrict (Ioc (-Real.pi) Real.pi), Gc φ ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤)) ω =
      psiUCAContinuum lam b⁻¹ b h βSq Gc ω := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hG_meas := measurable_azimuthArrayGain hGc
  have hG_bd := abs_azimuthArrayGain_le hMG
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG_meas ⊤) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, psiUCAContinuum_def, ite_eq_left rfl]
    simp
  · have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ α) (Measure.dirac βSq) :=
      integrable_dirac (by simp)
    rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β h hG_meas hG_bd ω,
      psiUCAContinuum_def, ite_eq_right hω, integral_dirac _ βSq, max_eq_left hβ.le]
    congr 1
    exact ucaContinuum_polar_exponent_eq hb hh hβ hGc hMG hGc_ne hω

/-! ### Point antenna (`eq:CFpoint_antenna_h>0`), `h → 0⁺` limit, and `|ω|` erratum -/

/-- Repaired point-antenna LOS characteristic function (`CF.tex:156`, `eq:CFpoint_antenna_h>0`)
using `ω` inside `P(-α, -i ω ...)`. -/
def psiPointAntenna (lam α b h βSq ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α * βSq ^ α : ℝ) : ℂ) *
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiPointAntenna_def (lam α b h βSq ω : ℝ) :
    psiPointAntenna lam α b h βSq ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α * βSq ^ α : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Exact point-antenna characteristic function identity (`CF.tex:156`, `eq:CFpoint_antenna_h>0`,
repaired) for unit isotropic gain `G ≡ 1` and constant fading `|β|² = βSq > 0`. -/
theorem charFun_losInterference_point_eq_psiPointAntenna {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h βSq : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (fun _ ↦ 1) ⊤)) ω =
      psiPointAntenna lam b⁻¹ b h βSq ω := by
  have heq : (fun _ : ℂ ↦ (1 : ℝ)) = azimuthArrayGain (fun _ ↦ 1) := by
    ext
    rw [azimuthArrayGain_def]
  rw [heq, charFun_losInterference_ucaContinuum_eq_psiUCAContinuum hlam hb hh hβ measurable_const
    (MG := 1) (fun _ ↦ by simp) (ae_of_all _ fun _ ↦ one_ne_zero) hP ω]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [psiUCAContinuum_def, psiPointAntenna_def]
  · rw [psiUCAContinuum_def, psiPointAntenna_def, ite_eq_right hω, ite_eq_right hω,
      pgUCAContinuum_def]
    congr 1
    simp only [abs_one, one_pow, Real.one_rpow, Complex.ofReal_one, mul_one,
      intervalIntegral.integral_const, Complex.real_smul, sub_neg_eq_add, ← two_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]

/-- Repaired general-fading point-antenna LOS characteristic function (`CF.tex:156`,
`eq:CFpoint_antenna_h>0`) for unit isotropic gain `G ≡ 1` and any positive fading distribution
`μβ` with finite `b⁻¹`-moment. -/
theorem charFun_losInterference_point_eq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 < u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (fun _ ↦ 1) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (∫ u : ℝ, ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun _ : ℂ ↦ (1 : ℝ)) = azimuthArrayGain (fun _ ↦ 1) := by
    ext
    rw [azimuthArrayGain_def]
  rw [heq, charFun_losInterference_ucaContinuum_eq_general hlam hb hh hμβ hint_β measurable_const
    (MG := 1) (fun _ ↦ by simp) (ae_of_all _ fun _ ↦ one_ne_zero) hP hω]
  congr 1
  simp only [abs_one, one_pow, Real.one_rpow, Complex.ofReal_one, mul_one,
    intervalIntegral.integral_const, Complex.real_smul, sub_neg_eq_add, ← two_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Exact point-antenna characteristic function identity (`CF.tex:156`, `eq:CFpoint_antenna_h>0`,
repaired) expressed via `azimuthArrayGain pointGain` for constant fading `|β|² = βSq > 0`. -/
theorem charFun_losInterference_pointGain_eq_psiPointAntenna {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h βSq : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h (azimuthArrayGain pointGain) ⊤)) ω =
      psiPointAntenna lam b⁻¹ b h βSq ω := by
  have heq : azimuthArrayGain pointGain = fun _ : ℂ ↦ (1 : ℝ) := by
    ext z
    simp [azimuthArrayGain_def]
  rw [heq]
  exact charFun_losInterference_point_eq_psiPointAntenna hlam hb hh hβ hP ω

/-- As `h → 0⁺`, `psiPointAntenna` converges to the `h = 0` skewed `α`-stable characteristic
function (`CF.tex:159`, `P(-α, -i ω βSq / h^(2b)) → 1`). -/
theorem tendsto_psiPointAntenna_zero_right {lam b βSq ω : ℝ}
    (hb : 1 < b) (hβ : 0 < βSq) (hω : ω ≠ 0) :
    Tendsto (fun h : ℝ ↦ psiPointAntenna lam b⁻¹ b h βSq ω) (𝓝[>] 0)
      (𝓝 (Complex.exp (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ * βSq ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ))))) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  have hT_atTop : Tendsto (fun h : ℝ ↦ βSq / (h ^ 2) ^ b) (𝓝[>] 0) atTop := by
    have hpow2 : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact sq_pos_of_pos hh
    have hpowb : Tendsto (fun x : ℝ ↦ x ^ b) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [Real.zero_rpow hb0.ne'] using
          (Real.continuousAt_rpow_const (0 : ℝ) b (Or.inr hb0.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact Real.rpow_pos_of_pos hx b
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul := (hinv.comp (hpowb.comp hpow2)).const_mul_atTop hβ
    refine hmul.congr fun h ↦ ?_
    rw [div_eq_mul_inv]
    rfl
  have hP_lim : Tendsto (fun h : ℝ ↦ regularizedLowerGamma (-(α : ℂ))
      (-Complex.I * (ω : ℂ) * (βSq : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hgam := (tendsto_regularizedLowerGamma_atTop hα0 hα1 hω).comp hT_atTop
    refine hgam.congr fun h ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    push_cast
    ring
  have hh_lim : Tendsto (fun h : ℝ ↦ ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ ↦ Real.pi * lam * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul h0
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp ht
  have hexp_lim : Tendsto (fun h : ℝ ↦
      -((Real.pi * lam / cAlpha α * |ω| ^ α * βSq ^ α : ℝ) : ℂ) *
        regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (βSq : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-((Real.pi * lam / cAlpha α * |ω| ^ α * βSq ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)))) := by
    have h1 := ((hP_lim.const_mul
      (-((Real.pi * lam / cAlpha α * |ω| ^ α * βSq ^ α : ℝ) : ℂ))).mul_const
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))).add hh_lim
    simpa only [mul_one, add_zero] using h1
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hexp_lim).congr fun h ↦ ?_
  dsimp only [Function.comp_def]
  rw [psiPointAntenna_def, ite_eq_right hω]

private lemma point_Ioi_sin_lt_half :
    IntegrableOn (fun r : ℝ ↦ r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) < 1 / 2 := by
  have h_inv_int : IntegrableOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (Ioc 0 1) := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact ContinuousOn.mul continuousOn_id
          (ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hcont.intervalIntegrable
    have h2 : IntegrableOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) one_pos).mono' ?_ ?_
      · exact (continuous_id.mul ((continuous_pow 2 |>.add continuous_const).rpow_const
          fun r ↦ Or.inl (by dsimp; positivity))).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
        have hr0 : 0 < r := zero_lt_one.trans hr
        rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg (by positivity) _))]
        have hden : (r ^ 2 + 1) ^ (-2 : ℝ) ≤ (r ^ 2) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (sq_nonneg r), inv_le_inv₀
            (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (sq_pos_of_pos hr0) _)]
          exact Real.rpow_le_rpow (sq_nonneg r) (by linarith) (by norm_num)
        calc
          r * (r ^ 2 + 1) ^ (-2 : ℝ) ≤ r * (r ^ 2) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hden hr0.le
          _ = r ^ (1 : ℝ) * r ^ (-4 : ℝ) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, Real.rpow_one]
            norm_num
          _ = r ^ (-3 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have h_inv_val : ∫ r in Ioi (0 : ℝ), r * (r ^ 2 + 1) ^ (-2 : ℝ) = 1 / 2 := by
    have hlim : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, r * (r ^ 2 + 1) ^ (-2 : ℝ)) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), r * (r ^ 2 + 1) ^ (-2 : ℝ))) :=
      intervalIntegral_tendsto_integral_Ioi 0 h_inv_int tendsto_id
    have heval : ∀ᶠ R : ℝ in atTop,
        (∫ r in (0 : ℝ)..R, r * (r ^ 2 + 1) ^ (-2 : ℝ)) =
          1 / 2 - 1 / 2 * (R ^ 2 + 1) ^ (-1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ ↦ -1 / 2 * (x ^ 2 + 1) ^ (-1 : ℝ))
            (r * (r ^ 2 + 1) ^ (-2 : ℝ)) r := by
        intro r _
        have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
        have hpow := (HasDerivAt.rpow_const hinner (p := (-1 : ℝ))
          (Or.inl (by positivity))).const_mul (-1 / 2 : ℝ)
        refine hpow.congr_deriv ?_
        norm_num
        ring
      have hcont : ContinuousOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (uIcc 0 R) :=
        (continuous_id.mul ((continuous_pow 2 |>.add continuous_const).rpow_const
          fun r ↦ Or.inl (by dsimp; positivity))).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      norm_num
      ring
    have hrhs : Tendsto (fun R : ℝ ↦ 1 / 2 - 1 / 2 * (R ^ 2 + 1) ^ (-1 : ℝ)) atTop (𝓝 (1 / 2)) := by
      have hpow : Tendsto (fun R : ℝ ↦ (R ^ 2 + 1) ^ (-1 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop zero_lt_one).comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
    exact tendsto_nhds_unique (hlim.congr' heval) hrhs
  have h_sin_int : IntegrableOn (fun r : ℝ ↦ r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) (Ioi 0) := by
    refine h_inv_int.mono' ?_ ?_
    · exact (continuous_id.mul (Real.continuous_sin.comp
        ((continuous_pow 2 |>.add continuous_const).rpow_const
          fun r ↦ Or.inl (by dsimp; positivity)))).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hpos : 0 < (r ^ 2 + 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have hle1 : (r ^ 2 + 1) ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have hsin_nn : 0 ≤ Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (hle1.trans (by linarith [Real.two_le_pi]))
      rw [Real.norm_of_nonneg (mul_nonneg hr.le hsin_nn)]
      exact mul_le_mul_of_nonneg_left (Real.sin_le hpos.le) hr.le
  have h_lt : (∫ r in Ioi (0 : ℝ), r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) <
      ∫ r in Ioi (0 : ℝ), r * (r ^ 2 + 1) ^ (-2 : ℝ) := by
    have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
        (r * (r ^ 2 + 1) ^ (-2 : ℝ) - r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) := by
      have h1 : 0 < ∫ r in Ioc (0 : ℝ) 1,
          (r * (r ^ 2 + 1) ^ (-2 : ℝ) - r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
        · have h_base : ContinuousOn (fun r : ℝ ↦ r ^ 2 + 1) (Icc 0 1) :=
            (continuous_pow 2 |>.add continuous_const).continuousOn
          have h_pow : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + 1) ^ (-2 : ℝ)) (Icc 0 1) :=
            h_base.rpow_const fun r _ ↦ Or.inl (by dsimp; positivity)
          have h_diff := h_pow.sub (Real.continuous_sin.comp_continuousOn h_pow)
          refine (continuousOn_id.mul h_diff).congr fun r _ ↦ ?_
          dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, Function.comp_def]
          ring
        · intro r hr
          have hpos : 0 < (r ^ 2 + 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          have hle := Real.sin_le hpos.le
          nlinarith [hr.1]
        · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          have hpos : 0 < ((1 / 2 : ℝ) ^ 2 + 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          have hlt := Real.sin_lt hpos
          nlinarith
      have h2 : 0 ≤ ∫ r in Ioi (1 : ℝ),
          (r * (r ^ 2 + 1) ^ (-2 : ℝ) - r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) := by
        refine setIntegral_nonneg measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_
        have hpos : 0 < (r ^ 2 + 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have hle := Real.sin_le hpos.le
        nlinarith
      have hd_int : IntegrableOn
          (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ) - r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)))
          (Ioi 0) :=
        h_inv_int.sub h_sin_int
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hd_int.mono_set Ioc_subset_Ioi_self)
        (hd_int.mono_set (Ioi_subset_Ioi zero_le_one))]
      linarith
    rw [integral_sub h_inv_int h_sin_int] at hdiff_pos
    linarith
  exact ⟨h_sin_int, h_lt.trans_eq h_inv_val⟩

/-- Erratum (`CF.tex:156`, `eq:CFpoint_antenna_h>0`): using `|ω|` rather than `ω` inside
`P(-α, -j |ω| ...)` causes `‖psiPointLOS 1 (1 / 2) 2 1 1 (-1)‖ > 1`, violating `‖charFun μ ω‖ ≤ 1`
so `psiPointLOS` cannot be the characteristic function of any probability measure. -/
theorem erratum_cfPointAntenna_abs_omega_not_charFun :
    1 < ‖psiPointLOS 1 (1 / 2) 2 1 1 (-1)‖ ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiPointLOS 1 (1 / 2) 2 1 1 ω := by
  let S := ∫ r in Ioi (0 : ℝ), r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))
  let C := ∫ r in Ioi (0 : ℝ), r * (Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) - 1)
  obtain ⟨hS_int, hS_lt⟩ := point_Ioi_sin_lt_half
  have hC_int : IntegrableOn (fun r : ℝ ↦ r * (Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) - 1)) (Ioi 0) := by
    have hint_c : IntegrableOn (fun r : ℝ ↦ (r : ℂ) *
        (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1)) (Ioi 0) := by
      simpa using integrableOn_polar_exp_sub_one (b := 2) (h := 1) (ω := 1) (u := 1) (g := 1)
        (by norm_num)
    have hre := hint_c.re
    refine hre.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [RCLike.re_to_complex]
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, sub_zero, zero_mul, add_zero]
  have h_polar := integral_Ioi_polar_exp_sub_one (b := 2) (h := 1) (ω := 1) (u := 1) (g := 1)
    (by norm_num) one_ne_zero one_ne_zero one_pos one_ne_zero
  have h_split :
      (∫ r in Ioi (0 : ℝ), (r : ℂ) *
        (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1)) =
      (C : ℂ) + Complex.I * (S : ℂ) := by
    have h_eq : EqOn
        (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1))
        (fun r : ℝ ↦ ((r * (Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) - 1) : ℝ) : ℂ) +
          Complex.I * ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ))
        (Ioi 0) := by
      intro r _
      dsimp only
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hC_C : IntegrableOn (fun r : ℝ ↦
        ((r * (Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) - 1) : ℝ) : ℂ)) (Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hC_int
    have hS_C : IntegrableOn (fun r : ℝ ↦
        Complex.I * ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) (Ioi 0) :=
      (Complex.ofRealCLM.integrable_comp hS_int).const_mul Complex.I
    have hC_val : (∫ r in Ioi (0 : ℝ),
        ((r * (Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) - 1) : ℝ) : ℂ)) = (C : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hC_int
    have hS_val : (∫ r in Ioi (0 : ℝ),
        ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) = (S : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hS_int
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_add hC_C hS_C, integral_const_mul,
      hC_val, hS_val]
  have h_e1 :
      -((1 / (2 * cAlpha (1 / 2)) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
          regularizedLowerGamma (-(1 / 2 : ℂ)) (-Complex.I) + ((1 / 2 : ℝ) : ℂ) =
        (C : ℂ) + Complex.I * (S : ℂ) := by
    have h_l : (∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
        ((1 * 1 ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) - 1)) =
          (C : ℂ) + Complex.I * (S : ℂ) := by
      rw [← h_split]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp [Real.rpow_neg (by positivity : 0 ≤ r ^ 2 + 1)]
    rw [h_l] at h_polar
    have hb2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    have hb2c : (2 : ℂ)⁻¹ = 1 / 2 := by norm_num
    have hm2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simp only [hb2, Complex.ofReal_ofNat, hb2c, hm2, abs_one, Real.one_rpow, one_pow, mul_one,
      Real.rpow_one, Real.rpow_two, Complex.ofReal_one, div_one] at h_polar
    linear_combination -h_polar
  have htan : Real.tan (Real.pi * (1 / 2 : ℝ) / 2) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have h_norm : ‖psiPointLOS 1 (1 / 2) 2 1 1 (-1)‖ = Real.exp (Real.pi * (1 - 2 * S)) := by
    rw [psiPointLOS_def]
    have hexp_eq :
        -((Real.pi * 1 / cAlpha (1 / 2) * |(-1 : ℝ)| ^ (1 / 2 : ℝ) * |(1 : ℝ)| ^ (2 * (1 / 2 : ℝ)) :
            ℝ) : ℂ) *
          regularizedLowerGamma (-((1 / 2 : ℝ) : ℂ))
            (-Complex.I * ((|(-1 : ℝ)| : ℝ) : ℂ) * ((1 ^ 2 : ℝ) : ℂ) /
              (((1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) *
          (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) +
          ((Real.pi * 1 * 1 ^ 2 : ℝ) : ℂ) =
        ((Real.pi * (1 - 2 * S) : ℝ) : ℂ) + ((2 * Real.pi * C - Real.pi : ℝ) : ℂ) * Complex.I := by
      have hid_I :
          (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) =
          Complex.I * (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) *
            (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) := by
        rw [htan, Real.sign_neg, Real.sign_one]
        push_cast
        calc
          1 - Complex.I * (-1) * 1 = 1 + Complex.I := by ring
          _ = Complex.I * (1 - Complex.I) := by rw [mul_sub, mul_one, Complex.I_mul_I]; ring
          _ = Complex.I * (1 - Complex.I * 1 * 1) := by ring
      have h_core :
          -((1 / (2 * cAlpha (1 / 2)) : ℝ) : ℂ) *
              regularizedLowerGamma (-(1 / 2 : ℂ)) (-Complex.I) *
              (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) *
                (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) =
            (C : ℂ) + Complex.I * (S : ℂ) - ((1 / 2 : ℝ) : ℂ) := by
        linear_combination h_e1
      have h_scale :
          -((Real.pi * 1 / cAlpha (1 / 2) * |(-1 : ℝ)| ^ (1 / 2 : ℝ) *
              |(1 : ℝ)| ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ) *
            regularizedLowerGamma (-((1 / 2 : ℝ) : ℂ))
              (-Complex.I * ((|(-1 : ℝ)| : ℝ) : ℂ) * ((1 ^ 2 : ℝ) : ℂ) /
                (((1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) *
              (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) =
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
            (-((1 / (2 * cAlpha (1 / 2)) : ℝ) : ℂ) *
              regularizedLowerGamma (-(1 / 2 : ℂ)) (-Complex.I) *
              (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) *
                (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ))) := by
        rw [hid_I]
        simp only [abs_neg, abs_one, Real.one_rpow, one_pow, mul_one,
          Complex.ofReal_one, div_one]
        push_cast
        ring
      rw [h_scale, h_core]
      simp only [one_pow, mul_one]
      push_cast
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((C : ℂ) + Complex.I * (S : ℂ) - 1 / 2) + (Real.pi : ℂ)
            = (Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (C : ℂ) +
                2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (S : ℂ) -
                (Real.pi : ℂ) * Complex.I := by ring
        _ = (Real.pi : ℂ) * (1 - 2 * (S : ℂ)) +
              (2 * (Real.pi : ℂ) * (C : ℂ) - (Real.pi : ℂ)) * Complex.I := by
            rw [Complex.I_mul_I]; ring
    rw [hexp_eq, Complex.norm_exp]
    simp
  have hgt : 1 < ‖psiPointLOS 1 (1 / 2) 2 1 1 (-1)‖ := by
    rw [h_norm, Real.one_lt_exp_iff]
    exact mul_pos Real.pi_pos (by linarith)
  refine ⟨hgt, ?_⟩
  rintro ⟨μ, hμ_prob, hμ⟩
  have hle := MeasureTheory.norm_charFun_le_one (μ := μ) (-1)
  rw [hμ (-1)] at hle
  exact not_lt_of_ge hle hgt

/-- Erratum (`CF.tex:113`, `eq:PGUCASummation`): replacing `ω` with `|ω|` inside
`P(-α, -j |ω| ...)` causes `1 < ‖psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 (fun _ ↦ 1) (-1)‖`, so
the `|ω|` sectored formula cannot be the characteristic function of any probability measure. -/
theorem erratum_pgUCASummation_abs_omega_not_charFun :
    let Gc : Fin 1 → ℝ := fun _ ↦ 1
    1 < ‖psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 Gc (-1)‖ ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 Gc ω := by
  intro Gc
  have heq : psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 Gc (-1) = psiPointLOS 1 (1 / 2) 2 1 1 (-1) := by
    rw [psiUCASectoredAbsOmega_def, ite_eq_right (by norm_num), pgUCASectoredAbsOmega_def,
      pgUCASectored_def, psiPointLOS_def]
    simp [Gc]
    congr 1
    ring
  have hgt : 1 < ‖psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 Gc (-1)‖ := by
    rw [heq]
    exact erratum_cfPointAntenna_abs_omega_not_charFun.1
  refine ⟨hgt, ?_⟩
  rintro ⟨μ, _, hμ⟩
  have hle := MeasureTheory.norm_charFun_le_one (μ := μ) (-1)
  rw [hμ (-1)] at hle
  exact not_lt_of_ge hle hgt

private lemma integrable_u_rpow_regularizedLowerGamma_of_nonneg' {b h ω g : ℝ} (hb : 1 < b)
    (hh : h ≠ 0) (hω : ω ≠ 0) (hg : g ≠ 0) {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ) :
    IntegrableOn (fun u : ℝ ↦ ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
      (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)))
      (Ioi (0 : ℝ)) μβ := by
  by_cases hc : μβ (Ioi (0 : ℝ)) = 0
  · rw [IntegrableOn, Measure.restrict_eq_zero.mpr hc]
    exact integrable_zero_measure
  · have hc_top : μβ (Ioi (0 : ℝ)) ≠ ⊤ := measure_ne_top μβ _
    let μ' : Measure ℝ := (μβ (Ioi (0 : ℝ)))⁻¹ • (μβ.restrict (Ioi (0 : ℝ)))
    have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
      simp only [μ', smul_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.inv_mul_cancel hc hc_top⟩
    have hμ'_pos : ∀ᵐ u ∂μ', 0 < u := by
      rw [ae_iff]
      have hms : MeasurableSet {a : ℝ | a ≤ 0} := measurableSet_Iic
      have hempty : {a : ℝ | a ≤ 0} ∩ Ioi 0 = ∅ := by ext x; simp
      simp only [not_lt, μ', smul_apply, smul_eq_mul, Measure.restrict_apply hms, hempty,
        measure_empty, mul_zero]
    have hint_β' : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μ' :=
      (hint_β.restrict (s := Ioi (0 : ℝ))).smul_measure (ENNReal.inv_ne_top.mpr hc)
    have h_int_μ' := integrable_u_rpow_regularizedLowerGamma hb hh hω hg hμ'_pos hint_β'
    have hsm := h_int_μ'.smul_measure hc_top
    have heq : μβ (Ioi (0 : ℝ)) • μ' = μβ.restrict (Ioi (0 : ℝ)) := by
      simp only [μ', smul_smul, ENNReal.mul_inv_cancel hc hc_top, one_smul]
    rwa [heq] at hsm

/-- Repaired general-fading continuum UCA characteristic function (`CF.tex:109, 117`,
`eq:CFUCA_h>0`, `eq:PGUCAAsymptotic`) valid for **any** nonnegative fading distribution `μβ`
(including `u = 0` atoms) with finite `b⁻¹`-moment and **arbitrary** bounded measurable `Gc`
(without requiring `Gc ≠ 0` a.e.). All `regularizedLowerGamma (-(b⁻¹ : ℂ))` integrals are
restricted strictly to `{φ | Gc φ ≠ 0}` and positive fading (`u ∈ Ioi 0`), avoiding the
`0 ^ (-b⁻¹)` singularity at `0`. -/
theorem charFun_losInterference_ucaContinuum_eq_general_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
              ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                ∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 * μβ.real (Ioi (0 : ℝ)) *
            (volume.real (Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0}) / (2 * Real.pi)) : ℝ) :
            ℂ)) := by
  let _ := hP.isProbabilityMeasure
  rcases eq_or_lt_of_le hlam with rfl | _
  · have hI_meas := measurable_losInterference hP.measurable b h (measurable_azimuthArrayGain hGc) ⊤
    have h0 : P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤) = Measure.dirac 0 := by
      have hc := fun t ↦ charFun_losInterference_top_eq_polar (le_rfl) hb hP hint_β h
        (measurable_azimuthArrayGain hGc) (abs_azimuthArrayGain_le hMG) t
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [hc t, MeasureTheory.charFun_dirac]
      simp
    simp [h0, MeasureTheory.charFun_dirac]
  · have hb0 : 0 < b := zero_lt_one.trans hb
    set α : ℝ := b⁻¹
    have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
    have hG_meas := measurable_azimuthArrayGain hGc
    have hG_bd := abs_azimuthArrayGain_le hMG
    rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β h hG_meas hG_bd ω]
    congr 1
    let J : ℝ × ℝ → ℂ := fun p ↦ ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((max p.1 0 * Gc p.2 ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
    obtain ⟨hJ_prod, hJ_swap⟩ := ucaContinuum_J_prod (h := h) hb hμβ hint_β hGc hMG ω
    rw [hJ_swap]
    let S : Set ℝ := Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0}
    have hm_set : MeasurableSet {φ : ℝ | Gc φ ≠ 0} :=
      ((measurableSet_singleton 0).preimage hGc).compl
    have hS_meas : MeasurableSet S := measurableSet_Ioc.inter hm_set
    have h_u_ind : ∀ φ : ℝ,
        (∫ u : ℝ, J (u, φ) ∂μβ) = ∫ u in Ioi (0 : ℝ), J (u, φ) ∂μβ := fun φ ↦ by
      have h_ae_u : ∀ᵐ u ∂μβ, J (u, φ) = (Ioi (0 : ℝ)).indicator (fun u ↦ J (u, φ)) u := by
        filter_upwards [hμβ] with u hu
        by_cases hpos : 0 < u
        · simp [Set.indicator_of_mem (mem_Ioi.mpr hpos)]
        · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu
          rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hpos)]
          simp [J, hu0]
      rw [integral_congr_ae h_ae_u, integral_indicator measurableSet_Ioi]
    have h_phi_restrict :
        (∫ φ in Ioc (-Real.pi) Real.pi, ∫ u : ℝ, J (u, φ) ∂μβ) =
          ∫ φ in S, ∫ u in Ioi (0 : ℝ), J (u, φ) ∂μβ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator hS_meas]
      congr 1
      ext φ
      by_cases hIoc : φ ∈ Ioc (-Real.pi) Real.pi
      · by_cases hφ0 : Gc φ = 0
        · have hnot : φ ∉ S := fun h ↦ h.2 hφ0
          have hJ0 : ∀ u, J (u, φ) = 0 := fun u ↦ by simp [J, hφ0]
          simp [hIoc, hnot, hJ0]
        · have hmem : φ ∈ S := ⟨hIoc, hφ0⟩
          simp [hIoc, hmem, h_u_ind φ]
      · have hnot : φ ∉ S := fun h ↦ hIoc h.1
        simp [hIoc, hnot]
    let cpref : ℂ := ((1 / (2 * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))
    have h_phi_eq : ∀ φ ∈ S,
        (∫ u in Ioi (0 : ℝ), J (u, φ) ∂μβ) =
          ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) : ℝ) : ℂ) -
            cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
              ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ := by
      intro φ hφS
      have hφ0 : Gc φ ≠ 0 := hφS.2
      have hint_u : Integrable (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))) (μβ.restrict (Ioi (0 : ℝ))) := by
        have h1 := integrable_u_rpow_regularizedLowerGamma_of_nonneg' hb hh hω hφ0 hint_β
          (μβ := μβ)
        rwa [← h_c] at h1
      have h_u_ae : ∀ᵐ u ∂(μβ.restrict (Ioi (0 : ℝ))), J (u, φ) =
          ((h ^ 2 / 2 : ℝ) : ℂ) -
            (cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ)) *
              (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hupos : 0 < u)
        dsimp only [J]
        rw [max_eq_left hupos.le]
        have h1 := integral_Ioi_polar_exp_sub_one hb hh hω hupos hφ0
        rw [← h_c] at h1
        rw [h1]
        dsimp only [cpref]
        push_cast [α]
        ring
      rw [integral_congr_ae h_u_ae, integral_sub (integrable_const _) (hint_u.const_mul _),
        setIntegral_const, Complex.real_smul, integral_const_mul]
      push_cast
      ring
    have hint_phi : Integrable (fun φ : ℝ ↦ ∫ u in Ioi (0 : ℝ), J (u, φ) ∂μβ)
        (volume.restrict S) := by
      have hp : Integrable (fun φ : ℝ ↦ ∫ u : ℝ, J (u, φ) ∂μβ)
          (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
        hJ_prod.integral_prod_right
      exact (hp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)).congr
        (ae_of_all _ fun φ ↦ h_u_ind φ)
    have hS_fin : IsFiniteMeasure (volume.restrict S) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt (by simp [Real.volume_Ioc])⟩
    have hint_rhs : Integrable (fun φ : ℝ ↦
        ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) : ℝ) : ℂ) -
          cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)
        (volume.restrict S) :=
      hint_phi.congr (ae_restrict_of_forall_mem hS_meas h_phi_eq)
    have hint_main : Integrable (fun φ : ℝ ↦
        cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)
        (volume.restrict S) := by
      have hdiff := (integrable_const ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) : ℝ) : ℂ)).sub
        hint_rhs
      exact hdiff.congr (ae_of_all _ fun φ ↦ by dsimp only [Pi.sub_apply]; ring)
    have h_int_eq :
        (∫ φ in S, ∫ u in Ioi (0 : ℝ), J (u, φ) ∂μβ) =
          (∫ _ in S, ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) : ℝ) : ℂ)) -
          (∫ φ in S,
            cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
              ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) := by
      rw [setIntegral_congr_fun hS_meas h_phi_eq, integral_sub (integrable_const _) hint_main]
    have h_c1 :
        (∫ _ in S, ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) : ℝ) : ℂ)) =
          ((μβ.real (Ioi (0 : ℝ)) * (h ^ 2 / 2) * volume.real S : ℝ) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul]
      push_cast
      ring
    have h_c2 :
        (∫ φ in S,
          cpref * ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) =
          cpref * ∫ φ in S, ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hS_meas fun φ _ ↦ ?_
      ring
    rw [h_phi_restrict, h_int_eq, h_c1, h_c2]
    dsimp only [cpref, S]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast [α]
    field_simp [hpi]
    ring

/-- Repaired continuum UCA characteristic function identity (`CF.tex:109, 117`, `eq:CFUCA_h>0`,
`eq:PGUCAAsymptotic`) for **any** bounded measurable `Gc` (possibly vanishing on a set of
positive measure) and **any** nonnegative constant fading `|β|² = βSq ≥ 0`. The azimuth
integral is restricted strictly to `{φ | Gc φ ≠ 0}` so `regularizedLowerGamma (-(b⁻¹ : ℂ))`
is never evaluated at `0`. -/
theorem charFun_losInterference_ucaContinuum_eq_psiUCAContinuum_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h βSq : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βSq)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤)) ω =
      if ω = 0 ∨ βSq = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
            (((βSq ^ b⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
                ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                  regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2) ^ b : ℝ) : ℂ))) +
            ((Real.pi * lam * h ^ 2 *
              (volume.real (Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0}) / (2 * Real.pi)) : ℝ) :
              ℂ)) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hG_meas := measurable_azimuthArrayGain hGc
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG_meas ⊤) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one]
    simp
  · have hμβ : ∀ᵐ u ∂Measure.dirac βSq, 0 ≤ u := by
      rw [ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
      exact hβ
    have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) (Measure.dirac βSq) :=
      integrable_dirac (by simp)
    rw [charFun_losInterference_ucaContinuum_eq_general_of_nonneg hlam hb hh hμβ hint_β hGc hMG hP
      hω]
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · have hreal0 : (Measure.dirac (0 : ℝ)).real (Ioi 0) = 0 := by
        simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
      have h_restr0 : (Measure.dirac (0 : ℝ)).restrict (Ioi (0 : ℝ)) = 0 := by
        rw [Measure.restrict_eq_zero]
        simp [Measure.dirac_apply' _ measurableSet_Ioi]
      simp [hω, hreal0, h_restr0]
    · have hreal1 : (Measure.dirac βSq).real (Ioi 0) = 1 := by
        simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, hβpos]
      have hne : ¬ (ω = 0 ∨ βSq = 0) := by
        rintro (rfl | rfl)
        · exact hω rfl
        · exact hβpos.ne' rfl
      rw [ite_eq_right hne, hreal1, mul_one]
      congr 1
      have hdir : ∀ φ : ℝ,
          (∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂Measure.dirac βSq) =
          ((βSq ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := fun φ ↦ by
        rw [← integral_indicator measurableSet_Ioi, integral_dirac,
          Set.indicator_of_mem (mem_Ioi.mpr hβpos)]
      simp_rw [hdir]
      congr 1
      have h_pull : ((((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
            ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) * (((βSq ^ b⁻¹ : ℝ) : ℂ) *
              regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)))) =
          ((βSq ^ b⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
              ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) := by
        have hin : (∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
            ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) * (((βSq ^ b⁻¹ : ℝ) : ℂ) *
              regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)))) =
            ((βSq ^ b⁻¹ : ℝ) : ℂ) *
              ∫ φ in Ioc (-Real.pi) Real.pi ∩ {φ | Gc φ ≠ 0},
                ((|Gc φ| ^ (2 * b⁻¹) : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun
            (measurableSet_Ioc.inter ((measurableSet_singleton 0).preimage hGc).compl)
            fun φ _ ↦ ?_
          ring
        rw [hin]
        push_cast
        ring
      rw [h_pull]

/-- Repaired general-fading point-antenna LOS characteristic function (`CF.tex:156`,
`eq:CFpoint_antenna_h>0`) for unit isotropic gain `G ≡ 1` and **any** nonnegative fading
distribution `μβ` (including `u = 0` atoms) with finite `b⁻¹`-moment. The `regularizedLowerGamma`
integral is restricted strictly to positive fading (`u ∈ Ioi 0`), avoiding the `0 ^ (-b⁻¹)`
singularity at `u = 0`. -/
theorem charFun_losInterference_point_eq_general_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h : ℝ}
    (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (fun _ ↦ 1) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 * μβ.real (Ioi (0 : ℝ)) : ℝ) : ℂ)) := by
  have heq : (fun _ : ℂ ↦ (1 : ℝ)) = azimuthArrayGain (fun _ ↦ 1) := by
    ext
    rw [azimuthArrayGain_def]
  rw [heq, charFun_losInterference_ucaContinuum_eq_general_of_nonneg hlam hb hh hμβ hint_β
    measurable_const (MG := 1) (fun _ ↦ by simp) hP hω]
  congr 1
  have hset : Ioc (-Real.pi) Real.pi ∩ {φ : ℝ | (1 : ℝ) ≠ 0} = Ioc (-Real.pi) Real.pi := by
    ext φ; simp
  rw [hset, setIntegral_const, Complex.real_smul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [abs_one, one_pow, Real.one_rpow, Complex.ofReal_one, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

end Papers.arxiv_2202_10363
