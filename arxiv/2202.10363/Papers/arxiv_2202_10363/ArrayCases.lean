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

public import Papers.arxiv_2202_10363.CharacteristicFunction
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Sectored UCA Case and Azimuth Array Maps (`arXiv:2202.10363v1`, Section 3.2)

This module formalizes the UCA periodicity, planar azimuth gain maps, half-line polar
integration identities, and the finite-sector UCA characteristic function (`Content/CF.tex`,
`subsec:SpecificCases`) of Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense
wireless networks in 5G and beyond using stochastic geometry* (`arXiv:2202.10363v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.periodic_ucaGain`,
  `Papers.arxiv_2202_10363.angularMeanPowerGain_eq_neg_pi_pi`,
  `Papers.arxiv_2202_10363.sectorArrayGain`, `Papers.arxiv_2202_10363.azimuthArrayGain`:
  `2π`-periodicity of `ucaGain`, angular mean power gain over `(-π, π]`, and planar UCA gain maps.
- `Papers.arxiv_2202_10363.integrableOn_polar_exp_sub_one`,
  `Papers.arxiv_2202_10363.integral_Ioi_polar_exp_sub_one`:
  half-line radial Campbell integral and its evaluation via `regularizedLowerGamma`.
- `Papers.arxiv_2202_10363.pgUCASectored`, `Papers.arxiv_2202_10363.psiUCASectored`,
  `Papers.arxiv_2202_10363.charFun_losInterference_ucaSectored_eq_general`,
  `Papers.arxiv_2202_10363.charFun_losInterference_ucaSectored_eq_psiUCASectored`,
  `Papers.arxiv_2202_10363.pgUCASectoredAbsOmega`,
  `Papers.arxiv_2202_10363.psiUCASectoredAbsOmega`:
  repaired sectored UCA characteristic functions for `h > 0` (`eq:CFUCA_h>0`, `eq:PGUCASummation`)
  and the paper's `|ω|` variant.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:SpecificCases`: `eq:CFUCA_h>0`, `eq:PGUCASummation`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Periodicity, planar UCA gain maps, and half-line radial evaluation -/

/-- The UCA azimuth gain pattern `ucaGain Nc φ₀` is `2π`-periodic. -/
theorem periodic_ucaGain (Nc : ℕ) (φ₀ : ℝ) : Function.Periodic (ucaGain Nc φ₀) (2 * Real.pi) := by
  intro φ
  simp only [ucaGain_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For a `2π`-periodic gain `Gc`, `angularMeanPowerGain Gc p` equals the average of `|Gc φ|^(2p)`
over `[-π, π]`. -/
theorem angularMeanPowerGain_eq_neg_pi_pi {Gc : ℝ → ℝ} (hper : Function.Periodic Gc (2 * Real.pi))
    (p : ℝ) :
    angularMeanPowerGain Gc p =
      (∫ φ in (-Real.pi)..Real.pi, |Gc φ| ^ (2 * p)) / (2 * Real.pi) := by
  have hper' : Function.Periodic (fun φ : ℝ ↦ |Gc φ| ^ (2 * p)) (2 * Real.pi) := fun φ ↦ by
    dsimp only
    rw [hper φ]
  have hshift := hper'.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [angularMeanPowerGain_def, hshift]

/-- Planar sectored UCA gain assigning `Gc k` on the `k`-th equal sector of `(-π, π]`. -/
def sectorArrayGain {K : ℕ} (Gc : Fin K → ℝ) (z : ℂ) : ℝ :=
  ∑ k : Fin K,
    if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) then Gc k else 0

theorem sectorArrayGain_def {K : ℕ} (Gc : Fin K → ℝ) (z : ℂ) :
    sectorArrayGain Gc z =
      ∑ k : Fin K,
        if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) then Gc k else 0 := by
  rfl

@[fun_prop]
theorem measurable_sectorArrayGain {K : ℕ} (Gc : Fin K → ℝ) :
    Measurable (sectorArrayGain Gc) := by
  have heq : sectorArrayGain Gc = fun z ↦ ∑ k : Fin K,
      if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) then Gc k else 0 := rfl
  rw [heq]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact Measurable.ite (measurableSet_Ioc.preimage Complex.measurable_arg)
    measurable_const measurable_const

theorem abs_sectorArrayGain_le {K : ℕ} (Gc : Fin K → ℝ) (z : ℂ) :
    |sectorArrayGain Gc z| ≤ ∑ k : Fin K, |Gc k| := by
  rw [sectorArrayGain_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs <;> simp [abs_nonneg]

private lemma sectorArrayGain_on_sector {K : ℕ} (hK : 0 < K) (Gc : Fin K → ℝ) (k : Fin K)
    {r φ : ℝ} (hr_pos : 0 < r)
    (hφ : φ ∈ Ioc (sectorLower K k) (sectorLower K (k + 1))) :
    sectorArrayGain Gc (circleMap 0 r φ) = Gc k := by
  have hφ_range : φ ∈ Ioc (-Real.pi) Real.pi := by
    have hs := sectorLower_strictMono hK
    refine ⟨(sectorLower_zero K ▸ hs.monotone (Nat.zero_le k)).trans_lt hφ.1,
      hφ.2.trans (sectorLower_self hK ▸ hs.monotone (Nat.succ_le_of_lt k.isLt))⟩
  have harg : Complex.arg (circleMap 0 r φ) = φ := by
    simpa [circleMap, Complex.exp_mul_I] using Complex.arg_mul_cos_add_sin_mul_I hr_pos hφ_range
  rw [sectorArrayGain_def, harg, Finset.sum_eq_single k]
  · simp [hφ]
  · intro k' _ hk'
    rw [ite_eq_right]
    intro hk'_mem
    have hs := sectorLower_strictMono hK
    rcases lt_or_gt_of_ne hk' with hlt | hgt
    · have hle : sectorLower K (k' + 1) ≤ sectorLower K k :=
        hs.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      linarith [hk'_mem.2, hφ.1]
    · have hle : sectorLower K (k + 1) ≤ sectorLower K k' :=
        hs.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      linarith [hφ.2, hk'_mem.1]
  · simp

/-- Planar azimuth-only gain `z ↦ Gc (Complex.arg z)` for continuous-angle UCA models. -/
def azimuthArrayGain (Gc : ℝ → ℝ) (z : ℂ) : ℝ :=
  Gc (Complex.arg z)

theorem azimuthArrayGain_def (Gc : ℝ → ℝ) (z : ℂ) :
    azimuthArrayGain Gc z = Gc (Complex.arg z) := by
  rfl

@[fun_prop]
theorem measurable_azimuthArrayGain {Gc : ℝ → ℝ} (hGc : Measurable Gc) :
    Measurable (azimuthArrayGain Gc) :=
  hGc.comp Complex.measurable_arg

theorem abs_azimuthArrayGain_le {Gc : ℝ → ℝ} {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG) (z : ℂ) :
    |azimuthArrayGain Gc z| ≤ MG :=
  hMG (Complex.arg z)

theorem integrableOn_polar_exp_sub_one {b h ω u g : ℝ} (hb : 1 < b) :
    IntegrableOn
      (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
      (Ioi 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hmeas : Measurable fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
    refine Complex.continuous_ofReal.measurable.mul ?_
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.div
      (((measurable_id.pow_const 2).add measurable_const).pow_const b)))).cexp.sub
      measurable_const
  have h1 : IntegrableOn
      (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
      (Ioc 0 1) := by
    refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hnorm : ‖Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1‖ ≤ 2 := by
      have hz : (-Complex.I * (((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))).re = 0 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hmin := (Complex.norm_exp_neg_sub_one_le_min hz.symm.le).trans (min_le_right _ _)
      have harg : -(-Complex.I * (((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))) =
          Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
        push_cast; ring
      rwa [harg] at hmin
    calc
      r * ‖Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1‖
          ≤ 1 * 2 := mul_le_mul hr.2 hnorm (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have h2 : IntegrableOn
      (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
      (Ioi 1) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ |ω * u * g ^ 2| * r ^ (1 - 2 * b)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1) one_pos).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hz : (-Complex.I * (((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))).re = 0 := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hbound := (Complex.norm_exp_neg_sub_one_le_min hz.symm.le).trans (min_le_left _ _)
    have harg : -(-Complex.I * (((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))) =
        Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
      push_cast; ring
    have hθ : ‖-Complex.I * (((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ))‖ =
        |ω * u * g ^ 2| / (r ^ 2 + h ^ 2) ^ b := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        ← mul_div_assoc, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_assoc]
    have hle_den : r ^ (2 * b) ≤ (r ^ 2 + h ^ 2) ^ b := by
      calc
        r ^ (2 * b) = (r ^ 2) ^ b := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; simp
        _ ≤ (r ^ 2 + h ^ 2) ^ b :=
          Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) hb0.le
    have hexp_b : ‖Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1‖ ≤
        |ω * u * g ^ 2| / r ^ (2 * b) := by
      rw [harg] at hbound
      rw [hθ] at hbound
      exact hbound.trans (div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hr0 _)
        hle_den)
    calc
      r * ‖Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1‖
          ≤ r * (|ω * u * g ^ 2| / r ^ (2 * b)) := mul_le_mul_of_nonneg_left hexp_b hr0.le
      _ = |ω * u * g ^ 2| * (r ^ (1 : ℝ) * r ^ (-(2 * b))) := by
        rw [div_eq_mul_inv, Real.rpow_neg hr0.le, Real.rpow_one]; ring
      _ = |ω * u * g ^ 2| * r ^ (1 - 2 * b) := by
        rw [← Real.rpow_add hr0, sub_eq_add_neg]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h1.union h2

theorem integral_Ioi_polar_exp_sub_one {b h ω u g : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hω : ω ≠ 0) (hu : 0 < u) (hg : g ≠ 0) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      ((h ^ 2 / 2 : ℝ) : ℂ) -
        ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * u ^ b⁻¹ * |g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let μ : ℝ := Real.sign ω * u * g ^ 2
  have hμ : μ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hu.ne') (pow_ne_zero 2 hg)
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · simp [Real.sign_of_neg hlt]
    · simp [Real.sign_of_pos hgt]
  have h_rw : (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      fun r : ℝ ↦ -((r : ℂ) * (1 - Complex.exp (((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
        Complex.I))) := by
    ext r
    have hsign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    have hid : ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) = μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) := by
      dsimp only [μ]
      calc
        ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b)
            = (Real.sign ω * |ω|) * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) := by rw [hsign]
        _ = Real.sign ω * u * g ^ 2 * (|ω| / (r ^ 2 + h ^ 2) ^ b) := by ring
    have hexp : Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
        ((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
      calc
        Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)
            = ((ω * (u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
        _ = ((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by rw [hid]
    rw [hexp]
    ring
  have hH_int : IntegrableOn (fun r : ℝ ↦ (r : ℂ) *
      (1 - Complex.exp (((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I))) (Ioi 0) := by
    have hint :=
      (integrableOn_polar_exp_sub_one (b := b) (h := h) (ω := ω) (u := u) (g := g) hb).neg
    refine hint.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    rw [Pi.neg_apply, congrFun h_rw r]
    simp
  set T : ℝ := |ω| / (h ^ 2) ^ b
  have hT_pos : 0 < T := div_pos (abs_pos.mpr hω) (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _)
  have hHt_int := intervalIntegrable_one_sub_exp_div_rpow hα1 μ hT_pos.le
  rw [h_rw, integral_neg, radial_substitution_Ioi hb hω hh hH_int hHt_int,
    integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ hT_pos]
  have h_neg_γ := neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hμ
  have h_abs_μ : |μ| ^ α = u ^ α * |g| ^ (2 * α) := by
    dsimp only [μ]
    rw [abs_mul, abs_mul, abs_of_pos hu, abs_sq]
    have hsign_abs : |Real.sign ω| = 1 := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    rw [hsign_abs, one_mul, Real.mul_rpow hu.le (sq_nonneg _), ← sq_abs g,
      ← Real.rpow_natCast |g| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
  have h_sign_μ : Real.sign μ = Real.sign ω := by
    dsimp only [μ]
    have hpos : 0 < u * g ^ 2 := mul_pos hu (sq_pos_of_ne_zero hg)
    rw [mul_assoc]
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · rw [Real.sign_of_neg hlt, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hpos)]
    · rw [Real.sign_of_pos hgt, one_mul, Real.sign_of_pos hpos]
  have h_arg : -Complex.I * (μ : ℂ) * (T : ℂ) =
      -Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ) := by
    have hsign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    dsimp only [μ, T]
    calc
      -Complex.I * ((Real.sign ω * u * g ^ 2 : ℝ) : ℂ) * (((|ω| / (h ^ 2) ^ b : ℝ) : ℂ))
          = -Complex.I * (((Real.sign ω * |ω| : ℝ) : ℂ)) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ) := by push_cast; ring
      _ = -Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ) := by
            rw [hsign]
  have hT_pow : (α / 2 * |ω| ^ α) * (1 / (α * T ^ α)) = h ^ 2 / 2 := by
    dsimp only [T]
    rw [Real.div_rpow (abs_nonneg ω) (Real.rpow_nonneg (sq_nonneg h) _),
      ← Real.rpow_mul (sq_nonneg h), show b * α = 1 by dsimp [α]; exact mul_inv_cancel₀ hb0.ne',
      Real.rpow_one]
    have hω_ne : |ω| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
    field_simp [hα0.ne', hω_ne]
  have hT_C : ((α / 2 * |ω| ^ α : ℝ) : ℂ) * (1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))) =
      ((h ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hT_pos.le]
    exact_mod_cast hT_pow
  have h_pref :
      ((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          (((u ^ α * |g| ^ (2 * α) / (α * cAlpha α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) =
        ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp [hα0.ne']
  have hα_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by push_cast [α]; rfl
  have h_eq1 :
      ((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
            regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ)))) =
        ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := by
    have hsplit :
        -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ))) =
        (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)))) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ)) := by ring
    rw [hsplit, h_neg_γ, h_abs_μ, h_sign_μ, h_arg, hα_c, ← mul_assoc, h_pref]
  change -(((α / 2 * |ω| ^ α : ℝ) : ℂ) *
      (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ))) -
        1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)))) = _
  rw [mul_sub, neg_sub, hT_C, h_eq1]

/-! ### Sectored and continuum UCA characteristic functions for `h > 0` (`eq:CFUCA_h>0`) -/

/-- Repaired sectored UCA `P_{G_c}(ω)` (`CF.tex:113`, `eq:PGUCASummation`) using `ω` inside
`P(-α, -i ω ...)` for constant fading `|β|² = βSq`. -/
def pgUCASectored {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ((βSq ^ α / K : ℝ) : ℂ) *
    ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
      regularizedLowerGamma (-α)
        (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUCASectored_def {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    pgUCASectored α b h βSq Gc ω =
      ((βSq ^ α / K : ℝ) : ℂ) *
        ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- Repaired sectored UCA characteristic function (`CF.tex:109, 113`, `eq:CFUCA_h>0`). -/
def psiUCASectored {K : ℕ} (lam α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        pgUCASectored α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiUCASectored_def {K : ℕ} (lam α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    psiUCASectored lam α b h βSq Gc ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUCASectored α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

private lemma polar_ang_sum_sector {K : ℕ} (hK : 0 < K) (Gc : Fin K → ℝ) (b h βSq ω r : ℝ)
    (hr_pos : 0 < r) :
    (∫ φ in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
        1)) =
      ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
  have h_ang_int : ∀ k : ℕ, k < K →
      IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
        volume (sectorLower K k) (sectorLower K (k + 1)) := by
    intro k _
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (2 : ℝ)))
      (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun φ ↦ ?_)
    · exact (measurable_const.mul ((measurable_const.mul (((measurable_sectorArrayGain Gc).comp
        (measurable_circleMap 0 r)).pow_const 2)).div measurable_const).complex_ofReal).cexp.sub
        measurable_const
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      have h1 : ‖Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * (ω : ℂ) *
              ((βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
            ((ω * (βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      linarith
  have h_ang_sum :
      (∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      ∑ k : Fin K, ∫ φ in (sectorLower K k)..(sectorLower K (k + 1)),
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
    rw [← sectorLower_zero K, ← sectorLower_self hK,
      ← intervalIntegral.sum_integral_adjacent_intervals h_ang_int,
      ← Fin.sum_univ_eq_sum_range _ K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h_sl : sectorLower K k ≤ sectorLower K (k + 1) :=
      (sectorLower_strictMono hK (Nat.lt_succ_self k)).le
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun φ hφ ↦ ?_)
    rw [uIoc_of_le h_sl] at hφ
    rw [sectorArrayGain_on_sector hK Gc k hr_pos hφ]
  have h_len : ∀ k : Fin K,
      (∫ _ in (sectorLower K k)..(sectorLower K (k + 1)),
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      ((2 * Real.pi / K : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((βSq * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
    intro k
    rw [intervalIntegral.integral_const, Complex.real_smul]
    congr 1
    rw [sectorLower_def, sectorLower_def]
    push_cast
    ring
  rw [h_ang_sum]
  simp_rw [h_len, ← Finset.mul_sum]

theorem integrable_u_rpow_regularizedLowerGamma {b h ω g : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hω : ω ≠ 0) (hg : g ≠ 0) {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hμβ : ∀ᵐ u ∂μβ, 0 < u) (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ) :
    Integrable (fun u : ℝ ↦ ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
      (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ))) μβ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let G0 : ℂ → ℝ := fun _ ↦ g
  have hint_vol := integrable_campbell_kernel hb hint_β h measurable_const
    (fun _ ↦ le_rfl) ⊤ ω (G := G0) (MG := |g|)
  have hint_u : Integrable (fun u : ℝ ↦
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * G0 (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) μβ := by
    refine hint_vol.integral_prod_right.congr (hint_vol.prod_left_ae.mono fun u hu ↦ ?_)
    dsimp only
    rw [hu.integral_eq_integral_circleMap 0]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp [pathLossKernel_def, norm_circleMap_zero, abs_of_pos hr]
  have h_ae : ∀ᵐ u ∂μβ,
      (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * G0 (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      ((Real.pi * h ^ 2 : ℝ) : ℂ) -
        ((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ))) := by
    filter_upwards [hμβ] with u hu
    have h_const_φ : ∀ r : ℝ,
        (∫ _ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G0 (circleMap 0 r 0) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
      intro r
      rw [intervalIntegral.integral_const, Complex.real_smul, max_eq_left hu.le]
      dsimp only [G0]
      push_cast
      ring
    have h_congr : EqOn
        (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G0 (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
        (fun r : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) *
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)))
        (Ioi 0) := by
      intro r _
      dsimp only [G0]
      rw [h_const_φ r]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_const_mul,
      integral_Ioi_polar_exp_sub_one hb hh hω hu hg, mul_sub]
    push_cast [α]
    ring
  have hint_rhs : Integrable (fun u : ℝ ↦
      ((Real.pi * h ^ 2 : ℝ) : ℂ) -
        ((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)))) μβ :=
    hint_u.congr h_ae
  have hint_sub : Integrable (fun u : ℝ ↦
      ((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)))) μβ := by
    have hdiff := (integrable_const ((Real.pi * h ^ 2 : ℝ) : ℂ)).sub hint_rhs
    exact hdiff.congr (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  have hc1 : ((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact div_ne_zero Real.pi_ne_zero (cAlpha_ne_zero hα0 hα1)
    · exact (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
    · exact (Real.rpow_pos_of_pos (abs_pos.mpr hg) (2 * α)).ne'
  have hc2 : 1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
    norm_num at hre
  have hmul_ne : ((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) ≠ 0 :=
    mul_ne_zero hc1 hc2
  have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
  refine (hint_sub.const_mul
    (((Real.pi / cAlpha α * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)))⁻¹).congr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left₀ hmul_ne, ← h_c]

/-- Repaired general-fading sectored UCA characteristic function (`CF.tex:109, 113`,
`eq:CFUCA_h>0`) under any fading distribution `μβ` supported on `(0, ∞)` with finite
`b⁻¹`-moment. -/
theorem charFun_losInterference_ucaSectored_eq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 < u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (((K : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin K, ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
            (∫ u : ℝ, ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · let _ := hP.isProbabilityMeasure
    have hI_meas := measurable_losInterference hP.measurable b h (measurable_sectorArrayGain Gc) ⊤
    have h0 : P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤) = Measure.dirac 0 := by
      have hc := fun t ↦ charFun_losInterference_top_eq_polar (le_rfl) hb hP hint_β h
        (measurable_sectorArrayGain Gc) (abs_sectorArrayGain_le Gc) t
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [hc t, MeasureTheory.charFun_dirac]
      simp
    simp [h0, MeasureTheory.charFun_dirac]
  · have hb0 : 0 < b := zero_lt_one.trans hb
    set α : ℝ := b⁻¹
    have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
    have hG_meas := measurable_sectorArrayGain Gc
    have hG_bd := abs_sectorArrayGain_le Gc
    rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β h hG_meas hG_bd ω]
    congr 1
    have h_u_eq : ∀ᵐ u ∂μβ,
        (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        ((Real.pi * h ^ 2 : ℝ) : ℂ) -
          ((Real.pi / (K * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
              (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ))) := by
      filter_upwards [hμβ] with u hu
      have h_rad_split :
          (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
            ∫ r in Ioi (0 : ℝ), (r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        have h_congr : EqOn
            (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((max u 0 * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
                  (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
            (fun r : ℝ ↦ ∑ k : Fin K, ((2 * Real.pi / K : ℝ) : ℂ) * ((r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)))
            (Ioi 0) := by
          intro r hr
          dsimp only
          rw [max_eq_left hu.le, polar_ang_sum_sector hK Gc b h u ω r hr, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin K)), IntegrableOn
            (fun r : ℝ ↦ ((2 * Real.pi / K : ℝ) : ℂ) * ((r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)))
            (Ioi 0) :=
          fun k _ ↦ (integrableOn_polar_exp_sub_one hb).const_mul _
        rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_finsetSum _ hint_k]
        simp_rw [integral_const_mul, ← Finset.mul_sum]
      rw [h_rad_split]
      have h_each : ∀ k : Fin K,
          ∫ r in Ioi (0 : ℝ), (r : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) =
          ((h ^ 2 / 2 : ℝ) : ℂ) -
            ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc k| ^ (2 * α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              regularizedLowerGamma (-(α : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) := fun k ↦ by
        have h1 := integral_Ioi_polar_exp_sub_one hb hh hω hu (hG_ne k)
        rwa [← h_c] at h1
      simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_sub]
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hbnd : ((2 * Real.pi / K : ℝ) : ℂ) * ((K : ℂ) * ((h ^ 2 / 2 : ℝ) : ℂ)) =
          ((Real.pi * h ^ 2 : ℝ) : ℂ) := by
        push_cast
        field_simp [hK_ne]
      have hsum_k :
          ((2 * Real.pi / K : ℝ) : ℂ) *
              ∑ k : Fin K,
                ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gc k| ^ (2 * α) : ℝ) : ℂ) *
                  (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
                  regularizedLowerGamma (-(α : ℂ))
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2) ^ b : ℝ) : ℂ)) =
            ((Real.pi / (K * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
                (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hbnd, hsum_k]
    have hint_k : ∀ k : Fin K, Integrable (fun u : ℝ ↦
        ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)))) μβ := fun k ↦ by
      have h1 := integrable_u_rpow_regularizedLowerGamma hb hh hω (hG_ne k) hμβ hint_β
      rw [← h_c] at h1
      exact h1.const_mul _
    have hint_sum : Integrable (fun u : ℝ ↦
        ((Real.pi / (K * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
            (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)))) μβ :=
      (integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hint_k k).const_mul _
    rw [integral_congr_ae h_u_eq, integral_sub (integrable_const _) hint_sum, integral_const,
      Complex.real_smul, measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one,
      one_mul, integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
        hint_k k]
    have h_const_out : ∀ k : Fin K,
        (∫ u : ℝ, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
          (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ))) ∂μβ) =
        ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
          ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ :=
      fun k ↦ integral_const_mul _ _
    simp_rw [h_const_out, ← h_c, mul_sub]
    push_cast [α]
    ring

/-- Repaired sectored UCA characteristic function identity (`CF.tex:109, 113`, `eq:CFUCA_h>0`,
`eq:PGUCASummation`) under constant fading `|β|² = βSq > 0` and nonzero sector gains. -/
theorem charFun_losInterference_ucaSectored_eq_psiUCASectored {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      psiUCASectored lam b⁻¹ b h βSq Gc ω := by
  let _ := hP.isProbabilityMeasure
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h (measurable_sectorArrayGain Gc) ⊤)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, ENNReal.toReal_one,
      psiUCASectored_def, ite_eq_left rfl]
    simp
  · have hμβ : ∀ᵐ u ∂Measure.dirac βSq, 0 < u := by
      rw [ae_dirac_iff (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      exact hβ
    have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) (Measure.dirac βSq) :=
      integrable_dirac (by simp)
    rw [charFun_losInterference_ucaSectored_eq_general hK hlam hb hh hμβ hint_β hG_ne hP hω,
      psiUCASectored_def, ite_eq_right hω, pgUCASectored_def]
    congr 1
    have hdir : ∀ k : Fin K,
        (∫ u : ℝ, ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)) ∂Measure.dirac βSq) =
        ((βSq ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)) :=
      fun k ↦ integral_dirac _ βSq
    simp_rw [hdir, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
    push_cast
    ring

/-- The paper's `eq:PGUCASummation` (`CF.tex:113`) with `|ω|` in place of `ω` inside
`P(-α, -j |ω| ...)`. -/
def pgUCASectoredAbsOmega {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  pgUCASectored α b h βSq Gc |ω|

theorem pgUCASectoredAbsOmega_def {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    pgUCASectoredAbsOmega α b h βSq Gc ω = pgUCASectored α b h βSq Gc |ω| := by
  rfl

/-- The paper's `eq:CFUCA_h>0` (`CF.tex:109, 113`) using `pgUCASectoredAbsOmega`. -/
def psiUCASectoredAbsOmega {K : ℕ} (lam α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        pgUCASectoredAbsOmega α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiUCASectoredAbsOmega_def {K : ℕ} (lam α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    psiUCASectoredAbsOmega lam α b h βSq Gc ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUCASectoredAbsOmega α b h βSq Gc ω + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

private lemma integrable_u_rpow_regularizedLowerGamma_of_nonneg {b h ω g : ℝ} (hb : 1 < b)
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

/-- Repaired general-fading sectored UCA characteristic function (`CF.tex:109, 113`,
`eq:CFUCA_h>0`) valid for **any** nonnegative fading distribution `μβ` (including `u = 0` atoms)
with finite `b⁻¹`-moment and **arbitrary** sector gains `Gc` (possibly vanishing on some sectors).
All `regularizedLowerGamma (-(b⁻¹ : ℂ))` terms are restricted strictly to active sectors
(`Gc k ≠ 0`) and positive fading (`u ∈ Ioi 0`), avoiding the `0 ^ (-b⁻¹)` singularity at `0`. -/
theorem charFun_losInterference_ucaSectored_eq_general_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (Gc : Fin K → ℝ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (((K : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ Gc k ≠ 0),
            ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
              (∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ) +
          ((Real.pi * lam * h ^ 2 * μβ.real (Ioi (0 : ℝ)) *
            (((Finset.univ.filter fun k : Fin K ↦ Gc k ≠ 0).card : ℝ) / K) : ℝ) : ℂ)) := by
  let _ := hP.isProbabilityMeasure
  rcases eq_or_lt_of_le hlam with rfl | _
  · have hI_meas := measurable_losInterference hP.measurable b h (measurable_sectorArrayGain Gc) ⊤
    have h0 : P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤) = Measure.dirac 0 := by
      have hc := fun t ↦ charFun_losInterference_top_eq_polar (le_rfl) hb hP hint_β h
        (measurable_sectorArrayGain Gc) (abs_sectorArrayGain_le Gc) t
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [hc t, MeasureTheory.charFun_dirac]
      simp
    simp [h0, MeasureTheory.charFun_dirac]
  · have hb0 : 0 < b := zero_lt_one.trans hb
    set α : ℝ := b⁻¹
    have h_c : -(α : ℂ) = -(b⁻¹ : ℂ) := by simp only [α, Complex.ofReal_inv]
    have hG_meas := measurable_sectorArrayGain Gc
    have hG_bd := abs_sectorArrayGain_le Gc
    rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β h hG_meas hG_bd ω]
    congr 1
    let Sact : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ Gc k ≠ 0
    let Cact : ℂ := ((Real.pi * h ^ 2 * ((Sact.card : ℝ) / K) : ℝ) : ℂ)
    let T : Fin K → ℝ → ℂ := fun k u ↦
      ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * (((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
        (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
          (((h ^ 2) ^ b : ℝ) : ℂ)))
    have hint_k : ∀ k ∈ Sact, Integrable (T k) (μβ.restrict (Ioi (0 : ℝ))) := fun k hk ↦ by
      have hg : Gc k ≠ 0 := (Finset.mem_filter.mp hk).2
      have h1 := integrable_u_rpow_regularizedLowerGamma_of_nonneg hb hh hω hg hint_β (μβ := μβ)
      rw [← h_c] at h1
      exact (h1.const_mul ((|Gc k| ^ (2 * α) : ℝ) : ℂ)).congr (ae_of_all _ fun _ ↦ rfl)
    have hint_sum : Integrable (fun u : ℝ ↦
        ((Real.pi / (K * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          ∑ k ∈ Sact, T k u) (μβ.restrict (Ioi (0 : ℝ))) :=
      (integrable_finsetSum Sact hint_k).const_mul _
    let F : ℝ → ℂ := fun u ↦
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
    have hF_ind : ∀ᵐ u ∂μβ, F u = (Ioi (0 : ℝ)).indicator F u := by
      filter_upwards [hμβ] with u hu
      by_cases hpos : 0 < u
      · simp [Set.indicator_of_mem (mem_Ioi.mpr hpos)]
      · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu
        rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hpos)]
        simp [F, hu0]
    have h_u_eq : ∀ᵐ u ∂(μβ.restrict (Ioi (0 : ℝ))),
        F u = Cact -
          ((Real.pi / (K * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ∑ k ∈ Sact, T k u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hupos : 0 < u)
      dsimp only [F]
      rw [max_eq_left hupos.le]
      have h_rad_split :
          (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k ∈ Sact,
            ∫ r in Ioi (0 : ℝ), (r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        have h_congr : EqOn
            (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * sectorArrayGain Gc (circleMap 0 r φ) ^ 2 /
                  (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
            (fun r : ℝ ↦ ∑ k : Fin K, ((2 * Real.pi / K : ℝ) : ℂ) * ((r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)))
            (Ioi 0) := by
          intro r hr
          dsimp only
          rw [polar_ang_sum_sector hK Gc b h u ω r hr, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hint_r : ∀ k ∈ (Finset.univ : Finset (Fin K)), IntegrableOn
            (fun r : ℝ ↦ ((2 * Real.pi / K : ℝ) : ℂ) * ((r : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)))
            (Ioi 0) :=
          fun k _ ↦ (integrableOn_polar_exp_sub_one hb).const_mul _
        rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_finsetSum _ hint_r]
        simp_rw [integral_const_mul, ← Finset.mul_sum]
        congr 1
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
        have hk0 : Gc k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        simp [hk0]
      rw [h_rad_split]
      have h_each : ∀ k ∈ Sact,
          ∫ r in Ioi (0 : ℝ), (r : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gc k ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) =
          ((h ^ 2 / 2 : ℝ) : ℂ) -
            ((1 / (2 * cAlpha α) * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              T k u := fun k hk ↦ by
        have hg : Gc k ≠ 0 := (Finset.mem_filter.mp hk).2
        have h1 := integral_Ioi_polar_exp_sub_one hb hh hω hupos hg
        rw [← h_c] at h1
        rw [h1]
        dsimp only [T]
        push_cast [α]
        ring
      rw [Finset.sum_congr rfl h_each, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_sub]
      congr 1
      · dsimp only [Cact]
        have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        push_cast
        field_simp [hK_ne]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
    change (lam : ℂ) * ∫ u : ℝ, F u ∂μβ = _
    rw [integral_congr_ae hF_ind, integral_indicator measurableSet_Ioi, integral_congr_ae h_u_eq,
      integral_sub (integrable_const _) hint_sum, setIntegral_const, Complex.real_smul,
      integral_const_mul, integral_finsetSum Sact hint_k]
    have h_const_out : ∀ k : Fin K,
        (∫ u in Ioi (0 : ℝ), T k u ∂μβ) =
          ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
            ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ :=
      fun k ↦ integral_const_mul _ _
    simp_rw [h_const_out, ← h_c, mul_sub]
    dsimp only [Cact, Sact]
    push_cast [α]
    ring

/-- Repaired sectored UCA characteristic function identity (`CF.tex:109, 113`, `eq:CFUCA_h>0`,
`eq:PGUCASummation`) for nonnegative constant fading `|β|² = βSq ≥ 0` and arbitrary sector gains
`Gc` (possibly vanishing on some sectors). Sums are restricted strictly to active sectors
`Gc k ≠ 0` so `regularizedLowerGamma (-(b⁻¹ : ℂ))` is never evaluated at `0`. -/
theorem charFun_losInterference_ucaSectored_eq_psiUCASectored_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βSq)
    (Gc : Fin K → ℝ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      if ω = 0 ∨ βSq = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
            (((βSq ^ b⁻¹ / K : ℝ) : ℂ) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ Gc k ≠ 0),
                ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                  regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2) ^ b : ℝ) : ℂ))) +
            ((Real.pi * lam * h ^ 2 *
              (((Finset.univ.filter fun k : Fin K ↦ Gc k ≠ 0).card : ℝ) / K) : ℝ) : ℂ)) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h (measurable_sectorArrayGain Gc) ⊤)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, ENNReal.toReal_one]
    simp
  · have hμβ : ∀ᵐ u ∂Measure.dirac βSq, 0 ≤ u := by
      rw [ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
      exact hβ
    have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) (Measure.dirac βSq) :=
      integrable_dirac (by simp)
    rw [charFun_losInterference_ucaSectored_eq_general_of_nonneg hK hlam hb hh hμβ hint_β Gc hP hω]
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
      have hdir : ∀ k : Fin K,
          (∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) ∂Measure.dirac βSq) =
          ((βSq ^ b⁻¹ : ℝ) : ℂ) * regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := fun k ↦ by
        rw [← integral_indicator measurableSet_Ioi, integral_dirac,
          Set.indicator_of_mem (mem_Ioi.mpr hβpos)]
      simp_rw [hdir, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
      push_cast
      ring

end Papers.arxiv_2202_10363
