module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02359.SphericalBasis
public import Papers.arxiv_2206_02359.FbmIntegral
public import Papers.arxiv_2206_02359.MolchanKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reproducing Kernel Identity for the Molchan–Golosov Kernel (`H ∈ (0, 1 / 2)`)

This module proves the `L²` integrability and reproducing kernel covariance identity for the
Molchan–Golosov kernel `molchanKernel H r s` in the singular Hurst regime `H ∈ (0, 1 / 2)` from
Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random source problem for the Helium
production-diffusion equation driven by a fractional Brownian motion"* (`arXiv:2206.02359v1`,
Section 2, Equation (2.1)):

1. **Pointwise and `L²` bounds** (`molchanKernel_le_bound`, `integrableOn_molchanKernel_one_sq`,
   `integrableOn_molchanKernel_sq`): bounds `K_H(r, s)` by a linear combination of
   `(r - s) ^ (H - 1 / 2)` and `s ^ (H - 1 / 2)`, giving `K_H(r, ·) ∈ L²(0, r)`.
2. **Unit normalization and covariance identity** (`integral_molchanKernel_sq_one`,
   `integral_molchanKernel_mul_eq_fbmCov`): establishes `∫₀¹ K_H(1, s)² ds = 1` via a Fubini
   increment identity and dominated convergence as `T → ∞`, and deduces
   `∫₀ʳ K_H(r, s) K_H(v, s) ds = fbmCov H r.toNNReal v.toNNReal` for `0 < r ≤ v`.

## Main declarations

* `Papers.arxiv_2206_02359.molchanKernel_le_bound`: pointwise singular-regime upper bound on
  `molchanKernel H r s` for `0 < s < r`.
* `Papers.arxiv_2206_02359.integrableOn_molchanKernel_sq`: `L²(0, r)` integrability of
  `s ↦ molchanKernel H r s ^ 2`.
* `Papers.arxiv_2206_02359.integral_molchanKernel_sq_one`: unit `L²(0, 1)` normalization
  `∫₀¹ K_H(1, s)² ds = 1`.
* `Papers.arxiv_2206_02359.integral_molchanKernel_mul_eq_fbmCov`: kernel covariance identity
  `∫₀ʳ K_H(r, s) K_H(v, s) ds = fbmCov H r.toNNReal v.toNNReal` for `0 < r ≤ v`.

## Source correspondence

* Section 2, Equation (2.1), reproducing kernel representation `R_H(r, v) = ∫₀^{r ∧ v} K_H(r, s)
  K_H(v, s) ds` for `H ∈ (0, 1 / 2)`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2206_02359

section MolchanReproducing

private lemma molchanKernel_one_le_bound {H s : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : s ∈ Ioo (0 : ℝ) 1) :
    molchanKernel H 1 s ≤
      molchanConstant H * (1 - s) ^ (H - 1 / 2) +
        (H / molchanConstant H) * s ^ (H - 1 / 2) := by
  have hc := molchanConstant_pos hH0 hH1
  have hs0 : 0 < s := hs.1; have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hs12 : s ^ (1 / 2 - H) ≤ 1 := Real.rpow_le_one hs0.le hs.2.le (by linarith)
  have h1 : (1 / s) ^ (H - 1 / 2) * (1 - s) ^ (H - 1 / 2) ≤ (1 - s) ^ (H - 1 / 2) := by
    rw [one_div, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le,
      show -(H - 1 / 2) = 1 / 2 - H by ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hs1.le _) hs12
  have hint_bnd : ∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) ≤
      s ^ (2 * H - 1) * fbmBeta (1 - 2 * H) (H + 1 / 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) hs0.ne' (a := (1 : ℝ)) (b := s⁻¹)
    rw [mul_one, mul_inv_cancel₀ hs0.ne', smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hs0.ne'] at hcomp
    have hsc : (∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) =
        s ^ (2 * H - 1) * ∫ w in (1 : ℝ)..s⁻¹, w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2) := by
      rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le ((one_le_inv₀ hs0).mpr hs.2.le)] at hw
      rw [show s * w - s = s * (w - 1) by ring,
        Real.mul_rpow hs0.le (zero_le_one.trans hw.1), Real.mul_rpow hs0.le (sub_nonneg.mpr hw.1),
        show s * (s ^ (H - 3 / 2) * w ^ (H - 3 / 2) * (s ^ (H - 1 / 2) * (w - 1) ^ (H - 1 / 2))) =
          (s ^ (H - 3 / 2) * s ^ (H - 1 / 2) * s) *
            (w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2)) by ring,
        ← Real.rpow_add hs0, ← Real.rpow_add_one hs0.ne']
      congr 2; ring
    have hinv_map : (∫ w in (1 : ℝ)..s⁻¹, w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2)) =
        ∫ t in s..1, t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) := by
      rw [intervalIntegral.integral_of_le ((one_le_inv₀ hs0).mpr hs.2.le),
        intervalIntegral.integral_of_le hs.2.le]
      have hderiv : ∀ x ∈ Ioo s 1, HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) (Ioo s 1) x := by
        intro x hx; have hx0 : 0 < x := hs0.trans hx.1
        exact (hasDerivAt_inv hx0.ne').hasDerivWithinAt
      have hbij : BijOn (fun t : ℝ ↦ t⁻¹) (Ioo s 1) (Ioo 1 s⁻¹) :=
        ⟨fun x hx ↦ ⟨(one_lt_inv₀ (hs0.trans hx.1)).mpr hx.2,
          (inv_lt_inv₀ (hs0.trans hx.1) hs0).mpr hx.1⟩,
         fun x _ y _ hxy ↦ inv_injective hxy,
         fun y hy ↦ ⟨y⁻¹, ⟨by rw [← inv_inv s]; exact (inv_lt_inv₀ (inv_pos.mpr hs0)
           (zero_lt_one.trans hy.1)).mpr hy.2, inv_lt_one_of_one_lt₀ hy.1⟩, inv_inv y⟩⟩
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioo hderiv hbij.injOn
        (fun w : ℝ ↦ w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2))
      rw [hbij.image_eq, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo] at hchg
      rw [hchg]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := hs0.trans ht.1
      have ht_inv2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ht0), ht_inv2,
        Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
        show t⁻¹ - 1 = (1 - t) * t⁻¹ by field_simp [ht0.ne'],
        Real.mul_rpow (sub_nonneg.mpr ht.2) (inv_nonneg.mpr ht0.le),
        Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      calc t ^ (-2 : ℝ) *
              (t ^ (-(H - 3 / 2)) * ((1 - t) ^ (H - 1 / 2) * t ^ (-(H - 1 / 2))))
        _ = (t ^ (-2 : ℝ) * t ^ (-(H - 3 / 2)) * t ^ (-(H - 1 / 2))) *
              (1 - t) ^ (H - 1 / 2) := by ring
        _ = t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
    have hbeta_le : ∫ t in s..1, t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) ≤
        fbmBeta (1 - 2 * H) (H + 1 / 2) := by
      rw [fbmBeta_def, intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_of_le zero_le_one,
        show (1 : ℝ) - 2 * H - 1 = -2 * H by ring,
        show H + 1 / 2 - 1 = H - 1 / 2 by ring]
      have hb_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2)) (Ioc 0 1) := by
        have hb := integrableOn_beta_Ioc (by linarith : 0 < 1 - 2 * H) (by linarith : 0 < H + 1 / 2)
        rwa [show (1 : ℝ) - 2 * H - 1 = -2 * H by ring,
          show H + 1 / 2 - 1 = H - 1 / 2 by ring] at hb
      refine setIntegral_mono_set hb_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
        (Eventually.of_forall (Ioc_subset_Ioc_left hs0.le))
    rw [hsc, hinv_map]; exact mul_le_mul_of_nonneg_left hbeta_le (Real.rpow_nonneg hs0.le _)
  have hc_rel : molchanConstant H * (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) =
      H / molchanConstant H := by
    set bval := fbmBeta (1 - 2 * H) (H + 1 / 2)
    have hb_pos : 0 < bval := fbmBeta_pos (by linarith) (by linarith)
    have hc2 : molchanConstant H ^ 2 = 2 * H / ((1 - 2 * H) * bval) := by
      have hmc := molchanConstant_def H
      rw [hmc, sq,
        Real.mul_self_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hb_pos.le))]
    rw [eq_div_iff hc.ne', show molchanConstant H * (1 / 2 - H) * bval * molchanConstant H =
      molchanConstant H ^ 2 * ((1 / 2 - H) * bval) by ring, hc2]
    field_simp [hb_pos.ne', (by linarith : 1 - 2 * H ≠ 0)]
  rw [molchanKernel_def]
  have h2 : -(H - 1 / 2) * s ^ (1 / 2 - H) *
      (∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) ≤
      (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) * s ^ (H - 1 / 2) := by
    calc -(H - 1 / 2) * s ^ (1 / 2 - H) * ∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)
      _ ≤ (1 / 2 - H) * s ^ (1 / 2 - H) *
            (s ^ (2 * H - 1) * fbmBeta (1 - 2 * H) (H + 1 / 2)) := by
          have : -(H - 1 / 2) = 1 / 2 - H := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hint_bnd
            (mul_nonneg (by linarith) (Real.rpow_nonneg hs0.le _))
      _ = (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) *
            (s ^ (1 / 2 - H) * s ^ (2 * H - 1)) := by ring
      _ = (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) * s ^ (H - 1 / 2) := by
          rw [← Real.rpow_add hs0]; congr 2; ring
  calc molchanConstant H * ((1 / s) ^ (H - 1 / 2) * (1 - s) ^ (H - 1 / 2) -
          (H - 1 / 2) * s ^ (1 / 2 - H) * ∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
    _ = molchanConstant H * ((1 / s) ^ (H - 1 / 2) * (1 - s) ^ (H - 1 / 2)) +
          molchanConstant H * (-(H - 1 / 2) * s ^ (1 / 2 - H) *
            ∫ u in s..1, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) := by ring
    _ ≤ molchanConstant H * (1 - s) ^ (H - 1 / 2) +
          molchanConstant H *
            ((1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) * s ^ (H - 1 / 2)) := by gcongr
    _ = molchanConstant H * (1 - s) ^ (H - 1 / 2) + (H / molchanConstant H) * s ^ (H - 1 / 2) := by
        rw [← mul_assoc, ← mul_assoc, hc_rel]

/-- Pointwise singular-regime upper bound on `molchanKernel H r s` for `0 < s < r`. -/
public theorem molchanKernel_le_bound {H r s : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hsr : s < r) :
    molchanKernel H r s ≤
      molchanConstant H * (r - s) ^ (H - 1 / 2) +
        (H / molchanConstant H) * s ^ (H - 1 / 2) := by
  have hr : 0 < r := hs.trans hsr
  have hsc := molchanKernel_scaling (H := H) hr (div_pos hs hr) ((div_lt_one hr).mpr hsr)
  rw [mul_one, mul_div_cancel₀ _ hr.ne'] at hsc
  have hle := molchanKernel_one_le_bound hH0 hH1 ⟨div_pos hs hr, (div_lt_one hr).mpr hsr⟩
  rw [hsc]
  calc r ^ (H - 1 / 2) * molchanKernel H 1 (s / r)
    _ ≤ r ^ (H - 1 / 2) *
          (molchanConstant H * (1 - s / r) ^ (H - 1 / 2) +
            (H / molchanConstant H) * (s / r) ^ (H - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le _)
    _ = molchanConstant H * (r ^ (H - 1 / 2) * (1 - s / r) ^ (H - 1 / 2)) +
          (H / molchanConstant H) * (r ^ (H - 1 / 2) * (s / r) ^ (H - 1 / 2)) := by ring
    _ = molchanConstant H * (r - s) ^ (H - 1 / 2) +
          (H / molchanConstant H) * s ^ (H - 1 / 2) := by
        rw [← Real.mul_rpow hr.le (by nlinarith [(div_lt_one hr).mpr hsr]),
          show r * (1 - s / r) = r - s by field_simp [hr.ne'],
          ← Real.mul_rpow hr.le (div_nonneg hs.le hr.le),
          mul_div_cancel₀ _ hr.ne']

/-- Square integrability of `s ↦ molchanKernel H 1 s ^ 2` on `(0, 1]` for `H ∈ (0, 1 / 2)`. -/
public theorem integrableOn_molchanKernel_one_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    IntegrableOn (fun s : ℝ ↦ molchanKernel H 1 s ^ 2) (Ioc 0 1) := by
  have hc := molchanConstant_pos hH0 hH1
  let A : ℝ := molchanConstant H
  let B : ℝ := H / molchanConstant H
  have hp : -1 < 2 * H - 1 := by linarith
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (2 * H - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hint2 : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (2 * H - 1)) (Ioc 0 1) := by
    have hr :=
      (intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ)) (b := (1 : ℝ))).comp_sub_left 1
    rw [sub_self, sub_zero] at hr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hr.symm
  have hdom := (hint2.const_mul (2 * A ^ 2)).add (hint1.const_mul (2 * B ^ 2))
  have haes :
      AEStronglyMeasurable (fun s : ℝ ↦ molchanKernel H 1 s ^ 2) (volume.restrict (Ioc 0 1)) :=
    ((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).pow_const 2
      |>.aestronglyMeasurable
  refine hdom.mono' haes ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ 1} = 0)] with s hne hs
  have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  have hnn := molchanKernel_nonneg hH0 hH1 hs_oo.1 hs_oo.2
  have hle := molchanKernel_one_le_bound hH0 hH1 hs_oo
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 0 ≤ (1 - s) ^ (H - 1 / 2) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have h2 : 0 ≤ s ^ (H - 1 / 2) := Real.rpow_nonneg hs.1.le _
  have hsq1 : ((1 - s) ^ (H - 1 / 2)) ^ 2 = (1 - s) ^ (2 * H - 1) := by
    rw [sq, ← Real.rpow_add (sub_pos.mpr hs_oo.2)]; congr 1; ring
  have hsq2 : (s ^ (H - 1 / 2)) ^ 2 = s ^ (2 * H - 1) := by
    rw [sq, ← Real.rpow_add hs_oo.1]; congr 1; ring
  calc molchanKernel H 1 s ^ 2
    _ ≤ (A * (1 - s) ^ (H - 1 / 2) + B * s ^ (H - 1 / 2)) ^ 2 := by nlinarith
    _ ≤ 2 * A ^ 2 * ((1 - s) ^ (H - 1 / 2)) ^ 2 + 2 * B ^ 2 * (s ^ (H - 1 / 2)) ^ 2 := by
        nlinarith [sq_nonneg (A * (1 - s) ^ (H - 1 / 2) - B * s ^ (H - 1 / 2))]
    _ = 2 * A ^ 2 * (1 - s) ^ (2 * H - 1) + 2 * B ^ 2 * s ^ (2 * H - 1) := by rw [hsq1, hsq2]

/-- Square integrability of `s ↦ molchanKernel H r s ^ 2` on `(0, r]` for `0 < r` and
`H ∈ (0, 1 / 2)`. -/
public theorem integrableOn_molchanKernel_sq {H r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ molchanKernel H r s ^ 2) (Ioc 0 r) := by
  have hmap_vol : Measure.map (fun s : ℝ ↦ r⁻¹ * s) volume = ENNReal.ofReal r • volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hr.ne')]; congr 2; rw [inv_inv, abs_of_pos hr]
  have hpre : ((fun s : ℝ ↦ r⁻¹ * s) ⁻¹' Ioc 0 1) = Ioc 0 r := by
    ext s; simp [Ioc, inv_pos, hr, inv_mul_le_iff₀ hr]
  have hmap : IntegrableOn (fun s : ℝ ↦ molchanKernel H 1 (s / r) ^ 2) (Ioc 0 r) := by
    have h1' : IntegrableOn (fun x ↦ molchanKernel H 1 x ^ 2) (Ioc 0 1)
        (Measure.map (fun s : ℝ ↦ r⁻¹ * s) volume) := by
      rw [hmap_vol]; change Integrable _ ((ENNReal.ofReal r • volume).restrict (Ioc 0 1))
      rw [Measure.restrict_smul]
      exact (integrableOn_molchanKernel_one_sq hH0 hH1).smul_measure ENNReal.ofReal_ne_top
    have h2' := (integrableOn_map_equiv
      (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne')).toMeasurableEquiv).mp h1'
    simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀] at h2'
    rw [hpre] at h2'; simpa only [Function.comp_def, div_eq_inv_mul] using h2'
  refine MeasureTheory.IntegrableOn.congr_fun (hmap.const_mul (r ^ (2 * H - 1)))
    (fun s hs ↦ ?_) measurableSet_Ioc
  rcases eq_or_lt_of_le hs.2 with rfl | hsr
  · rw [div_self hr.ne', molchanKernel_self (by linarith : H ≠ 1 / 2),
      molchanKernel_self (by linarith : H ≠ 1 / 2)]
    simp
  have hsc := molchanKernel_scaling (H := H) hr (div_pos hs.1 hr) ((div_lt_one hr).mpr hsr)
  rw [mul_one, mul_div_cancel₀ _ hr.ne'] at hsc
  rw [hsc, mul_pow, sq (r ^ (H - 1 / 2)), ← Real.rpow_add hr,
    show H - 1 / 2 + (H - 1 / 2) = 2 * H - 1 by ring]

private lemma integral_molchanKernel_mul_diff_eq {H r v : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hr : 0 < r) (hrv : r < v) :
    (∫ s in (0 : ℝ)..r, molchanKernel H r s * molchanKernel H v s) -
      (∫ s in (0 : ℝ)..r, molchanKernel H r s ^ 2) =
      (1 / 2 : ℝ) * (v ^ (2 * H) - r ^ (2 * H) - (v - r) ^ (2 * H)) := by
  let μr : Measure ℝ := volume.restrict (Ioc 0 r)
  let μv : Measure ℝ := volume.restrict (Ioc r v)
  have : SigmaFinite μr := inferInstance; have : SigmaFinite μv := inferInstance
  let f : ℝ × ℝ → ℝ := fun p ↦
    molchanKernel H r p.2 *
      ((H - 1 / 2) * molchanConstant H * (p.1 / p.2) ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 3 / 2))
  have hf_meas : Measurable f := by
    dsimp only [f]
    exact ((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_snd)).mul
      (((measurable_const.mul ((measurable_fst.div measurable_snd).pow_const _)).mul
        ((measurable_fst.sub measurable_snd).pow_const _)))
  have hf_prod : Integrable f (μv.prod μr) := by
    rw [MeasureTheory.integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have h_int : IntegrableOn
          (fun s ↦ ((H - 1 / 2) * molchanConstant H) *
            (molchanKernel H r s * (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2)))
          (Ioc 0 r) :=
        (integral_molchanKernel_mul_deriv_eq hH0 hH1 hr hw.1).1.const_mul
          ((H - 1 / 2) * molchanConstant H)
      refine h_int.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      dsimp only [f]; ring
    · have hdom_w : IntegrableOn (fun w : ℝ ↦ H * ((w - r) ^ (2 * H - 1) - w ^ (2 * H - 1)))
          (Ioc r v) := by
        have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (2 * H - 1)) volume r v :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * H - 1)
            (a := (0 : ℝ)) (b := v)).mono_set
            (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.le hrv.le) Set.right_mem_uIcc)
        have h2 : IntervalIntegrable (fun w : ℝ ↦ (w - r) ^ (2 * H - 1)) volume r v := by
          have := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * H - 1)
            (a := (0 : ℝ)) (b := v - r)).comp_sub_right r
          simpa only [Function.comp_def, zero_add, sub_add_cancel] using this
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrv.le).mp ((h2.sub h1).const_mul H)
      refine hdom_w.mono'
        (hf_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hvw : r < w := hw.1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_eq : (∫ s, ‖f (w, s)‖ ∂μr) =
          -(∫ s in (0 : ℝ)..r,
            molchanKernel H r s * (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2) *
              ((H - 1 / 2) * molchanConstant H)) := by
        dsimp only [μr]
        rw [← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.le] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp [f, molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
        rcases eq_or_lt_of_le hs.2 with rfl | hsr
        · simp [f, molchanKernel_self (by linarith : H ≠ 1 / 2)]
        have hk_nn := molchanKernel_nonneg hH0 hH1 hs0 hsr
        have hc_pos := molchanConstant_pos hH0 hH1
        have hp_nn : 0 ≤ (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2) :=
          mul_nonneg (Real.rpow_nonneg (div_nonneg (hs0.trans (hsr.trans hvw)).le hs0.le) _)
            (Real.rpow_nonneg (by linarith) _)
        have hneg : f (w, s) ≤ 0 := by
          dsimp only [f]
          have hc_neg : (H - 1 / 2) * molchanConstant H ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith : H - 1 / 2 ≤ 0) hc_pos.le
          have hrhs : ((H - 1 / 2) * molchanConstant H *
              (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hc_neg
                (Real.rpow_nonneg (div_nonneg (hs0.trans (hsr.trans hvw)).le hs0.le) _))
              (Real.rpow_nonneg (by linarith : 0 ≤ w - s) _)
          exact mul_nonpos_of_nonneg_of_nonpos hk_nn hrhs
        rw [Real.norm_of_nonpos hneg]; dsimp only [f]; ring
      obtain ⟨_, heval⟩ := integral_molchanKernel_mul_deriv_eq hH0 hH1 hr hvw
      rw [hnorm_eq, intervalIntegral.integral_mul_const,
        mul_comm _ ((H - 1 / 2) * molchanConstant H), heval]
      linarith
  have h1 : (∫ s, ∫ w, f (w, s) ∂μv ∂μr) =
      (∫ s in (0 : ℝ)..r, molchanKernel H r s * molchanKernel H v s) -
        ∫ s in (0 : ℝ)..r, molchanKernel H r s ^ 2 := by
    have hae : (fun s ↦ ∫ w, f (w, s) ∂μv) =ᵐ[μr]
        fun s ↦ molchanKernel H r s * molchanKernel H v s - molchanKernel H r s ^ 2 := by
      dsimp only [μr]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ r} = 0)] with s hne hs
      have hsr : s < r := lt_of_le_of_ne hs.2 hne
      dsimp only [μv, f]
      rw [← intervalIntegral.integral_of_le hrv.le, intervalIntegral.integral_const_mul,
        ← molchanKernel_sub_eq_integral hH0 hs.1 hsr hrv.le]
      ring
    have hint_sq : IntegrableOn (fun s ↦ molchanKernel H r s ^ 2) (Ioc 0 r) :=
      integrableOn_molchanKernel_sq hH0 hH1 hr
    have hint_prod :
        IntegrableOn (fun s ↦ molchanKernel H r s * molchanKernel H v s) (Ioc 0 r) := by
      refine hint_sq.mono'
        (((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_molchanKernel H).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      change ∀ᵐ s ∂volume.restrict (Ioc 0 r), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ r} = 0)] with s hne hs
      have hsr : s < r := lt_of_le_of_ne hs.2 hne
      have hk1 := molchanKernel_nonneg hH0 hH1 hs.1 hsr
      have hk2 := molchanKernel_nonneg hH0 hH1 hs.1 (hsr.trans hrv)
      have hanti := molchanKernel_anti_left hH0 hH1 hs.1 hsr hrv.le
      rw [Real.norm_of_nonneg (mul_nonneg hk1 hk2), sq]
      exact mul_le_mul_of_nonneg_left hanti hk1
    dsimp only [μr]; rw [integral_congr_ae hae, MeasureTheory.integral_sub hint_prod hint_sq,
      intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
  have h2 : (∫ w, ∫ s, f (w, s) ∂μr ∂μv) =
      (1 / 2 : ℝ) * (v ^ (2 * H) - r ^ (2 * H) - (v - r) ^ (2 * H)) := by
    have hae : (fun w ↦ ∫ s, f (w, s) ∂μr) =ᵐ[μv]
        fun w ↦ H * (w ^ (2 * H - 1) - (w - r) ^ (2 * H - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      dsimp only [μr, f]; rw [← intervalIntegral.integral_of_le hr.le]
      have hcm : (∫ s in (0 : ℝ)..r, molchanKernel H r s *
          ((H - 1 / 2) * molchanConstant H * (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2))) =
          (H - 1 / 2) * molchanConstant H * ∫ s in (0 : ℝ)..r,
            molchanKernel H r s * (w / s) ^ (H - 1 / 2) * (w - s) ^ (H - 3 / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcm]; exact (integral_molchanKernel_mul_deriv_eq hH0 hH1 hr hw.1).2
    dsimp only [μv]; rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hrv.le,
      intervalIntegral.integral_const_mul]
    have hp : -1 < 2 * H - 1 := by linarith
    have h2H : (2 : ℝ) * H ≠ 0 := by linarith
    have hi1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (2 * H - 1)) volume r v :=
      (intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ)) (b := v)).mono_set
        (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.le hrv.le) Set.right_mem_uIcc)
    have hi2 : IntervalIntegrable (fun w : ℝ ↦ (w - r) ^ (2 * H - 1)) volume r v := by
      have := (intervalIntegral.intervalIntegrable_rpow' hp
        (a := (0 : ℝ)) (b := v - r)).comp_sub_right r
      simpa only [Function.comp_def, zero_add, sub_add_cancel] using this
    rw [intervalIntegral.integral_sub hi1 hi2, integral_rpow (Or.inl hp),
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (2 * H - 1)) r,
      integral_rpow (Or.inl hp), show (2 : ℝ) * H - 1 + 1 = 2 * H by ring,
      sub_self, Real.zero_rpow h2H]
    field_simp [h2H]; ring
  have hswap := MeasureTheory.integral_integral_swap (f := fun w s ↦ f (w, s)) hf_prod
  rw [h1, h2] at hswap; linarith

/-- Unit `L²(0, 1)` normalization `∫₀¹ K_H(1, s)² ds = 1` for `H ∈ (0, 1 / 2)`. -/
public theorem integral_molchanKernel_sq_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2 = 1 := by
  have hc := molchanConstant_pos hH0 hH1
  let seq : ℕ → ℝ → ℝ := fun N s ↦ molchanKernel H 1 s * molchanKernel H (N + 2 : ℝ) s
  have hdom : IntegrableOn (fun s : ℝ ↦ molchanKernel H 1 s ^ 2) (Ioc 0 1) :=
    integrableOn_molchanKernel_one_sq hH0 hH1
  have hlim_pt : ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ ↦ molchanKernel H (N + 2 : ℝ) s) atTop
        (𝓝 ((H / molchanConstant H) * s ^ (H - 1 / 2))) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hT_top : Tendsto (fun N : ℕ ↦ (N + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hterm1 : Tendsto
        (fun N : ℕ ↦ ((N + 2 : ℝ) / s) ^ (H - 1 / 2) * ((N + 2 : ℝ) - s) ^ (H - 1 / 2))
        atTop (𝓝 0) := by
      have ht1 : Tendsto (fun N : ℕ ↦ ((N + 2 : ℝ) / s) ^ (H - 1 / 2)) atTop (𝓝 0) := by
        have hbase := (tendsto_rpow_neg_atTop (by linarith : 0 < -(H - 1 / 2))).comp
          (hT_top.atTop_div_const hs0)
        simpa only [Function.comp_def, neg_neg] using hbase
      have ht2 : Tendsto (fun N : ℕ ↦ ((N + 2 : ℝ) - s) ^ (H - 1 / 2)) atTop (𝓝 0) := by
        have hbase := (tendsto_rpow_neg_atTop (by linarith : 0 < -(H - 1 / 2))).comp
          (hT_top.atTop_add (tendsto_const_nhds (x := -s)))
        simpa only [Function.comp_def, neg_neg, sub_eq_add_neg] using hbase
      simpa using ht1.mul ht2
    have hterm2 : Tendsto
        (fun N : ℕ ↦ ∫ u in s..(N + 2 : ℝ), u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
        atTop (𝓝 (s ^ (2 * H - 1) * fbmBeta (1 - 2 * H) (H + 1 / 2))) := by
      have hconv : ∀ N : ℕ,
          (∫ u in s..(N + 2 : ℝ), u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) =
            s ^ (2 * H - 1) * ∫ t in (Ioc 0 1),
              (Ioc (s / (N + 2 : ℝ)) 1).indicator
                (fun t : ℝ ↦ t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2)) t := by
        intro N
        set T : ℝ := (N + 2 : ℝ)
        have hT_gt : 1 < T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) N]
        have hsT : s < T := hs.2.trans hT_gt
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun u : ℝ ↦ u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) hs0.ne'
          (a := (1 : ℝ)) (b := T / s)
        rw [mul_one, mul_div_cancel₀ _ hs0.ne', smul_eq_mul,
          eq_inv_mul_iff_mul_eq₀ hs0.ne'] at hcomp
        have hsc : (∫ u in s..T, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) =
            s ^ (2 * H - 1) *
              ∫ w in (1 : ℝ)..(T / s), w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2) := by
          rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun w hw ↦ ?_
          rw [uIcc_of_le ((one_le_div hs0).mpr hsT.le)] at hw
          rw [show s * w - s = s * (w - 1) by ring,
            Real.mul_rpow hs0.le (zero_le_one.trans hw.1),
            Real.mul_rpow hs0.le (sub_nonneg.mpr hw.1),
            show s * (s ^ (H - 3 / 2) * w ^ (H - 3 / 2) *
                (s ^ (H - 1 / 2) * (w - 1) ^ (H - 1 / 2))) =
              (s ^ (H - 3 / 2) * s ^ (H - 1 / 2) * s) *
                (w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2)) by ring,
            ← Real.rpow_add hs0, ← Real.rpow_add_one hs0.ne']
          congr 2; ring
        have hinv_map : (∫ w in (1 : ℝ)..(T / s), w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2)) =
            ∫ t in (s / T)..1, t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) := by
          have hsT_div : s / T ≤ 1 := (div_le_one (zero_lt_one.trans hT_gt)).mpr hsT.le
          rw [intervalIntegral.integral_of_le ((one_le_div hs0).mpr hsT.le),
            intervalIntegral.integral_of_le hsT_div]
          have hderiv : ∀ x ∈ Ioo (s / T) 1,
              HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) (Ioo (s / T) 1) x := by
            intro x hx
            have hx0 : 0 < x := lt_trans (div_pos hs0 (zero_lt_one.trans hT_gt)) hx.1
            exact (hasDerivAt_inv hx0.ne').hasDerivWithinAt
          have hbij : BijOn (fun t : ℝ ↦ t⁻¹) (Ioo (s / T) 1) (Ioo 1 (T / s)) :=
            ⟨fun x hx ↦
                ⟨(one_lt_inv₀ (lt_trans (div_pos hs0 (zero_lt_one.trans hT_gt)) hx.1)).mpr hx.2,
                  by rw [← inv_div s T]; exact (inv_lt_inv₀
                    (lt_trans (div_pos hs0 (zero_lt_one.trans hT_gt)) hx.1)
                    (div_pos hs0 (zero_lt_one.trans hT_gt))).mpr hx.1⟩,
             fun x _ y _ hxy ↦ inv_injective hxy,
             fun y hy ↦ ⟨y⁻¹, ⟨by rw [← inv_div T s]; exact (inv_lt_inv₀
               (div_pos (zero_lt_one.trans hT_gt) hs0) (zero_lt_one.trans hy.1)).mpr hy.2,
               inv_lt_one_of_one_lt₀ hy.1⟩, inv_inv y⟩⟩
          have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            measurableSet_Ioo hderiv hbij.injOn
            (fun w : ℝ ↦ w ^ (H - 3 / 2) * (w - 1) ^ (H - 1 / 2))
          rw [hbij.image_eq, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo] at hchg
          rw [hchg]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          have ht0 : 0 < t := lt_trans (div_pos hs0 (zero_lt_one.trans hT_gt)) ht.1
          have ht_inv2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
          rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ht0), ht_inv2,
            Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
            show t⁻¹ - 1 = (1 - t) * t⁻¹ by field_simp [ht0.ne'],
            Real.mul_rpow (sub_nonneg.mpr ht.2) (inv_nonneg.mpr ht0.le),
            Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
          calc t ^ (-2 : ℝ) *
                  (t ^ (-(H - 3 / 2)) * ((1 - t) ^ (H - 1 / 2) * t ^ (-(H - 1 / 2))))
            _ = (t ^ (-2 : ℝ) * t ^ (-(H - 3 / 2)) * t ^ (-(H - 1 / 2))) *
                  (1 - t) ^ (H - 1 / 2) := by ring
            _ = t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) := by
              rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
        have hsT_div : s / T ≤ 1 := (div_le_one (zero_lt_one.trans hT_gt)).mpr hsT.le
        rw [hsc, hinv_map, intervalIntegral.integral_of_le hsT_div,
          integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_left (div_nonneg hs0.le (zero_lt_one.trans hT_gt).le))]
      simp_rw [hconv]; refine tendsto_const_nhds.mul ?_
      have hb_int :
          IntegrableOn (fun t : ℝ ↦ t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2)) (Ioc 0 1) := by
        have hb := integrableOn_beta_Ioc (by linarith : 0 < 1 - 2 * H) (by linarith : 0 < H + 1 / 2)
        rwa [show (1 : ℝ) - 2 * H - 1 = -2 * H by ring,
          show H + 1 / 2 - 1 = H - 1 / 2 by ring] at hb
      have hbeta_eq : ∫ t in Ioc (0 : ℝ) 1, t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2) =
          fbmBeta (1 - 2 * H) (H + 1 / 2) := by
        rw [fbmBeta_def, intervalIntegral.integral_of_le zero_le_one,
          show (1 : ℝ) - 2 * H - 1 = -2 * H by ring,
          show H + 1 / 2 - 1 = H - 1 / 2 by ring]
      rw [← hbeta_eq]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ t ^ (-2 * H) * (1 - t) ^ (H - 1 / 2))
        (Eventually.of_forall fun _ ↦ (hb_int.aestronglyMeasurable.indicator measurableSet_Ioc))
        (Eventually.of_forall fun N ↦ ?_) hb_int ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hmem : t ∈ Ioc (s / (N + 2 : ℝ)) 1
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))]
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hlim0 : Tendsto (fun N : ℕ ↦ s / (N + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hT_top
        have hev_lt : ∀ᶠ N : ℕ in atTop, s / (N + 2 : ℝ) < t :=
          (tendsto_order.mp hlim0).2 t ht.1
        refine tendsto_nhds_of_eventually_eq (hev_lt.mono fun N hlt ↦ ?_)
        exact Set.indicator_of_mem (show t ∈ Ioc (s / (N + 2 : ℝ)) 1 from ⟨hlt, ht.2⟩) _
    have hc_rel : molchanConstant H * (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2) =
        H / molchanConstant H := by
      set bval := fbmBeta (1 - 2 * H) (H + 1 / 2)
      have hb_pos : 0 < bval := fbmBeta_pos (by linarith) (by linarith)
      have hc2 : molchanConstant H ^ 2 = 2 * H / ((1 - 2 * H) * bval) := by
        have hmc := molchanConstant_def H
        rw [hmc, sq,
          Real.mul_self_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hb_pos.le))]
      rw [eq_div_iff hc.ne', show molchanConstant H * (1 / 2 - H) * bval * molchanConstant H =
        molchanConstant H ^ 2 * ((1 / 2 - H) * bval) by ring, hc2]
      field_simp [hb_pos.ne', (by linarith : 1 - 2 * H ≠ 0)]
    have hcomb := (tendsto_const_nhds (x := molchanConstant H)).mul
      (hterm1.sub ((tendsto_const_nhds (x := (H - 1 / 2) * s ^ (1 / 2 - H))).mul hterm2))
    have hlim_eq : molchanConstant H * (0 - (H - 1 / 2) * s ^ (1 / 2 - H) *
        (s ^ (2 * H - 1) * fbmBeta (1 - 2 * H) (H + 1 / 2))) =
        (H / molchanConstant H) * s ^ (H - 1 / 2) := by
      calc molchanConstant H * (0 - (H - 1 / 2) * s ^ (1 / 2 - H) *
              (s ^ (2 * H - 1) * fbmBeta (1 - 2 * H) (H + 1 / 2)))
        _ = (molchanConstant H * (1 / 2 - H) * fbmBeta (1 - 2 * H) (H + 1 / 2)) *
              (s ^ (1 / 2 - H) * s ^ (2 * H - 1)) := by ring
        _ = (H / molchanConstant H) * s ^ (H - 1 / 2) := by
            rw [hc_rel, ← Real.rpow_add hs0]; congr 2; ring
    rw [hlim_eq] at hcomb
    exact hcomb.congr' (Eventually.of_forall fun _ ↦ (molchanKernel_def _ _ _).symm)
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..(1 : ℝ), seq N s) atTop (𝓝 (1 / 2)) := by
    have hval : (∫ s in (0 : ℝ)..(1 : ℝ),
        molchanKernel H 1 s * ((H / molchanConstant H) * s ^ (H - 1 / 2))) = 1 / 2 := by
      have hcm : (∫ s in (0 : ℝ)..(1 : ℝ),
          molchanKernel H 1 s * ((H / molchanConstant H) * s ^ (H - 1 / 2))) =
          (H / molchanConstant H) *
            ∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s * s ^ (H - 1 / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcm, integral_molchanKernel_mul_rpow_one hH0 hH1]
      field_simp [hc.ne', hH0.ne']
    rw [← hval]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ molchanKernel H 1 s ^ 2)
      (Eventually.of_forall fun _ ↦
        (((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_molchanKernel H).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ ?_) hdom ?_
    · change ∀ᵐ s ∂volume.restrict (Ioc 0 1), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ 1} = 0)] with s hne hs
      have hT_gt : 1 < (N + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 hne
      have hk1 := molchanKernel_nonneg hH0 hH1 hs.1 hs1
      have hkT := molchanKernel_nonneg hH0 hH1 hs.1 (hs1.trans hT_gt)
      have hanti := molchanKernel_anti_left hH0 hH1 hs.1 hs1 hT_gt.le
      dsimp only [seq]; rw [Real.norm_of_nonneg (mul_nonneg hk1 hkT), sq]
      exact mul_le_mul_of_nonneg_left hanti hk1
    · change ∀ᵐ s ∂volume.restrict (Ioc 0 1), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ 1} = 0)] with s hne hs
      exact tendsto_const_nhds.mul (hlim_pt s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩)
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ (∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2) +
        (1 / 2 : ℝ) * ((N + 2 : ℝ) ^ (2 * H) - 1 - ((N + 2 : ℝ) - 1) ^ (2 * H)))
      atTop (𝓝 ((∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2) - 1 / 2)) := by
    have hdiff0 : Tendsto (fun N : ℕ ↦ (N + 2 : ℝ) ^ (2 * H) - ((N + 2 : ℝ) - 1) ^ (2 * H))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbnd : ∀ N : ℕ,
          ‖(N + 2 : ℝ) ^ (2 * H) - ((N + 2 : ℝ) - 1) ^ (2 * H)‖ ≤
            (2 * H) * ((N + 1 : ℝ) ^ (2 * H - 1)) := by
        intro N
        have ha : 0 < (N + 2 : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have hab : (N + 2 : ℝ) - 1 < (N + 2 : ℝ) := by linarith
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * H))
          (fun x ↦ (2 * H) * x ^ (2 * H - 1)) hab
          (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
          (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')))
        rw [show (N + 2 : ℝ) - ((N + 2 : ℝ) - 1) = 1 by ring, div_one] at hc_eq
        rw [Real.norm_eq_abs, ← hc_eq,
          abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (ha.trans hc_mem.1) _))]
        have hc_ge : (N + 1 : ℝ) ≤ c := by linarith [hc_mem.1]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) N])
            hc_ge (by linarith)) (by positivity)
      have htop : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hpow0 : Tendsto (fun N : ℕ ↦ (2 * H) * ((N + 1 : ℝ) ^ (2 * H - 1))) atTop (𝓝 0) := by
        have hbase := (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * H - 1))).comp htop
        simp only [Function.comp_def, neg_neg] at hbase
        simpa using tendsto_const_nhds.mul hbase
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbnd hpow0
    have hrew : (fun N : ℕ ↦ (∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2) +
        (1 / 2 : ℝ) * ((N + 2 : ℝ) ^ (2 * H) - 1 - ((N + 2 : ℝ) - 1) ^ (2 * H))) =
        fun N : ℕ ↦ ((∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2) - 1 / 2) +
          (1 / 2 : ℝ) * ((N + 2 : ℝ) ^ (2 * H) - ((N + 2 : ℝ) - 1) ^ (2 * H)) := by
      ext N; ring
    rw [hrew]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hdiff0)
  have heq_seq : (fun N : ℕ ↦ ∫ s in (0 : ℝ)..(1 : ℝ), seq N s) =
      fun N : ℕ ↦ (∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s ^ 2) +
        (1 / 2 : ℝ) * ((N + 2 : ℝ) ^ (2 * H) - 1 - ((N + 2 : ℝ) - 1) ^ (2 * H)) := by
    ext N
    have hT_gt : 1 < (N + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hd := integral_molchanKernel_mul_diff_eq hH0 hH1 zero_lt_one hT_gt
    rw [Real.one_rpow] at hd; dsimp only [seq]; linarith
  rw [heq_seq] at hlim_int
  have huniq := tendsto_nhds_unique hlim_int hrhs_lim
  linarith

/-- Reproducing kernel covariance identity
`∫₀ʳ K_H(r, s) K_H(v, s) ds = fbmCov H r.toNNReal v.toNNReal` for `H ∈ (0, 1 / 2)` and
`0 < r ≤ v`. -/
public theorem integral_molchanKernel_mul_eq_fbmCov {H r v : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hr : 0 < r) (hrv : r ≤ v) :
    ∫ s in (0 : ℝ)..r, molchanKernel H r s * molchanKernel H v s =
      fbmCov H r.toNNReal v.toNNReal := by
  have hsq : ∫ s in (0 : ℝ)..r, molchanKernel H r s ^ 2 = r ^ (2 * H) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ molchanKernel H r s ^ 2) hr.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne'] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    have hcongr : (∫ x in (0 : ℝ)..(1 : ℝ), r * molchanKernel H r (r * x) ^ 2) =
        r ^ (2 * H) * ∫ x in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp [molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
      have hsc := molchanKernel_scaling (H := H) hr hx0 hx1; rw [mul_one] at hsc
      have hr_pow : r * (r ^ (H - 1 / 2)) ^ 2 = r ^ (2 * H) := by
        rw [sq, ← Real.rpow_add hr, mul_comm r, ← Real.rpow_add_one hr.ne']; congr 1; ring
      rw [hsc, mul_pow, ← mul_assoc, hr_pow]
    rw [hcongr, integral_molchanKernel_sq_one hH0 hH1, mul_one]
  rcases eq_or_lt_of_le hrv with rfl | hlt
  · simp_rw [← sq]; rw [hsq, fbmCov_self hH0.ne', Real.coe_toNNReal r hr.le]
  · have hdiff := integral_molchanKernel_mul_diff_eq hH0 hH1 hr hlt
    rw [hsq] at hdiff
    simp only [fbmCov_apply, Real.coe_toNNReal r hr.le, Real.coe_toNNReal v (hr.trans hlt).le,
      abs_of_pos (sub_pos.mpr hlt)]
    linarith

end MolchanReproducing

end Papers.arxiv_2206_02359
