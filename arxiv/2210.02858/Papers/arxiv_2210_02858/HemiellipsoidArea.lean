module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02858.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_02858.DefiniteIntegrals
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Unified Geometric Surface-Area Reduction for Hemiellipsoids (Section 3 of `arXiv:2210.02858v1`)

This module formalizes the geometric surface-area reduction in Section 3 of Pathan, Qureshi,
and Majid (`arXiv:2210.02858v1`): for any positive semi-axes $u_0, v_0, w_0 > 0$, the curved
surface area of the graph $w = w_0 \sqrt{1 - u^2 / u_0^2 - v^2 / v_0^2}$ over the open
elliptical disk $(u / u_0)^2 + (v / v_0)^2 < 1$ reduces via linear scaling, polar coordinates
(Eqs. `\eqref{z12.102}`, `\eqref{z12.11}`), and radial/angular integration to the single integral
$$\frac{\pi u_0^2 v_0^2 w_0^2}{2} \int_{0}^{1} s^{-1/2}
  \frac{u_0^2(1 - s) + v_0^2(1 - s) + 2 w_0^2 s}
       {\bigl(u_0^2(1 - s) + w_0^2 s\bigr)^{3/2}\bigl(v_0^2(1 - s) + w_0^2 s\bigr)^{3/2}}
  \,ds.$$

## Main declarations

* `Papers.arxiv_2210_02858.hemiellipsoidGraphArea_eq_single_integral`.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`, Section 3):
* Polar double integral ,  and radial/angular reduction:
  `hemiellipsoidGraphArea_eq_single_integral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Unified Hemiellipsoid Graph Surface-Area Reduction -/

section UnifiedReduction

private lemma isOpen_openEllipseDisk (u₀ v₀ : ℝ) : IsOpen (openEllipseDisk u₀ v₀) :=
  isOpen_lt (by fun_prop) continuous_const

private lemma measurableSet_openEllipseDisk (u₀ v₀ : ℝ) : MeasurableSet (openEllipseDisk u₀ v₀) :=
  (isOpen_openEllipseDisk u₀ v₀).measurableSet

private lemma isOpen_openUnitDisk : IsOpen openUnitDisk :=
  isOpen_lt (by fun_prop) continuous_const

private lemma measurableSet_openUnitDisk : MeasurableSet openUnitDisk :=
  isOpen_openUnitDisk.measurableSet

private lemma integrableOn_rpow_neg_half_Ioo :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, mul_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
  rw [hcongr] at hbeta
  refine MeasureTheory.Integrable.of_integral_ne_zero ?_
  rw [hbeta]
  have hG1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
  have hG3 : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  exact (div_pos (mul_pos hG1 hG2) hG3).ne'

private lemma integrableOn_one_sub_rpow_neg_half_Ioo :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (a := 1) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
  rw [hcongr] at hbeta
  refine MeasureTheory.Integrable.of_integral_ne_zero ?_
  rw [hbeta]
  have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG3 : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  exact (div_pos (mul_pos hG1 hG2) hG3).ne'

private lemma fderiv_hemiellipsoid_graph {u₀ v₀ w₀ : ℝ} (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ openEllipseDisk u₀ v₀) :
    let q := 1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2
    1 + (fderiv ℝ (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) p
          (1, 0)) ^ 2 +
        (fderiv ℝ (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) p
          (0, 1)) ^ 2 =
      1 + (w₀ ^ 2 / q) * (p.1 ^ 2 / u₀ ^ 4 + p.2 ^ 2 / v₀ ^ 4) := by
  intro q
  have hq : 0 < q := sub_pos.mpr (by rw [openEllipseDisk_def] at hp; dsimp at hp; linarith)
  let g : ℝ × ℝ → ℝ := fun x ↦ 1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2
  let dg : ℝ × ℝ →L[ℝ] ℝ :=
    (-(2 * p.1 / u₀ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(2 * p.2 / v₀ ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdg : HasFDerivAt g dg p := by
    have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 / u₀) ^ 2)
        ((2 * p.1 / u₀ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 / u₀)
          ((1 / u₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [div_eq_mul_inv, mul_comm] using
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (1 / u₀)
      convert hlin.pow 2 using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_fst', Pi.smul_apply,
        smul_eq_mul, one_div]
      ring
    have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.2 / v₀) ^ 2)
        ((2 * p.2 / v₀ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 / v₀)
          ((1 / v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [div_eq_mul_inv, mul_comm] using
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (1 / v₀)
      convert hlin.pow 2 using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply,
        smul_eq_mul, one_div]
      ring
    convert ((hasFDerivAt_const (1 : ℝ) p).sub hd1).sub hd2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [dg, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsqrt_deriv : HasDerivAt Real.sqrt ((2 * Real.sqrt q)⁻¹) q := by
    have hr : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (1 * (1 / 2 : ℝ) * q ^ (1 / 2 - 1 : ℝ)) q :=
      (hasDerivAt_id q).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq.ne')
    have hfn : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt :=
      funext fun x ↦ (Real.sqrt_eq_rpow x).symm
    rw [hfn] at hr
    convert hr using 1
    have hq_rpow : q ^ (1 / 2 - 1 : ℝ) = (Real.sqrt q)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hq.le, Real.sqrt_eq_rpow]
    rw [hq_rpow]
    ring
  have hsqrt : HasFDerivAt (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (g x))
      ((w₀ * (2 * Real.sqrt q)⁻¹) • dg) p := by
    have hs := hsqrt_deriv.comp_hasFDerivAt p hdg
    simpa [smul_smul] using hs.const_mul w₀
  rw [hsqrt.fderiv]
  have h10 : ((w₀ * (2 * Real.sqrt q)⁻¹) • dg) (1, 0) = -w₀ * p.1 / (u₀ ^ 2 * Real.sqrt q) := by
    simp only [dg, FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hu, hsq_ne]
    ring
  have h01 : ((w₀ * (2 * Real.sqrt q)⁻¹) • dg) (0, 1) = -w₀ * p.2 / (v₀ ^ 2 * Real.sqrt q) := by
    simp only [dg, FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hv, hsq_ne]
    ring
  rw [h10, h01]
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hu, hv, hsq_ne]
  rw [hsq]
  ring

private lemma hemiellipsoidGraphArea_eq_polar {u₀ v₀ w₀ : ℝ}
    (hu : 0 < u₀) (hv : 0 < v₀) (hw : 0 < w₀) :
    graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) =
    u₀ * v₀ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫ r in Set.Ioo (0 : ℝ) 1,
        r * Real.sqrt (1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
          (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)) := by
  have hcongr1 : graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) =
      ∫ p in openEllipseDisk u₀ v₀,
        Real.sqrt (1 + (w₀ ^ 2 / (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) *
          (p.1 ^ 2 / u₀ ^ 4 + p.2 ^ 2 / v₀ ^ 4)) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_openEllipseDisk u₀ v₀) fun p hp ↦ ?_
    rw [fderiv_hemiellipsoid_graph hu.ne' hv.ne' hp]
  rw [hcongr1]
  let scaleLin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      (Matrix.of ![![u₀, 0], ![0, v₀]])).toContinuousLinearMap
  have hscale_apply : ∀ q : ℝ × ℝ, scaleLin q = (u₀ * q.1, v₀ * q.2) := by
    intro q
    simp [scaleLin, Matrix.toLin_finTwoProd_apply]
  have hscale_det : scaleLin.det = u₀ * v₀ := by
    simp [scaleLin, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
      Matrix.det_fin_two_of]
  have hscale_inj : Set.InjOn scaleLin openUnitDisk := by
    intro q₁ _ q₂ _ hEq
    rw [hscale_apply, hscale_apply, Prod.mk.injEq] at hEq
    exact Prod.ext (mul_left_cancel₀ hu.ne' hEq.1) (mul_left_cancel₀ hv.ne' hEq.2)
  have hscale_img : scaleLin '' openUnitDisk = openEllipseDisk u₀ v₀ := by
    ext p
    simp only [Set.mem_image, openUnitDisk_def, openEllipseDisk_def, Set.mem_ofPred_eq,
      hscale_apply]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [mul_div_cancel_left₀ _ hu.ne', mul_div_cancel_left₀ _ hv.ne'] using hq
    · intro hp
      refine ⟨(p.1 / u₀, p.2 / v₀), hp, Prod.ext ?_ ?_⟩
      · exact mul_div_cancel₀ p.1 hu.ne'
      · exact mul_div_cancel₀ p.2 hv.ne'
  have hchg_scale := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_openUnitDisk (fun q _ ↦ scaleLin.hasFDerivAt.hasFDerivWithinAt) hscale_inj
    (fun p : ℝ × ℝ ↦ Real.sqrt (1 + (w₀ ^ 2 / (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) *
      (p.1 ^ 2 / u₀ ^ 4 + p.2 ^ 2 / v₀ ^ 4)))
  rw [hscale_img] at hchg_scale
  rw [hchg_scale]
  have hunit_eq : ∫ q in openUnitDisk, |scaleLin.det| •
      Real.sqrt (1 + (w₀ ^ 2 / (1 - ((scaleLin q).1 / u₀) ^ 2 - ((scaleLin q).2 / v₀) ^ 2)) *
        ((scaleLin q).1 ^ 2 / u₀ ^ 4 + (scaleLin q).2 ^ 2 / v₀ ^ 4)) =
      (u₀ * v₀) * ∫ q in openUnitDisk,
        Real.sqrt (1 + (w₀ ^ 2 / (1 - q.1 ^ 2 - q.2 ^ 2)) *
          (q.1 ^ 2 / u₀ ^ 2 + q.2 ^ 2 / v₀ ^ 2)) := by
    rw [hscale_det, abs_of_pos (mul_pos hu hv), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_openUnitDisk fun q _ ↦ ?_
    simp only [smul_eq_mul, hscale_apply, mul_div_cancel_left₀ _ hu.ne',
      mul_div_cancel_left₀ _ hv.ne']
    congr 3
    field_simp [hu.ne', hv.ne']
  rw [hunit_eq]
  congr 1
  let F : ℝ × ℝ → ℝ := fun q ↦
    openUnitDisk.indicator (fun x : ℝ × ℝ ↦
      Real.sqrt (1 + (w₀ ^ 2 / (1 - x.1 ^ 2 - x.2 ^ 2)) *
        (x.1 ^ 2 / u₀ ^ 2 + x.2 ^ 2 / v₀ ^ 2))) q
  have hpolar := integral_comp_polarCoord_symm F
  have hF_int : ∫ q, F q = ∫ q in openUnitDisk,
      Real.sqrt (1 + (w₀ ^ 2 / (1 - q.1 ^ 2 - q.2 ^ 2)) *
        (q.1 ^ 2 / u₀ ^ 2 + q.2 ^ 2 / v₀ ^ 2)) :=
    MeasureTheory.integral_indicator measurableSet_openUnitDisk
  rw [← hF_int, ← hpolar]
  have hrect_eq : ∫ p in polarCoord.target, p.1 • F (polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * Real.sqrt (1 + (w₀ ^ 2 * p.1 ^ 2 / (1 - p.1 ^ 2)) *
          (Real.cos p.2 ^ 2 / u₀ ^ 2 + Real.sin p.2 ^ 2 / v₀ ^ 2)) := by
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨(Set.mem_Ioo.mp hr).1, hθ⟩
    rw [← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet,
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨r, θ⟩ ↦ ?_)
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hr0 : 0 < r
      · by_cases hr1 : r < 1
        · have hmem_rect : (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
            ⟨⟨hr0, hr1⟩, hθ⟩
          have hmem_tgt : (r, θ) ∈ polarCoord.target := hsub hmem_rect
          have hmem_disk : polarCoord.symm (r, θ) ∈ openUnitDisk := by
            simp only [openUnitDisk_def, Set.mem_ofPred_eq, polarCoord_symm_apply]
            have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
                _ = r ^ 2 := mul_one _
            rw [hcs]
            nlinarith
          simp only [Set.indicator_of_mem hmem_tgt, Set.indicator_of_mem hmem_rect, smul_eq_mul]
          dsimp only [F]
          rw [Set.indicator_of_mem hmem_disk]
          simp only [polarCoord_symm_apply]
          congr 2
          have hsub_eq : 1 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = 1 - r ^ 2 := by
            have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
                _ = r ^ 2 := mul_one _
            linarith
          rw [hsub_eq]
          field_simp [hu.ne', hv.ne']
        · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
            intro h; exact hr1 (Set.mem_Ioo.mp h.1).2
          have hnot_disk : polarCoord.symm (r, θ) ∉ openUnitDisk := by
            simp only [openUnitDisk_def, Set.mem_ofPred_eq, polarCoord_symm_apply, not_lt]
            have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
                _ = r ^ 2 := mul_one _
            rw [hcs]
            nlinarith [not_lt.mp hr1]
          rw [Set.indicator_of_notMem hnot_rect]
          by_cases hmem_tgt : (r, θ) ∈ polarCoord.target
          · rw [Set.indicator_of_mem hmem_tgt]
            dsimp only [F]
            rw [Set.indicator_of_notMem hnot_disk, smul_zero]
          · rw [Set.indicator_of_notMem hmem_tgt]
      · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          intro h; exact hr0 (Set.mem_Ioo.mp h.1).1
        have hnot_tgt : (r, θ) ∉ polarCoord.target := by
          intro h; exact hr0 h.1
        rw [Set.indicator_of_notMem hnot_rect, Set.indicator_of_notMem hnot_tgt]
    · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        intro h; exact hθ h.2
      have hnot_tgt : (r, θ) ∉ polarCoord.target := by
        intro h; exact hθ h.2
      rw [Set.indicator_of_notMem hnot_rect, Set.indicator_of_notMem hnot_tgt]
  rw [hrect_eq]
  have hrestrict : (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt (1 + (w₀ ^ 2 * p.1 ^ 2 / (1 - p.1 ^ 2)) *
        (Real.cos p.2 ^ 2 / u₀ ^ 2 + Real.sin p.2 ^ 2 / v₀ ^ 2)))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    let C : ℝ := 1 + w₀ * (1 / u₀ + 1 / v₀)
    have hC_pos : 0 < C := by positivity
    have hconst_θ : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp)
    have hdom_int : IntegrableOn (fun p : ℝ × ℝ ↦ (C * (1 - p.1) ^ (-(1 / 2 : ℝ))) * 1)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      rw [IntegrableOn, hrestrict]
      exact (integrableOn_one_sub_rpow_neg_half_Ioo.const_mul C).mul_prod hconst_θ
    refine hdom_int.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (Filter.Eventually.of_forall fun ⟨r, θ⟩ hp ↦ ?_)
    rcases Set.mem_Ioo.mp hp.1 with ⟨hr0, hr1⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hA_le : Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2 ≤ (1 / u₀ + 1 / v₀) ^ 2 := by
      have hc : Real.cos θ ^ 2 / u₀ ^ 2 ≤ (1 / u₀) ^ 2 := by
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_right (Real.cos_sq_le_one θ) (sq_nonneg u₀)
      have hs : Real.sin θ ^ 2 / v₀ ^ 2 ≤ (1 / v₀) ^ 2 := by
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_right (Real.sin_sq_le_one θ) (sq_nonneg v₀)
      have hcross : 0 ≤ 2 * (1 / u₀) * (1 / v₀) := by positivity
      linarith [show (1 / u₀ + 1 / v₀) ^ 2 = (1 / u₀) ^ 2 + (1 / v₀) ^ 2 +
        2 * (1 / u₀) * (1 / v₀) by ring]
    have hinside_le : 1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
        (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2) ≤
        (C * (1 - r) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      have h1r_ge1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r).mpr (by linarith)
      have h1r2_ge : 1 - r ≤ 1 - r ^ 2 := by nlinarith
      have hinv_le : (1 - r ^ 2)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h1r h1r2_ge
      have hsq_rpow : ((1 - r) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - r)⁻¹ := by
        rw [← Real.rpow_natCast ((1 - r) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul h1r.le, Nat.cast_ofNat, show -(1 / 2 : ℝ) * 2 = -1 by ring,
          Real.rpow_neg_one]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith
      have hmul_le : (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
          (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2) ≤
          (w₀ * (1 / u₀ + 1 / v₀)) ^ 2 * (1 - r)⁻¹ := by
        calc (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
              (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)
            ≤ (w₀ ^ 2 * 1 * (1 - r)⁻¹) * (1 / u₀ + 1 / v₀) ^ 2 := by
              rw [div_eq_mul_inv]
              gcongr
          _ = (w₀ * (1 / u₀ + 1 / v₀)) ^ 2 * (1 - r)⁻¹ := by ring
      have hC_sq : (C * (1 - r) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (1 + 2 * (w₀ * (1 / u₀ + 1 / v₀)) + (w₀ * (1 / u₀ + 1 / v₀)) ^ 2) * (1 - r)⁻¹ := by
        rw [mul_pow, hsq_rpow]; dsimp [C]; ring
      rw [hC_sq]
      nlinarith [show 0 ≤ w₀ * (1 / u₀ + 1 / v₀) by positivity]
    rw [Real.norm_of_nonneg (by positivity), mul_one]
    calc r * Real.sqrt (1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
          (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2))
        ≤ 1 * Real.sqrt ((C * (1 - r) ^ (-(1 / 2 : ℝ))) ^ 2) :=
          mul_le_mul hr1.le (Real.sqrt_le_sqrt hinside_le) (Real.sqrt_nonneg _) zero_le_one
      _ = C * (1 - r) ^ (-(1 / 2 : ℝ)) := by
          rw [one_mul, Real.sqrt_sq (by positivity)]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
  have hint_prod' : Integrable
      (Function.uncurry fun r θ : ℝ ↦ r * Real.sqrt (1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
        (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [← hrestrict]
    exact hint_prod.integrable
  exact MeasureTheory.integral_integral_swap hint_prod'

private lemma radial_ellipsoid_inner_eq_beta_integral {α : ℝ} (hα : 0 < α) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r * Real.sqrt (1 + α * r ^ 2 / (1 - r ^ 2)) =
      (α / 2) * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ)) * (1 - s + α * s) ^ (-2 : ℝ) := by
  let g₁ : ℝ → ℝ := fun r ↦ 1 - r ^ 2
  have hg₁_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g₁ (-2 * r) (Set.Ioo (0 : ℝ) 1) r := by
    intro r _
    have hd : HasDerivAt g₁ (0 - 2 * r ^ (2 - 1) * 1) r :=
      (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)
    simpa [g₁, pow_one] using hd.hasDerivWithinAt
  have hg₁_inj : Set.InjOn g₁ (Set.Ioo (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    rcases Set.mem_Ioo.mp hr₁ with ⟨hr₁0, _⟩
    rcases Set.mem_Ioo.mp hr₂ with ⟨hr₂0, _⟩
    nlinarith [sq_nonneg (r₁ - r₂)]
  have hg₁_img : g₁ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, g₁]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.sqrt (1 - t), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (by linarith : 1 - t < 1))
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hchg₁ := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg₁_deriv hg₁_inj
    (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t))))
  rw [hg₁_img] at hchg₁
  have hstep1 : ∫ r in Set.Ioo (0 : ℝ) 1, r * Real.sqrt (1 + α * r ^ 2 / (1 - r ^ 2)) =
      (1 / 2 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) := by
    rw [← MeasureTheory.integral_const_mul, hchg₁]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rcases Set.mem_Ioo.mp hr with ⟨hr0, hr1⟩
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have habs : |-2 * r| = 2 * r := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr0]
    have hsqrt_t : (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - r ^ 2))⁻¹ := by
      rw [Real.rpow_neg h1r2.le, Real.sqrt_eq_rpow]
    have hsub : 1 - (1 - r ^ 2) = r ^ 2 := by ring
    simp only [smul_eq_mul, habs, g₁, hsub, hsqrt_t]
    have hquot : 1 + α * r ^ 2 / (1 - r ^ 2) =
        ((1 - r ^ 2) + α * r ^ 2) / (1 - r ^ 2) := by
      field_simp [h1r2.ne']
    rw [hquot, Real.sqrt_div (by positivity), div_eq_mul_inv]
    ring
  rw [hstep1]
  let g₂ : ℝ → ℝ := fun t ↦ t / (t + α * (1 - t))
  have hden_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < t + α * (1 - t) := by
    intro t ht
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have : 0 < α * (1 - t) := mul_pos hα (sub_pos.mpr ht1)
    linarith
  have hg₂_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g₂ (α / (t + α * (1 - t)) ^ 2) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have hd_num : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hd_den : HasDerivAt (fun x : ℝ ↦ x + α * (1 - x)) (1 - α) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ α * (1 - x)) (-α) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul α
      convert hd_num.add h1 using 1
    have hd := hd_num.div hd_den (hden_pos t ht).ne'
    convert hd.hasDerivWithinAt using 1
    have hnum_eq : 1 * (t + α * (1 - t)) - t * (1 - α) = α := by ring
    rw [hnum_eq]
  have hg₂_inj : Set.InjOn g₂ (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hd1 := (hden_pos t₁ ht₁).ne'
    have hd2 := (hden_pos t₂ ht₂).ne'
    dsimp [g₂] at hEq
    rw [div_eq_div_iff hd1 hd2] at hEq
    have hdiff : α * (t₁ - t₂) = 0 := by linear_combination hEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hα.ne')
  have hg₂_img : g₂ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g₂]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hd := hden_pos t ht
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      refine ⟨div_pos ht0 hd, (div_lt_one hd).mpr ?_⟩
      linarith [mul_pos hα (sub_pos.mpr ht1)]
    · rintro ⟨hs0, hs1⟩
      have hden_s : 0 < 1 - s + α * s := by
        have : 0 < 1 - s := sub_pos.mpr hs1
        have : 0 < α * s := mul_pos hα hs0
        linarith
      refine ⟨α * s / (1 - s + α * s), ⟨div_pos (mul_pos hα hs0) hden_s,
        (div_lt_one hden_s).mpr (by linarith [sub_pos.mpr hs1])⟩, ?_⟩
      have h1t : 1 - α * s / (1 - s + α * s) = (1 - s) / (1 - s + α * s) := by
        field_simp [hden_s.ne']; ring
      rw [h1t]
      field_simp [hden_s.ne', hα.ne']
      ring
  have hchg₂ := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg₂_deriv hg₂_inj
    (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * (1 - s + α * s) ^ (-2 : ℝ))
  rw [hg₂_img] at hchg₂
  have hconst_lhs : (1 / 2 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1,
      (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) : ℝ) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) *
        (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) : ℝ) :=
    (MeasureTheory.integral_const_mul (1 / 2 : ℝ) (fun t : ℝ ↦
      (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) : ℝ))).symm
  have hconst_rhs : (α / 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
      (|α / (s + α * (1 - s)) ^ 2| •
        (g₂ s ^ (-(1 / 2 : ℝ)) * (1 - g₂ s + α * g₂ s) ^ (-2 : ℝ)) : ℝ) =
      ∫ s in Set.Ioo (0 : ℝ) 1, (α / 2) *
        (|α / (s + α * (1 - s)) ^ 2| •
          (g₂ s ^ (-(1 / 2 : ℝ)) * (1 - g₂ s + α * g₂ s) ^ (-2 : ℝ)) : ℝ) :=
    (MeasureTheory.integral_const_mul (α / 2) (fun s : ℝ ↦
      (|α / (s + α * (1 - s)) ^ 2| •
        (g₂ s ^ (-(1 / 2 : ℝ)) * (1 - g₂ s + α * g₂ s) ^ (-2 : ℝ)) : ℝ))).symm
  rw [hchg₂, hconst_lhs, hconst_rhs]
  refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
  rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
  have hd := hden_pos t ht
  have habs : |α / (t + α * (1 - t)) ^ 2| = α / (t + α * (1 - t)) ^ 2 :=
    abs_of_pos (div_pos hα (sq_pos_of_pos hd))
  have h1g₂ : 1 - g₂ t + α * g₂ t = α / (t + α * (1 - t)) := by
    dsimp [g₂]; field_simp [hd.ne']; ring
  have hg₂_rpow : (g₂ t) ^ (-(1 / 2 : ℝ)) =
      t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) := by
    dsimp [g₂]
    rw [Real.div_rpow ht0.le hd.le, div_eq_mul_inv,
      ← Real.rpow_neg hd.le, neg_neg, ← Real.sqrt_eq_rpow]
  have hden_rpow : (α / (t + α * (1 - t))) ^ (-2 : ℝ) =
      α ^ (-2 : ℝ) * (t + α * (1 - t)) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (div_nonneg hα.le hd.le), Real.rpow_neg hα.le,
      Real.rpow_natCast, Real.rpow_natCast, div_pow, inv_div]
    ring
  have hα_mul : α * α ^ (-2 : ℝ) = α⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα.le, Real.rpow_natCast]
    field_simp [hα.ne']
  simp only [smul_eq_mul, habs, h1g₂, hg₂_rpow, hden_rpow]
  calc (1 / 2 : ℝ) * (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)))
      = (1 / 2 : ℝ) * ((α * α ^ (-2 : ℝ)) * α) *
          (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t))) := by
        rw [hα_mul, inv_mul_cancel₀ hα.ne', mul_one]
    _ = (α / 2) * ((α / (t + α * (1 - t)) ^ 2) *
          (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) *
            (α ^ (-2 : ℝ) * (t + α * (1 - t)) ^ 2))) := by
        simp only [div_eq_mul_inv]
        have hinv : ((t + α * (1 - t)) ^ 2)⁻¹ * (t + α * (1 - t)) ^ 2 = 1 :=
          inv_mul_cancel₀ (a := (t + α * (1 - t)) ^ 2) (pow_ne_zero 2 hd.ne')
        calc (1 / 2) * (α * α ^ (-2 : ℝ) * α) *
              (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)))
            = (1 / 2) * (α * α ^ (-2 : ℝ) * α) *
                (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t))) *
                (((t + α * (1 - t)) ^ 2)⁻¹ * (t + α * (1 - t)) ^ 2) := by rw [hinv, mul_one]
          _ = α * 2⁻¹ * (α * ((t + α * (1 - t)) ^ 2)⁻¹ *
                (t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t + α * (1 - t)) *
                  (α ^ (-2 : ℝ) * (t + α * (1 - t)) ^ 2))) := by ring

/-! ### 2. Angular Quadratic Form Integrals -/

private lemma quad_trig_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (θ : ℝ) :
    0 < P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 := by
  have hmin : 0 < min P Q := lt_min hP hQ
  have hle : min P Q * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
      P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 := by
    nlinarith [min_le_left P Q, min_le_right P Q, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  rw [Real.cos_sq_add_sin_sq, mul_one] at hle
  linarith

private lemma integral_inv_quad_trig_half_pi {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹ =
      Real.pi / (2 * Real.sqrt (P * Q)) := by
  let k : ℝ := Real.sqrt (Q / P)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hQ hP)
  have hk_sq : k ^ 2 = Q / P := Real.sq_sqrt (div_nonneg hQ.le hP.le)
  have hk_mul : Real.sqrt P * k = Real.sqrt Q := by
    dsimp [k]; rw [Real.sqrt_div hQ.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP).ne']
  have hsqrtPQ : Real.sqrt (P * Q) = P * k := by
    rw [Real.sqrt_mul hP.le, ← hk_mul, ← mul_assoc, Real.mul_self_sqrt hP.le]
  let F : ℝ → ℝ := fun θ ↦ (Real.sqrt (P * Q))⁻¹ * Real.arctan (k * Real.tan θ)
  have hF_deriv : ∀ θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹) θ := by
    intro θ hθ
    rcases Set.mem_Ico.mp hθ with ⟨hθ0, hθpi⟩
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hcos_pos.ne'
    have harctan : HasDerivAt (Real.arctan ∘ fun x : ℝ ↦ k * Real.tan x)
        ((1 / (1 + (k * Real.tan θ) ^ 2)) * (k * (1 / Real.cos θ ^ 2))) θ :=
      (Real.hasDerivAt_arctan (k * Real.tan θ)).comp θ (htan.const_mul k)
    convert harctan.const_mul (Real.sqrt (P * Q))⁻¹ using 1
    · rfl
    · have hden_ne : P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 ≠ 0 := (quad_trig_pos hP hQ θ).ne'
      have h1tan : 1 + (k * Real.tan θ) ^ 2 =
          (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) / (P * Real.cos θ ^ 2) := by
        rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq]
        field_simp [hP.ne', hcos_pos.ne']
      rw [one_div, h1tan, hsqrtPQ]
      field_simp [hP.ne', hk_pos.ne', hcos_pos.ne', hden_ne]
  have hcont_prim : Continuous (fun b : ℝ ↦
      ∫ θ in (0 : ℝ)..b, (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹) := by
    have hcont_f : Continuous (fun θ : ℝ ↦ (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun θ ↦ (quad_trig_pos hP hQ θ).ne'
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont_f.intervalIntegrable a b) 0
  have htend_lhs : Tendsto
      (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹)) :=
    hcont_prim.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / (2 * Real.sqrt (P * Q)))) := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos_zero : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
      simpa [Real.cos_pi_div_two] using
        (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos_pos : ∀ᶠ θ in 𝓝[<] (Real.pi / 2), 0 < Real.cos θ := by
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with θ hθ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hcos_nhds : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcos_zero, hcos_pos⟩
    have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      have hdiv := Filter.Tendsto.pos_mul_atTop zero_lt_one hsin
        (tendsto_inv_nhdsGT_zero.comp hcos_nhds)
      refine hdiv.congr fun θ ↦ ?_
      simp [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    have hktan : Tendsto (fun θ : ℝ ↦ k * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hk_pos htan_top
    have harctan : Tendsto (fun θ : ℝ ↦ Real.arctan (k * Real.tan θ))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hktan
    convert harctan.const_mul (Real.sqrt (P * Q))⁻¹ using 2
    ring
  have hev_eq : (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)⁻¹)
      =ᶠ[𝓝[<] (Real.pi / 2)] F := by
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with b hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hF_deriv θ ⟨(Set.uIcc_of_le hb.1.le ▸ hθ).1,
        lt_of_le_of_lt (Set.uIcc_of_le hb.1.le ▸ hθ).2 hb.2⟩)
      ((Continuous.inv₀ (by fun_prop) fun θ ↦ (quad_trig_pos hP hQ θ).ne').intervalIntegrable 0 b)
    have hF0 : F 0 = 0 := by simp [F]
    rw [hftc, hF0, sub_zero]
  exact tendsto_nhds_unique (htend_lhs.congr' hev_eq) htend_rhs

private lemma integral_quad_trig_diff_half_pi {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (P * Real.cos θ ^ 2 - Q * Real.sin θ ^ 2) /
        (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 = 0 := by
  let G : ℝ → ℝ := fun θ ↦
    (Real.sin θ * Real.cos θ) / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2)
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G
      ((P * Real.cos θ ^ 2 - Q * Real.sin θ ^ 2) /
        (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) θ := by
    intro θ
    have hd_num : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.cos x)
        (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have hd_den : HasDerivAt (fun x : ℝ ↦ P * Real.cos x ^ 2 + Q * Real.sin x ^ 2)
        (P * (2 * Real.cos θ ^ (2 - 1) * (-Real.sin θ)) +
          Q * (2 * Real.sin θ ^ (2 - 1) * Real.cos θ)) θ :=
      (((Real.hasDerivAt_cos θ).pow 2).const_mul P).add
        (((Real.hasDerivAt_sin θ).pow 2).const_mul Q)
    have hden_ne : P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 ≠ 0 := (quad_trig_pos hP hQ θ).ne'
    convert hd_num.div hd_den hden_ne using 1
    congr 1
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    rw [h21, pow_one, pow_one]
    linear_combination -(P * Real.cos θ ^ 2 - Q * Real.sin θ ^ 2) * hcs
  have hcont : Continuous (fun θ : ℝ ↦
      (P * Real.cos θ ^ 2 - Q * Real.sin θ ^ 2) /
        (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ pow_ne_zero 2 (quad_trig_pos hP hQ θ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ)
    (hcont.intervalIntegrable _ _)]
  simp [G, Real.cos_pi_div_two]

private lemma integral_cos_sin_sq_div_quad_sq {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
      Real.pi / (P * Real.sqrt (P * Q))) ∧
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
      Real.pi / (Q * Real.sqrt (P * Q))) := by
  let I₁ : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2
  let I₂ : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2
  have hint₁ : IntervalIntegrable (fun θ : ℝ ↦
      Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) volume 0 (Real.pi / 2) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (quad_trig_pos hP hQ θ).ne').intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun θ : ℝ ↦
      Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) volume 0 (Real.pi / 2) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (quad_trig_pos hP hQ θ).ne').intervalIntegrable _ _
  have hsum_eq : P * I₁ + Q * I₂ = Real.pi / (2 * Real.sqrt (P * Q)) := by
    dsimp [I₁, I₂]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint₁.const_mul P) (hint₂.const_mul Q),
      ← integral_inv_quad_trig_half_pi hP hQ]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hden_ne : P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 ≠ 0 := (quad_trig_pos hP hQ θ).ne'
    field_simp [hden_ne]
  have hdiff_eq : P * I₁ - Q * I₂ = 0 := by
    have hdiff_lhs : P * I₁ - Q * I₂ = ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (P * Real.cos θ ^ 2 - Q * Real.sin θ ^ 2) /
          (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 := by
      dsimp [I₁, I₂]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint₁.const_mul P) (hint₂.const_mul Q)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hden_ne : P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 ≠ 0 := (quad_trig_pos hP hQ θ).ne'
      field_simp [hden_ne]
    rw [hdiff_lhs, integral_quad_trig_diff_half_pi hP hQ]
  have hI₁ : I₁ = Real.pi / (4 * P * Real.sqrt (P * Q)) := by
    have h2P : 2 * P * I₁ = Real.pi / (2 * Real.sqrt (P * Q)) := by linarith
    have hsq_ne : Real.sqrt (P * Q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne'
    field_simp [hP.ne', hsq_ne] at h2P ⊢
    linarith
  have hI₂ : I₂ = Real.pi / (4 * Q * Real.sqrt (P * Q)) := by
    have h2Q : 2 * Q * I₂ = Real.pi / (2 * Real.sqrt (P * Q)) := by linarith
    have hsq_ne : Real.sqrt (P * Q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne'
    field_simp [hQ.ne', hsq_ne] at h2Q ⊢
    linarith
  have hsymm : ∀ g : ℝ → ℝ, Continuous g →
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.cos θ ^ 2) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (Real.cos θ ^ 2) := by
    intro g hg
    have h1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.cos θ ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, g (Real.cos θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    have h2 : ∫ θ in (-Real.pi)..Real.pi, g (Real.cos θ ^ 2) =
        (∫ θ in (-Real.pi)..0, g (Real.cos θ ^ 2)) +
        (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg.comp (by fun_prop)).intervalIntegrable _ _)
        ((hg.comp (by fun_prop)).intervalIntegrable _ _)).symm
    have hneg : ∫ θ in (-Real.pi)..0, g (Real.cos θ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ g (Real.cos θ ^ 2))
        (a := -Real.pi) (b := 0)
      simp only [neg_neg, neg_zero] at hc
      simpa [Real.cos_neg] using hc
    have h3 : ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ ^ 2) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), g (Real.cos θ ^ 2)) +
        (∫ θ in (Real.pi / 2)..Real.pi, g (Real.cos θ ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg.comp (by fun_prop)).intervalIntegrable _ _)
        ((hg.comp (by fun_prop)).intervalIntegrable _ _)).symm
    have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, g (Real.cos θ ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), g (Real.cos θ ^ 2) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ g (Real.cos θ ^ 2))
        Real.pi (a := Real.pi / 2) (b := Real.pi)
      rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
      simpa [Real.cos_pi_sub] using hc
    linarith
  let clamp01 : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp_cos : ∀ θ : ℝ, clamp01 (Real.cos θ ^ 2) = Real.cos θ ^ 2 := fun θ ↦ by
    dsimp [clamp01]
    rw [min_eq_right (Real.cos_sq_le_one θ), max_eq_right (sq_nonneg _)]
  have hden_clamp_pos : ∀ t : ℝ, 0 < P * clamp01 t + Q * (1 - clamp01 t) := fun t ↦ by
    have ht := hclamp_mem t
    rcases eq_or_lt_of_le ht.1 with h0 | ht0
    · rw [← h0]; linarith [mul_pos hQ (by norm_num : (0 : ℝ) < 1 - 0)]
    · linarith [mul_pos hP ht0, mul_nonneg hQ.le (sub_nonneg.mpr ht.2)]
  constructor
  · let g₁ : ℝ → ℝ := fun t ↦ clamp01 t / (P * clamp01 t + Q * (1 - clamp01 t)) ^ 2
    have hg₁ : Continuous g₁ :=
      Continuous.div hclamp_cont (by fun_prop) fun t ↦ pow_ne_zero 2 (hden_clamp_pos t).ne'
    have hcongr₁ : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, g₁ (Real.cos θ ^ 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp [g₁]
      rw [hclamp_cos,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    have hcongr₁' : ∫ θ in (0 : ℝ)..(Real.pi / 2), g₁ (Real.cos θ ^ 2) = I₁ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [g₁]
      rw [hclamp_cos,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    rw [hcongr₁, hsymm g₁ hg₁, hcongr₁', hI₁]
    field_simp [hP.ne', (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne']
  · let g₂ : ℝ → ℝ := fun t ↦ (1 - clamp01 t) / (P * clamp01 t + Q * (1 - clamp01 t)) ^ 2
    have hg₂ : Continuous g₂ :=
      Continuous.div (continuous_const.sub hclamp_cont) (by fun_prop) fun t ↦
        pow_ne_zero 2 (hden_clamp_pos t).ne'
    have hcongr₂ : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, g₂ (Real.cos θ ^ 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      dsimp [g₂]
      rw [hclamp_cos,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    have hcongr₂' : ∫ θ in (0 : ℝ)..(Real.pi / 2), g₂ (Real.cos θ ^ 2) = I₂ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [g₂]
      rw [hclamp_cos,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    rw [hcongr₂, hsymm g₂ hg₂, hcongr₂', hI₂]
    field_simp [hQ.ne', (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne']

/-- **Unified single-integral reduction for hemiellipsoid curved surface area**:
for any positive semi-axes $u_0, v_0, w_0 > 0$,
$$\mathrm{graphSurfaceArea}(\text{openEllipseDisk } u_0\,v_0, w)
  = \frac{\pi u_0^2 v_0^2 w_0^2}{2} \int_{0}^{1} s^{-1/2}
    \frac{u_0^2(1 - s) + v_0^2(1 - s) + 2 w_0^2 s}
         {\bigl(u_0^2(1 - s) + w_0^2 s\bigr)^{3/2}\bigl(v_0^2(1 - s) + w_0^2 s\bigr)^{3/2}}
    \,ds.$$ -/
theorem hemiellipsoidGraphArea_eq_single_integral {u₀ v₀ w₀ : ℝ}
    (hu : 0 < u₀) (hv : 0 < v₀) (hw : 0 < w₀) :
    graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun x : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (x.1 / u₀) ^ 2 - (x.2 / v₀) ^ 2)) =
    (Real.pi * u₀ ^ 2 * v₀ ^ 2 * w₀ ^ 2 / 2) *
      ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (-(1 / 2 : ℝ)) *
          (u₀ ^ 2 * (1 - s) + v₀ ^ 2 * (1 - s) + 2 * w₀ ^ 2 * s) /
          ((u₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ) *
           (v₀ ^ 2 * (1 - s) + w₀ ^ 2 * s) ^ (3 / 2 : ℝ)) := by
  rw [hemiellipsoidGraphArea_eq_polar hu hv hw]
  let α : ℝ → ℝ := fun θ ↦ w₀ ^ 2 * (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)
  have hα_pos : ∀ θ : ℝ, 0 < α θ := fun θ ↦ by
    have hq := quad_trig_pos (inv_pos.mpr (sq_pos_of_pos hu))
      (inv_pos.mpr (sq_pos_of_pos hv)) θ
    have hq' : 0 < Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2 := by
      simpa [div_eq_inv_mul] using hq
    exact mul_pos (sq_pos_of_pos hw) hq'
  have hα_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ θ : ℝ, c₀ ≤ α θ := by
    refine ⟨w₀ ^ 2 * min (1 / u₀ ^ 2) (1 / v₀ ^ 2), by positivity, fun θ ↦ ?_⟩
    dsimp [α]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w₀)
    have hcs := Real.cos_sq_add_sin_sq θ
    have hle : min (1 / u₀ ^ 2) (1 / v₀ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
        (1 / u₀ ^ 2) * Real.cos θ ^ 2 + (1 / v₀ ^ 2) * Real.sin θ ^ 2 := by
      nlinarith [min_le_left (1 / u₀ ^ 2) (1 / v₀ ^ 2), min_le_right (1 / u₀ ^ 2) (1 / v₀ ^ 2),
        sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    rw [hcs, mul_one] at hle
    simpa [div_eq_inv_mul] using hle
  rcases hα_lower with ⟨c₀, hc₀_pos, hc₀_le⟩
  have hα_upper : ∀ θ : ℝ, α θ ≤ w₀ ^ 2 * (1 / u₀ ^ 2 + 1 / v₀ ^ 2) := fun θ ↦ by
    dsimp [α]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w₀)
    have hc : Real.cos θ ^ 2 / u₀ ^ 2 ≤ 1 / u₀ ^ 2 :=
      div_le_div_of_nonneg_right (Real.cos_sq_le_one θ) (sq_nonneg u₀)
    have hs : Real.sin θ ^ 2 / v₀ ^ 2 ≤ 1 / v₀ ^ 2 :=
      div_le_div_of_nonneg_right (Real.sin_sq_le_one θ) (sq_nonneg v₀)
    linarith
  have hinner : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫ r in Set.Ioo (0 : ℝ) 1,
        r * Real.sqrt (1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
          (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (α θ / 2) * (s ^ (-(1 / 2 : ℝ)) * (1 - s + α θ * s) ^ (-2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hcongr_r : ∫ r in Set.Ioo (0 : ℝ) 1,
        r * Real.sqrt (1 + (w₀ ^ 2 * r ^ 2 / (1 - r ^ 2)) *
          (Real.cos θ ^ 2 / u₀ ^ 2 + Real.sin θ ^ 2 / v₀ ^ 2)) =
        ∫ r in Set.Ioo (0 : ℝ) 1, r * Real.sqrt (1 + α θ * r ^ 2 / (1 - r ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      congr 2; dsimp [α]; ring
    rw [hcongr_r, radial_ellipsoid_inner_eq_beta_integral (hα_pos θ),
      ← MeasureTheory.integral_const_mul]
  rw [hinner]
  let m₀ : ℝ := min 1 c₀
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one hc₀_pos
  have hden_ge : ∀ θ : ℝ, ∀ s ∈ Set.Ioo (0 : ℝ) 1, m₀ ≤ 1 - s + α θ * s := fun θ s hs ↦ by
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    nlinarith [min_le_left (1 : ℝ) c₀, min_le_right (1 : ℝ) c₀, hc₀_le θ]
  have hrestrict : (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (0 : ℝ) 1) =
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  let M : ℝ := (w₀ ^ 2 * (1 / u₀ ^ 2 + 1 / v₀ ^ 2) / 2) * (m₀ ^ 2)⁻¹
  have hM_nonneg : 0 ≤ M := by positivity
  have hint_prod : Integrable
      (Function.uncurry fun θ s : ℝ ↦
        (α θ / 2) * (s ^ (-(1 / 2 : ℝ)) * (1 - s + α θ * s) ^ (-2 : ℝ)))
      ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [← hrestrict]
    have hconst_θ : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp)
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ M * p.2 ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [IntegrableOn, hrestrict]
      exact hconst_θ.mul_prod integrableOn_rpow_neg_half_Ioo
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          (α p.1 / 2) * (p.2 ^ (-(1 / 2 : ℝ)) * (1 - p.2 + α p.1 * p.2) ^ (-2 : ℝ)))
          (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (0 : ℝ) 1) := by
        refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
        · exact ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
            Or.inl (Set.mem_Ioo.mp hp.2).1.ne'
        · exact ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
            Or.inl (lt_of_lt_of_le hm₀_pos (hden_ge p.1 p.2 hp.2)).ne'
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    · refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (Filter.Eventually.of_forall fun ⟨θ, s⟩ hp ↦ ?_)
      rcases Set.mem_Ioo.mp hp.2 with ⟨hs0, hs1⟩
      have hden := lt_of_lt_of_le hm₀_pos (hden_ge θ s hp.2)
      have hnonneg : 0 ≤ (α θ / 2) * (s ^ (-(1 / 2 : ℝ)) * (1 - s + α θ * s) ^ (-2 : ℝ)) :=
        mul_nonneg (div_nonneg (hα_pos θ).le (by norm_num))
          (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hden.le _))
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg hnonneg]
      have hpow_le : (1 - s + α θ * s) ^ (-2 : ℝ) ≤ (m₀ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden.le,
          Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos hm₀_pos)
          (pow_le_pow_left₀ hm₀_pos.le (hden_ge θ s hp.2) 2)
      calc (α θ / 2) * (s ^ (-(1 / 2 : ℝ)) * (1 - s + α θ * s) ^ (-2 : ℝ))
          ≤ (w₀ ^ 2 * (1 / u₀ ^ 2 + 1 / v₀ ^ 2) / 2) *
              (s ^ (-(1 / 2 : ℝ)) * (m₀ ^ 2)⁻¹) := by
            gcongr
            exact hα_upper θ
        _ = M * s ^ (-(1 / 2 : ℝ)) := by dsimp [M]; ring
  rw [MeasureTheory.integral_integral_swap hint_prod, ← MeasureTheory.integral_const_mul (u₀ * v₀),
    ← MeasureTheory.integral_const_mul (Real.pi * u₀ ^ 2 * v₀ ^ 2 * w₀ ^ 2 / 2)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
  let A : ℝ := u₀ ^ 2 * (1 - s) + w₀ ^ 2 * s
  let B : ℝ := v₀ ^ 2 * (1 - s) + w₀ ^ 2 * s
  have hA : 0 < A := by dsimp [A]; nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hw]
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_pos_of_pos hv, sq_pos_of_pos hw]
  let P : ℝ := A / u₀ ^ 2
  let Q : ℝ := B / v₀ ^ 2
  have hP : 0 < P := div_pos hA (sq_pos_of_pos hu)
  have hQ : 0 < Q := div_pos hB (sq_pos_of_pos hv)
  have hint_P : IntegrableOn
      (fun θ : ℝ ↦ Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)
      (Set.Ioo (-Real.pi) Real.pi) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (quad_trig_pos hP hQ θ).ne').continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hint_Q : IntegrableOn
      (fun θ : ℝ ↦ Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)
      (Set.Ioo (-Real.pi) Real.pi) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (quad_trig_pos hP hQ θ).ne').continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rcases integral_cos_sin_sq_div_quad_sq hP hQ with ⟨hcos_int, hsin_int⟩
  have hcongr_θ : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (α θ / 2) * (s ^ (-(1 / 2 : ℝ)) * (1 - s + α θ * s) ^ (-2 : ℝ)) =
      (s ^ (-(1 / 2 : ℝ)) * w₀ ^ 2 / 2) *
        ((1 / u₀ ^ 2) * (Real.pi / (P * Real.sqrt (P * Q))) +
         (1 / v₀ ^ 2) * (Real.pi / (Q * Real.sqrt (P * Q)))) := by
    rw [← hcos_int, ← hsin_int]
    have h1 : (1 / u₀ ^ 2) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) :=
      (MeasureTheory.integral_const_mul (1 / u₀ ^ 2) (fun θ : ℝ ↦
        Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)).symm
    have h2 : (1 / v₀ ^ 2) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2 =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) :=
      (MeasureTheory.integral_const_mul (1 / v₀ ^ 2) (fun θ : ℝ ↦
        Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)).symm
    have h3 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ((1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) +
           (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)) =
        (∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)) +
        (∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)) :=
      MeasureTheory.integral_add (hint_P.const_mul _) (hint_Q.const_mul _)
    have h4 : (s ^ (-(1 / 2 : ℝ)) * w₀ ^ 2 / 2) *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ((1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) +
             (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, (s ^ (-(1 / 2 : ℝ)) * w₀ ^ 2 / 2) *
          ((1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) +
           (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2)) :=
      (MeasureTheory.integral_const_mul (s ^ (-(1 / 2 : ℝ)) * w₀ ^ 2 / 2) (fun θ : ℝ ↦
        (1 / u₀ ^ 2) * (Real.cos θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2) +
        (1 / v₀ ^ 2) * (Real.sin θ ^ 2 / (P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2) ^ 2))).symm
    rw [h1, h2, ← h3, h4]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hden_eq : 1 - s + α θ * s = P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      dsimp [α, P, Q, A, B]
      field_simp [hu.ne', hv.ne']
      linear_combination -(1 - s) * u₀ ^ 2 * v₀ ^ 2 * hcs
    have hden_pos' : 0 < P * Real.cos θ ^ 2 + Q * Real.sin θ ^ 2 := quad_trig_pos hP hQ θ
    rw [hden_eq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden_pos'.le,
      Real.rpow_natCast]
    dsimp [α]
    ring
  rw [hcongr_θ]
  have hsqrtPQ : Real.sqrt (P * Q) = Real.sqrt A * Real.sqrt B / (u₀ * v₀) := by
    dsimp [P, Q]
    rw [div_mul_div_comm, ← mul_pow, Real.sqrt_div (mul_nonneg hA.le hB.le),
      Real.sqrt_mul hA.le, Real.sqrt_sq (mul_nonneg hu.le hv.le)]
  have hA32 : A ^ (3 / 2 : ℝ) = A * Real.sqrt A := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hB32 : B ^ (3 / 2 : ℝ) = B * Real.sqrt B := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hB, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hsqrtPQ, hA32, hB32]
  have hAB_eq : A + B = u₀ ^ 2 * (1 - s) + v₀ ^ 2 * (1 - s) + 2 * w₀ ^ 2 * s := by
    dsimp [A, B]; ring
  rw [← hAB_eq]
  have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  dsimp [P, Q]
  field_simp [hu.ne', hv.ne', hA.ne', hB.ne', hsqA_ne, hsqB_ne]
  ring

end UnifiedReduction

end Papers.arxiv_2210_02858
