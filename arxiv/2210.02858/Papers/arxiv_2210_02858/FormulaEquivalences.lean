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
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_02858.AnalyticContinuation
import Papers.arxiv_2210_02858.HemiellipsoidClosedForms

/-!
# Geometric and Analytic Equivalence of Hemiellipsoid Area Formulas (`arXiv:2210.02858v1`)

This module formalizes the Remark following Theorem 6 in Section 3 of Pathan,
Qureshi, and Majid (`arXiv:2210.02858v1`), establishing that the three closed-form expressions
$\hat{S}_1$, $\hat{S}_2$, and $\hat{S}_3$
represent the exact same curved surface area:
1. By an explicit smooth change of coordinates $(X, Y) \mapsto (Y, \sqrt{1 - X^2 - Y^2})$ on the
   two open half-disks of the unit disk, the hemiellipsoid surface areas above the $x$-$y$ plane
   and above the $y$-$z$ plane agree identically for all positive semi-axes $a, b, c > 0$:
   `hemiellipsoidAreaZ a b c = hemiellipsoidAreaX a b c`.
2. Combining this geometric invariance with Theorems 4 and 6 yields
   `ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS2 a b c` for $a \ge b \ge c > 0$ with
   $a^2 / b^2 < 2$, and `ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS3 a b c` for
   $a \ge b \ge c > 0$ with $a^2 / b^2 > 2$.

## Main declarations

* `Papers.arxiv_2210_02858.hemiellipsoidAreaZ_eq_hemiellipsoidAreaX`: geometric equality of the
  hemiellipsoid surface areas above `z = 0` and above `x = 0`.
* `Papers.arxiv_2210_02858.hemiellipsoidAreaX_eq_S1`: evaluation of `hemiellipsoidAreaX` via
  `ellipsoidAreaFormS1` for all `a ≥ b ≥ c > 0`.
* `Papers.arxiv_2210_02858.ellipsoidAreaFormS1_eq_S2`: equivalence of  and
   in Case I (`a^2 / b^2 < 2`).
* `Papers.arxiv_2210_02858.ellipsoidAreaFormS1_eq_S3`: equivalence of  and
   in Case II (`a^2 / b^2 > 2`).

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`, Section 3):
* Remark following Eq.  (equivalence of formulas `\eqref{p12.1}`, `\eqref{t12.1}`,
  and `\eqref{z12.3}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Set
open scoped Topology Real

/-! ### 1. Unit-Disk Surface-Area Integral and Half-Disk Diffeomorphism -/

section UnitDiskEquivalence

private def unitDiskAreaIntegrand (u₀ v₀ w₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((u₀ ^ 2 * v₀ ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2) +
      v₀ ^ 2 * w₀ ^ 2 * q.1 ^ 2 + u₀ ^ 2 * w₀ ^ 2 * q.2 ^ 2) /
    (1 - q.1 ^ 2 - q.2 ^ 2))

private def diskXPos : Set (ℝ × ℝ) := openUnitDisk ∩ {q : ℝ × ℝ | 0 < q.1}
private def diskXNeg : Set (ℝ × ℝ) := openUnitDisk ∩ {q : ℝ × ℝ | q.1 < 0}
private def diskYPos : Set (ℝ × ℝ) := openUnitDisk ∩ {r : ℝ × ℝ | 0 < r.2}
private def diskYNeg : Set (ℝ × ℝ) := openUnitDisk ∩ {r : ℝ × ℝ | r.2 < 0}

private lemma isOpen_openEllipseDisk (u₀ v₀ : ℝ) : IsOpen (openEllipseDisk u₀ v₀) :=
  isOpen_lt (by fun_prop) continuous_const

private lemma isOpen_openUnitDisk : IsOpen openUnitDisk :=
  isOpen_lt (by fun_prop) continuous_const

private lemma measurableSet_openEllipseDisk (u₀ v₀ : ℝ) : MeasurableSet (openEllipseDisk u₀ v₀) :=
  (isOpen_openEllipseDisk u₀ v₀).measurableSet

private lemma measurableSet_openUnitDisk : MeasurableSet openUnitDisk :=
  isOpen_openUnitDisk.measurableSet

private lemma measurableSet_diskXPos : MeasurableSet diskXPos :=
  measurableSet_openUnitDisk.inter (isOpen_lt continuous_const continuous_fst).measurableSet

private lemma measurableSet_diskXNeg : MeasurableSet diskXNeg :=
  measurableSet_openUnitDisk.inter (isOpen_lt continuous_fst continuous_const).measurableSet

private lemma measurableSet_diskYPos : MeasurableSet diskYPos :=
  measurableSet_openUnitDisk.inter (isOpen_lt continuous_const continuous_snd).measurableSet

private lemma measurableSet_diskYNeg : MeasurableSet diskYNeg :=
  measurableSet_openUnitDisk.inter (isOpen_lt continuous_snd continuous_const).measurableSet

private lemma hasFDerivAt_one_sub_sq_sub_sq (q : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ 1 - x.1 ^ 2 - x.2 ^ 2)
      ((-(2 * q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(2 * q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_fst', Pi.smul_apply, smul_eq_mul]
    ring
  have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ 2)
      ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
    ring
  convert ((hasFDerivAt_const (1 : ℝ) q).sub hd1).sub hd2 using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma graphSurfaceArea_hemiellipsoid_eq_unitDisk {u₀ v₀ : ℝ} (w₀ : ℝ)
    (hu : 0 < u₀) (hv : 0 < v₀) :
    graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun p : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) =
    ∫ q in openUnitDisk, unitDiskAreaIntegrand u₀ v₀ w₀ q := by
  have hcongr1 : graphSurfaceArea (openEllipseDisk u₀ v₀)
      (fun p : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) =
      ∫ p in openEllipseDisk u₀ v₀,
        Real.sqrt (1 + (w₀ ^ 2 / (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) *
          (p.1 ^ 2 / u₀ ^ 4 + p.2 ^ 2 / v₀ ^ 4)) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_openEllipseDisk u₀ v₀) fun p hp ↦ ?_
    let q := 1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2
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
      have hd := (hasDerivAt_id' q).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq.ne')
      convert hd using 1
      · ext t; exact Real.sqrt_eq_rpow t
      · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hq.le,
          ← Real.sqrt_eq_rpow]
        ring
    have hf_deriv : HasFDerivAt
        (fun p : ℝ × ℝ ↦ w₀ * Real.sqrt (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2))
        ((w₀ * (2 * Real.sqrt q)⁻¹) • dg) p := by
      have hs := hsqrt_deriv.comp_hasFDerivAt p hdg
      simpa [smul_smul] using hs.const_mul w₀
    rw [hf_deriv.fderiv]
    congr 1
    simp only [dg, FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hq_ne : q ≠ 0 := hq.ne'
    simp only [mul_pow, inv_pow, hsq]
    dsimp only [q] at hq_ne ⊢
    field_simp [hu.ne', hv.ne', hq_ne]
    ring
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
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_openUnitDisk (fun q _ ↦ scaleLin.hasFDerivAt.hasFDerivWithinAt) hscale_inj
    (fun p : ℝ × ℝ ↦ Real.sqrt (1 + (w₀ ^ 2 / (1 - (p.1 / u₀) ^ 2 - (p.2 / v₀) ^ 2)) *
      (p.1 ^ 2 / u₀ ^ 4 + p.2 ^ 2 / v₀ ^ 4)))
  rw [hscale_img] at hchg
  rw [hchg, hscale_det, abs_of_pos (mul_pos hu hv)]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_const_mul]
  symm
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_openUnitDisk fun q hq ↦ ?_
  have hden : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 :=
    sub_pos.mpr (by rw [openUnitDisk_def] at hq; dsimp at hq; linarith)
  simp only [hscale_apply, mul_div_cancel_left₀ _ hu.ne', mul_div_cancel_left₀ _ hv.ne']
  rw [← Real.sqrt_sq (mul_nonneg hu.le hv.le), ← Real.sqrt_mul (sq_nonneg _)]
  dsimp [unitDiskAreaIntegrand]
  congr 1
  field_simp [hu.ne', hv.ne', hden.ne']
  ring

private lemma integrableOn_unitDiskAreaIntegrand {u₀ v₀ w₀ : ℝ}
    (hu : 0 < u₀) (hv : 0 < v₀) (hw : 0 < w₀) :
    IntegrableOn (unitDiskAreaIntegrand u₀ v₀ w₀) openUnitDisk := by
  have hr_val : ∫ r in Set.Ioo (0 : ℝ) 1, r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 / 2 : ℝ) * (Real.Gamma 1 * Real.Gamma (1 / 2) / Real.Gamma (1 + 1 / 2)) := by
    let g : ℝ → ℝ := fun r ↦ r ^ 2
    have hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt g (2 * r) (Set.Ioo (0 : ℝ) 1) r := by
      intro r _
      convert ((hasDerivAt_id' r).pow 2).hasDerivWithinAt using 1
      ring
    have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have h := congr_arg Real.sqrt hEq
      rwa [Real.sqrt_sq (Set.mem_Ioo.mp hr₁).1.le, Real.sqrt_sq (Set.mem_Ioo.mp hr₂).1.le] at h
    have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext s
      simp only [Set.mem_image, Set.mem_Ioo, g]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
      · rintro ⟨hs0, hs1⟩
        refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩
        rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hg_deriv hg_inj (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ)))
    rw [hg_img] at hchg
    have hbeta := Real.betaIntegral_eq_gamma_div (a := 1) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    have hbeta_congr : ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ ((1 : ℝ) - 1) * (1 - s) ^ ((1 / 2 : ℝ) - 1) =
        ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ (-(1 / 2 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    rw [hbeta_congr] at hbeta
    have hcongr2 : ∫ r in Set.Ioo (0 : ℝ) 1, |2 * r| • (1 - g r) ^ (-(1 / 2 : ℝ)) =
        2 * ∫ r in Set.Ioo (0 : ℝ) 1, r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := (Set.mem_Ioo.mp hr).1
      simp only [smul_eq_mul, g, abs_of_pos (by positivity : 0 < 2 * r)]
      ring
    rw [hcongr2, hbeta] at hchg
    linarith
  let Fbase : ℝ × ℝ → ℝ :=
    openUnitDisk.indicator (fun x : ℝ × ℝ ↦ (1 - x.1 ^ 2 - x.2 ^ 2) ^ (-(1 / 2 : ℝ)))
  have hbase_int : Integrable Fbase := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    rw [← integral_comp_polarCoord_symm Fbase]
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨(Set.mem_Ioo.mp hr).1, hθ⟩
    have hrect_eq : ∫ p in polarCoord.target, p.1 • Fbase (polarCoord.symm p) =
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 * (1 - p.1 ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet,
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨r, θ⟩ ↦ ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hr0 : 0 < r
        · by_cases hr1 : r < 1
          · have hmem_rect : (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
              ⟨⟨hr0, hr1⟩, hθ⟩
            have hmem_tgt : (r, θ) ∈ polarCoord.target := hsub hmem_rect
            have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
              simp only [polarCoord_symm_apply]
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hmem_disk : polarCoord.symm (r, θ) ∈ openUnitDisk := by
              rw [openUnitDisk_def]; dsimp; rw [hsq]; nlinarith
            simp only [Set.indicator_of_mem hmem_tgt, Set.indicator_of_mem hmem_rect, smul_eq_mul]
            dsimp only [Fbase]
            rw [Set.indicator_of_mem hmem_disk]
            simp only [polarCoord_symm_apply]
            have hsub_eq : 1 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = 1 - r ^ 2 := by
              have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
                calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                    = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                  _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
              linarith
            rw [hsub_eq]
          · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
              intro hmem; exact hr1 hmem.1.2
            have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
              simp only [polarCoord_symm_apply]
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hnot_disk : polarCoord.symm (r, θ) ∉ openUnitDisk := by
              rw [openUnitDisk_def]; dsimp; rw [hsq]; nlinarith [not_lt.mp hr1]
            rw [Set.indicator_of_notMem hnot_rect]
            by_cases hmem_tgt : (r, θ) ∈ polarCoord.target
            · rw [Set.indicator_of_mem hmem_tgt]
              simp only [Fbase, Set.indicator_of_notMem hnot_disk, smul_zero]
            · rw [Set.indicator_of_notMem hmem_tgt]
        · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
            intro hmem; exact hr0 hmem.1.1
          have hnot_tgt : (r, θ) ∉ polarCoord.target := by
            intro hmem; exact hr0 hmem.1
          rw [Set.indicator_of_notMem hnot_rect, Set.indicator_of_notMem hnot_tgt]
      · have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          intro hmem; exact hθ hmem.2
        have hnot_tgt : (r, θ) ∉ polarCoord.target := by
          intro hmem; exact hθ hmem.2
        rw [Set.indicator_of_notMem hnot_rect, Set.indicator_of_notMem hnot_tgt]
    rw [hrect_eq]
    have hrestrict : (volume : Measure (ℝ × ℝ)).restrict
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    let fr : ℝ → ℝ := fun r ↦ r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ))
    let gθ : ℝ → ℝ := fun _ ↦ 1
    have hfn : (fun p : ℝ × ℝ ↦ p.1 * (1 - p.1 ^ 2) ^ (-(1 / 2 : ℝ))) =
        fun p : ℝ × ℝ ↦ fr p.1 * gθ p.2 := by
      ext p; simp [fr, gθ]
    have hpi : 0 < Real.pi - -Real.pi := by linarith [Real.pi_pos]
    rw [hrestrict, hfn, MeasureTheory.integral_prod_mul]
    simp only [fr, gθ, MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal hpi.le, smul_eq_mul, mul_one, hr_val]
    have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hG3 : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hdisk_base : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1 ^ 2 - q.2 ^ 2) ^ (-(1 / 2 : ℝ)))
      openUnitDisk :=
    (MeasureTheory.integrable_indicator_iff measurableSet_openUnitDisk).mp hbase_int
  let C : ℝ := Real.sqrt (u₀ ^ 2 * v₀ ^ 2 + v₀ ^ 2 * w₀ ^ 2 + u₀ ^ 2 * w₀ ^ 2)
  refine (hdisk_base.const_mul C).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    change Measurable (fun q : ℝ × ℝ ↦ unitDiskAreaIntegrand u₀ v₀ w₀ q)
    dsimp [unitDiskAreaIntegrand]
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_openUnitDisk] with q hq
    have hden : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 :=
      sub_pos.mpr (by rw [openUnitDisk_def] at hq; dsimp at hq; linarith)
    have hden_le : 1 - q.1 ^ 2 - q.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hq1_le : q.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2]
    have hq2_le : q.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.1]
    have ht1 : u₀ ^ 2 * v₀ ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2) ≤ u₀ ^ 2 * v₀ ^ 2 * 1 := by gcongr
    have ht2 : v₀ ^ 2 * w₀ ^ 2 * q.1 ^ 2 ≤ v₀ ^ 2 * w₀ ^ 2 * 1 := by gcongr
    have ht3 : u₀ ^ 2 * w₀ ^ 2 * q.2 ^ 2 ≤ u₀ ^ 2 * w₀ ^ 2 * 1 := by gcongr
    have hnum_le : u₀ ^ 2 * v₀ ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2) +
        v₀ ^ 2 * w₀ ^ 2 * q.1 ^ 2 + u₀ ^ 2 * w₀ ^ 2 * q.2 ^ 2 ≤
        u₀ ^ 2 * v₀ ^ 2 + v₀ ^ 2 * w₀ ^ 2 + u₀ ^ 2 * w₀ ^ 2 := by linarith
    dsimp [unitDiskAreaIntegrand, C]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by positivity),
      Real.sqrt_eq_rpow (1 - q.1 ^ 2 - q.2 ^ 2), div_eq_mul_inv, ← Real.rpow_neg hden.le]
    gcongr

private lemma integral_openUnitDisk_eq_split_x (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f openUnitDisk) :
    ∫ q in openUnitDisk, f q = (∫ q in diskXPos, f q) + ∫ q in diskXNeg, f q := by
  let lineX0 : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.univ
  have hline : volume lineX0 = 0 := by
    dsimp [lineX0]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hae : (openUnitDisk : Set (ℝ × ℝ)) =ᵐ[volume] diskXPos ∪ diskXNeg := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun q hq ↦ ?_) hline, measure_mono_null (fun q hq ↦ ?_) hline⟩
    · rcases hq with ⟨hdisk, hnot⟩
      simp only [diskXPos, diskXNeg, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hnot
      have h0 : q.1 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Or.inr ⟨hdisk, hlt⟩)
        · exact hnot (Or.inl ⟨hdisk, hgt⟩)
      exact ⟨Set.mem_singleton_iff.mpr h0, Set.mem_univ _⟩
    · rcases hq with ⟨hunion, hnot⟩
      exfalso
      rcases hunion with hpos | hneg
      · exact hnot hpos.1
      · exact hnot hneg.1
  have hdisj : Disjoint diskXPos diskXNeg := by
    rw [Set.disjoint_left]
    intro q hp hn
    have hp2 : 0 < q.1 := hp.2
    have hn2 : q.1 < 0 := hn.2
    linarith
  rw [MeasureTheory.setIntegral_congr_set hae,
    MeasureTheory.setIntegral_union hdisj measurableSet_diskXNeg
      (hf.mono_set Set.inter_subset_left) (hf.mono_set Set.inter_subset_left)]

private lemma integral_openUnitDisk_eq_split_y (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f openUnitDisk) :
    ∫ r in openUnitDisk, f r = (∫ r in diskYPos, f r) + ∫ r in diskYNeg, f r := by
  let lineY0 : Set (ℝ × ℝ) := Set.univ ×ˢ ({0} : Set ℝ)
  have hline : volume lineY0 = 0 := by
    dsimp [lineY0]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hae : (openUnitDisk : Set (ℝ × ℝ)) =ᵐ[volume] diskYPos ∪ diskYNeg := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun r hr ↦ ?_) hline, measure_mono_null (fun r hr ↦ ?_) hline⟩
    · rcases hr with ⟨hdisk, hnot⟩
      simp only [diskYPos, diskYNeg, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hnot
      have h0 : r.2 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Or.inr ⟨hdisk, hlt⟩)
        · exact hnot (Or.inl ⟨hdisk, hgt⟩)
      exact ⟨Set.mem_univ _, Set.mem_singleton_iff.mpr h0⟩
    · rcases hr with ⟨hunion, hnot⟩
      exfalso
      rcases hunion with hpos | hneg
      · exact hnot hpos.1
      · exact hnot hneg.1
  have hdisj : Disjoint diskYPos diskYNeg := by
    rw [Set.disjoint_left]
    intro r hp hn
    have hp2 : 0 < r.2 := hp.2
    have hn2 : r.2 < 0 := hn.2
    linarith
  rw [MeasureTheory.setIntegral_congr_set hae,
    MeasureTheory.setIntegral_union hdisj measurableSet_diskYNeg
      (hf.mono_set Set.inter_subset_left) (hf.mono_set Set.inter_subset_left)]

private noncomputable def halfDiskChart (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2, Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2))

private noncomputable def halfDiskChartDeriv (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let z := Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    (Matrix.of ![![0, 1], ![-(q.1 / z), -(q.2 / z)]])).toContinuousLinearMap

private lemma hasFDerivAt_halfDiskChart {q : ℝ × ℝ} (hq : q ∈ openUnitDisk) :
    HasFDerivAt halfDiskChart (halfDiskChartDeriv q) q := by
  let g : ℝ × ℝ → ℝ := fun x ↦ 1 - x.1 ^ 2 - x.2 ^ 2
  have hg_pos : 0 < g q :=
    sub_pos.mpr (by rw [openUnitDisk_def] at hq; dsimp [g] at hq ⊢; linarith)
  let z : ℝ := Real.sqrt (g q)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hg_pos
  have hsqrt_deriv : HasDerivAt Real.sqrt ((2 * z)⁻¹) (g q) := by
    have hd := (hasDerivAt_id' (g q)).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hg_pos.ne')
    convert hd using 1
    · ext t; exact Real.sqrt_eq_rpow t
    · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hg_pos.le,
        ← Real.sqrt_eq_rpow]
      ring
  have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sqrt (g x))
      ((-(q.1 / z)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(q.2 / z)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    change HasFDerivAt (Real.sqrt ∘ g) _ q
    have hcomp := hsqrt_deriv.comp_hasFDerivAt q (hasFDerivAt_one_sub_sq_sub_sq q)
    convert hcomp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hz_pos.ne']
  have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  change HasFDerivAt (fun x : ℝ × ℝ ↦ (x.2, Real.sqrt (g x))) (halfDiskChartDeriv q) q
  have hprod := hd1.prodMk hd2
  convert hprod using 1
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp [halfDiskChartDeriv, Matrix.toLin_finTwoProd_apply]
  · simp only [halfDiskChartDeriv, Matrix.toLin_finTwoProd_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_fst', Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, g]

private lemma det_halfDiskChartDeriv (q : ℝ × ℝ) :
    (halfDiskChartDeriv q).det = q.1 / Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) := by
  simp [halfDiskChartDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

private lemma halfDiskChart_image_pos : halfDiskChart '' diskXPos = diskYPos := by
  ext r
  simp only [Set.mem_image, diskXPos, diskYPos, openUnitDisk_def, Set.mem_inter_iff,
    Set.mem_ofPred_eq, halfDiskChart]
  constructor
  · rintro ⟨q, ⟨hq_disk, hq_pos⟩, rfl⟩
    have hden : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by linarith
    refine ⟨?_, Real.sqrt_pos.mpr hden⟩
    rw [Real.sq_sqrt hden.le]
    nlinarith [sq_pos_of_pos hq_pos]
  · rintro ⟨hr_disk, hr_pos⟩
    have hden : 0 < 1 - r.1 ^ 2 - r.2 ^ 2 := by linarith
    refine ⟨(Real.sqrt (1 - r.1 ^ 2 - r.2 ^ 2), r.1), ⟨?_, Real.sqrt_pos.mpr hden⟩, Prod.ext rfl ?_⟩
    · rw [Real.sq_sqrt hden.le]
      nlinarith [sq_pos_of_pos hr_pos]
    · have hsub : 1 - (Real.sqrt (1 - r.1 ^ 2 - r.2 ^ 2)) ^ 2 - r.1 ^ 2 = r.2 ^ 2 := by
        rw [Real.sq_sqrt hden.le]; ring
      rw [hsub, Real.sqrt_sq hr_pos.le]

private lemma halfDiskChart_image_neg : halfDiskChart '' diskXNeg = diskYPos := by
  ext r
  simp only [Set.mem_image, diskXNeg, diskYPos, openUnitDisk_def, Set.mem_inter_iff,
    Set.mem_ofPred_eq, halfDiskChart]
  constructor
  · rintro ⟨q, ⟨hq_disk, hq_neg⟩, rfl⟩
    have hden : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by linarith
    refine ⟨?_, Real.sqrt_pos.mpr hden⟩
    rw [Real.sq_sqrt hden.le]
    have hq1_sq : 0 < q.1 ^ 2 := by nlinarith
    linarith
  · rintro ⟨hr_disk, hr_pos⟩
    have hden : 0 < 1 - r.1 ^ 2 - r.2 ^ 2 := by linarith
    refine ⟨(-Real.sqrt (1 - r.1 ^ 2 - r.2 ^ 2), r.1),
      ⟨?_, neg_lt_zero.mpr (Real.sqrt_pos.mpr hden)⟩, Prod.ext rfl ?_⟩
    · rw [neg_sq, Real.sq_sqrt hden.le]
      nlinarith [sq_pos_of_pos hr_pos]
    · have hsub : 1 - (-Real.sqrt (1 - r.1 ^ 2 - r.2 ^ 2)) ^ 2 - r.1 ^ 2 = r.2 ^ 2 := by
        rw [neg_sq, Real.sq_sqrt hden.le]; ring
      rw [hsub, Real.sqrt_sq hr_pos.le]

private lemma halfDiskChart_injOn_pos : Set.InjOn halfDiskChart diskXPos := by
  intro q₁ hq₁ q₂ hq₂ hEq
  simp only [halfDiskChart, Prod.mk.injEq] at hEq
  have hd₁ : 0 ≤ 1 - q₁.1 ^ 2 - q₁.2 ^ 2 := by
    have h1 := hq₁.1; rw [openUnitDisk_def] at h1; dsimp at h1; linarith
  have hd₂ : 0 ≤ 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := by
    have h2 := hq₂.1; rw [openUnitDisk_def] at h2; dsimp at h2; linarith
  have hsq_z : 1 - q₁.1 ^ 2 - q₁.2 ^ 2 = 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := by
    calc 1 - q₁.1 ^ 2 - q₁.2 ^ 2
        = (Real.sqrt (1 - q₁.1 ^ 2 - q₁.2 ^ 2)) ^ 2 := (Real.sq_sqrt hd₁).symm
      _ = (Real.sqrt (1 - q₂.1 ^ 2 - q₂.2 ^ 2)) ^ 2 := by rw [hEq.2]
      _ = 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := Real.sq_sqrt hd₂
  have hsq₁ : q₁.1 ^ 2 = q₂.1 ^ 2 := by rw [hEq.1] at hsq_z; linarith
  have h1 : q₁.1 = q₂.1 := by
    have hq1_pos : 0 < q₁.1 := hq₁.2
    have hq2_pos : 0 < q₂.1 := hq₂.2
    have h := congr_arg Real.sqrt hsq₁
    rwa [Real.sqrt_sq hq1_pos.le, Real.sqrt_sq hq2_pos.le] at h
  exact Prod.ext h1 hEq.1

private lemma halfDiskChart_injOn_neg : Set.InjOn halfDiskChart diskXNeg := by
  intro q₁ hq₁ q₂ hq₂ hEq
  simp only [halfDiskChart, Prod.mk.injEq] at hEq
  have hd₁ : 0 ≤ 1 - q₁.1 ^ 2 - q₁.2 ^ 2 := by
    have h1 := hq₁.1; rw [openUnitDisk_def] at h1; dsimp at h1; linarith
  have hd₂ : 0 ≤ 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := by
    have h2 := hq₂.1; rw [openUnitDisk_def] at h2; dsimp at h2; linarith
  have hsq_z : 1 - q₁.1 ^ 2 - q₁.2 ^ 2 = 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := by
    calc 1 - q₁.1 ^ 2 - q₁.2 ^ 2
        = (Real.sqrt (1 - q₁.1 ^ 2 - q₁.2 ^ 2)) ^ 2 := (Real.sq_sqrt hd₁).symm
      _ = (Real.sqrt (1 - q₂.1 ^ 2 - q₂.2 ^ 2)) ^ 2 := by rw [hEq.2]
      _ = 1 - q₂.1 ^ 2 - q₂.2 ^ 2 := Real.sq_sqrt hd₂
  have hsq₁ : (-q₁.1) ^ 2 = (-q₂.1) ^ 2 := by rw [hEq.1] at hsq_z; linarith
  have h1 : q₁.1 = q₂.1 := by
    have hq1_neg : q₁.1 < 0 := hq₁.2
    have hq2_neg : q₂.1 < 0 := hq₂.2
    have h := congr_arg Real.sqrt hsq₁
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)] at h
    linarith
  exact Prod.ext h1 hEq.1

private lemma halfDiskChart_integrand_eq {a b c : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ openUnitDisk) (hq1 : q.1 ≠ 0) :
    |(halfDiskChartDeriv q).det| * unitDiskAreaIntegrand b c a (halfDiskChart q) =
      unitDiskAreaIntegrand a b c q := by
  have hden : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 :=
    sub_pos.mpr (by rw [openUnitDisk_def] at hq; dsimp at hq; linarith)
  have hz_pos : 0 < Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) := Real.sqrt_pos.mpr hden
  rw [det_halfDiskChartDeriv, abs_div, abs_of_pos hz_pos]
  dsimp [unitDiskAreaIntegrand, halfDiskChart]
  have hden2 : 1 - q.2 ^ 2 - (Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)) ^ 2 = q.1 ^ 2 := by
    rw [Real.sq_sqrt hden.le]; ring
  have hnum_eq : b ^ 2 * c ^ 2 * (1 - q.2 ^ 2 - (Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)) ^ 2) +
      c ^ 2 * a ^ 2 * q.2 ^ 2 + b ^ 2 * a ^ 2 * (Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)) ^ 2 =
      a ^ 2 * b ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2) +
        b ^ 2 * c ^ 2 * q.1 ^ 2 + a ^ 2 * c ^ 2 * q.2 ^ 2 := by
    rw [hden2, Real.sq_sqrt hden.le]; ring
  rw [hnum_eq, hden2, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs,
    Real.sqrt_div (by positivity)]
  field_simp [abs_ne_zero.mpr hq1, hz_pos.ne']

/-! ### 2. Geometric and Analytic Equivalences -/

/-- **Geometric Invariance of Hemiellipsoid Surface Area** (`arXiv:2210.02858v1`, Section 3):
for all positive semi-axes `a, b, c > 0`, the curved surface area of the hemiellipsoid
`z = c √(1 - x²/a² - y²/b²)` above `z = 0` equals the curved surface area of the hemiellipsoid
`x = a √(1 - y²/b² - z²/c²)` above `x = 0`. -/
theorem hemiellipsoidAreaZ_eq_hemiellipsoidAreaX {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    hemiellipsoidAreaZ a b c = hemiellipsoidAreaX a b c := by
  have hZ := graphSurfaceArea_hemiellipsoid_eq_unitDisk c ha hb
  have hX := graphSurfaceArea_hemiellipsoid_eq_unitDisk a hb hc
  change graphSurfaceArea (openEllipseDisk a b)
      (fun p : ℝ × ℝ ↦ c * Real.sqrt (1 - (p.1 / a) ^ 2 - (p.2 / b) ^ 2)) =
    graphSurfaceArea (openEllipseDisk b c)
      (fun p : ℝ × ℝ ↦ a * Real.sqrt (1 - (p.1 / b) ^ 2 - (p.2 / c) ^ 2))
  rw [hZ, hX]
  have hintZ := integrableOn_unitDiskAreaIntegrand ha hb hc
  have hintX := integrableOn_unitDiskAreaIntegrand hb hc ha
  rw [integral_openUnitDisk_eq_split_x _ hintZ, integral_openUnitDisk_eq_split_y _ hintX]
  have hpos_eq : ∫ q in diskXPos, unitDiskAreaIntegrand a b c q =
      ∫ r in diskYPos, unitDiskAreaIntegrand b c a r := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_diskXPos
      (fun q hq ↦ (hasFDerivAt_halfDiskChart hq.1).hasFDerivWithinAt)
      halfDiskChart_injOn_pos (unitDiskAreaIntegrand b c a)
    rw [halfDiskChart_image_pos] at hchg
    rw [hchg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_diskXPos fun q hq ↦ ?_
    simp only [smul_eq_mul]
    exact (halfDiskChart_integrand_eq hq.1 hq.2.ne').symm
  have hneg_eq : ∫ q in diskXNeg, unitDiskAreaIntegrand a b c q =
      ∫ r in diskYPos, unitDiskAreaIntegrand b c a r := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_diskXNeg
      (fun q hq ↦ (hasFDerivAt_halfDiskChart hq.1).hasFDerivWithinAt)
      halfDiskChart_injOn_neg (unitDiskAreaIntegrand b c a)
    rw [halfDiskChart_image_neg] at hchg
    rw [hchg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_diskXNeg fun q hq ↦ ?_
    dsimp [diskXNeg] at hq
    simp only [smul_eq_mul]
    exact (halfDiskChart_integrand_eq hq.1 hq.2.ne).symm
  have hy_neg_eq : ∫ r in diskYNeg, unitDiskAreaIntegrand b c a r =
      ∫ r in diskYPos, unitDiskAreaIntegrand b c a r := by
    let reflY : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        (Matrix.of ![![1, 0], ![0, -1]])).toContinuousLinearMap
    have hrefl_apply : ∀ r : ℝ × ℝ, reflY r = (r.1, -r.2) := by
      intro r; simp [reflY, Matrix.toLin_finTwoProd_apply]
    have hrefl_det : reflY.det = -1 := by
      simp [reflY, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
        Matrix.det_fin_two_of]
    have hrefl_inj : Set.InjOn reflY diskYNeg := by
      intro r₁ _ r₂ _ hEq
      rw [hrefl_apply, hrefl_apply, Prod.mk.injEq] at hEq
      exact Prod.ext hEq.1 (neg_inj.mp hEq.2)
    have hrefl_img : reflY '' diskYNeg = diskYPos := by
      ext r
      simp only [Set.mem_image, diskYNeg, diskYPos, openUnitDisk_def, Set.mem_inter_iff,
        Set.mem_ofPred_eq, hrefl_apply]
      constructor
      · rintro ⟨q, ⟨hq_disk, hq_neg⟩, rfl⟩
        refine ⟨?_, neg_pos.mpr hq_neg⟩
        simpa [neg_sq] using hq_disk
      · rintro ⟨hr_disk, hr_pos⟩
        refine ⟨(r.1, -r.2), ⟨?_, neg_lt_zero.mpr hr_pos⟩, Prod.ext rfl (neg_neg r.2)⟩
        simpa [neg_sq] using hr_disk
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_diskYNeg (fun r _ ↦ reflY.hasFDerivAt.hasFDerivWithinAt)
      hrefl_inj (unitDiskAreaIntegrand b c a)
    rw [hrefl_img] at hchg
    rw [hchg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_diskYNeg fun r _ ↦ ?_
    simp [smul_eq_mul, hrefl_det, hrefl_apply, unitDiskAreaIntegrand]
  rw [hpos_eq, hneg_eq, hy_neg_eq]

/-- **Universal Evaluation of `hemiellipsoidAreaX`** (`arXiv:2210.02858v1`, Section 3):
for all `a ≥ b ≥ c > 0` (including the Case I/Case II boundary `a² / b² = 2`), the curved surface
area of the hemiellipsoid `x = a √(1 - y²/b² - z²/c²)` above `x = 0` equals
`ellipsoidAreaFormS1 a b c`. -/
theorem hemiellipsoidAreaX_eq_S1 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    hemiellipsoidAreaX a b c = ellipsoidAreaFormS1 a b c := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc hb
  have ha_pos : 0 < a := lt_of_lt_of_le hb_pos ha
  exact (hemiellipsoidAreaZ_eq_hemiellipsoidAreaX ha_pos hb_pos hc).symm.trans
    (hemiellipsoidAreaZ_eq ha hb hc)

/-- **Equivalence of Formulas `\eqref{p12.1}` and `\eqref{t12.1}`** (Remark following
 of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0` with `a² / b² < 2`,
`ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS2 a b c`. -/
theorem ellipsoidAreaFormS1_eq_S2 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hcase : a ^ 2 / b ^ 2 < 2) :
    ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS2 a b c :=
  (hemiellipsoidAreaX_eq_S1 ha hb hc).symm.trans (hemiellipsoidAreaX_eq_caseOne ha hb hc hcase)

/-- **Equivalence of Formulas `\eqref{p12.1}` and `\eqref{z12.3}`** (Remark following
 of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0` with `2 < a² / b²`,
`ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS3 a b c`. -/
theorem ellipsoidAreaFormS1_eq_S3 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hcase : 2 < a ^ 2 / b ^ 2) :
    ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS3 a b c := by
  have hb_pos : 0 < b := lt_of_lt_of_le hc hb
  have hba : b < a := by
    refine lt_of_le_of_ne ha fun heq ↦ ?_
    rw [← heq, div_self (sq_pos_of_pos hb_pos).ne'] at hcase
    linarith
  exact (hemiellipsoidAreaX_eq_S1 ha hb hc).symm.trans
    (hemiellipsoidAreaX_eq_caseTwo hc hb hba hcase)

end UnitDiskEquivalence

end Papers.arxiv_2210_02858
