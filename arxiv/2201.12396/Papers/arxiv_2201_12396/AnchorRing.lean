module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, "Tubular Surfaces Whose
   Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$", arXiv:2201.12396 (v1),
   https://arxiv.org/abs/2201.12396. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12396.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Differential Geometry and Second-Form Laplacian of Anchor Rings

This module computes the coordinate tangents, unit normal (Gauss map), fundamental forms,
Gaussian and mean curvatures, and third coordinate of $\Delta^{II}\mathbf{N}$ for the standard
toroidal parametrization `anchorRingParam` of an anchor ring of major radius $R$ and minor
radius $r$ ($0 < r < R$) in $\mathbb{E}^3$.

## Main declarations

- `Papers.arxiv_2201_12396.paramTangent_anchorRingParam`,
  `Papers.arxiv_2201_12396.normalCross_anchorRingParam`,
  `Papers.arxiv_2201_12396.normalCross_anchorRingParam_ne_zero`,
  `Papers.arxiv_2201_12396.unitNormal_anchorRingParam`,
  `Papers.arxiv_2201_12396.contDiff_anchorRingParam`: regularity, coordinate tangents,
  nonvanishing normal cross product, and unit normal of `anchorRingParam R r`.
- `Papers.arxiv_2201_12396.curvatures_anchorRingParam`: first fundamental form, Gaussian
  curvature $K = \cos\phi / (r(R + r\cos\phi))$, and mean curvature
  $2H = (2(R + r\cos\phi) - R)/(r(R + r\cos\phi))$.
- `Papers.arxiv_2201_12396.beltramiSecondParamVec_unitNormal_anchorRingParam_two`: third
  coordinate of $\Delta^{II}\mathbf{N}$ on `anchorRingParam R r`.

## Source correspondence

Corresponds to Section 3 (`Tubes in \mathbb{E}^3`, Case I, lines 321--362) of
`main.tex` (`arXiv:2201.12396v1`):
- Anchor-ring parametrization and fundamental forms (lines 324--335):
  `paramTangent_anchorRingParam`, `curvatures_anchorRingParam`.
- Anchor-ring Gauss map and $\Delta^{II} N_3$ (, lines 346 and 360):
  `unitNormal_anchorRingParam`, `beltramiSecondParamVec_unitNormal_anchorRingParam_two`.

## Formalization Notes

None.
-/

public section

open ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2201_12396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def anchorCoordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_anchorCoord (i : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i) (anchorCoordCLM i) p :=
  (anchorCoordCLM i).hasFDerivAt

private lemma secondFundFormMat_anchor_apply (σ : ℝ² → ℝ³) (p : ℝ²)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    secondFundFormMat σ p i j =
      -inner ℝ (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1))
        (paramTangent σ p j) := by
  have hT_diff : DifferentiableAt ℝ (fun q ↦ paramTangent σ q j) p :=
    ((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  let crossBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
            map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
            map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
        map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
        map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
      1
      fun u v ↦ by
        have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            cross_dot_cross]
          have hu : ofLp u ⬝ᵥ ofLp u = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          have hv : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [hu, hv, dotProduct_comm (ofLp v) (ofLp u)]
          nlinarith [sq_nonneg (ofLp u ⬝ᵥ ofLp v)]
        have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
          nlinarith [norm_nonneg (toLp 2 (ofLp u ⨯₃ ofLp v)),
            mul_nonneg (norm_nonneg u) (norm_nonneg v)]
        simpa [one_mul] using hle
  have hnc_diff : DifferentiableAt ℝ (normalCross σ) p :=
    (crossBL.differentiableAt.comp p
      (((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))).clm_apply
      (((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
  have hN_diff : DifferentiableAt ℝ (unitNormal σ) p := by
    have hfun : unitNormal σ = fun q ↦ ‖normalCross σ q‖⁻¹ • normalCross σ q := by
      funext q; exact unitNormal_def σ q
    rw [hfun]
    exact ((hnc_diff.norm ℝ hnc).inv (norm_ne_zero_iff.mpr hnc)).smul hnc_diff
  have hzero : (fun q ↦ inner ℝ (unitNormal σ q) (paramTangent σ q j)) = fun _ ↦ (0 : ℝ) := by
    funext q; exact inner_unitNormal_paramTangent σ q j
  have hd := hN_diff.hasFDerivAt.inner ℝ hT_diff.hasFDerivAt
  rw [hzero] at hd
  have h0 := hd.unique (hasFDerivAt_const (0 : ℝ) p)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at hval
  change inner ℝ (unitNormal σ p) (paramSecondDeriv σ p i j) +
    inner ℝ (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1)) (paramTangent σ p j) = 0 at hval
  rw [secondFundFormMat_apply, real_inner_comm]
  linarith

private lemma inv_mat_fin2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    M⁻¹ i j = M.det⁻¹ * M.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

private lemma hasFDerivAt_anchorRingParam (R r : ℝ) (p : ℝ²) :
    HasFDerivAt (anchorRingParam R r)
      ((anchorCoordCLM 0).smulRight
          (toLp 2 ![-(R + r * Real.cos (p 1)) * Real.sin (p 0),
            (R + r * Real.cos (p 1)) * Real.cos (p 0), 0]) +
        (anchorCoordCLM 1).smulRight
          (toLp 2 ![-r * Real.sin (p 1) * Real.cos (p 0),
            -r * Real.sin (p 1) * Real.sin (p 0), r * Real.cos (p 1)])) p := by
  have hp0_d := hasFDerivAt_anchorCoord 0 p
  have hp1_d := hasFDerivAt_anchorCoord 1 p
  have hΞ : HasFDerivAt (fun q : ℝ² ↦ R + r * Real.cos (q 1))
      ((-r * Real.sin (p 1)) • anchorCoordCLM 1) p := by
    have h1 := (hasFDerivAt_const (R : ℝ) p).add
      (((Real.hasDerivAt_cos (p 1)).const_mul r).comp_hasFDerivAt p hp1_d)
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hcos0 : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 0))
      ((-Real.sin (p 0)) • anchorCoordCLM 0) p := by
    have h1 := (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p hp0_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hsin0 : HasFDerivAt (fun q : ℝ² ↦ Real.sin (q 0))
      ((Real.cos (p 0)) • anchorCoordCLM 0) p := by
    have h1 := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p hp0_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hsin1 : HasFDerivAt (fun q : ℝ² ↦ r * Real.sin (q 1))
      ((r * Real.cos (p 1)) • anchorCoordCLM 1) p := by
    have h1 := ((Real.hasDerivAt_sin (p 1)).const_mul r).comp_hasFDerivAt p hp1_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hc0 := hΞ.mul hcos0
  have hc1 := hΞ.mul hsin0
  let e0 : ℝ³ := toLp 2 ![1, 0, 0]
  let e1 : ℝ³ := toLp 2 ![0, 1, 0]
  let e2 : ℝ³ := toLp 2 ![0, 0, 1]
  have heq : anchorRingParam R r =
      fun q ↦ ((R + r * Real.cos (q 1)) * Real.cos (q 0)) • e0 +
        ((R + r * Real.cos (q 1)) * Real.sin (q 0)) • e1 + (r * Real.sin (q 1)) • e2 := by
    funext q
    ext i; fin_cases i <;>
      simp [anchorRingParam_def, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have htot := ((hc0.smul_const e0).add (hc1.smul_const e1)).add (hsin1.smul_const e2)
  refine htot.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [anchorCoordCLM, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Coordinate tangents of `anchorRingParam R r`. -/
theorem paramTangent_anchorRingParam (R r : ℝ) (p : ℝ²) :
    paramTangent (anchorRingParam R r) p 0 =
        toLp 2 ![-(R + r * Real.cos (p 1)) * Real.sin (p 0),
          (R + r * Real.cos (p 1)) * Real.cos (p 0), 0] ∧
      paramTangent (anchorRingParam R r) p 1 =
        toLp 2 ![-r * Real.sin (p 1) * Real.cos (p 0),
          -r * Real.sin (p 1) * Real.sin (p 0), r * Real.cos (p 1)] := by
  refine ⟨?_, ?_⟩ <;>
    · rw [paramTangent_def, (hasFDerivAt_anchorRingParam R r p).fderiv]
      simp [anchorCoordCLM]

/-- Normal cross product of `anchorRingParam R r`. -/
theorem normalCross_anchorRingParam (R r : ℝ) (p : ℝ²) :
    normalCross (anchorRingParam R r) p =
      (r * (R + r * Real.cos (p 1))) •
        toLp 2 ![Real.cos (p 0) * Real.cos (p 1),
          Real.sin (p 0) * Real.cos (p 1), Real.sin (p 1)] := by
  obtain ⟨ht0, ht1⟩ := paramTangent_anchorRingParam R r p
  rw [normalCross_def, ht0, ht1]
  have htrig := Real.sin_sq_add_cos_sq (p 0)
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · ring
  · linear_combination r * (R + r * Real.cos (p 1)) * Real.sin (p 1) * htrig

/-- Nonvanishing of `normalCross (anchorRingParam R r) p` when $0 < r < R$. -/
theorem normalCross_anchorRingParam_ne_zero {R r : ℝ} (hr : 0 < r) (hR : r < R) (p : ℝ²) :
    normalCross (anchorRingParam R r) p ≠ 0 := by
  rw [normalCross_anchorRingParam]
  have hΞ : 0 < R + r * Real.cos (p 1) := by
    nlinarith [Real.neg_one_le_cos (p 1)]
  refine smul_ne_zero (mul_ne_zero hr.ne' hΞ.ne') ?_
  intro h0
  have h0_eval := congrArg (fun v : ℝ³ ↦ (ofLp v 0) ^ 2 + (ofLp v 1) ^ 2 + (ofLp v 2) ^ 2) h0
  simp only [ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h0_eval
  have hc0 := Real.sin_sq_add_cos_sq (p 0)
  have hc1 := Real.sin_sq_add_cos_sq (p 1)
  nlinarith [sq_nonneg (Real.cos (p 1))]

/-- Unit normal (Gauss map) of `anchorRingParam R r` when $0 < r < R$. -/
theorem unitNormal_anchorRingParam {R r : ℝ} (hr : 0 < r) (hR : r < R) (p : ℝ²) :
    unitNormal (anchorRingParam R r) p =
      toLp 2 ![Real.cos (p 0) * Real.cos (p 1),
        Real.sin (p 0) * Real.cos (p 1), Real.sin (p 1)] := by
  have hΞ : 0 < R + r * Real.cos (p 1) := by nlinarith [Real.neg_one_le_cos (p 1)]
  have hrΞ : 0 < r * (R + r * Real.cos (p 1)) := mul_pos hr hΞ
  have hunit : ‖toLp 2 ![Real.cos (p 0) * Real.cos (p 1),
      Real.sin (p 0) * Real.cos (p 1), Real.sin (p 1)]‖ = 1 := by
    have hsq : ‖toLp 2 ![Real.cos (p 0) * Real.cos (p 1),
        Real.sin (p 0) * Real.cos (p 1), Real.sin (p 1)]‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      have hc0 := Real.sin_sq_add_cos_sq (p 0)
      have hc1 := Real.sin_sq_add_cos_sq (p 1)
      linear_combination Real.cos (p 1) ^ 2 * hc0 + hc1
    nlinarith [norm_nonneg (toLp 2 ![Real.cos (p 0) * Real.cos (p 1),
      Real.sin (p 0) * Real.cos (p 1), Real.sin (p 1)])]
  rw [unitNormal_def, normalCross_anchorRingParam, norm_smul, Real.norm_eq_abs, abs_of_pos hrΞ,
    hunit, mul_one, smul_smul, inv_mul_cancel₀ hrΞ.ne', one_smul]

/-- Smoothness (`ContDiff ℝ 3`) of `anchorRingParam R r`. -/
theorem contDiff_anchorRingParam (R r : ℝ) : ContDiff ℝ 3 (anchorRingParam R r) := by
  let e0 : ℝ³ := toLp 2 ![1, 0, 0]
  let e1 : ℝ³ := toLp 2 ![0, 1, 0]
  let e2 : ℝ³ := toLp 2 ![0, 0, 1]
  have heq : anchorRingParam R r =
      fun q ↦ ((R + r * Real.cos (q 1)) * Real.cos (q 0)) • e0 +
        ((R + r * Real.cos (q 1)) * Real.sin (q 0)) • e1 + (r * Real.sin (q 1)) • e2 := by
    funext q
    ext i; fin_cases i <;>
      simp [anchorRingParam_def, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hp0 : ContDiff ℝ 3 (fun q : ℝ² ↦ q 0) := (anchorCoordCLM 0).contDiff
  have hp1 : ContDiff ℝ 3 (fun q : ℝ² ↦ q 1) := (anchorCoordCLM 1).contDiff
  have hΞ : ContDiff ℝ 3 (fun q : ℝ² ↦ R + r * Real.cos (q 1)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hp1))
  exact (((hΞ.mul (Real.contDiff_cos.comp hp0)).smul contDiff_const).add
    ((hΞ.mul (Real.contDiff_sin.comp hp0)).smul contDiff_const)).add
    ((contDiff_const.mul (Real.contDiff_sin.comp hp1)).smul contDiff_const)

private lemma hasFDerivAt_unitNormal_anchorRingParam {R r : ℝ} (hr : 0 < r) (hR : r < R) (p : ℝ²) :
    HasFDerivAt (unitNormal (anchorRingParam R r))
      ((anchorCoordCLM 0).smulRight
          (toLp 2 ![-Real.sin (p 0) * Real.cos (p 1), Real.cos (p 0) * Real.cos (p 1), 0]) +
        (anchorCoordCLM 1).smulRight
          (toLp 2 ![-Real.cos (p 0) * Real.sin (p 1),
            -Real.sin (p 0) * Real.sin (p 1), Real.cos (p 1)])) p := by
  have hp0_d := hasFDerivAt_anchorCoord 0 p
  have hp1_d := hasFDerivAt_anchorCoord 1 p
  have hcos0 : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 0))
      ((-Real.sin (p 0)) • anchorCoordCLM 0) p := by
    have h1 := (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p hp0_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hsin0 : HasFDerivAt (fun q : ℝ² ↦ Real.sin (q 0))
      ((Real.cos (p 0)) • anchorCoordCLM 0) p := by
    have h1 := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p hp0_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hcos1 : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 1))
      ((-Real.sin (p 1)) • anchorCoordCLM 1) p := by
    have h1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  have hsin1 : HasFDerivAt (fun q : ℝ² ↦ Real.sin (q 1))
      ((Real.cos (p 1)) • anchorCoordCLM 1) p := by
    have h1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul]
  let e0 : ℝ³ := toLp 2 ![1, 0, 0]
  let e1 : ℝ³ := toLp 2 ![0, 1, 0]
  let e2 : ℝ³ := toLp 2 ![0, 0, 1]
  have heq : unitNormal (anchorRingParam R r) =
      fun q ↦ (Real.cos (q 0) * Real.cos (q 1)) • e0 +
        (Real.sin (q 0) * Real.cos (q 1)) • e1 + (Real.sin (q 1)) • e2 := by
    funext q
    rw [unitNormal_anchorRingParam hr hR q]
    ext i; fin_cases i <;>
      simp [e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have htot := (((hcos0.mul hcos1).smul_const e0).add
    ((hsin0.mul hcos1).smul_const e1)).add (hsin1.smul_const e2)
  refine htot.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [anchorCoordCLM, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- First and second fundamental forms, Gaussian curvature, and mean curvature of an anchor ring
`anchorRingParam R r` for $0 < r < R$ (with respect to the outward unit normal). -/
theorem curvatures_anchorRingParam {R r : ℝ} (hr : 0 < r) (hR : r < R) (p : ℝ²) :
    firstFundForm (anchorRingParam R r) p 0 0 = (R + r * Real.cos (p 1)) ^ 2 ∧
      firstFundForm (anchorRingParam R r) p 0 1 = 0 ∧
      firstFundForm (anchorRingParam R r) p 1 0 = 0 ∧
      firstFundForm (anchorRingParam R r) p 1 1 = r ^ 2 ∧
      gaussCurvature (anchorRingParam R r) p =
        Real.cos (p 1) / (r * (R + r * Real.cos (p 1))) ∧
      2 * meanCurvature (anchorRingParam R r) p =
        -((2 * (R + r * Real.cos (p 1)) - R) / (r * (R + r * Real.cos (p 1)))) := by
  have hσ2 : ContDiffAt ℝ 2 (anchorRingParam R r) p :=
    (contDiff_anchorRingParam R r).contDiffAt.of_le (by norm_num)
  have hnc := normalCross_anchorRingParam_ne_zero hr hR p
  obtain ⟨ht0, ht1⟩ := paramTangent_anchorRingParam R r p
  have hfN := (hasFDerivAt_unitNormal_anchorRingParam hr hR p).fderiv
  have hc0 := Real.sin_sq_add_cos_sq (p 0)
  have hc1 := Real.sin_sq_add_cos_sq (p 1)
  have hΞ : 0 < R + r * Real.cos (p 1) := by nlinarith [Real.neg_one_le_cos (p 1)]
  have hg00 : firstFundForm (anchorRingParam R r) p 0 0 = (R + r * Real.cos (p 1)) ^ 2 := by
    rw [firstFundForm_apply, ht0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    linear_combination (R + r * Real.cos (p 1)) ^ 2 * hc0
  have hg01 : firstFundForm (anchorRingParam R r) p 0 1 = 0 := by
    rw [firstFundForm_apply, ht0, ht1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  have hg10 : firstFundForm (anchorRingParam R r) p 1 0 = 0 := by
    rw [(firstFundForm_isSymm (anchorRingParam R r) p).apply 0 1, hg01]
  have hg11 : firstFundForm (anchorRingParam R r) p 1 1 = r ^ 2 := by
    rw [firstFundForm_apply, ht1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    linear_combination r ^ 2 * Real.sin (p 1) ^ 2 * hc0 + r ^ 2 * hc1
  have hb00 : secondFundFormMat (anchorRingParam R r) p 0 0 =
      -(R + r * Real.cos (p 1)) * Real.cos (p 1) := by
    rw [secondFundFormMat_anchor_apply (anchorRingParam R r) p hσ2 hnc 0 0, hfN, ht0,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, anchorCoordCLM,
      PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), one_smul,
      zero_smul, add_zero, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    linear_combination -(R + r * Real.cos (p 1)) * Real.cos (p 1) * hc0
  have hb01 : secondFundFormMat (anchorRingParam R r) p 0 1 = 0 := by
    rw [secondFundFormMat_anchor_apply (anchorRingParam R r) p hσ2 hnc 0 1, hfN, ht1,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, anchorCoordCLM,
      PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), one_smul,
      zero_smul, add_zero, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  have hb11 : secondFundFormMat (anchorRingParam R r) p 1 1 = -r := by
    rw [secondFundFormMat_anchor_apply (anchorRingParam R r) p hσ2 hnc 1 1, hfN, ht1,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, anchorCoordCLM,
      PiLp.proj_apply, PiLp.single_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), one_smul,
      zero_smul, zero_add, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    linear_combination -r * Real.sin (p 1) ^ 2 * hc0 - r * hc1
  have hdetI : (firstFundForm (anchorRingParam R r) p).det =
      r ^ 2 * (R + r * Real.cos (p 1)) ^ 2 := by
    rw [Matrix.det_fin_two, hg00, hg01, hg10, hg11]; ring
  have hdetII : (secondFundFormMat (anchorRingParam R r) p).det =
      r * (R + r * Real.cos (p 1)) * Real.cos (p 1) := by
    rw [Matrix.det_fin_two, (secondFundFormMat_isSymm hσ2).apply 0 1, hb00, hb01, hb11]; ring
  refine ⟨hg00, hg01, hg10, hg11, ?_, ?_⟩
  · rw [gaussCurvature_eq_det_div hnc, hdetII, hdetI]
    field_simp [hr.ne', hΞ.ne']
  · rw [meanCurvature_eq_div_symm hσ2 hnc, hg00, hg01, hg11, hb00, hb01, hb11]
    field_simp [hr.ne', hΞ.ne']
    ring

private lemma partialDeriv_gaussCurvature_anchorRingParam {R r : ℝ}
    (hr : 0 < r) (hR : r < R) (p : ℝ²) :
    PaperLib.Curvilinear.partialDeriv 1 (gaussCurvature (anchorRingParam R r)) p =
      -(R * Real.sin (p 1)) / (r * (R + r * Real.cos (p 1)) ^ 2) := by
  have hΞ : 0 < R + r * Real.cos (p 1) := by nlinarith [Real.neg_one_le_cos (p 1)]
  have heq : gaussCurvature (anchorRingParam R r) =
      (fun q : ℝ² ↦ Real.cos (q 1)) * (fun q : ℝ² ↦ (r * (R + r * Real.cos (q 1)))⁻¹) := by
    funext q
    simp only [Pi.mul_apply, ← div_eq_mul_inv]
    exact (curvatures_anchorRingParam hr hR q).2.2.2.2.1
  rw [PaperLib.Curvilinear.partialDeriv_eq_fderiv]
  have hp1_d : HasFDerivAt (fun q : ℝ² ↦ q 1) (anchorCoordCLM 1) p := hasFDerivAt_anchorCoord 1 p
  have hcos_d : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 1))
      ((-Real.sin (p 1)) • anchorCoordCLM 1) p := by
    have h1 := ((Real.hasDerivAt_cos (p 1)).hasFDerivAt).comp p hp1_d
    refine h1.congr_fderiv ?_
    ext v; simp [anchorCoordCLM, smul_eq_mul, mul_comm]
  have hR_d : HasFDerivAt (fun _ : ℝ² ↦ R) (0 : ℝ² →L[ℝ] ℝ) p := hasFDerivAt_const R p
  have hr_d : HasFDerivAt (fun _ : ℝ² ↦ r) (0 : ℝ² →L[ℝ] ℝ) p := hasFDerivAt_const r p
  have hden_d : HasFDerivAt (fun q : ℝ² ↦ r * (R + r * Real.cos (q 1)))
      ((-r ^ 2 * Real.sin (p 1)) • anchorCoordCLM 1) p := by
    have hd := hr_d.mul (hR_d.add (hr_d.mul hcos_d))
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, zero_apply, anchorCoordCLM, PiLp.proj_apply, smul_eq_mul]
    ring
  have hinv_d : HasFDerivAt (fun q : ℝ² ↦ (r * (R + r * Real.cos (q 1)))⁻¹)
      ((-((r * (R + r * Real.cos (p 1))) ^ 2)⁻¹) •
        ((-r ^ 2 * Real.sin (p 1)) • anchorCoordCLM 1)) p :=
    (hasDerivAt_inv (mul_ne_zero hr.ne' hΞ.ne')).comp_hasFDerivAt p hden_d
  have hquot : HasFDerivAt (gaussCurvature (anchorRingParam R r))
      (Real.cos (p 1) •
          ((-((r * (R + r * Real.cos (p 1))) ^ 2)⁻¹) •
            ((-r ^ 2 * Real.sin (p 1)) • anchorCoordCLM 1)) +
        (r * (R + r * Real.cos (p 1)))⁻¹ •
          ((-Real.sin (p 1)) • anchorCoordCLM 1)) p :=
    heq ▸ (hcos_d.mul hinv_d)
  rw [hquot.fderiv]
  simp only [add_apply, smul_apply, anchorCoordCLM, PiLp.proj_apply,
    PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
  field_simp [hr.ne', hΞ.ne']
  ring

/-- Third coordinate of $\Delta^{II}\mathbf{N}$ for `anchorRingParam R r` where $\cos\phi \neq 0$
(cf. , line 360):
$$\Delta^{II} N_3(u, \phi) = -\frac{(4(R + r\cos\phi) - R)\sin\phi}{2r(R + r\cos\phi)}.$$ -/
theorem beltramiSecondParamVec_unitNormal_anchorRingParam_two {R r : ℝ}
    (hr : 0 < r) (hR : r < R) {p : ℝ²} (hcos : Real.cos (p 1) ≠ 0) :
    beltramiSecondParamVec (secondFundFormMat (anchorRingParam R r))
        (unitNormal (anchorRingParam R r)) p 2 =
      -(((4 * (R + r * Real.cos (p 1)) - R) * Real.sin (p 1)) /
        (2 * r * (R + r * Real.cos (p 1)))) := by
  have hσ3 : ContDiffAt ℝ 3 (anchorRingParam R r) p :=
    (contDiff_anchorRingParam R r).contDiffAt
  have hnc := normalCross_anchorRingParam_ne_zero hr hR p
  obtain ⟨hg00, hg01, hg10, hg11, hK, h2H⟩ := curvatures_anchorRingParam hr hR p
  have hΞ : 0 < R + r * Real.cos (p 1) := by nlinarith [Real.neg_one_le_cos (p 1)]
  have hK_ne : gaussCurvature (anchorRingParam R r) p ≠ 0 := by
    rw [hK]; exact div_ne_zero hcos (mul_ne_zero hr.ne' hΞ.ne')
  have hidx2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rw [beltramiSecondParamVec_unitNormal_eq hσ3 hnc hK_ne, ofLp_add, ofLp_smul, ofLp_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, firstFundGrad_def,
    Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, ofLp_add, ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    invFirstFundForm_def, inv_mat_fin2_apply (firstFundForm (anchorRingParam R r) p),
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,
    (paramTangent_anchorRingParam R r p).1, (paramTangent_anchorRingParam R r p).2,
    unitNormal_anchorRingParam hr hR p, ofLp_toLp, hidx2, hg00, hg01, hg10, hg11, hK, h2H]
  rw [partialDeriv_gaussCurvature_anchorRingParam hr hR p]
  have hdetI : (firstFundForm (anchorRingParam R r) p).det =
      r ^ 2 * (R + r * Real.cos (p 1)) ^ 2 := by
    rw [Matrix.det_fin_two, hg00, hg01, hg10, hg11]; ring
  rw [hdetI]
  set Ξ := R + r * Real.cos (p 1)
  have hΞ_ne : Ξ ≠ 0 := hΞ.ne'
  field_simp [hr.ne', hΞ_ne, hcos]
  ring

end Papers.arxiv_2201_12396
