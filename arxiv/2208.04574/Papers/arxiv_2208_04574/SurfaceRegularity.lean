module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04574.ShellKinematics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reference-Surface Continuity, Pointwise Bounds, and `L^\infty(\omega)` Geometric Tensors

Pointwise continuity and uniform `L^\infty(\omega)` measurability/boundedness bounds for the
reference-surface geometric tensors (`gradSurfaceMat`, `gradTheta0`, `(gradTheta0)⁻¹`, `tensorB`,
`tensorC`, `meanCurv`, `gaussCurv`, and `det gradTheta0`) over a `C²` regular parametric surface
(`linear-models.tex`, Sections 3.2 and 3.3).

## Main declarations

- **Pointwise continuity**: `continuousAt_paramTangent`, `continuousAt_paramSecondDeriv`,
  `continuousAt_normalCross`, `continuousAt_unitNormal`, `continuousAt_gradSurfaceMat`,
  `continuousAt_gradTheta0`, `continuousAt_det_gradTheta0`, `continuousAt_inv_gradTheta0`,
  `continuousAt_weingartenMap`, `continuousAt_tensorB`, `continuousAt_tensorC`,
  `continuousAt_meanCurv`, `continuousAt_gaussCurv`.
- **Bounded measurability (`L^\infty(\omega)`)**: `aesm_of_continuousAt`,
  `gradSurfaceMat_ext_meas_bd`, `inv_gradTheta0_meas_bd`, `geom_tensors_meas_bd`,
  `nc_ne_zero_of_det`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  regularity assumptions `\eqref{26lin}`, `\eqref{26lin2}` (Sections 2.2, 3.2, 3.3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Pointwise Continuity of Reference-Surface Geometric Fields -/

section PointwiseContinuity

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

/-- Pointwise continuity of coordinate tangent vectors `paramTangent y₀ · α`. -/
theorem continuousAt_paramTangent {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (α : Fin 2) :
    ContinuousAt (fun q ↦ ParametricSurface.paramTangent y₀ q α) x := by
  have hfd : ContinuousAt (fderiv ℝ y₀) x := hy₀.continuousAt_fderiv (by simp)
  have hev : ContinuousAt (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ y₀ x) :=
    (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single α (1 : ℝ))).continuous.continuousAt
  exact hev.comp hfd

/-- Pointwise continuity of second partial derivatives `paramSecondDeriv y₀ · α β`. -/
theorem continuousAt_paramSecondDeriv {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (α β : Fin 2) :
    ContinuousAt (fun q ↦ ParametricSurface.paramSecondDeriv y₀ q α β) x := by
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ y₀) x := hy₀.fderiv_right (by norm_num)
  have htan_cd : ContDiffAt ℝ 1 (fun q ↦ ParametricSurface.paramTangent y₀ q β) x :=
    (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single β (1 : ℝ))).contDiff.contDiffAt.comp
      x hfd1
  have hfd2 : ContinuousAt (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent y₀ q β)) x :=
    htan_cd.continuousAt_fderiv (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ³
    (EuclideanSpace.single α (1 : ℝ))).continuous.continuousAt.comp hfd2

/-- Pointwise continuity of `ParametricSurface.normalCross y₀`. -/
theorem continuousAt_normalCross {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) :
    ContinuousAt (ParametricSurface.normalCross y₀) x := by
  have hc : ∀ α i, ContinuousAt
      (fun q ↦ WithLp.ofLp (ParametricSurface.paramTangent y₀ q α) i) x := fun α i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt).comp
      (continuousAt_paramTangent hy₀ α)
  have hpi : ContinuousAt (fun q ↦ WithLp.ofLp (ParametricSurface.normalCross y₀ q)) x := by
    rw [continuousAt_pi]; intro i
    have hfun : (fun q ↦ WithLp.ofLp (ParametricSurface.normalCross y₀ q) i) =
        fun q ↦ ![WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 1 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 2 -
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 2 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 1,
          WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 2 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 0 -
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 0 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 2,
          WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 0 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 1 -
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 0) 1 *
            WithLp.ofLp (ParametricSurface.paramTangent y₀ q 1) 0] i := by
      funext q; rw [ParametricSurface.normalCross_def, WithLp.ofLp_toLp, cross_apply]
    rw [hfun]; fin_cases i <;> exact ((hc 0 _).mul (hc 1 _)).sub ((hc 0 _).mul (hc 1 _))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp hpi

/-- Pointwise continuity of `ParametricSurface.unitNormal y₀` at a regular `C²` point. -/
theorem continuousAt_unitNormal {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    ContinuousAt (ParametricSurface.unitNormal y₀) x := by
  have hc := continuousAt_normalCross hy₀
  have hn : ContinuousAt (fun q ↦ ‖ParametricSurface.normalCross y₀ q‖) x := hc.norm
  exact (hn.inv₀ (norm_ne_zero_iff.mpr hnc)).smul hc

/-- Entrywise continuity of `gradSurfaceMat y₀`. -/
theorem continuousAt_gradSurfaceMat {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (i : Fin 3) (α : Fin 2) :
    ContinuousAt (fun q ↦ gradSurfaceMat y₀ q i α) x := by
  simp_rw [gradSurfaceMat_apply]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt).comp
    (continuousAt_paramTangent hy₀ α)

/-- Entrywise continuity of `gradTheta0 y₀` at a regular `C²` point. -/
theorem continuousAt_gradTheta0 {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun q ↦ gradTheta0 y₀ q i j) x := by
  simp_rw [gradTheta0_apply, appendCol_apply]
  split_ifs
  · exact continuousAt_gradSurfaceMat hy₀ i _
  · simp_rw [unitNormalVec_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt).comp
      (continuousAt_unitNormal hy₀ hnc)

/-- Pointwise continuity of `(gradTheta0 y₀ ·).det`. -/
theorem continuousAt_det_gradTheta0 {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) :
    ContinuousAt (fun q ↦ (gradTheta0 y₀ q).det) x := by
  have hfun : (fun q ↦ (gradTheta0 y₀ q).det) =
      fun q ↦ ‖ParametricSurface.normalCross y₀ q‖ := by
    funext q; exact det_gradTheta0_eq_norm_normalCross y₀ q
  rw [hfun]; exact (continuousAt_normalCross hy₀).norm

/-- Entrywise continuity of `(gradTheta0 y₀ ·)⁻¹` at a regular `C²` point. -/
theorem continuousAt_inv_gradTheta0 {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun q ↦ (gradTheta0 y₀ q)⁻¹ i j) x := by
  have hfun : (fun q ↦ (gradTheta0 y₀ q)⁻¹ i j) =
      fun q ↦ (gradTheta0 y₀ q).det⁻¹ * (gradTheta0 y₀ q).adjugate i j := by
    funext q
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hdet_ne : (gradTheta0 y₀ x).det ≠ 0 := (isUnit_det_gradTheta0 hnc).ne_zero
  have hadj : ContinuousAt (fun q ↦ (gradTheta0 y₀ q).adjugate i j) x := by
    have he : ∀ r s, ContinuousAt (fun q ↦ gradTheta0 y₀ q r s) x :=
      fun r s ↦ continuousAt_gradTheta0 hy₀ hnc r s
    simp_rw [Matrix.adjugate_fin_three]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
    all_goals first
      | exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
      | exact ((he _ _).mul (he _ _)).neg.add ((he _ _).mul (he _ _))
  exact ((continuousAt_det_gradTheta0 hy₀).inv₀ hdet_ne).mul hadj

/-- Entrywise continuity of `weingartenMap y₀` at a regular `C²` point. -/
theorem continuousAt_weingartenMap {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 2) :
    ContinuousAt (fun q ↦ weingartenMap y₀ q i j) x := by
  have hI : ∀ a b : Fin 2, ContinuousAt (fun q ↦ ParametricSurface.firstFundForm y₀ q a b) x :=
    fun a b ↦ (continuousAt_paramTangent hy₀ a).inner (continuousAt_paramTangent hy₀ b)
  have hII : ∀ a b : Fin 2, ContinuousAt (fun q ↦ ParametricSurface.secondFundFormMat y₀ q a b) x :=
    fun a b ↦ (continuousAt_paramSecondDeriv hy₀ a b).inner (continuousAt_unitNormal hy₀ hnc)
  have hdet_eq : ∀ q, (ParametricSurface.firstFundForm y₀ q).det =
      ParametricSurface.firstFundForm y₀ q 0 0 * ParametricSurface.firstFundForm y₀ q 1 1 -
        ParametricSurface.firstFundForm y₀ q 0 1 * ParametricSurface.firstFundForm y₀ q 1 0 :=
    fun q ↦ Matrix.det_fin_two _
  have hdet_c : ContinuousAt (fun q ↦ (ParametricSurface.firstFundForm y₀ q).det) x := by
    simp only [hdet_eq]; exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hdet_ne : (ParametricSurface.firstFundForm y₀ x).det ≠ 0 := by
    rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hI_inv : ∀ a b : Fin 2,
      ContinuousAt (fun q ↦ (ParametricSurface.firstFundForm y₀ q)⁻¹ a b) x := fun a b ↦ by
    have hfun : (fun q ↦ (ParametricSurface.firstFundForm y₀ q)⁻¹ a b) = fun q ↦
        (ParametricSurface.firstFundForm y₀ q).det⁻¹ *
          (ParametricSurface.firstFundForm y₀ q).adjugate a b := by
      funext q
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    have hadj : ContinuousAt
        (fun q ↦ (ParametricSurface.firstFundForm y₀ q).adjugate a b) x := by
      simp_rw [Matrix.adjugate_fin_two]
      rcases fin2_cases a with rfl | rfl <;>
        rcases fin2_cases b with rfl | rfl <;>
        simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hI 1 1
      · exact (hI 0 1).neg
      · exact (hI 1 0).neg
      · exact hI 0 0
    exact (hdet_c.inv₀ hdet_ne).mul hadj
  have hfun : (fun q ↦ weingartenMap y₀ q i j) =
      fun q ↦ (ParametricSurface.firstFundForm y₀ q)⁻¹ i 0 *
        ParametricSurface.secondFundFormMat y₀ q 0 j +
        (ParametricSurface.firstFundForm y₀ q)⁻¹ i 1 *
        ParametricSurface.secondFundFormMat y₀ q 1 j := by
    funext q; rw [weingartenMap_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  exact ((hI_inv i 0).mul (hII 0 j)).add ((hI_inv i 1).mul (hII 1 j))

/-- Entrywise continuity of `tensorB y₀` at a regular `C²` point. -/
theorem continuousAt_tensorB {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun q ↦ tensorB y₀ q i j) x := by
  have hev : (fun q ↦ tensorB y₀ q i j) =ᶠ[𝓝 x]
      fun q ↦ (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q) * (gradTheta0 y₀ q)⁻¹) i j := by
    have hopen : ∀ᶠ q in 𝓝 x, ParametricSurface.normalCross y₀ q ≠ 0 ∧ ContDiffAt ℝ 2 y₀ q :=
      ((continuousAt_normalCross hy₀).eventually_ne hnc).and (hy₀.eventually (by simp))
    filter_upwards [hopen] with q ⟨hq_nc, hq_cd⟩
    rw [tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hq_cd hq_nc]
  refine ContinuousAt.congr ?_ hev.symm
  have hL : ∀ k : Fin 3, ContinuousAt
      (fun q ↦ (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q)) i k) x := fun k ↦ by
    have hk : ∀ a : Fin 2, ContinuousAt
        (fun q ↦ liftFlat (weingartenMap y₀ q) ⟨a.val, by omega⟩ k) x := fun a ↦ by
      have ha0 : (⟨a.val, by omega⟩ : Fin 2) = a := Fin.eta a _
      rcases fin3_cases k with rfl | rfl | rfl
      · simpa [liftFlat_apply, a.isLt, ha0] using continuousAt_weingartenMap hy₀ hnc a 0
      · simpa [liftFlat_apply, a.isLt, ha0] using continuousAt_weingartenMap hy₀ hnc a 1
      · simp only [Fin.isValue, liftFlat_apply, Order.lt_two_iff, Fin.coe_ofNat_eq_mod,
          Nat.mod_succ, lt_self_iff_false, ↓reduceDIte]
        exact continuousAt_const
    have hsum : (fun q ↦ (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q)) i k) =
        fun q ↦ gradTheta0 y₀ q i 0 * liftFlat (weingartenMap y₀ q) 0 k +
          gradTheta0 y₀ q i 1 * liftFlat (weingartenMap y₀ q) 1 k := by
      funext q; rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [liftFlat_apply]
    rw [hsum]
    exact ((continuousAt_gradTheta0 hy₀ hnc i 0).mul (hk 0)).add
      ((continuousAt_gradTheta0 hy₀ hnc i 1).mul (hk 1))
  have hsum : (fun q ↦ (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q) *
      (gradTheta0 y₀ q)⁻¹) i j) = fun q ↦
      (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q)) i 0 * (gradTheta0 y₀ q)⁻¹ 0 j +
      (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q)) i 1 * (gradTheta0 y₀ q)⁻¹ 1 j +
      (gradTheta0 y₀ q * liftFlat (weingartenMap y₀ q)) i 2 * (gradTheta0 y₀ q)⁻¹ 2 j := by
    funext q; rw [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hsum]
  exact (((hL 0).mul (continuousAt_inv_gradTheta0 hy₀ hnc 0 j)).add
    ((hL 1).mul (continuousAt_inv_gradTheta0 hy₀ hnc 1 j))).add
    ((hL 2).mul (continuousAt_inv_gradTheta0 hy₀ hnc 2 j))

/-- Entrywise continuity of `tensorC y₀` at a regular `C²` point. -/
theorem continuousAt_tensorC {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun q ↦ tensorC y₀ q i j) x := by
  have hev : (fun q ↦ tensorC y₀ q i j) =ᶠ[𝓝 x]
      fun q ↦ (-vecCrossMat (unitNormalVec y₀ q) (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
    filter_upwards [(continuousAt_normalCross hy₀).eventually_ne hnc] with q hq
    rw [tensorC_eq_neg_vecCrossMat_unitNormal hq]
  refine ContinuousAt.congr ?_ hev.symm
  have hu : ∀ k, ContinuousAt (fun q ↦ unitNormalVec y₀ q k) x := fun k ↦ by
    simp_rw [unitNormalVec_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).continuousAt).comp
      (continuousAt_unitNormal hy₀ hnc)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, vecCrossMat_one, anti_apply, Fin.isValue, neg_neg, neg_zero]
  all_goals first
    | exact continuousAt_const
    | exact (hu _).neg
    | exact hu _

/-- Pointwise continuity of `meanCurv y₀` at a regular `C²` point. -/
theorem continuousAt_meanCurv {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    ContinuousAt (meanCurv y₀) x := by
  have hfun : meanCurv y₀ =
      fun q ↦ (1 / 2 : ℝ) * (weingartenMap y₀ q 0 0 + weingartenMap y₀ q 1 1) := by
    funext q; have h := two_mul_meanCurv_eq_trace_weingartenMap y₀ q
    rw [Matrix.trace_fin_two] at h; linarith
  rw [hfun]
  exact continuousAt_const.mul
    ((continuousAt_weingartenMap hy₀ hnc 0 0).add (continuousAt_weingartenMap hy₀ hnc 1 1))

/-- Pointwise continuity of `gaussCurv y₀` at a regular `C²` point. -/
theorem continuousAt_gaussCurv {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    ContinuousAt (gaussCurv y₀) x := by
  have hfun : gaussCurv y₀ = fun q ↦
      weingartenMap y₀ q 0 0 * weingartenMap y₀ q 1 1 -
        weingartenMap y₀ q 0 1 * weingartenMap y₀ q 1 0 := by
    funext q; rw [gaussCurv_eq_det_weingartenMap, Matrix.det_fin_two]
  rw [hfun]
  exact ((continuousAt_weingartenMap hy₀ hnc 0 0).mul
    (continuousAt_weingartenMap hy₀ hnc 1 1)).sub
    ((continuousAt_weingartenMap hy₀ hnc 0 1).mul (continuousAt_weingartenMap hy₀ hnc 1 0))

end PointwiseContinuity

/-! ### 2. Entrywise Frobenius Bounds and `L^\infty(\omega)` Measurability -/

section BoundedMeasurability

/-- Every matrix entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_entry_le_frobenius {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) : |M i j| ≤ ‖M‖ := by
  have hsq : |M i j| ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [sq_abs, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    calc (M i j) ^ 2 = M i j * M i j := sq (M i j)
      _ ≤ ∑ s : Fin n, M i s * M i s :=
        Finset.single_le_sum (fun s _ ↦ mul_self_nonneg (M i s)) (Finset.mem_univ j)
      _ ≤ ∑ r : Fin m, ∑ s : Fin n, M r s * M r s :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (M r s))
          (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg M)

/-- Pointwise continuity on an open set implies `AEStronglyMeasurable` on `volume.restrict ω`. -/
theorem aesm_of_continuousAt {ω : Opens ℝ²} {f : ℝ² → ℝ}
    (hf : ∀ x ∈ (ω : Set ℝ²), ContinuousAt f x) :
    AEStronglyMeasurable f (volume.restrict (ω : Set ℝ²)) :=
  ContinuousOn.aestronglyMeasurable (fun x hx ↦ (hf x hx).continuousWithinAt)
    ω.isOpen.measurableSet

/-- Explicit determinant bound from a Frobenius norm bound on a `3 × 3` matrix. -/
theorem det_bound_of_norm_le (M : Matrix (Fin 3) (Fin 3) ℝ) {R : ℝ}
    (hR : ‖M‖ ≤ R) : |M.det| ≤ 6 * R ^ 3 := by
  have hR_nn : 0 ≤ R := (norm_nonneg M).trans hR
  have he : ∀ i j, |M i j| ≤ R := fun i j ↦ (abs_entry_le_frobenius M i j).trans hR
  have h3 : ∀ a b c : ℝ, |a| ≤ R → |b| ≤ R → |c| ≤ R → |a * b * c| ≤ R ^ 3 :=
    fun a b c ha hb hc ↦ by
      rw [abs_mul, abs_mul, show R ^ 3 = R * R * R by ring]
      exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hR_nn) hc (abs_nonneg _)
        (mul_nonneg hR_nn hR_nn)
  rw [Matrix.det_fin_three]
  have hp1 : |M 0 0 * M 1 1 * M 2 2| ≤ R ^ 3 := h3 _ _ _ (he 0 0) (he 1 1) (he 2 2)
  have hp2 : |M 0 0 * M 1 2 * M 2 1| ≤ R ^ 3 := h3 _ _ _ (he 0 0) (he 1 2) (he 2 1)
  have hp3 : |M 0 1 * M 1 0 * M 2 2| ≤ R ^ 3 := h3 _ _ _ (he 0 1) (he 1 0) (he 2 2)
  have hp4 : |M 0 1 * M 1 2 * M 2 0| ≤ R ^ 3 := h3 _ _ _ (he 0 1) (he 1 2) (he 2 0)
  have hp5 : |M 0 2 * M 1 0 * M 2 1| ≤ R ^ 3 := h3 _ _ _ (he 0 2) (he 1 0) (he 2 1)
  have hp6 : |M 0 2 * M 1 1 * M 2 0| ≤ R ^ 3 := h3 _ _ _ (he 0 2) (he 1 1) (he 2 0)
  have h1 : |M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1| ≤ 2 * R ^ 3 :=
    (abs_sub _ _).trans (by linarith only [hp1, hp2])
  have h2 : |M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2| ≤
      3 * R ^ 3 := (abs_sub _ _).trans (by linarith only [h1, hp3])
  have h4 : |M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0| ≤ 4 * R ^ 3 := (abs_add_le _ _).trans (by linarith only [h2, hp4])
  have h5 : |M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1| ≤ 5 * R ^ 3 :=
    (abs_add_le _ _).trans (by linarith only [h4, hp5])
  exact (abs_sub _ _).trans (by linarith only [h5, hp6])

/-- Explicit entrywise inverse bound from Frobenius norm upper bound and determinant lower bound.
-/
theorem inv_entry_bound_of_norm_det {M : Matrix (Fin 3) (Fin 3) ℝ} {R a₀ : ℝ}
    (ha₀ : 0 < a₀) (hR : ‖M‖ ≤ R) (hdet : a₀ ≤ M.det) (i j : Fin 3) :
    |M⁻¹ i j| ≤ 2 * R ^ 2 / a₀ := by
  have hR_nn : 0 ≤ R := (norm_nonneg M).trans hR
  have he : ∀ r s, |M r s| ≤ R := fun r s ↦ (abs_entry_le_frobenius M r s).trans hR
  have hadj : |M.adjugate i j| ≤ 2 * R ^ 2 := by
    have hdet2 : ∀ a b c d : ℝ, |a| ≤ R → |b| ≤ R → |c| ≤ R → |d| ≤ R →
        |a * d - b * c| ≤ 2 * R ^ 2 := fun a b c d ha hb hc hd ↦ by
      have h1 : |a * d| ≤ R ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul ha hd (abs_nonneg _) hR_nn
      have h2 : |b * c| ≤ R ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hb hc (abs_nonneg _) hR_nn
      linarith [abs_sub (a * d) (b * c)]
    have hdet2_neg : ∀ a b c d : ℝ, |a| ≤ R → |b| ≤ R → |c| ≤ R → |d| ≤ R →
        |-(a * d) + b * c| ≤ 2 * R ^ 2 := fun a b c d ha hb hc hd ↦ by
      rw [show -(a * d) + b * c = b * c - a * d by ring]
      exact hdet2 b a d c hb ha hd hc
    rw [Matrix.adjugate_fin_three]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
    all_goals first
      | exact hdet2 _ _ _ _ (he _ _) (he _ _) (he _ _) (he _ _)
      | exact hdet2_neg _ _ _ _ (he _ _) (he _ _) (he _ _) (he _ _)
  change |(M⁻¹) i j| ≤ 2 * R ^ 2 / a₀
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos (ha₀.trans_le hdet), inv_mul_eq_div]
  exact div_le_div₀ (by positivity) hadj ha₀ hdet

variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

/-- Uniform determinant lower bound implies `normalCross y₀ x ≠ 0` on `ω`. -/
theorem nc_ne_zero_of_det {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    {x : ℝ²} (hx : x ∈ (ω : Set ℝ²)) :
    ParametricSurface.normalCross y₀ x ≠ 0 := by
  have hd : 0 < (gradTheta0 y₀ x).det := ha₀.trans_le (hdet x hx)
  rw [det_gradTheta0_eq_norm_normalCross] at hd
  exact norm_ne_zero_iff.mp hd.ne'

/-- Entrywise `AEStronglyMeasurable` and uniform bound for `appendZero (gradSurfaceMat y₀ ·)`. -/
theorem gradSurfaceMat_ext_meas_bd
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ) :
    (∀ i j : Fin 3, AEStronglyMeasurable (fun x ↦ appendZero (gradSurfaceMat y₀ x) i j)
      (volume.restrict (ω : Set ℝ²))) ∧
    ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j : Fin 3, |appendZero (gradSurfaceMat y₀ x) i j| ≤ C := by
  refine ⟨fun i j ↦ aesm_of_continuousAt fun x hx ↦ ?_, ?_⟩
  · simp_rw [appendZero_apply]
    split_ifs with hj
    · exact continuousAt_gradSurfaceMat (hy₀ x hx) i ⟨j.val, hj⟩
    · exact continuousAt_const
  · obtain ⟨MΘ, hMΘ⟩ := hΘ
    refine ⟨max MΘ 0, fun x hx i j ↦ ?_⟩
    simp only [appendZero_apply]
    split_ifs with hj
    · have h1 : |gradSurfaceMat y₀ x i ⟨j.val, hj⟩| = |gradTheta0 y₀ x i j| := by
        simp [gradTheta0_apply, appendCol_apply, hj]
      rw [h1]
      exact (abs_entry_le_frobenius _ _ _).trans ((hMΘ x hx).trans (le_max_left _ _))
    · simp

/-- Entrywise `AEStronglyMeasurable` and uniform bound for `(gradTheta0 y₀ ·)⁻¹`. -/
theorem inv_gradTheta0_meas_bd
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det) :
    (∀ i j : Fin 3, AEStronglyMeasurable (fun x ↦ (gradTheta0 y₀ x)⁻¹ i j)
      (volume.restrict (ω : Set ℝ²))) ∧
    ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j : Fin 3, |(gradTheta0 y₀ x)⁻¹ i j| ≤ C := by
  refine ⟨fun i j ↦ aesm_of_continuousAt fun x hx ↦
      continuousAt_inv_gradTheta0 (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx) i j, ?_⟩
  obtain ⟨MΘ, hMΘ⟩ := hΘ
  exact ⟨2 * MΘ ^ 2 / a₀,
    fun x hx i j ↦ inv_entry_bound_of_norm_det ha₀ (hMΘ x hx) (hdet x hx) i j⟩

/-- Uniform `AEStronglyMeasurable` and `L^\infty(\omega)` bounds for `tensorB`, `tensorC`,
`meanCurv`, `gaussCurv`, and `det gradTheta0`. -/
theorem geom_tensors_meas_bd
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax) :
    ((∀ i j, AEStronglyMeasurable (fun x ↦ tensorB y₀ x i j) (volume.restrict (ω : Set ℝ²))) ∧
      ∃ CB, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |tensorB y₀ x i j| ≤ CB) ∧
    ((∀ i j, AEStronglyMeasurable (fun x ↦ tensorC y₀ x i j) (volume.restrict (ω : Set ℝ²))) ∧
      ∃ CC, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |tensorC y₀ x i j| ≤ CC) ∧
    (AEStronglyMeasurable (meanCurv y₀) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CH, ∀ x ∈ (ω : Set ℝ²), |meanCurv y₀ x| ≤ CH) ∧
    (AEStronglyMeasurable (gaussCurv y₀) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CK, ∀ x ∈ (ω : Set ℝ²), |gaussCurv y₀ x| ≤ CK) ∧
    (AEStronglyMeasurable (fun x ↦ (gradTheta0 y₀ x).det) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CD, ∀ x ∈ (ω : Set ℝ²), |(gradTheta0 y₀ x).det| ≤ CD) := by
  obtain ⟨MΘ, hMΘ⟩ := hΘ
  obtain ⟨κMax, hκMax⟩ := hκ
  have hB : (∀ i j, AEStronglyMeasurable (fun x ↦ tensorB y₀ x i j)
      (volume.restrict (ω : Set ℝ²))) ∧
      ∃ CB, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |tensorB y₀ x i j| ≤ CB := by
    refine ⟨fun i j ↦ aesm_of_continuousAt fun x hx ↦
      continuousAt_tensorB (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx) i j,
      max κMax 0 * √3, fun x hx i j ↦ ?_⟩
    have hnb := frobenius_norm_mul_tensorB_le (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx)
      (1 : Matrix (Fin 3) (Fin 3) ℝ)
    rw [Matrix.one_mul, principalCurvMaxAbs_def] at hnb
    have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = √3 := by
      have hsq : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = 3 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_three]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [h1] at hnb
    exact (abs_entry_le_frobenius _ _ _).trans (hnb.trans (mul_le_mul_of_nonneg_right
      ((hκMax x hx).trans (le_max_left κMax 0)) (Real.sqrt_nonneg 3)))
  have hC : (∀ i j, AEStronglyMeasurable (fun x ↦ tensorC y₀ x i j)
      (volume.restrict (ω : Set ℝ²))) ∧
      ∃ CC, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |tensorC y₀ x i j| ≤ CC := by
    refine ⟨fun i j ↦ aesm_of_continuousAt fun x hx ↦
      continuousAt_tensorC (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx) i j, √2, fun x hx i j ↦ ?_⟩
    have hsq := frobenius_norm_sq_tensorC_eq_two (nc_ne_zero_of_det ha₀ hdet hx)
    have hn : ‖tensorC y₀ x‖ = √2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    exact (abs_entry_le_frobenius _ _ _).trans hn.le
  have hH : AEStronglyMeasurable (meanCurv y₀) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CH, ∀ x ∈ (ω : Set ℝ²), |meanCurv y₀ x| ≤ CH := by
    refine ⟨aesm_of_continuousAt fun x hx ↦
      continuousAt_meanCurv (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx),
      max κMax 0, fun x hx ↦ ?_⟩
    have hsum := principalCurv1_add_principalCurv2 y₀ x
    have hbd := hκMax x hx
    have ha1 := abs_le.mp ((le_max_left _ _).trans (hbd.trans (le_max_left κMax 0)))
    have ha2 := abs_le.mp ((le_max_right _ _).trans (hbd.trans (le_max_left κMax 0)))
    rw [abs_le]; constructor <;> linarith
  have hK : AEStronglyMeasurable (gaussCurv y₀) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CK, ∀ x ∈ (ω : Set ℝ²), |gaussCurv y₀ x| ≤ CK := by
    refine ⟨aesm_of_continuousAt fun x hx ↦
      continuousAt_gaussCurv (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx),
      (max κMax 0) ^ 2, fun x hx ↦ ?_⟩
    rw [← principalCurv1_mul_principalCurv2 (hy₀ x hx) (nc_ne_zero_of_det ha₀ hdet hx),
      abs_mul, sq]
    exact mul_le_mul ((le_max_left _ _).trans ((hκMax x hx).trans (le_max_left κMax 0)))
      ((le_max_right _ _).trans ((hκMax x hx).trans (le_max_left κMax 0)))
      (abs_nonneg _) (le_max_right κMax 0)
  have hD : AEStronglyMeasurable (fun x ↦ (gradTheta0 y₀ x).det) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ CD, ∀ x ∈ (ω : Set ℝ²), |(gradTheta0 y₀ x).det| ≤ CD :=
    ⟨aesm_of_continuousAt fun x hx ↦ continuousAt_det_gradTheta0 (hy₀ x hx),
      6 * MΘ ^ 3, fun x hx ↦ det_bound_of_norm_le _ (hMΘ x hx)⟩
  exact ⟨hB, hC, hH, hK, hD⟩

/-- Closure of `AEStronglyMeasurable` and uniform `ω`-boundedness under pointwise products. -/
theorem prod_aesm_bd {ω : Opens ℝ²} {f g : ℝ² → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M₁, ∀ x ∈ (ω : Set ℝ²), |f x| ≤ M₁)
    (hg : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M₂, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M₂) :
    AEStronglyMeasurable (fun x ↦ f x * g x) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M, ∀ x ∈ (ω : Set ℝ²), |f x * g x| ≤ M := by
  obtain ⟨hfm, M₁, hM₁⟩ := hf
  obtain ⟨hgm, M₂, hM₂⟩ := hg
  refine ⟨hfm.mul hgm, max M₁ 0 * max M₂ 0, fun x hx ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM₁ x hx).trans (le_max_left M₁ 0)) ((hM₂ x hx).trans (le_max_left M₂ 0))
    (abs_nonneg _) (le_max_right M₁ 0)

/-- Constant functions are `AEStronglyMeasurable` and uniformly bounded on `ω`. -/
theorem const_aesm_bd {ω : Opens ℝ²} (c : ℝ) :
    AEStronglyMeasurable (fun _ : ℝ² ↦ c) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M, ∀ x ∈ (ω : Set ℝ²), |c| ≤ M :=
  ⟨aestronglyMeasurable_const, |c|, fun _ _ ↦ le_rfl⟩

/-- Closure of `AEStronglyMeasurable` and uniform `ω`-boundedness under pointwise sums. -/
theorem add_aesm_bd {ω : Opens ℝ²} {f g : ℝ² → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M₁, ∀ x ∈ (ω : Set ℝ²), |f x| ≤ M₁)
    (hg : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M₂, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M₂) :
    AEStronglyMeasurable (fun x ↦ f x + g x) (volume.restrict (ω : Set ℝ²)) ∧
      ∃ M, ∀ x ∈ (ω : Set ℝ²), |f x + g x| ≤ M := by
  obtain ⟨hfm, M₁, hM₁⟩ := hf
  obtain ⟨hgm, M₂, hM₂⟩ := hg
  refine ⟨hfm.add hgm, M₁ + M₂, fun x hx ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))

end BoundedMeasurability

end Papers.arxiv_2208_04574

end
