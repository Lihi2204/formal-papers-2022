module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Furuichi, Mohammad Sababheh, Hamid
   Reza Moradi, "Operator inequalities via the triangle inequality", arXiv:2204.07622 (v1),
   https://arxiv.org/abs/2204.07622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2204_07622.OperatorGeometricMean
public import Papers.arxiv_2204_07622.ScalarInequalities

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hilbert-Space Operator Inequalities via Refined Triangle Bounds

This module formalizes Section 2.2 of Furuichi–Sababheh–Moradi (`arXiv:2204.07622v1`), deriving
refined mixed Schwarz inequalities, numerical radius upper bounds, and geometric-mean numerical
radius lower bounds on complex Hilbert spaces under standard Lean axioms, together with
infinite-dimensional (`lp (fun _ : ℤ ↦ ℂ) 2`) and finite-dimensional (`EuclideanSpace ℂ (Fin 2)`)
non-vacuity and strict-refinement witnesses.

## Main declarations

* `Papers.arxiv_2204_07622.polarInnerAngle`,
  `Papers.arxiv_2204_07622.polarRealInnerAngle`,
  `Papers.arxiv_2204_07622.inner_apply_eq_inner_rpow_modulus`,
  `Papers.arxiv_2204_07622.norm_rpow_modulus_adjoint_le`: polar-decomposition inner angles and
  adjoint power norm comparison.
* `Papers.arxiv_2204_07622.norm_inner_apply_le_mu_mul_sqrt_of_polar`,
  `Papers.arxiv_2204_07622.norm_inner_apply_le_mu_mul_sqrt`: refined mixed Schwarz inequality.
* `Papers.arxiv_2204_07622.numericalRadius_le_mu_div_two_norm_add_of_polar`,
  `Papers.arxiv_2204_07622.numericalRadius_le_mu_div_two_norm_add`,
  `Papers.arxiv_2204_07622.numericalRadius_le_mu_div_two_norm_add_of_Icc_pi_div_two_pi`,
  `Papers.arxiv_2204_07622.not_exists_unit_pi_div_two_le_lt_polarInnerAngle`,
  `Papers.arxiv_2204_07622.exists_realInnerAngle_pi_div_two_pi_numericalRadius_gt`,
  `Papers.arxiv_2204_07622.norm_realPart_le_mu_div_two_norm_add_of_realInnerAngle`,
  `Papers.arxiv_2204_07622.numericalRadius_eq_half_norm_of_polarInnerAngle_eq_pi_div_two`:
  refined Kittaneh-type numerical radius bounds, vacuity/discrepancy analysis on `(π / 2, π]`,
  repaired real-part bound, and orthogonal equality case.
* `Papers.arxiv_2204_07622.cos_mul_norm_operatorGeomMean_le_numericalRadius_of_polar`,
  `Papers.arxiv_2204_07622.cos_mul_norm_operatorGeomMean_le_numericalRadius`,
  `Papers.arxiv_2204_07622.cos_mul_norm_geometricMean_le_numericalRadius`,
  `Papers.arxiv_2204_07622.cos_mul_norm_operatorGeomMean_le_numericalRadius_of_Icc_pi_div_two_pi`,
  `Papers.arxiv_2204_07622.abs_cos_mul_norm_operatorGeomMean_le_numericalRadius_of_realInnerAngle`
  (geometric-mean lower bounds for the numerical radius).
* `Papers.arxiv_2204_07622.bilateralShiftEquiv`, `Papers.arxiv_2204_07622.bilateralShift`,
  `Papers.arxiv_2204_07622.shiftOp`,
  `Papers.arxiv_2204_07622.shiftOp_witness_corollaries`,
  `Papers.arxiv_2204_07622.exists_infiniteDim_joint_witness_corollaries`,
  `Papers.arxiv_2204_07622.exists_strict_mixed_schwarz_refinement`: infinite-dimensional
  `ℓ²(ℤ, ℂ)` joint non-vacuity witness and finite-dimensional `ℂ²` strict mixed Schwarz witness.

## Source correspondence

Read against `main.tex` (`arXiv:2204.07622v1`):

* Section 2.2, Theorem 2.2 (lines 235–251):
  `norm_inner_apply_le_mu_mul_sqrt_of_polar`, `norm_inner_apply_le_mu_mul_sqrt`.
* Section 2.2, Corollary 2.4 (lines 265–273):
  `numericalRadius_le_mu_div_two_norm_add_of_polar`, `numericalRadius_le_mu_div_two_norm_add`,
  `numericalRadius_le_mu_div_two_norm_add_of_Icc_pi_div_two_pi`.
* Section 2.2, Remark 2.2 (lines 288–293):
  `numericalRadius_eq_half_norm_of_polarInnerAngle_eq_pi_div_two`.
* Section 2.2, Corollary 2.5 (lines 358–382):
  `cos_mul_norm_operatorGeomMean_le_numericalRadius_of_polar`,
  `cos_mul_norm_operatorGeomMean_le_numericalRadius`,
  `cos_mul_norm_geometricMean_le_numericalRadius`,
  `cos_mul_norm_operatorGeomMean_le_numericalRadius_of_Icc_pi_div_two_pi`.

## Formalization notes

Two statements in Section 2.2 (`main.tex`, lines 270–272 and
362–364 of `arXiv:2204.07622v1`) exhibit a vacuity and a sign/real-part obstruction on
`[π / 2, π]` (see also `Papers/arxiv_2204_07622/README.md`):

1. Both Corollary 2.4(ii) and Corollary 2.5(ii) assume `π / 2 ≤ θ₁ < θ_x < θ₂ ≤ π` for
   `θ_x = innerAngle ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) (U† x))`. Because `innerAngle`
   uses `‖⟪u, w⟫_ℂ‖` in the numerator of `Real.arccos`, `innerAngle u w ∈ [0, π / 2]` always holds,
   so this hypothesis is vacuously false on every nontrivial Hilbert space
   (`not_exists_unit_pi_div_two_le_lt_polarInnerAngle`).
2. Replacing `innerAngle` by `realInnerAngle` (which drops the norm around `⟪u, w⟫_ℂ` and takes
   values in `[0, π]`) makes the `(π / 2, π]` range inhabited. However, the numerical-radius
   upper bound of Corollary 2.4(ii) fails for `A = (-1 + I) • 1` on
   `EuclideanSpace ℂ (Fin 2)` (`exists_realInnerAngle_pi_div_two_pi_numericalRadius_gt`); the
   valid upper bound under `realInnerAngle` bounds the norm of the real part `‖(ℜ A : H →L[ℂ] H)‖`
   (`norm_realPart_le_mu_div_two_norm_add_of_realInnerAngle`). Likewise, in Corollary 2.5(ii),
   `Real.cos θ₁ ≤ 0` on `[π / 2, π]`, whereas under `realInnerAngle` the positive lower bound holds
   with coefficient `|Real.cos θ₁|`
   (`abs_cos_mul_norm_operatorGeomMean_le_numericalRadius_of_realInnerAngle`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexStarModule ENNReal NNReal

namespace Papers.arxiv_2204_07622

/-! ### Section 1: Polar Inner Angles and Partial-Isometry Norm Lemma -/

section PolarAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_le_one_of_isPartialIsometry {U : H →L[ℂ] H} (hU : U.IsPartialIsometry) :
    ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set P : H →L[ℂ] H := U† ∘L U
  have hP : IsStarProjection P := hU.isStarProjection_adjoint_comp_self
  have hU_sq : ‖U x‖ ^ 2 = RCLike.re ⟪P x, x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left U x (U x)]
    rfl
  have hP_sq : ‖P x‖ ^ 2 = RCLike.re ⟪P x, x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hP.isSelfAdjoint.isSymmetric.apply_clm (P x) x,
      ← ContinuousLinearMap.comp_apply (f := P), ← ContinuousLinearMap.mul_def,
      hP.isIdempotentElem.eq]
  have hP_le : ‖P x‖ ≤ ‖x‖ := by
    by_cases hPx : ‖P x‖ = 0
    · rw [hPx]; exact norm_nonneg x
    · have hPx_pos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPx)
      have hcs : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
        rw [hP_sq]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm (P x) x)
      nlinarith
  have hsq : ‖U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hU_sq, ← hP_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hP_le 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The polar-decomposition inner angle `innerAngle ((|A| ^ v) x) ((|A| ^ (1 - v)) (U† y))`. -/
noncomputable def polarInnerAngle (A U : H →L[ℂ] H) (v : ℝ) (x y : H) : ℝ :=
  innerAngle ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) y))

/-- Unfolding lemma for `polarInnerAngle`. -/
theorem polarInnerAngle_def (A U : H →L[ℂ] H) (v : ℝ) (x y : H) :
    polarInnerAngle A U v x y =
      innerAngle ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) y)) :=
  rfl

/-- The polar-decomposition real-part inner angle
`realInnerAngle ((|A| ^ v) x) ((|A| ^ (1 - v)) (U† y))`. -/
noncomputable def polarRealInnerAngle (A U : H →L[ℂ] H) (v : ℝ) (x y : H) : ℝ :=
  realInnerAngle ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) y))

/-- Unfolding lemma for `polarRealInnerAngle`. -/
theorem polarRealInnerAngle_def (A U : H →L[ℂ] H) (v : ℝ) (x y : H) :
    polarRealInnerAngle A U v x y =
      realInnerAngle ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) y)) :=
  rfl

/-- At `v = 0`, `polarInnerAngle` reduces to `innerAngle x (A.modulus (U† y))`. -/
theorem polarInnerAngle_zero (A U : H →L[ℂ] H) (x y : H) :
    polarInnerAngle A U 0 x y = innerAngle x (A.modulus ((U†) y)) := by
  rw [polarInnerAngle_def, CFC.rpow_zero _ A.modulus_nonneg, one_apply_eq_self, sub_zero,
    CFC.rpow_one _ A.modulus_nonneg]

/-- At `v = 0`, `polarRealInnerAngle` reduces to `realInnerAngle x (A.modulus (U† y))`. -/
theorem polarRealInnerAngle_zero (A U : H →L[ℂ] H) (x y : H) :
    polarRealInnerAngle A U 0 x y = realInnerAngle x (A.modulus ((U†) y)) := by
  rw [polarRealInnerAngle_def, CFC.rpow_zero _ A.modulus_nonneg, one_apply_eq_self, sub_zero,
    CFC.rpow_one _ A.modulus_nonneg]

/-- Polar quadratic-form factorization: if `A = U ∘L A.modulus` and `v ∈ [0, 1]`, then
`⟪A x, y⟫_ℂ = ⟪(|A| ^ v) x, (|A| ^ (1 - v)) (U† y)⟫_ℂ`. -/
theorem inner_apply_eq_inner_rpow_modulus {A U : H →L[ℂ] H} (hA : A = U ∘L A.modulus)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (x y : H) :
    ⟪A x, y⟫_ℂ = ⟪(A.modulus ^ v) x, (A.modulus ^ (1 - v)) ((U†) y)⟫_ℂ := by
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hsplit : A.modulus = (A.modulus ^ (1 - v)) ∘L (A.modulus ^ v) := by
    rw [← ContinuousLinearMap.rpow_add_of_nonneg A.modulus_nonneg h1v hv.1, sub_add_cancel,
      CFC.rpow_one A.modulus A.modulus_nonneg]
  have hsa : IsSelfAdjoint (A.modulus ^ (1 - v)) :=
    (CFC.rpow_nonneg (a := A.modulus) (y := 1 - v)).isSelfAdjoint
  calc
    ⟪A x, y⟫_ℂ = ⟪(U ∘L A.modulus) x, y⟫_ℂ := by rw [← hA]
    _ = ⟪U ((A.modulus ^ (1 - v)) ((A.modulus ^ v) x)), y⟫_ℂ := by
      conv_lhs => rw [hsplit]
      rfl
    _ = ⟪(A.modulus ^ (1 - v)) ((A.modulus ^ v) x), (U†) y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right U _ y).symm
    _ = ⟪(A.modulus ^ v) x, (A.modulus ^ (1 - v)) ((U†) y)⟫_ℂ :=
      hsa.isSymmetric.apply_clm _ _

private lemma rpow_modulus_comp_adjoint_eq_polarFactor {A U : H →L[ℂ] H}
    (hA : A = U ∘L A.modulus) {t : ℝ} (ht : 0 < t) :
    (A.modulus ^ t) ∘L U† = (A.modulus ^ t) ∘L A.polarFactor† := by
  have hrange : ∀ z : H, (A.modulus ^ t) z ∈ A.modulus.range.topologicalClosure := by
    intro z
    rw [A.topologicalClosure_range_modulus]
    intro w hw
    have hw_rpow : (A.modulus ^ t) w = 0 :=
      (ContinuousLinearMap.rpow_modulus_apply_eq_zero_iff A ht w).mpr hw
    have hsa : IsSelfAdjoint (A.modulus ^ t) :=
      (CFC.rpow_nonneg (a := A.modulus) (y := t)).isSelfAdjoint
    rw [← hsa.isSymmetric.apply_clm w z, hw_rpow, inner_zero_left]
  have heq_range : ∀ z ∈ (A.modulus.range : Set H), U z = A.polarFactor z := by
    rintro _ ⟨s, rfl⟩
    calc
      U (A.modulus s) = (U ∘L A.modulus) s := rfl
      _ = A s := by rw [← hA]
      _ = (A.polarFactor ∘L A.modulus) s := by rw [A.polarFactor_comp_modulus]
      _ = A.polarFactor (A.modulus s) := rfl
  have heq_closure : ∀ z ∈ (A.modulus.range.topologicalClosure : Set H),
      U z = A.polarFactor z := by
    intro z hz
    rw [Submodule.topologicalClosure_coe] at hz
    have heq_sub : (A.modulus.range : Set H) ⊆ {w : H | U w = A.polarFactor w} := heq_range
    have hclosed : IsClosed {w : H | U w = A.polarFactor w} :=
      isClosed_eq U.continuous A.polarFactor.continuous
    exact closure_minimal heq_sub hclosed hz
  have hcomp : U ∘L (A.modulus ^ t) = A.polarFactor ∘L (A.modulus ^ t) := by
    ext z
    exact heq_closure ((A.modulus ^ t) z) (hrange z)
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp
  have hsa : (A.modulus ^ t)† = A.modulus ^ t :=
    (CFC.rpow_nonneg (a := A.modulus) (y := t)).isSelfAdjoint.adjoint_eq
  simpa only [ContinuousLinearMap.adjoint_comp, hsa] using hadj

/-- Adjoint modulus-power norm comparison for any contraction `U` factoring `A = U ∘L A.modulus`
and `v ∈ [0, 1]`: `‖(|A| ^ (1 - v)) (U† y)‖ ≤ ‖(|A†| ^ (1 - v)) y‖`. -/
theorem norm_rpow_modulus_adjoint_le {A U : H →L[ℂ] H} (hU : ‖U‖ ≤ 1)
    (hA : A = U ∘L A.modulus) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (y : H) :
    ‖(A.modulus ^ (1 - v)) ((U†) y)‖ ≤ ‖((A†).modulus ^ (1 - v)) y‖ := by
  rcases eq_or_lt_of_le hv.2 with rfl | hlt
  · rw [sub_self, CFC.rpow_zero _ A.modulus_nonneg, CFC.rpow_zero _ (A†).modulus_nonneg,
      one_apply_eq_self, one_apply_eq_self]
    have hUadj : ‖U†‖ ≤ 1 := by
      simpa only [LinearIsometryEquiv.norm_map] using hU
    exact ((U†).le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right hUadj (norm_nonneg y))
  · have hpos : 0 < 1 - v := sub_pos.mpr hlt
    have heq : (A.modulus ^ (1 - v)) ((U†) y) = (A.modulus ^ (1 - v)) ((A.polarFactor†) y) :=
      DFunLike.congr_fun (rpow_modulus_comp_adjoint_eq_polarFactor hA hpos) y
    rw [heq]
    exact ContinuousLinearMap.norm_rpow_modulus_adjoint_polarFactor_apply_le A hpos.le y

private lemma norm_rpow_modulus_adjoint_eq_of_forall_unit_ne_zero {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hne : v = 1 → ∀ x : H, ‖x‖ = 1 → (U†) x ≠ 0) (y : H) :
    ‖(A.modulus ^ (1 - v)) ((U†) y)‖ = ‖((A†).modulus ^ (1 - v)) y‖ := by
  rcases eq_or_lt_of_le hv.2 with rfl | hlt
  · rw [sub_self, CFC.rpow_zero _ A.modulus_nonneg, CFC.rpow_zero _ (A†).modulus_nonneg,
      one_apply_eq_self, one_apply_eq_self]
    have hker : (U†).ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      by_contra hz0
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      let u : H := ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ hnz]
      have hUz : (U†) u = 0 := by
        change (U†) (((‖z‖⁻¹ : ℝ) : ℂ) • z) = 0
        rw [map_smul, show (U†) z = 0 from hz, smul_zero]
      exact hne rfl u hu hUz
    have hy_mem : y ∈ (U†).kerᗮ := by
      rw [hker, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top
    exact hU.adjoint.norm_map hy_mem
  · have hpos : 0 < 1 - v := sub_pos.mpr hlt
    have heq : (A.modulus ^ (1 - v)) ((U†) y) = (A.modulus ^ (1 - v)) ((A.polarFactor†) y) :=
      DFunLike.congr_fun (rpow_modulus_comp_adjoint_eq_polarFactor hA hpos) y
    rw [heq]
    exact ContinuousLinearMap.norm_rpow_modulus_adjoint_polarFactor_apply_of_pos A hpos y

end PolarAngles

/-! ### Section 2: Refined Mixed Schwarz Inequality -/

section MixedSchwarz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_inner_apply_le_mu_mul_sqrt_of_contraction {A U : H →L[ℂ] H} (hU : ‖U‖ ≤ 1)
    (hA : A = U ∘L A.modulus) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (x y : H) :
    ‖⟪A x, y⟫_ℂ‖ ≤
      mu (polarInnerAngle A U v x y) *
        √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) := by
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hmu_nn : 0 ≤ mu (polarInnerAngle A U v x y) :=
    (abs_cos_le_mu_and_mu_le_one (polarInnerAngle A U v x y)).1.trans' (abs_nonneg _)
  have hu_sq : ‖(A.modulus ^ v) x‖ ^ 2 = RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg hv.1 x
  have hw_sq :
      ‖((A†).modulus ^ (1 - v)) y‖ ^ 2 = RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq (A†).modulus_nonneg h1v y
  have hw_le : ‖(A.modulus ^ (1 - v)) ((U†) y)‖ ≤ ‖((A†).modulus ^ (1 - v)) y‖ :=
    norm_rpow_modulus_adjoint_le hU hA hv y
  have hsqrt :
      ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) y‖ =
        √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) := by
    rw [← hu_sq, ← hw_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    ‖⟪A x, y⟫_ℂ‖
        = ‖⟪(A.modulus ^ v) x, (A.modulus ^ (1 - v)) ((U†) y)⟫_ℂ‖ := by
      rw [inner_apply_eq_inner_rpow_modulus hA hv x y]
    _ ≤ mu (polarInnerAngle A U v x y) * ‖(A.modulus ^ v) x‖ *
          ‖(A.modulus ^ (1 - v)) ((U†) y)‖ := by
      rw [polarInnerAngle_def]
      exact norm_inner_le_mu_mul_norm _ _
    _ ≤ mu (polarInnerAngle A U v x y) * ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) y‖ :=
      mul_le_mul_of_nonneg_left hw_le (mul_nonneg hmu_nn (norm_nonneg _))
    _ = mu (polarInnerAngle A U v x y) *
          √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
            RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) := by
      rw [mul_assoc, hsqrt]

/-- Refined mixed Schwarz inequality for any polar factorization `A = U ∘L A.modulus` with partial
isometry `U` and weight `v ∈ [0, 1]`. -/
theorem norm_inner_apply_le_mu_mul_sqrt_of_polar {A U : H →L[ℂ] H} (hU : U.IsPartialIsometry)
    (hA : A = U ∘L A.modulus) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (x y : H) :
    ‖⟪A x, y⟫_ℂ‖ ≤
      mu (polarInnerAngle A U v x y) *
        √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) :=
  norm_inner_apply_le_mu_mul_sqrt_of_contraction (norm_le_one_of_isPartialIsometry hU) hA hv x y

/-- Canonical refined mixed Schwarz inequality using `A.polarFactor`. -/
theorem norm_inner_apply_le_mu_mul_sqrt (A : H →L[ℂ] H) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (x y : H) :
    ‖⟪A x, y⟫_ℂ‖ ≤
      mu (polarInnerAngle A A.polarFactor v x y) *
        √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) :=
  norm_inner_apply_le_mu_mul_sqrt_of_polar A.isPartialIsometry_polarFactor
    A.polarFactor_comp_modulus.symm hv x y

end MixedSchwarz

/-! ### Section 3: Refined Numerical Radius Bounds and Real-Part Analysis -/

section NumericalRadiusBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sqrt_re_inner_rpow_mul_le_half_norm_add {A : H →L[ℂ] H}
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {x : H} (hx : ‖x‖ = 1) :
    √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
        RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) ≤
      (1 / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have ha_nn : 0 ≤ RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg hv.1 x]
    exact sq_nonneg _
  have hb_nn : 0 ≤ RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.norm_rpow_apply_sq (A†).modulus_nonneg h1v x]
    exact sq_nonneg _
  set a : ℝ := RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ
  set b : ℝ := RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ
  have ham : √(a * b) ≤ (a + b) / 2 := by
    have hsq : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rw [Real.sqrt_le_iff]
    exact ⟨div_nonneg (add_nonneg ha_nn hb_nn) zero_le_two, by linarith⟩
  set B : H →L[ℂ] H := A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))
  have hsum : a + b = RCLike.re ⟪B x, x⟫_ℂ := by
    simp [a, b, B, inner_add_left, map_add]
  have hB : RCLike.re ⟪B x, x⟫_ℂ ≤ ‖B‖ := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    simpa [hx] using mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x)
  linarith

/-- Refined Kittaneh-type numerical radius upper bound for angles in `[0, π / 2]`. -/
theorem numericalRadius_le_mu_div_two_norm_add_of_polar {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi / 2)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A U v x x ∧ polarInnerAngle A U v x x < θ₂) :
    A.numericalRadius ≤
      (mu θ₁ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by
  have hmu_nn : 0 ≤ mu θ₁ := (abs_cos_le_mu_and_mu_le_one θ₁).1.trans' (abs_nonneg _)
  rw [ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg (div_nonneg hmu_nn zero_le_two)
    (norm_nonneg _))]
  intro x hx
  have hmixed := norm_inner_apply_le_mu_mul_sqrt_of_polar hU hA hv x x
  have hmu_le : mu (polarInnerAngle A U v x x) ≤ mu θ₁ :=
    mu_le_of_lt_on_Icc_zero_pi_div_two hθ₁ (hθ x hx).1 (hθ x hx).2 hθ₂
  have hsqrt_le := sqrt_re_inner_rpow_mul_le_half_norm_add (A := A) hv hx
  rw [norm_inner_symm]
  calc
    ‖⟪A x, x⟫_ℂ‖
        ≤ mu (polarInnerAngle A U v x x) *
            √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
              RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) := hmixed
    _ ≤ mu θ₁ *
          √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
            RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) :=
      mul_le_mul_of_nonneg_right hmu_le (Real.sqrt_nonneg _)
    _ ≤ mu θ₁ * ((1 / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖) :=
      mul_le_mul_of_nonneg_left hsqrt_le hmu_nn
    _ = (mu θ₁ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by ring

/-- Canonical `A.polarFactor` specialization of the refined numerical radius upper bound for
angles in `[0, π / 2]`. -/
theorem numericalRadius_le_mu_div_two_norm_add (A : H →L[ℂ] H) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi / 2)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A A.polarFactor v x x ∧
        polarInnerAngle A A.polarFactor v x x < θ₂) :
    A.numericalRadius ≤
      (mu θ₁ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ :=
  numericalRadius_le_mu_div_two_norm_add_of_polar A.isPartialIsometry_polarFactor
    A.polarFactor_comp_modulus.symm hv hθ₁ hθ₂ hθ

/-- Literal formalization of the `[π / 2, π]` case of the numerical radius upper bound using
`polarInnerAngle`. -/
theorem numericalRadius_le_mu_div_two_norm_add_of_Icc_pi_div_two_pi {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : Real.pi / 2 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A U v x x ∧ polarInnerAngle A U v x x < θ₂) :
    A.numericalRadius ≤
      (mu θ₂ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by
  have hmu_nn : 0 ≤ mu θ₂ := (abs_cos_le_mu_and_mu_le_one θ₂).1.trans' (abs_nonneg _)
  rw [ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg (div_nonneg hmu_nn zero_le_two)
    (norm_nonneg _))]
  intro x hx
  have hmixed := norm_inner_apply_le_mu_mul_sqrt_of_polar hU hA hv x x
  have hmu_le : mu (polarInnerAngle A U v x x) ≤ mu θ₂ :=
    mu_le_of_lt_on_Icc_pi_div_two_pi hθ₁ (hθ x hx).1 (hθ x hx).2 hθ₂
  have hsqrt_le := sqrt_re_inner_rpow_mul_le_half_norm_add (A := A) hv hx
  rw [norm_inner_symm]
  calc
    ‖⟪A x, x⟫_ℂ‖
        ≤ mu (polarInnerAngle A U v x x) *
            √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
              RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) := hmixed
    _ ≤ mu θ₂ *
          √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
            RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) :=
      mul_le_mul_of_nonneg_right hmu_le (Real.sqrt_nonneg _)
    _ ≤ mu θ₂ * ((1 / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖) :=
      mul_le_mul_of_nonneg_left hsqrt_le hmu_nn
    _ = (mu θ₂ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by ring

/-- Vacuity theorem: on any nontrivial Hilbert space, no operator admits unit vectors with
`π / 2 ≤ θ₁ < polarInnerAngle A U v x x`. -/
theorem not_exists_unit_pi_div_two_le_lt_polarInnerAngle [Nontrivial H]
    (A U : H →L[ℂ] H) (v : ℝ) {θ₁ : ℝ} (hθ₁ : Real.pi / 2 ≤ θ₁) :
    ¬ (∀ x : H, ‖x‖ = 1 → θ₁ < polarInnerAngle A U v x x) := by
  intro h
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let x : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ hny]
  have hgt : Real.pi / 2 < polarInnerAngle A U v x x := hθ₁.trans_lt (h x hx)
  have hle : polarInnerAngle A U v x x ≤ Real.pi / 2 := by
    rw [polarInnerAngle_def]
    exact innerAngle_le_pi_div_two _ _
  linarith

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` showing that replacing `innerAngle` by
`realInnerAngle` makes the `(π / 2, π]` range inhabited while the numerical-radius bound
`A.numericalRadius ≤ (mu θ₂ / 2) * ‖|A| ^ (2v) + |A†| ^ (2(1-v))‖` fails. -/
theorem exists_realInnerAngle_pi_div_two_pi_numericalRadius_gt :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (v θ₁ θ₂ : ℝ),
      v ∈ Set.Icc (0 : ℝ) 1 ∧ Real.pi / 2 ≤ θ₁ ∧ θ₂ ≤ Real.pi ∧
        (∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
          θ₁ < polarRealInnerAngle A A.polarFactor v x x ∧
            polarRealInnerAngle A A.polarFactor v x x < θ₂) ∧
        (mu θ₂ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ <
          A.numericalRadius := by
  let c : ℂ := -1 + Complex.I
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_norm_sq : ‖c‖ ^ 2 = 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    simp [c]; norm_num
  have hc_norm : ‖c‖ = s2 := by
    refine (sq_eq_sq₀ (norm_nonneg c) hs2_pos.le).mp ?_
    rw [hc_norm_sq, hs2_sq]
  have hA_adj : A† =
      (star c) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [show A = c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) from rfl,
      map_smulₛₗ, ContinuousLinearMap.adjoint_one]
    rfl
  have hA_mod : A.modulus =
      (s2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr hs2_pos.le)
    · ext x
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, hA_adj, A]
      rw [smul_smul, smul_smul]
      have hcoef : (s2 : ℂ) * (s2 : ℂ) = star c * c := by
        have hstar : star c * c = (2 : ℂ) := by
          apply Complex.ext
          · simp [c]; norm_num
          · simp [c]
        have hs2c : (s2 : ℂ) * (s2 : ℂ) = (2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hs2_sq]; norm_num
        rw [hstar, hs2c]
      rw [hcoef]
  have hAa_mod : (A†).modulus =
      (s2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr hs2_pos.le)
    · ext x
      rw [ContinuousLinearMap.adjoint_adjoint]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, hA_adj, A]
      rw [smul_smul, smul_smul]
      have hcoef : (s2 : ℂ) * (s2 : ℂ) = c * star c := by
        have hmul : c * star c = (2 : ℂ) := by
          apply Complex.ext
          · simp [c]; norm_num
          · simp [c]
        have hs2c : (s2 : ℂ) * (s2 : ℂ) = (2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hs2_sq]; norm_num
        rw [hmul, hs2c]
      rw [hcoef]
  let u : ℂ := c / (s2 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le, hc_norm,
      div_self hs2_pos.ne']
  have hA_pol : A.polarFactor =
      u • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine (ContinuousLinearMap.eq_polarFactor ?_ fun x hx ↦ ?_).symm
    · ext x
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, hA_mod, A]
      rw [smul_smul]
      have hcoef : u * (s2 : ℂ) = c := div_mul_cancel₀ c (Complex.ofReal_ne_zero.mpr hs2_pos.ne')
      rw [hcoef]
    · have hc_ne : c ≠ 0 := by intro h; rw [h, norm_zero] at hc_norm; linarith
      have hx0 : x = 0 := by
        have hAx : A x = 0 := hx
        simp only [A, smul_apply, one_apply_eq_self, smul_eq_zero] at hAx
        exact hAx.resolve_left hc_ne
      simp [hx0]
  have hA_pol_adj : A.polarFactor† =
      (star u) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [hA_pol, map_smulₛₗ, ContinuousLinearMap.adjoint_one]
    rfl
  let r : ℝ := Real.sqrt s2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs2_pos
  have hr_sq : r ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
  have hmod_half : A.modulus ^ (1 / 2 : ℝ) =
      (r : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [← CFC.sqrt_eq_rpow]
    refine CFC.sqrt_unique ?_ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hr_pos.le)))
    ext x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, one_apply_eq_self, hA_mod]
    rw [smul_smul, ← Complex.ofReal_mul, ← sq, hr_sq]
  have hangle_val : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
      polarRealInnerAngle A A.polarFactor (1 / 2) x x = 3 * Real.pi / 4 := by
    intro x hx
    rw [polarRealInnerAngle_def]
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, hmod_half, hA_pol_adj]
    simp only [smul_apply, one_apply_eq_self]
    let v1 : EuclideanSpace ℂ (Fin 2) := (r : ℂ) • x
    let v2 : EuclideanSpace ℂ (Fin 2) := (r : ℂ) • ((star u) • x)
    change realInnerAngle v1 v2 = 3 * Real.pi / 4
    have hv2 : v2 = ((r : ℂ) * star u) • x := by simp [v2, smul_smul]
    have hxx : ⟪x, x⟫_ℂ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [hx]
    have hre : RCLike.re ⟪v1, v2⟫_ℂ = -1 := by
      rw [hv2, inner_smul_left, inner_smul_right, hxx, mul_one, Complex.conj_ofReal]
      have hru : (r : ℂ) * ((r : ℂ) * star u) = (-1 - Complex.I : ℂ) := by
        have hrs2 : (r : ℂ) * (r : ℂ) = (s2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hr_sq]
        have hsu : star u = (-1 - Complex.I : ℂ) / (s2 : ℂ) := by
          simp only [u, map_div₀, Complex.star_def, Complex.conj_ofReal]
          congr 1
          apply Complex.ext <;> simp [c]
        calc
          (r : ℂ) * ((r : ℂ) * star u) = ((r : ℂ) * (r : ℂ)) * star u := by ring
          _ = (s2 : ℂ) * ((-1 - Complex.I : ℂ) / (s2 : ℂ)) := by rw [hrs2, hsu]
          _ = -1 - Complex.I := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs2_pos.ne')
      rw [hru, RCLike.re_to_complex]
      simp
    have hnv1 : ‖v1‖ = r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hx, mul_one]
    have hnv2 : ‖v2‖ = r := by
      rw [hv2, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_star,
        hu_norm, mul_one, hx, mul_one]
    have hquot : RCLike.re ⟪v1, v2⟫_ℂ / (‖v1‖ * ‖v2‖) = -(Real.sqrt 2 / 2) := by
      rw [hre, hnv1, hnv2, ← sq, hr_sq, neg_div, neg_inj,
        div_eq_div_iff hs2_pos.ne' two_ne_zero]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [realInnerAngle_def, hquot]
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    rw [← hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  refine ⟨A, 1 / 2, 2 * Real.pi / 3, 5 * Real.pi / 6, by norm_num, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], fun x hx ↦ ?_, ?_⟩
  · rw [hangle_val x hx]
    constructor <;> linarith [Real.pi_pos]
  · have hsum_norm : ‖A.modulus ^ (2 * (1 / 2 : ℝ)) + (A†).modulus ^ (2 * (1 - 1 / 2 : ℝ))‖ =
        2 * s2 := by
      norm_num [CFC.rpow_one A.modulus A.modulus_nonneg,
        CFC.rpow_one (A†).modulus (A†).modulus_nonneg]
      rw [hA_mod, hAa_mod, ← add_smul, norm_smul]
      have h1norm : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 :=
        norm_one
      rw [h1norm, mul_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    have hwA : A.numericalRadius = s2 := by
      simp only [A, ContinuousLinearMap.numericalRadius_smul,
        ContinuousLinearMap.numericalRadius_one, mul_one, hc_norm]
    have hmu_lt : mu (5 * Real.pi / 6) < 1 := by
      have hlt : mu (5 * Real.pi / 6) < mu Real.pi :=
        strictMonoOn_mu_Icc_pi_div_two_pi
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
      rwa [mu_pi] at hlt
    rw [hsum_norm, hwA]
    nlinarith [hs2_pos]

/-- Repaired real-part operator norm bound for `realInnerAngle` on `[π / 2, π]`:
`‖(ℜ A : H →L[ℂ] H)‖ ≤ (mu θ₂ / 2) * ‖|A| ^ (2v) + |A†| ^ (2(1 - v))‖`. -/
theorem norm_realPart_le_mu_div_two_norm_add_of_realInnerAngle {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : Real.pi / 2 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarRealInnerAngle A U v x x ∧ polarRealInnerAngle A U v x x < θ₂) :
    ‖(ℜ A : H →L[ℂ] H)‖ ≤
      (mu θ₂ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by
  have hmu_nn : 0 ≤ mu θ₂ := (abs_cos_le_mu_and_mu_le_one θ₂).1.trans' (abs_nonneg _)
  have hsa : IsSelfAdjoint (ℜ A : H →L[ℂ] H) := (ℜ A).2
  rw [← hsa.numericalRadius_eq_opNorm,
    ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg (div_nonneg hmu_nn zero_le_two)
      (norm_nonneg _))]
  intro x hx
  have hre_inner : ⟪x, (ℜ A : H →L[ℂ] H) x⟫_ℂ = ((RCLike.re ⟪A x, x⟫_ℂ : ℝ) : ℂ) := by
    rw [realPart_apply_coe, smul_apply, add_apply,
      ContinuousLinearMap.star_eq_adjoint, ← Complex.coe_smul, inner_smul_right,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (A x) x, Complex.add_conj ⟪x, A x⟫_ℂ, RCLike.re_to_complex,
      Complex.conj_re]
    push_cast; ring
  have hnorm_re : ‖⟪x, (ℜ A : H →L[ℂ] H) x⟫_ℂ‖ = |RCLike.re ⟪A x, x⟫_ℂ| := by
    rw [hre_inner, Complex.norm_real, Real.norm_eq_abs]
  have hcs : |RCLike.re ⟪A x, x⟫_ℂ| ≤
      mu (polarRealInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
        ‖(A.modulus ^ (1 - v)) ((U†) x)‖ := by
    rw [inner_apply_eq_inner_rpow_modulus hA hv x x, polarRealInnerAngle_def]
    exact abs_re_inner_le_mu_realInnerAngle_mul_norm _ _
  have hw_le : ‖(A.modulus ^ (1 - v)) ((U†) x)‖ ≤ ‖((A†).modulus ^ (1 - v)) x‖ :=
    norm_rpow_modulus_adjoint_le (norm_le_one_of_isPartialIsometry hU) hA hv x
  have hmu_le : mu (polarRealInnerAngle A U v x x) ≤ mu θ₂ :=
    mu_le_of_lt_on_Icc_pi_div_two_pi hθ₁ (hθ x hx).1 (hθ x hx).2 hθ₂
  have hmu_x_nn : 0 ≤ mu (polarRealInnerAngle A U v x x) :=
    (abs_cos_le_mu_and_mu_le_one _).1.trans' (abs_nonneg _)
  have hu_sq : ‖(A.modulus ^ v) x‖ ^ 2 = RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg hv.1 x
  have hw_sq :
      ‖((A†).modulus ^ (1 - v)) x‖ ^ 2 = RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq (A†).modulus_nonneg (sub_nonneg.mpr hv.2) x
  have hsqrt_eq :
      ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖ =
        √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) := by
    rw [← hu_sq, ← hw_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hsqrt_le := sqrt_re_inner_rpow_mul_le_half_norm_add (A := A) hv hx
  rw [hnorm_re]
  calc
    |RCLike.re ⟪A x, x⟫_ℂ|
        ≤ mu (polarRealInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
            ‖(A.modulus ^ (1 - v)) ((U†) x)‖ := hcs
    _ ≤ mu (polarRealInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
          ‖((A†).modulus ^ (1 - v)) x‖ :=
      mul_le_mul_of_nonneg_left hw_le (mul_nonneg hmu_x_nn (norm_nonneg _))
    _ = mu (polarRealInnerAngle A U v x x) *
          (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖) := by ring
    _ ≤ mu θ₂ * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖) :=
      mul_le_mul_of_nonneg_right hmu_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = mu θ₂ *
          √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
            RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) := by
      rw [hsqrt_eq]
    _ ≤ mu θ₂ * ((1 / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖) :=
      mul_le_mul_of_nonneg_left hsqrt_le hmu_nn
    _ = (mu θ₂ / 2) * ‖A.modulus ^ (2 * v) + (A†).modulus ^ (2 * (1 - v))‖ := by ring

/-- Orthogonal polar angle equality case at weight `v = 1 / 2`: when every unit vector has polar
inner angle `π / 2`, the Kittaneh upper and lower chains collapse to `A.numericalRadius = ‖A‖ / 2`.
-/
theorem numericalRadius_eq_half_norm_of_polarInnerAngle_eq_pi_div_two {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus)
    (hθ : ∀ x : H, ‖x‖ = 1 → polarInnerAngle A U (1 / 2) x x = Real.pi / 2) :
    (1 / 2) * ‖A‖ ≤ A.numericalRadius ∧
      A.numericalRadius ≤ (1 / 4) * ‖A.modulus + (A†).modulus‖ ∧
      (1 / 4) * ‖A.modulus + (A†).modulus‖ ≤ (1 / 2) * ‖A‖ ∧
      A.numericalRadius = (1 / 2) * ‖A‖ := by
  have h1 : (1 / 2) * ‖A‖ ≤ A.numericalRadius := by
    simpa [div_eq_inv_mul, mul_comm] using A.half_opNorm_le_numericalRadius
  have h2 : A.numericalRadius ≤ (1 / 4) * ‖A.modulus + (A†).modulus‖ := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
    intro x hx
    have hmixed := norm_inner_apply_le_mu_mul_sqrt_of_polar hU hA
      (v := (1 / 2 : ℝ)) (by norm_num) x x
    rw [hθ x hx, mu_pi_div_two] at hmixed
    have hsqrt_le := sqrt_re_inner_rpow_mul_le_half_norm_add (A := A) (v := (1 / 2 : ℝ))
      (by norm_num) hx
    have h2v : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have h21v : (2 * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
    rw [h2v, h21v, CFC.rpow_one A.modulus A.modulus_nonneg,
      CFC.rpow_one (A†).modulus (A†).modulus_nonneg] at hmixed hsqrt_le
    rw [norm_inner_symm]
    linarith
  have h3 : (1 / 4) * ‖A.modulus + (A†).modulus‖ ≤ (1 / 2) * ‖A‖ := by
    have htri : ‖A.modulus + (A†).modulus‖ ≤ ‖A.modulus‖ + ‖(A†).modulus‖ := norm_add_le _ _
    rw [ContinuousLinearMap.norm_modulus, ContinuousLinearMap.norm_modulus,
      LinearIsometryEquiv.norm_map] at htri
    linarith
  exact ⟨h1, h2, h3, by linarith⟩

end NumericalRadiusBounds

/-! ### Section 4: Geometric Mean vs Numerical Radius Lower Bounds -/

section GeometricMeanBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma c_mul_norm_operatorGeomMean_le_numericalRadius_of_forall_unit {A : H →L[ℂ] H}
    {v c : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (hstep : ∀ x : H, ‖x‖ = 1 →
      c * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖) ≤ ‖⟪A x, x⟫_ℂ‖) :
    c * ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius := by
  set M : H →L[ℂ] H := operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [A.numericalRadius_nonneg]
  have hsa : IsSelfAdjoint M := isSelfAdjoint_operatorGeomMean _ _
  rw [← hsa.numericalRadius_eq_opNorm, ← le_div_iff₀' hc_pos,
    ContinuousLinearMap.numericalRadius_le_iff (div_nonneg A.numericalRadius_nonneg hc)]
  intro x hx
  rw [le_div_iff₀' hc_pos]
  have hM_pos : M.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (operatorGeomMean_nonneg _ _)
  have hM_mem := (ContinuousLinearMap.isPositive_iff_numericalRange M).mp hM_pos
    ⟪x, M x⟫_ℂ (M.inner_apply_self_mem_numericalRange hx)
  have hM_norm : ‖⟪x, M x⟫_ℂ‖ = RCLike.re ⟪M x, x⟫_ℂ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hM_mem.1, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq hM_mem.2, ← RCLike.re_to_complex, inner_re_symm]
  have hgm := re_inner_operatorGeomMean_le_sqrt
    (CFC.rpow_nonneg (a := A.modulus) (y := 2 * v))
    (CFC.rpow_nonneg (a := (A†).modulus) (y := 2 * (1 - v))) x
  have hu_sq : ‖(A.modulus ^ v) x‖ ^ 2 = RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg hv.1 x
  have hw_sq :
      ‖((A†).modulus ^ (1 - v)) x‖ ^ 2 = RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ :=
    ContinuousLinearMap.norm_rpow_apply_sq (A†).modulus_nonneg (sub_nonneg.mpr hv.2) x
  have hsqrt_eq :
      √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) x, x⟫_ℂ) =
        ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖ := by
    rw [← hu_sq, ← hw_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hAx : ‖⟪A x, x⟫_ℂ‖ ≤ A.numericalRadius := by
    rw [norm_inner_symm]
    simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x
  calc
    c * ‖⟪x, M x⟫_ℂ‖ = c * RCLike.re ⟪M x, x⟫_ℂ := by rw [hM_norm]
    _ ≤ c * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖) := by
      gcongr
      exact hgm.trans_eq hsqrt_eq
    _ ≤ ‖⟪A x, x⟫_ℂ‖ := hstep x hx
    _ ≤ A.numericalRadius := hAx

/-- Geometric-mean numerical radius lower bound for polar inner angles in `[0, π / 2]`. -/
theorem cos_mul_norm_operatorGeomMean_le_numericalRadius_of_polar {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi / 2)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A U v x x ∧ polarInnerAngle A U v x x < θ₂) :
    Real.cos θ₂ *
        ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius := by
  rcases subsingleton_or_nontrivial H with hsub | _
  · set M : H →L[ℂ] H := operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))
    have hM0 : M = 0 := Subsingleton.elim _ _
    have hw0 : A.numericalRadius = 0 := A.numericalRadius_eq_zero_of_subsingleton
    rw [hM0, norm_zero, mul_zero, hw0]
  have hθ₂_mem : θ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    let x₀ : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hx₀ : ‖x₀‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ hnu]
    exact ⟨hθ₁.trans ((hθ x₀ hx₀).1.trans (hθ x₀ hx₀).2).le, hθ₂⟩
  have hcos_nn : 0 ≤ Real.cos θ₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₂_mem.1, Real.pi_pos], hθ₂_mem.2⟩
  refine c_mul_norm_operatorGeomMean_le_numericalRadius_of_forall_unit hv hcos_nn fun x hx ↦ ?_
  have hne : v = 1 → ∀ z : H, ‖z‖ = 1 → (U†) z ≠ 0 := by
    intro _ z hz hUz
    have hpi2 : polarInnerAngle A U v z z = Real.pi / 2 := by
      rw [polarInnerAngle_def, innerAngle_eq_pi_div_two_iff, hUz, map_zero, inner_zero_right]
    linarith [(hθ z hz).2, hθ₂]
  have hw_eq : ‖(A.modulus ^ (1 - v)) ((U†) x)‖ = ‖((A†).modulus ^ (1 - v)) x‖ :=
    norm_rpow_modulus_adjoint_eq_of_forall_unit_ne_zero hU hA hv hne x
  have hang_mem : polarInnerAngle A U v x x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨hθ₁.trans (hθ x hx).1.le, (hθ x hx).2.le.trans hθ₂⟩
  have hgamma_le :
      gamma (1 / 2) θ₂ ≤ gamma (1 / 2) (polarInnerAngle A U v x x) :=
    antitoneOn_gamma_Icc_zero_pi_div_two (by norm_num) hang_mem hθ₂_mem (hθ x hx).2.le
  have hrev := (reverse_cauchy_schwarz_gamma
    ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) x)) (t := (1 / 2 : ℝ)) (by norm_num)).2
  rw [← polarInnerAngle_def, hw_eq, ← inner_apply_eq_inner_rpow_modulus hA hv x x] at hrev
  have hcos_gamma : Real.cos θ₂ = gamma (1 / 2) θ₂ := by
    rw [gamma_half, abs_of_nonneg hcos_nn]
  calc
    Real.cos θ₂ * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖)
        = gamma (1 / 2) θ₂ * ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖ := by
      rw [hcos_gamma, mul_assoc]
    _ ≤ gamma (1 / 2) (polarInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
          ‖((A†).modulus ^ (1 - v)) x‖ := by
      gcongr
    _ ≤ ‖⟪A x, x⟫_ℂ‖ := hrev

/-- Canonical `A.polarFactor` specialization of the geometric-mean numerical radius lower bound on
`[0, π / 2]`. -/
theorem cos_mul_norm_operatorGeomMean_le_numericalRadius (A : H →L[ℂ] H) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi / 2)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A A.polarFactor v x x ∧
        polarInnerAngle A A.polarFactor v x x < θ₂) :
    Real.cos θ₂ *
        ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius :=
  cos_mul_norm_operatorGeomMean_le_numericalRadius_of_polar A.isPartialIsometry_polarFactor
    A.polarFactor_comp_modulus.symm hv hθ₁ hθ₂ hθ

/-- Invertible specialization of the geometric-mean numerical radius lower bound using
`TauCeti.geometricMean`. -/
theorem cos_mul_norm_geometricMean_le_numericalRadius (A : H →L[ℂ] H) (hA_unit : IsUnit A)
    {v θ₁ θ₂ : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi / 2)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A A.polarFactor v x x ∧
        polarInnerAngle A A.polarFactor v x x < θ₂) :
    Real.cos θ₂ *
        ‖TauCeti.geometricMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius := by
  have hmod_sp : IsStrictlyPositive (A.modulus ^ (2 * v)) :=
    ⟨CFC.rpow_nonneg,
      (ContinuousLinearMap.isStrictlyPositive_modulus_of_isInvertible
        ⟨ContinuousLinearEquiv.unitsEquiv ℂ H hA_unit.unit, rfl⟩).isUnit.cfcRpow (2 * v)
        A.modulus_nonneg⟩
  rw [← operatorGeomMean_eq_geometricMean hmod_sp CFC.rpow_nonneg]
  exact cos_mul_norm_operatorGeomMean_le_numericalRadius A hv hθ₁ hθ₂ hθ

/-- Literal formalization of the `[π / 2, π]` case of the geometric-mean numerical radius lower
bound using `polarInnerAngle`. -/
theorem cos_mul_norm_operatorGeomMean_le_numericalRadius_of_Icc_pi_div_two_pi {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : Real.pi / 2 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarInnerAngle A U v x x ∧ polarInnerAngle A U v x x < θ₂) :
    Real.cos θ₁ *
        ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius := by
  have hstep : |Real.cos θ₁| *
      ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
        A.numericalRadius := by
    refine c_mul_norm_operatorGeomMean_le_numericalRadius_of_forall_unit hv (abs_nonneg _)
      fun x hx ↦ ?_
    have hne : v = 1 → ∀ z : H, ‖z‖ = 1 → (U†) z ≠ 0 := by
      intro _ z hz hUz
      have hpi2 : polarInnerAngle A U v z z = Real.pi / 2 := by
        rw [polarInnerAngle_def, innerAngle_eq_pi_div_two_iff, hUz, map_zero, inner_zero_right]
      linarith [hθ₁, (hθ z hz).1]
    have hw_eq : ‖(A.modulus ^ (1 - v)) ((U†) x)‖ = ‖((A†).modulus ^ (1 - v)) x‖ :=
      norm_rpow_modulus_adjoint_eq_of_forall_unit_ne_zero hU hA hv hne x
    have hθ₁_mem : θ₁ ∈ Set.Icc (Real.pi / 2) Real.pi :=
      ⟨hθ₁, ((hθ x hx).1.trans (hθ x hx).2).le.trans hθ₂⟩
    have hang_mem : polarInnerAngle A U v x x ∈ Set.Icc (Real.pi / 2) Real.pi :=
      ⟨hθ₁.trans (hθ x hx).1.le, (hθ x hx).2.le.trans hθ₂⟩
    have hgamma_le :
        gamma (1 / 2) θ₁ ≤ gamma (1 / 2) (polarInnerAngle A U v x x) :=
      monotoneOn_gamma_Icc_pi_div_two_pi (by norm_num) hθ₁_mem hang_mem (hθ x hx).1.le
    have hrev := (reverse_cauchy_schwarz_gamma
      ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) x)) (t := (1 / 2 : ℝ)) (by norm_num)).2
    rw [← polarInnerAngle_def, hw_eq, ← inner_apply_eq_inner_rpow_modulus hA hv x x] at hrev
    calc
      |Real.cos θ₁| * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖)
          = gamma (1 / 2) θ₁ * ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖ := by
        rw [gamma_half, mul_assoc]
      _ ≤ gamma (1 / 2) (polarInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
            ‖((A†).modulus ^ (1 - v)) x‖ := by
        gcongr
      _ ≤ ‖⟪A x, x⟫_ℂ‖ := hrev
  exact (mul_le_mul_of_nonneg_right (le_abs_self (Real.cos θ₁)) (norm_nonneg _)).trans hstep

/-- Repaired positive geometric-mean numerical radius lower bound on `[π / 2, π]` under
`polarRealInnerAngle`:
`|Real.cos θ₁| * ‖operatorGeomMean (|A| ^ (2v)) (|A†| ^ (2(1-v)))‖ ≤ A.numericalRadius`. -/
theorem abs_cos_mul_norm_operatorGeomMean_le_numericalRadius_of_realInnerAngle {A U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hA : A = U ∘L A.modulus) {v θ₁ θ₂ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : Real.pi / 2 ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi)
    (hθ : ∀ x : H, ‖x‖ = 1 →
      θ₁ < polarRealInnerAngle A U v x x ∧ polarRealInnerAngle A U v x x < θ₂) :
    |Real.cos θ₁| *
        ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ≤
      A.numericalRadius := by
  refine c_mul_norm_operatorGeomMean_le_numericalRadius_of_forall_unit hv (abs_nonneg _)
    fun x hx ↦ ?_
  have hne : v = 1 → ∀ z : H, ‖z‖ = 1 → (U†) z ≠ 0 := by
    intro _ z hz hUz
    have hpi2 : polarRealInnerAngle A U v z z = Real.pi / 2 := by
      rw [polarRealInnerAngle_def, realInnerAngle_def, hUz, map_zero, inner_zero_right,
        map_zero, zero_div, Real.arccos_zero]
    linarith [hθ₁, (hθ z hz).1]
  have hw_eq : ‖(A.modulus ^ (1 - v)) ((U†) x)‖ = ‖((A†).modulus ^ (1 - v)) x‖ :=
    norm_rpow_modulus_adjoint_eq_of_forall_unit_ne_zero hU hA hv hne x
  have hθ₁_mem : θ₁ ∈ Set.Icc (Real.pi / 2) Real.pi :=
    ⟨hθ₁, ((hθ x hx).1.trans (hθ x hx).2).le.trans hθ₂⟩
  have hang_mem : polarRealInnerAngle A U v x x ∈ Set.Icc (Real.pi / 2) Real.pi :=
    ⟨hθ₁.trans (hθ x hx).1.le, (hθ x hx).2.le.trans hθ₂⟩
  have hgamma_le :
      gamma (1 / 2) θ₁ ≤ gamma (1 / 2) (polarRealInnerAngle A U v x x) :=
    monotoneOn_gamma_Icc_pi_div_two_pi (by norm_num) hθ₁_mem hang_mem (hθ x hx).1.le
  have hrev := (reverse_cauchy_schwarz_gamma_realInnerAngle
    ((A.modulus ^ v) x) ((A.modulus ^ (1 - v)) ((U†) x)) (t := (1 / 2 : ℝ)) (by norm_num)).2
  have hre_le : |RCLike.re ⟪(A.modulus ^ v) x, (A.modulus ^ (1 - v)) ((U†) x)⟫_ℂ| ≤
      ‖⟪A x, x⟫_ℂ‖ := by
    rw [← inner_apply_eq_inner_rpow_modulus hA hv x x]
    exact RCLike.abs_re_le_norm _
  rw [← polarRealInnerAngle_def, hw_eq] at hrev
  calc
    |Real.cos θ₁| * (‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖)
        = gamma (1 / 2) θ₁ * ‖(A.modulus ^ v) x‖ * ‖((A†).modulus ^ (1 - v)) x‖ := by
      rw [gamma_half, mul_assoc]
    _ ≤ gamma (1 / 2) (polarRealInnerAngle A U v x x) * ‖(A.modulus ^ v) x‖ *
          ‖((A†).modulus ^ (1 - v)) x‖ := by
      gcongr
    _ ≤ |RCLike.re ⟪(A.modulus ^ v) x, (A.modulus ^ (1 - v)) ((U†) x)⟫_ℂ| := hrev
    _ ≤ ‖⟪A x, x⟫_ℂ‖ := hre_le

private lemma operatorGeomMean_one_modulus_sq_eq (A : H →L[ℂ] H) :
    operatorGeomMean 1 (A.modulus ^ (2 : ℝ)) = A.modulus := by
  rw [operatorGeomMean_eq_geometricMean isStrictlyPositive_one
      (CFC.rpow_nonneg (a := A.modulus) (y := (2 : ℝ))),
    TauCeti.one_geometricMean]
  refine CFC.sqrt_unique ?_ A.modulus_nonneg
  rw [← sq, ← CFC.rpow_natCast A.modulus 2 A.modulus_nonneg]
  norm_num

end GeometricMeanBounds

/-! ### Section 5: Infinite-Dimensional and Finite-Dimensional Concrete Witnesses -/

section Witnesses

/-- The bilateral shift on `ℓ²(ℤ, ℂ)` as a linear isometric equivalence sending `f` to
`n ↦ f (n - 1)`. -/
noncomputable def bilateralShiftEquiv :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ f (n - 1), memℓp_gen <|
    ((Equiv.subRight (1 : ℤ)).summable_iff).mpr ((lp.memℓp f).summable (by norm_num))⟩
  invFun f := ⟨fun n ↦ f (n + 1), memℓp_gen <|
    ((Equiv.addRight (1 : ℤ)).summable_iff).mpr ((lp.memℓp f).summable (by norm_num))⟩
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp
  map_add' f g := by ext n; rfl
  map_smul' c f := by ext n; rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun i : ℤ ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

/-- Pointwise evaluation formula for `bilateralShiftEquiv`. -/
theorem bilateralShiftEquiv_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShiftEquiv f n = f (n - 1) :=
  rfl

/-- Pointwise evaluation formula for `bilateralShiftEquiv.symm`. -/
theorem bilateralShiftEquiv_symm_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShiftEquiv.symm f n = f (n + 1) :=
  rfl

/-- The bilateral right shift operator on `ℓ²(ℤ, ℂ)`. -/
noncomputable def bilateralShift :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (bilateralShiftEquiv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)

/-- Unfolding lemma for `bilateralShift`. -/
theorem bilateralShift_def :
    bilateralShift =
      (bilateralShiftEquiv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
  rfl

/-- Coordinate formula `(bilateralShift f) n = f (n - 1)`. -/
theorem bilateralShift_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShift f n = f (n - 1) := by
  rw [bilateralShift_def]
  rfl

/-- Coordinate formula `(bilateralShift† f) n = f (n + 1)`. -/
theorem bilateralShift_adjoint_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (bilateralShift†) f n = f (n + 1) := by
  have hadj : (bilateralShift†) = (bilateralShiftEquiv.symm :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
    rw [bilateralShift_def]
    exact LinearIsometryEquiv.adjoint_eq_symm bilateralShiftEquiv
  rw [hadj]
  rfl

/-- The bilateral shift has operator norm `1`. -/
theorem norm_bilateralShift : ‖bilateralShift‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [bilateralShift_def]
    exact bilateralShiftEquiv.toLinearIsometry.norm_toContinuousLinearMap_le
  · let e0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
    have he0 : ‖e0‖ = 1 := by
      simp [e0]
    have h1 : ‖bilateralShift e0‖ = 1 := by
      rw [bilateralShift_def]
      exact (bilateralShiftEquiv.norm_map e0).trans he0
    simpa [he0, h1] using bilateralShift.le_opNorm e0

/-- Shifted bilateral shift `shiftOp = 3 • 1 + bilateralShift` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def shiftOp :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) + bilateralShift

/-- Unfolding lemma for `shiftOp`. -/
theorem shiftOp_def :
    shiftOp =
      (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) + bilateralShift :=
  rfl

/-- Coordinate formula for `shiftOp†`. -/
theorem shiftOp_adjoint_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (shiftOp†) f n = 3 * f n + f (n + 1) := by
  have hadj : (shiftOp†) =
      (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) + bilateralShift† := by
    rw [shiftOp_def, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_ofNat]
  rw [hadj, add_apply, smul_apply, one_apply_eq_self, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilateralShift_adjoint_apply]

private lemma bilateralShift_adjoint_no_eigenvector
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (μ : ℂ)
    (heig : (bilateralShift†) x = μ • x) : x = 0 := by
  have hrec : ∀ n : ℤ, x (n + 1) = μ * x n := by
    intro n
    have hn := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f n) heig
    simpa [bilateralShift_adjoint_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hn
  have hfwd : ∀ k : ℕ, x (k : ℤ) = μ ^ k * x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk, hrec (k : ℤ), ih, pow_succ']
      ring
  have hbwd : ∀ k : ℕ, x 0 = μ ^ k * x (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : -(k : ℤ) = (-((k + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      rw [ih, hk, hrec (-((k + 1 : ℕ) : ℤ)), pow_succ']
      ring
  have hs_int : Summable (fun n : ℤ ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  have hlim_pos : Tendsto (fun k : ℕ ↦ ‖x (k : ℤ)‖ ^ (2 : ℝ)) atTop (nhds 0) :=
    (hs_int.comp_injective Nat.cast_injective).tendsto_atTop_zero
  have hlim_neg : Tendsto (fun k : ℕ ↦ ‖x (-(k : ℤ))‖ ^ (2 : ℝ)) atTop (nhds 0) :=
    (hs_int.comp_injective (neg_injective.comp Nat.cast_injective)).tendsto_atTop_zero
  have hx0 : x 0 = 0 := by
    rcases le_total 1 ‖μ‖ with hge | hle
    · have hle_k : ∀ k : ℕ, ‖x 0‖ ^ (2 : ℝ) ≤ ‖x (k : ℤ)‖ ^ (2 : ℝ) := fun k ↦ by
        rw [hfwd k, norm_mul, norm_pow]
        have h1 : 1 ≤ ‖μ‖ ^ k := one_le_pow₀ hge
        have hn : ‖x 0‖ ≤ ‖μ‖ ^ k * ‖x 0‖ := le_mul_of_one_le_left (norm_nonneg _) h1
        exact Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
      have h0_le : ‖x 0‖ ^ (2 : ℝ) ≤ 0 :=
        ge_of_tendsto hlim_pos (Eventually.of_forall hle_k)
      have h0_eq : ‖x 0‖ ^ (2 : ℝ) = 0 :=
        le_antisymm h0_le (Real.rpow_nonneg (norm_nonneg _) _)
      have hn0 : ‖x 0‖ = 0 := by
        simpa [Real.rpow_two] using h0_eq
      exact norm_eq_zero.mp hn0
    · have hle_k : ∀ k : ℕ, ‖x 0‖ ^ (2 : ℝ) ≤ ‖x (-(k : ℤ))‖ ^ (2 : ℝ) := fun k ↦ by
        rw [hbwd k, norm_mul, norm_pow]
        have h1 : ‖μ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
        have hn : ‖μ‖ ^ k * ‖x (-(k : ℤ))‖ ≤ ‖x (-(k : ℤ))‖ :=
          mul_le_of_le_one_left (norm_nonneg _) h1
        exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
      have h0_le : ‖x 0‖ ^ (2 : ℝ) ≤ 0 :=
        ge_of_tendsto hlim_neg (Eventually.of_forall hle_k)
      have h0_eq : ‖x 0‖ ^ (2 : ℝ) = 0 :=
        le_antisymm h0_le (Real.rpow_nonneg (norm_nonneg _) _)
      have hn0 : ‖x 0‖ = 0 := by
        simpa [Real.rpow_two] using h0_eq
      exact norm_eq_zero.mp hn0
  ext n
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have hn_eq : n = (n - 1) + 1 := by ring
    rw [hn_eq, hrec (n - 1), zero_mul]
    rfl
  · rcases le_or_gt 0 n with hn_nn | hn_neg
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn_nn
      rw [hfwd k, hx0, mul_zero]; rfl
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn_neg.le)
      have hn_eq : n = -(k : ℤ) := by omega
      have hmul0 : μ ^ k * x n = 0 := by
        rw [hn_eq, ← hbwd k, hx0]
      rw [mul_eq_zero] at hmul0
      exact hmul0.resolve_left (pow_ne_zero k hμ0)

private lemma shiftOp_adjoint_unit_bounds (x : lp (fun _ : ℤ ↦ ℂ) 2) (hx : ‖x‖ = 1) :
    2 ≤ ‖(shiftOp†) x‖ ∧ ‖(shiftOp†) x‖ ≤ 4 ∧
      2 ≤ RCLike.re ⟪x, (shiftOp†) x⟫_ℂ ∧
      ‖⟪x, (shiftOp†) x⟫_ℂ‖ < ‖x‖ * ‖(shiftOp†) x‖ := by
  have hadj : (shiftOp†) =
      (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) + bilateralShift† := by
    rw [shiftOp_def, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_ofNat]
  have hS_norm : ‖(bilateralShift†) x‖ = 1 := by
    have h1 : (bilateralShift†) = (bilateralShiftEquiv.symm :
        lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
      rw [bilateralShift_def]
      exact LinearIsometryEquiv.adjoint_eq_symm bilateralShiftEquiv
    rw [h1]
    exact (bilateralShiftEquiv.symm.norm_map x).trans hx
  have h3x_norm : ‖(3 : ℂ) • x‖ = 3 := by
    rw [norm_smul, Complex.norm_ofNat, hx, mul_one]
  have hy_eq : (shiftOp†) x = (3 : ℂ) • x + (bilateralShift†) x := by
    rw [hadj]; rfl
  have hge2 : 2 ≤ ‖(shiftOp†) x‖ := by
    have hrev : ‖(3 : ℂ) • x‖ - ‖(bilateralShift†) x‖ ≤ ‖(3 : ℂ) • x + (bilateralShift†) x‖ := by
      have h1 := norm_le_add_norm_add ((3 : ℂ) • x) ((bilateralShift†) x)
      linarith
    rw [← hy_eq, h3x_norm, hS_norm] at hrev
    linarith
  have hle4 : ‖(shiftOp†) x‖ ≤ 4 := by
    rw [hy_eq]
    exact (norm_add_le _ _).trans (by rw [h3x_norm, hS_norm]; norm_num)
  have hre2 : 2 ≤ RCLike.re ⟪x, (shiftOp†) x⟫_ℂ := by
    have hcs : |RCLike.re ⟪x, (bilateralShift†) x⟫_ℂ| ≤ 1 := by
      refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hx, hS_norm, mul_one]
    have hxx : RCLike.re ⟪x, (3 : ℂ) • x⟫_ℂ = 3 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [hx]
    rw [hy_eq, inner_add_right, map_add, hxx]
    linarith [(abs_le.mp hcs).1]
  have hlt : ‖⟪x, (shiftOp†) x⟫_ℂ‖ < ‖x‖ * ‖(shiftOp†) x‖ := by
    have hle_cs := norm_inner_le_norm (𝕜 := ℂ) x ((shiftOp†) x)
    refine lt_of_le_of_ne hle_cs fun heq ↦ ?_
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
    have hy0 : (shiftOp†) x ≠ 0 := by
      intro h; rw [h, norm_zero] at hge2; norm_num at hge2
    obtain ⟨c, _, hc⟩ := (norm_inner_eq_norm_iff hx0 hy0).mp heq
    have heig : (bilateralShift†) x = (c - 3) • x := by
      have hsub : (shiftOp†) x - (3 : ℂ) • x = (bilateralShift†) x := by
        rw [hy_eq]; abel
      rw [← hsub, hc, ← sub_smul]
    exact hx0 (bilateralShift_adjoint_no_eigenvector x (c - 3) heig)
  exact ⟨hge2, hle4, hre2, hlt⟩

/-- Concrete infinite-dimensional witness on `ℓ²(ℤ, ℂ)` verifying joint non-vacuity of all
hypotheses of the geometric-mean numerical radius lower bounds for `shiftOp` (on `[0, π / 2]` with
`polarInnerAngle`) and `-shiftOp` (on `[π / 2, π]` with `polarRealInnerAngle`). -/
theorem shiftOp_witness_corollaries :
    Infinite (lp (fun _ : ℤ ↦ ℂ) 2) ∧ IsUnit shiftOp ∧ ¬ IsSelfAdjoint shiftOp ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 0 ∧ 5 * Real.pi / 12 ≤ Real.pi / 2 ∧
      0 < Real.cos (5 * Real.pi / 12) ∧
      0 < ‖operatorGeomMean (shiftOp.modulus ^ (2 * (0 : ℝ)))
        ((shiftOp†).modulus ^ (2 * (1 - (0 : ℝ))))‖ ∧
      (∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
        0 < polarInnerAngle shiftOp shiftOp.polarFactor 0 x x ∧
          polarInnerAngle shiftOp shiftOp.polarFactor 0 x x < 5 * Real.pi / 12) ∧
      Real.pi / 2 ≤ 7 * Real.pi / 12 ∧ Real.pi ≤ Real.pi ∧
      0 < |Real.cos (7 * Real.pi / 12)| ∧
      0 < ‖operatorGeomMean ((-shiftOp).modulus ^ (2 * (0 : ℝ)))
        (((-shiftOp)†).modulus ^ (2 * (1 - (0 : ℝ))))‖ ∧
      (∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
        7 * Real.pi / 12 < polarRealInnerAngle (-shiftOp) (-shiftOp).polarFactor 0 x x ∧
          polarRealInnerAngle (-shiftOp) (-shiftOp).polarFactor 0 x x < Real.pi) := by
  have hinf : Infinite (lp (fun _ : ℤ ↦ ℂ) 2) := by
    refine Infinite.of_injective (fun n : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (1 : ℂ)) ?_
    intro n m hnm
    have hv := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f n) hnm
    by_contra hne
    simp only [lp.coeFn_single, Pi.single_eq_same] at hv
    rw [Pi.single_eq_of_ne hne] at hv
    exact one_ne_zero hv
  have hunit : IsUnit shiftOp := by
    have hnorm : ‖-((3⁻¹ : ℂ) • bilateralShift)‖ < 1 := by
      rw [norm_neg, norm_smul, norm_inv, Complex.norm_ofNat, norm_bilateralShift]
      norm_num
    have hu1 : IsUnit (1 - -((3⁻¹ : ℂ) • bilateralShift)) :=
      (Units.oneSub (-((3⁻¹ : ℂ) • bilateralShift)) hnorm).isUnit
    have heq : shiftOp =
        ((3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) *
          (1 - -((3⁻¹ : ℂ) • bilateralShift)) := by
      rw [shiftOp_def, sub_neg_eq_add, mul_add, mul_one, ContinuousLinearMap.mul_def]
      ext x
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        one_apply_eq_self, smul_smul]
      norm_num
    rw [heq]
    have h3 : IsUnit ((3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) :=
      ⟨⟨(3 : ℂ) • 1, (3⁻¹ : ℂ) • 1, by ext x; simp [smul_smul], by ext x; simp [smul_smul]⟩,
        rfl⟩
    exact h3.mul hu1
  have hnot_sa : ¬ IsSelfAdjoint shiftOp := by
    intro hsa
    let e0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
    have h_eq : (shiftOp†) e0 = shiftOp e0 := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    have h1 := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f 1) h_eq
    have h10 : (1 : ℤ) ≠ 0 := by decide
    have hL : (shiftOp†) e0 1 = 0 := by
      rw [shiftOp_adjoint_apply]
      simp [e0, h10]
    have hR : shiftOp e0 1 = 1 := by
      rw [shiftOp_def, add_apply, smul_apply, one_apply_eq_self, lp.coeFn_add,
        lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilateralShift_apply]
      simp [e0, h10]
    rw [hL, hR] at h1
    exact zero_ne_one h1
  have hcos_pos : 0 < Real.cos (5 * Real.pi / 12) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  have habs_cos_pos : 0 < |Real.cos (7 * Real.pi / 12)| := by
    rw [abs_pos]
    have hlt : Real.cos (7 * Real.pi / 12) < Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_two] at hlt
    exact hlt.ne
  have hgm_pos : 0 < ‖operatorGeomMean (shiftOp.modulus ^ (2 * (0 : ℝ)))
      ((shiftOp†).modulus ^ (2 * (1 - (0 : ℝ))))‖ := by
    have h0 : shiftOp.modulus ^ (2 * (0 : ℝ)) = 1 := by
      rw [mul_zero, CFC.rpow_zero _ shiftOp.modulus_nonneg]
    have h2r : 2 * (1 - (0 : ℝ)) = 2 := by norm_num
    have hgm_eq : operatorGeomMean (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
        ((shiftOp†).modulus ^ (2 : ℝ)) = (shiftOp†).modulus :=
      operatorGeomMean_one_modulus_sq_eq (shiftOp†)
    rw [h0, h2r, hgm_eq, ContinuousLinearMap.norm_modulus, LinearIsometryEquiv.norm_map]
    let e0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hge2 : 2 ≤ ‖shiftOp‖ := by
      have h1 := (shiftOp_adjoint_unit_bounds e0 he0_norm).1
      have hadj : ‖(shiftOp†) e0‖ ≤ ‖shiftOp†‖ * ‖e0‖ := (shiftOp†).le_opNorm e0
      rw [he0_norm, mul_one, LinearIsometryEquiv.norm_map] at hadj
      linarith
    linarith
  have hgm_neg_pos : 0 < ‖operatorGeomMean ((-shiftOp).modulus ^ (2 * (0 : ℝ)))
      (((-shiftOp)†).modulus ^ (2 * (1 - (0 : ℝ))))‖ := by
    simpa [ContinuousLinearMap.modulus_neg] using hgm_pos
  have hpol0 : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2,
      polarInnerAngle shiftOp shiftOp.polarFactor 0 x x = innerAngle x ((shiftOp†) x) :=
    fun x ↦ by
      rw [polarInnerAngle_zero, ContinuousLinearMap.modulus_apply_adjoint_polarFactor_apply]
  have hrpol0 : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2,
      polarRealInnerAngle (-shiftOp) (-shiftOp).polarFactor 0 x x =
        realInnerAngle x (-((shiftOp†) x)) := fun x ↦ by
    rw [polarRealInnerAngle_zero, ContinuousLinearMap.modulus_apply_adjoint_polarFactor_apply,
      map_neg, neg_apply]
  have hang1 : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
      0 < polarInnerAngle shiftOp shiftOp.polarFactor 0 x x ∧
        polarInnerAngle shiftOp shiftOp.polarFactor 0 x x < 5 * Real.pi / 12 := by
    intro x hx
    rw [hpol0 x]
    obtain ⟨_, hle4, hre2, hlt⟩ := shiftOp_adjoint_unit_bounds x hx
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne (innerAngle_nonneg _ _) fun h0 ↦ ?_
      have heq := innerAngle_eq_zero_imp_norm_inner_eq h0.symm
      linarith
    · have hcos_ge : 1 / 2 ≤ Real.cos (innerAngle x ((shiftOp†) x)) := by
        rw [cos_innerAngle, hx, one_mul]
        have hnum : 2 ≤ ‖⟪x, (shiftOp†) x⟫_ℂ‖ := hre2.trans (RCLike.re_le_norm _)
        have hden_pos : 0 < ‖(shiftOp†) x‖ := by linarith
        calc
          (1 / 2 : ℝ) = 2 / 4 := by norm_num
          _ ≤ 2 / ‖(shiftOp†) x‖ := div_le_div_of_nonneg_left (by norm_num) hden_pos hle4
          _ ≤ ‖⟪x, (shiftOp†) x⟫_ℂ‖ / ‖(shiftOp†) x‖ :=
            div_le_div_of_nonneg_right hnum hden_pos.le
      have hcos_lt : Real.cos (5 * Real.pi / 12) < Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at hcos_lt
      have hcos_strict : Real.cos (5 * Real.pi / 12) < Real.cos (innerAngle x ((shiftOp†) x)) :=
        hcos_lt.trans_le hcos_ge
      by_contra hnot
      push Not at hnot
      have hcos_rev : Real.cos (innerAngle x ((shiftOp†) x)) ≤ Real.cos (5 * Real.pi / 12) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨innerAngle_nonneg _ _, innerAngle_le_pi _ _⟩ hnot
      linarith
  have hang2 : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
      7 * Real.pi / 12 < polarRealInnerAngle (-shiftOp) (-shiftOp).polarFactor 0 x x ∧
        polarRealInnerAngle (-shiftOp) (-shiftOp).polarFactor 0 x x < Real.pi := by
    intro x hx
    rw [hrpol0 x]
    obtain ⟨hge2, hle4, hre2, hlt⟩ := shiftOp_adjoint_unit_bounds x hx
    have hmem := realInnerAngle_mem_Icc x (-(shiftOp†) x)
    refine ⟨?_, ?_⟩
    · have hcos_le : Real.cos (realInnerAngle x (-(shiftOp†) x)) ≤ -(1 / 2) := by
        rw [cos_realInnerAngle, hx, one_mul, norm_neg, inner_neg_right, map_neg]
        have hden_pos : 0 < ‖(shiftOp†) x‖ := by linarith
        have h1 : (-RCLike.re ⟪x, (shiftOp†) x⟫_ℂ) / ‖(shiftOp†) x‖ ≤ (-2) / ‖(shiftOp†) x‖ :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
        have h2 : 2 / 4 ≤ 2 / ‖(shiftOp†) x‖ :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hle4
        linarith [show (-2) / ‖(shiftOp†) x‖ = -(2 / ‖(shiftOp†) x‖) by ring,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num]
      have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have hcos_lt : Real.cos (2 * Real.pi / 3) < Real.cos (7 * Real.pi / 12) :=
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      rw [hcos_2pi3] at hcos_lt
      have hcos_strict : Real.cos (realInnerAngle x (-(shiftOp†) x)) <
          Real.cos (7 * Real.pi / 12) := hcos_le.trans_lt hcos_lt
      by_contra hnot
      push Not at hnot
      have hcos_rev : Real.cos (7 * Real.pi / 12) ≤ Real.cos (realInnerAngle x (-(shiftOp†) x)) :=
        Real.strictAntiOn_cos.antitoneOn hmem
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hnot
      linarith
    · refine lt_of_le_of_ne hmem.2 fun hpi ↦ ?_
      have hcos := cos_realInnerAngle x (-(shiftOp†) x)
      rw [hpi, Real.cos_pi, hx, one_mul, norm_neg, inner_neg_right, map_neg] at hcos
      have hden_pos : 0 < ‖(shiftOp†) x‖ := by linarith
      have hre_eq : RCLike.re ⟪x, (shiftOp†) x⟫_ℂ = ‖(shiftOp†) x‖ := by
        have hmul := (eq_div_iff hden_pos.ne').mp hcos
        linarith
      have hle_norm : ‖(shiftOp†) x‖ ≤ ‖⟪x, (shiftOp†) x⟫_ℂ‖ := by
        rw [← hre_eq]; exact RCLike.re_le_norm _
      rw [hx, one_mul] at hlt
      linarith
  exact ⟨hinf, hunit, hnot_sa, by norm_num, le_rfl, by linarith [Real.pi_pos], hcos_pos, hgm_pos,
    hang1, by linarith [Real.pi_pos], le_rfl, habs_cos_pos, hgm_neg_pos, hang2⟩

/-- Existential formulation of the infinite-dimensional `ℓ²(ℤ, ℂ)` joint non-vacuity witness. -/
theorem exists_infiniteDim_joint_witness_corollaries :
    Infinite (lp (fun _ : ℤ ↦ ℂ) 2) ∧
      ∃ (A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
        (v θ₁ θ₂ ψ₁ ψ₂ : ℝ),
        IsUnit A ∧ ¬ IsSelfAdjoint A ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
          0 ≤ θ₁ ∧ θ₂ ≤ Real.pi / 2 ∧ 0 < Real.cos θ₂ ∧
          0 < ‖operatorGeomMean (A.modulus ^ (2 * v)) ((A†).modulus ^ (2 * (1 - v)))‖ ∧
          (∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
            θ₁ < polarInnerAngle A A.polarFactor v x x ∧
              polarInnerAngle A A.polarFactor v x x < θ₂) ∧
          Real.pi / 2 ≤ ψ₁ ∧ ψ₂ ≤ Real.pi ∧ 0 < |Real.cos ψ₁| ∧
          0 < ‖operatorGeomMean ((-A).modulus ^ (2 * v)) (((-A)†).modulus ^ (2 * (1 - v)))‖ ∧
          (∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖x‖ = 1 →
            ψ₁ < polarRealInnerAngle (-A) (-A).polarFactor v x x ∧
              polarRealInnerAngle (-A) (-A).polarFactor v x x < ψ₂) := by
  obtain ⟨hinf, hu, hnsa, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    shiftOp_witness_corollaries
  exact ⟨hinf, shiftOp, 0, 0, 5 * Real.pi / 12, 7 * Real.pi / 12, Real.pi,
    hu, hnsa, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Strict-refinement witness on `EuclideanSpace ℂ (Fin 2)` showing that the refined mixed
Schwarz factor `mu (polarInnerAngle A A.polarFactor v x y)` strictly improves Kato's bound
`√(Re ⟪|A|^{2v} x, x⟫ * Re ⟪|A†|^{2(1-v)} y, y⟫)` while `0 < ‖⟪A x, y⟫_ℂ‖`. -/
theorem exists_strict_mixed_schwarz_refinement :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (v : ℝ)
      (x y : EuclideanSpace ℂ (Fin 2)),
      v ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < ‖⟪A x, y⟫_ℂ‖ ∧
        mu (polarInnerAngle A A.polarFactor v x y) *
            √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
              RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) <
          √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
            RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let v : ℝ := 1 / 2
  let x : EuclideanSpace ℂ (Fin 2) := e0
  let y : EuclideanSpace ℂ (Fin 2) := e0 + e1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e0, e0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0]; simp
  have h11 : ⟪e1, e1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1]; simp
  have hxy : ⟪x, y⟫_ℂ = 1 := by
    change ⟪e0, e0 + e1⟫_ℂ = 1
    rw [inner_add_right, h00, h01, add_zero]
  have hyy : ⟪y, y⟫_ℂ = 2 := by
    change ⟪e0 + e1, e0 + e1⟫_ℂ = 2
    rw [inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11]
    norm_num
  have hnx : ‖x‖ = 1 := horth.1 0
  have hny : ‖y‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hyy]
    simp
  have hang : polarInnerAngle A A.polarFactor v x y = Real.pi / 4 := by
    rw [polarInnerAngle_def, innerAngle_def]
    simp only [A, ContinuousLinearMap.modulus_one, ContinuousLinearMap.polarFactor_one,
      ContinuousLinearMap.adjoint_one, CFC.one_rpow, one_apply_eq_self]
    rw [hxy, norm_one, hnx, hny, one_mul]
    have hquot : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hquot, ← Real.cos_pi_div_four,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hmu_lt : mu (Real.pi / 4) < 1 := by
    have hlt : mu (Real.pi / 4) < mu 0 :=
      strictAntiOn_mu_Icc_zero_pi_div_two ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rwa [mu_zero] at hlt
  have hrad : √(RCLike.re ⟪(A.modulus ^ (2 * v)) x, x⟫_ℂ *
      RCLike.re ⟪((A†).modulus ^ (2 * (1 - v))) y, y⟫_ℂ) = Real.sqrt 2 := by
    simp only [A, ContinuousLinearMap.modulus_one, ContinuousLinearMap.adjoint_one,
      CFC.one_rpow, one_apply_eq_self]
    rw [h00, hyy]
    simp
  refine ⟨A, v, x, y, by norm_num [v], ?_, ?_⟩
  · simp [A, hxy]
  · rw [hang, hrad]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith

end Witnesses

end Papers.arxiv_2204_07622
