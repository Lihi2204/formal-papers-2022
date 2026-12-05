module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Three-Dimensional Magnetic Forward Model, Level-Set Susceptibility, and Modulus Data

This module formalizes the three-dimensional potential-field magnetic forward operator, the
dipolar magnetic integral kernel, the nonlinear magnetic modulus observable, and the piecewise
and signed-distance level-set susceptibility representations on `EuclideanSpace ℝ (Fin 3)`.

Starting from `invNormDiff r r' = ‖r - r'‖⁻¹`, we compute its spatial gradient away from the
diagonal and prove that `∇_r ⟪b0Hat, ∇_r (‖r - r'‖⁻¹)⟫` coincides with `magneticKernel`, together
with the sharp decay bound `‖magneticKernel b0Hat r r'‖ ≤ 2 * ‖b0Hat‖ * ‖r - r'‖⁻¹ ^ 3` and its
axial attainment witness. Integrating against a scalar susceptibility yields `magneticField`, its
Cartesian coordinates `magneticComponent`, and the rotation- and reflection-invariant
`magneticModulus`, with exterior $L^1$ integrability and norm bounds under positive separation.
Finally, we relate `piecewiseSusceptibility` to `levelSetSusceptibility` of `signedDistAnomaly`,
verify unit normalization of `inducingDir`, and construct a concrete three-dimensional shallow
survey witness with strictly negative vertical component and strictly positive magnetic modulus.

## Main declarations

* `invNormDiff`, `magneticKernel`: reciprocal distance and dipolar kernel on `EuclideanSpace ℝ
  (Fin 3)`, with `hasGradientAt_invNormDiff`, `gradient_invNormDiff_eq`,
  `hasGradientAt_inner_gradient_invNormDiff`, `gradient_inner_gradient_invNormDiff_eq`,
  `norm_magneticKernel_le`, and `norm_magneticKernel_attained`.
* `magneticField`, `magneticComponent`, `magneticModulus`: forward vector field, coordinate
  integrals, and modulus observable, with `magneticField_apply_eq_magneticComponent`,
  `magneticModulus_linearIsometryEquiv`, `integrableOn_smul_magneticKernel_of_dist`, and
  `norm_magneticField_le_of_dist`.
* `heaviside`, `piecewiseSusceptibility`, `levelSetSusceptibility`, `signedDistAnomaly`: step
  function, anomaly susceptibilities, and signed distance to `frontier D`, with
  `levelSet_signedDistAnomaly_zero_of_isOpen`, `levelSetSusceptibility_signedDistAnomaly_eq`, and
  `integrableOn_piecewiseSusceptibility`.
* `inducingDir`, `norm_inducingDir`, `shallowSurveyDomain`, `shallowAnomalyBall`,
  `shallowSensorPoint`, `magneticComponent_shallowSurveyDomain_two_neg`,
  `magneticModulus_shallowSurveyDomain_pos`: inducing unit vector and non-degenerate 3D witness.

## Source correspondence

* `\label{eqn1}`, `\label{eqn16}`, `\label{eqn32}` (`paper.tex`,
  lines 72–76, 160–162, 262–264): `magneticField`, `magneticComponent`,
  `magneticField_apply_eq_magneticComponent`, `integrableOn_smul_magneticKernel_of_dist`,
  `norm_magneticField_le_of_dist`.
* `\label{eqn2}`, `\label{eqn30}`, decay remark (`paper.tex`, lines 78–81, 251–254):
  `invNormDiff`, `magneticKernel`, `hasGradientAt_invNormDiff`,
  `hasGradientAt_inner_gradient_invNormDiff`, `gradient_inner_gradient_invNormDiff_eq`,
  `norm_magneticKernel_le`, `norm_magneticKernel_attained`.
* `\label{eqn3}` (`paper.tex`, lines 84–86): `magneticModulus`, `magneticModulus_eq_sqrt_sum`,
  `magneticModulus_linearIsometryEquiv`.
* `\label{eqn4}`–`\label{eqn6}` (`paper.tex`, lines 90–109): `heaviside`,
  `piecewiseSusceptibility`, `levelSetSusceptibility`, `signedDistAnomaly`,
  `levelSet_signedDistAnomaly_zero_of_isOpen`, `levelSetSusceptibility_signedDistAnomaly_eq`.
* Inducing direction and shallow-region setup (`paper.tex`, lines 352–360): `inducingDir`,
  `norm_inducingDir`, `shallowSurveyDomain`, `shallowAnomalyBall`, `shallowSensorPoint`,
  `magneticComponent_shallowSurveyDomain_two_neg`, `magneticModulus_shallowSurveyDomain_pos`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2201_03964

/-! ### Newton reciprocal distance and dipolar magnetic kernel -/

/-- Reciprocal Euclidean distance `‖r - r'‖⁻¹` on `ℝ³` (equal to `0` on the diagonal `r = r'`). -/
noncomputable def invNormDiff (r r' : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖r - r'‖⁻¹

lemma invNormDiff_def (r r' : EuclideanSpace ℝ (Fin 3)) : invNormDiff r r' = ‖r - r'‖⁻¹ := rfl

@[simp, grind =] lemma invNormDiff_self (r : EuclideanSpace ℝ (Fin 3)) : invNormDiff r r = 0 := by
  simp [invNormDiff_def]

/-- `invNormDiff` is symmetric in the observation and source coordinates. -/
theorem invNormDiff_symm (r r' : EuclideanSpace ℝ (Fin 3)) :
    invNormDiff r r' = invNormDiff r' r := by rw [invNormDiff_def, invNormDiff_def, norm_sub_rev]

/-- `invNormDiff r r'` is nonnegative for all `r, r' ∈ ℝ³`. -/
theorem invNormDiff_nonneg (r r' : EuclideanSpace ℝ (Fin 3)) : 0 ≤ invNormDiff r r' :=
  inv_nonneg.mpr (norm_nonneg _)

/-- Away from the diagonal `r = r'`, `invNormDiff r r'` is strictly positive. -/
theorem invNormDiff_pos {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') : 0 < invNormDiff r r' :=
  inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h))

/-- The three-dimensional dipolar magnetic kernel
`‖r - r'‖⁻¹ ^ 3 • ((3 * ⟪b0Hat, r - r'⟫ / ‖r - r'‖ ^ 2) • (r - r') - b0Hat)`. -/
noncomputable def magneticKernel (b0Hat r r' : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖r - r'‖⁻¹ ^ 3 • ((3 * ⟪b0Hat, r - r'⟫ / ‖r - r'‖ ^ 2) • (r - r') - b0Hat)

lemma magneticKernel_def (b0Hat r r' : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel b0Hat r r' =
      ‖r - r'‖⁻¹ ^ 3 • ((3 * ⟪b0Hat, r - r'⟫ / ‖r - r'‖ ^ 2) • (r - r') - b0Hat) := rfl

@[simp, grind =] lemma magneticKernel_self (b0Hat r : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel b0Hat r r = 0 := by simp [magneticKernel_def]

/-- The dipolar kernel `magneticKernel b0Hat` is symmetric in `r` and `r'`. -/
theorem magneticKernel_symm (b0Hat r r' : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel b0Hat r' r = magneticKernel b0Hat r r' := by
  rw [magneticKernel_def, magneticKernel_def, norm_sub_rev r' r,
    show r' - r = -(r - r') by abel, inner_neg_right, smul_neg]
  congr 2
  rw [show 3 * -⟪b0Hat, r - r'⟫ / ‖r - r'‖ ^ 2 = -(3 * ⟪b0Hat, r - r'⟫ / ‖r - r'‖ ^ 2) by ring,
    neg_smul, neg_neg]

@[simp, grind =] lemma magneticKernel_zero_left (r r' : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel 0 r r' = 0 := by simp [magneticKernel_def]

@[simp, grind =] lemma magneticKernel_smul_left (c : ℝ) (b0Hat r r' : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel (c • b0Hat) r r' = c • magneticKernel b0Hat r r' := by
  ext i
  simp only [magneticKernel_def, real_inner_smul_left, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

@[simp, grind =] lemma magneticKernel_add_left (u v r r' : EuclideanSpace ℝ (Fin 3)) :
    magneticKernel (u + v) r r' = magneticKernel u r r' + magneticKernel v r r' := by
  rw [magneticKernel_def, magneticKernel_def, magneticKernel_def, inner_add_left, ← smul_add]
  congr 1
  rw [show 3 * (⟪u, r - r'⟫ + ⟪v, r - r'⟫) / ‖r - r'‖ ^ 2 =
      3 * ⟪u, r - r'⟫ / ‖r - r'‖ ^ 2 + 3 * ⟪v, r - r'⟫ / ‖r - r'‖ ^ 2 by ring, add_smul]
  abel

/-- For fixed `b0Hat` and `r`, `r' ↦ magneticKernel b0Hat r r'` is continuous on `{r' | r ≠ r'}`. -/
theorem continuousOn_magneticKernel (b0Hat r : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (magneticKernel b0Hat r) {r' | r ≠ r'} := by
  intro r' hr'
  have hne : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr')
  have hdiff : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ r - y) :=
    continuous_const.sub continuous_id
  have hinv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖r - y‖⁻¹ ^ 3) r' :=
    (hdiff.norm.continuousAt.inv₀ hne).pow 3
  have hfrac : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      3 * ⟪b0Hat, r - y⟫ / ‖r - y‖ ^ 2) r' :=
    (continuous_const.mul (continuous_const.inner hdiff)).continuousAt.div
      (hdiff.norm.pow 2).continuousAt (pow_ne_zero 2 hne)
  exact (hinv.smul ((hfrac.smul hdiff.continuousAt).sub continuousAt_const)).continuousWithinAt

private lemma hasFDerivAt_norm_sub {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - r'‖)
      (‖r - r'‖⁻¹ • innerSL ℝ (r - r')) r := by
  have hne : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hsqrt := (TauCeti.hasFDerivAt_norm_sq_sub r' r).sqrt (pow_ne_zero 2 hne)
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ √(‖x - r'‖ ^ 2)) = fun x ↦ ‖x - r'‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  field_simp

/-- Spatial gradient of `x ↦ invNormDiff x r'` at `r ≠ r'`. -/
theorem hasGradientAt_invNormDiff {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HasGradientAt (fun x ↦ invNormDiff x r') (-(‖r - r'‖⁻¹ ^ 3) • (r - r')) r := by
  have hne : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasDerivAt_inv hne).comp_hasFDerivAt r (hasFDerivAt_norm_sub h)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  field_simp

/-- Explicit formula for `gradient (fun x ↦ invNormDiff x r') r` when `r ≠ r'`. -/
theorem gradient_invNormDiff_eq {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    gradient (fun x ↦ invNormDiff x r') r = -(‖r - r'‖⁻¹ ^ 3) • (r - r') :=
  (hasGradientAt_invNormDiff h).gradient

/-- Away from `r = r'`, the gradient of `x ↦ ⟪b0Hat, gradient (fun y ↦ invNormDiff y r') x⟫`
is `magneticKernel b0Hat r r'`. -/
theorem hasGradientAt_inner_gradient_invNormDiff (b0Hat : EuclideanSpace ℝ (Fin 3))
    {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HasGradientAt (fun x ↦ ⟪b0Hat, gradient (fun y ↦ invNormDiff y r') x⟫)
      (magneticKernel b0Hat r r') r := by
  have hne : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hev : (fun x ↦ ⟪b0Hat, gradient (fun y ↦ invNormDiff y r') x⟫) =ᶠ[𝓝 r]
      fun x ↦ (‖x - r'‖ ^ 3)⁻¹ * ⟪-b0Hat, x - r'⟫ := by
    filter_upwards [eventually_ne_nhds h] with x hx
    rw [gradient_invNormDiff_eq hx, real_inner_smul_right, inner_neg_left, inv_pow]; ring
  have hpow_inv : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-(3 * (‖r - r'‖ ^ 4)⁻¹)) ‖r - r'‖ := by
    refine ((hasDerivAt_pow 3 ‖r - r'‖).inv (pow_ne_zero 3 hne)).congr_deriv ?_
    field_simp; ring
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x - r'‖ ^ 3)⁻¹)
      ((-(3 * (‖r - r'‖ ^ 4)⁻¹) * ‖r - r'‖⁻¹) • innerSL ℝ (r - r')) r := by
    refine (hpow_inv.comp_hasFDerivAt r (hasFDerivAt_norm_sub h)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪-b0Hat, x - r'⟫)
      (innerSL ℝ (-b0Hat)) r :=
    (((innerSL ℝ (-b0Hat)).hasFDerivAt (x := r)).sub_const ⟪-b0Hat, r'⟫).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ inner_sub_right (-b0Hat) x r')
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hu.mul hv).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w
  simp only [magneticKernel_def, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_sub_left, inner_neg_left]
  field_simp; ring

/-- Away from `r = r'`, `∇_r ⟪b0Hat, ∇_r (‖r - r'‖⁻¹)⟫ = magneticKernel b0Hat r r'`. -/
theorem gradient_inner_gradient_invNormDiff_eq (b0Hat : EuclideanSpace ℝ (Fin 3))
    {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    gradient (fun x ↦ ⟪b0Hat, gradient (fun y ↦ invNormDiff y r') x⟫) r =
      magneticKernel b0Hat r r' :=
  (hasGradientAt_inner_gradient_invNormDiff b0Hat h).gradient

/-- Sharp pointwise Euclidean decay bound on `magneticKernel`:
`‖magneticKernel b0Hat r r'‖ ≤ 2 * ‖b0Hat‖ * ‖r - r'‖⁻¹ ^ 3` for all `b0Hat, r, r' ∈ ℝ³`. -/
theorem norm_magneticKernel_le (b0Hat r r' : EuclideanSpace ℝ (Fin 3)) :
    ‖magneticKernel b0Hat r r'‖ ≤ 2 * ‖b0Hat‖ * ‖r - r'‖⁻¹ ^ 3 := by
  by_cases h : r = r'
  · subst h; simp
  · have hpos : 0 < ‖r - r'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hne : ‖r - r'‖ ≠ 0 := hpos.ne'
    set d : EuclideanSpace ℝ (Fin 3) := r - r'
    set a : ℝ := 3 * ⟪b0Hat, d⟫ / ‖d‖ ^ 2
    have hsq_le : ‖a • d - b0Hat‖ ^ 2 ≤ (2 * ‖b0Hat‖) ^ 2 := by
      have hexp : ‖a • d - b0Hat‖ ^ 2 = 3 * ⟪b0Hat, d⟫ ^ 2 / ‖d‖ ^ 2 + ‖b0Hat‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
        dsimp [a]; rw [real_inner_comm d b0Hat]; field_simp; ring
      have hcs : ⟪b0Hat, d⟫ ^ 2 ≤ ‖b0Hat‖ ^ 2 * ‖d‖ ^ 2 := by
        have habs := abs_real_inner_le_norm b0Hat d
        nlinarith [abs_nonneg ⟪b0Hat, d⟫, sq_abs ⟪b0Hat, d⟫, mul_nonneg (norm_nonneg b0Hat) hpos.le]
      have hdiv : 3 * ⟪b0Hat, d⟫ ^ 2 / ‖d‖ ^ 2 ≤ 3 * ‖b0Hat‖ ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]; nlinarith
      linarith
    have hv_le : ‖a • d - b0Hat‖ ≤ 2 * ‖b0Hat‖ := by
      nlinarith [norm_nonneg (a • d - b0Hat), norm_nonneg b0Hat]
    rw [magneticKernel_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans_eq (by ring)

/-- The constant `2` in `norm_magneticKernel_le` is attained whenever `r - r'` is a nonzero
scalar multiple of `e₀ = EuclideanSpace.single 0 1` aligned with `b0Hat = e₀`. -/
theorem norm_magneticKernel_attained {r r' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ≠ 0)
    (hr : r - r' = t • EuclideanSpace.single 0 1) :
    ‖magneticKernel (EuclideanSpace.single 0 1) r r'‖ =
      2 * ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ * ‖r - r'‖⁻¹ ^ 3 := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hd_norm : ‖r - r'‖ = |t| := by rw [hr, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hinner : ⟪e₀, r - r'⟫ = t := by
    rw [hr, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; ring
  have hvec : (3 * ⟪e₀, r - r'⟫ / ‖r - r'‖ ^ 2) • (r - r') - e₀ = (2 : ℝ) • e₀ := by
    rw [hinner, hd_norm, sq_abs, hr, smul_smul, show 3 * t / t ^ 2 * t = 3 by field_simp]
    ext i
    simp only [e₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [magneticKernel_def, hvec, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), he₀_norm]
  ring

/-! ### Forward magnetic vector field, scalar components, modulus, and exterior bounds -/

/-- Forward magnetic vector field `(B0 / (4 * π)) • ∫ r' in Ω, κ r' • magneticKernel b0Hat r r'`
generated by susceptibility `κ` supported on `Ω ⊆ ℝ³`. -/
noncomputable def magneticField (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (B0 / (4 * Real.pi)) • ∫ r' in Ω, κ r' • magneticKernel b0Hat r r'

lemma magneticField_def (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    magneticField B0 b0Hat Ω κ r =
      (B0 / (4 * Real.pi)) • ∫ r' in Ω, κ r' • magneticKernel b0Hat r r' := rfl

@[simp, grind =] lemma magneticField_zero_left (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : magneticField 0 b0Hat Ω κ r = 0 := by simp [magneticField_def]

@[simp, grind =] lemma magneticField_empty (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticField B0 b0Hat ∅ κ r = 0 := by simp [magneticField_def]

/-- The `s`-th Cartesian component `(B0 / (4 * π)) * ∫ r' in Ω, κ r' * magneticKernel b0Hat r r' s`
of the forward magnetic field. -/
noncomputable def magneticComponent (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (B0 / (4 * Real.pi)) * ∫ r' in Ω, κ r' * magneticKernel b0Hat r r' s

lemma magneticComponent_def (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticComponent B0 b0Hat Ω κ s r =
      (B0 / (4 * Real.pi)) * ∫ r' in Ω, κ r' * magneticKernel b0Hat r r' s := rfl

@[simp, grind =] lemma magneticComponent_zero_left (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticComponent 0 b0Hat Ω κ s r = 0 := by simp [magneticComponent_def]

@[simp, grind =] lemma magneticComponent_empty (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticComponent B0 b0Hat ∅ κ s r = 0 := by simp [magneticComponent_def]

/-- When `r' ↦ κ r' • magneticKernel b0Hat r r'` is Bochner integrable on `Ω`, the `s`-th
coordinate of `magneticField B0 b0Hat Ω κ r` equals `magneticComponent B0 b0Hat Ω κ s r`. -/
theorem magneticField_apply_eq_magneticComponent (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (s : Fin 3) {r : EuclideanSpace ℝ (Fin 3)}
    (hInt : IntegrableOn (fun r' ↦ κ r' • magneticKernel b0Hat r r') Ω) :
    magneticField B0 b0Hat Ω κ r s = magneticComponent B0 b0Hat Ω κ s r := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) s
  have hcomm := proj.integral_comp_comm hInt
  change (B0 / (4 * Real.pi)) * proj (∫ r' in Ω, κ r' • magneticKernel b0Hat r r') = _
  rw [← hcomm, magneticComponent_def]; rfl

/-- Linearity of `magneticField` under addition of integrable susceptibility distributions. -/
theorem magneticField_add (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ₁ κ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (h₁ : IntegrableOn (fun r' ↦ κ₁ r' • magneticKernel b0Hat r r') Ω)
    (h₂ : IntegrableOn (fun r' ↦ κ₂ r' • magneticKernel b0Hat r r') Ω) :
    magneticField B0 b0Hat Ω (κ₁ + κ₂) r =
      magneticField B0 b0Hat Ω κ₁ r + magneticField B0 b0Hat Ω κ₂ r := by
  simp only [magneticField_def, Pi.add_apply, add_smul]; rw [integral_add h₁ h₂, smul_add]

/-- Homogeneity of `magneticField` under scalar multiplication of the susceptibility. -/
theorem magneticField_smul (B0 c : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    magneticField B0 b0Hat Ω (c • κ) r = c • magneticField B0 b0Hat Ω κ r := by
  simp only [magneticField_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun r' ↦ (c * κ r') • magneticKernel b0Hat r r') =
      fun r' ↦ c • (κ r' • magneticKernel b0Hat r r') from funext fun _ ↦ mul_smul c _ _,
    integral_smul, smul_comm]

/-- Linearity of `magneticComponent` under addition of integrable susceptibility distributions. -/
theorem magneticComponent_add (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ₁ κ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (s : Fin 3) {r : EuclideanSpace ℝ (Fin 3)}
    (h₁ : IntegrableOn (fun r' ↦ κ₁ r' * magneticKernel b0Hat r r' s) Ω)
    (h₂ : IntegrableOn (fun r' ↦ κ₂ r' * magneticKernel b0Hat r r' s) Ω) :
    magneticComponent B0 b0Hat Ω (κ₁ + κ₂) s r =
      magneticComponent B0 b0Hat Ω κ₁ s r + magneticComponent B0 b0Hat Ω κ₂ s r := by
  simp only [magneticComponent_def, Pi.add_apply, add_mul]; rw [integral_add h₁ h₂, mul_add]

/-- Homogeneity of `magneticComponent` under scalar multiplication of the susceptibility. -/
theorem magneticComponent_smul (B0 c : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticComponent B0 b0Hat Ω (c • κ) s r = c * magneticComponent B0 b0Hat Ω κ s r := by
  simp only [magneticComponent_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun r' ↦ c * κ r' * magneticKernel b0Hat r r' s) =
      fun r' ↦ c * (κ r' * magneticKernel b0Hat r r' s) from funext fun _ ↦ mul_assoc _ _ _,
    integral_const_mul]; ring

/-- Nonlinear magnetic modulus observable `‖B‖` on `ℝ³`. -/
noncomputable def magneticModulus (B : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖B‖

lemma magneticModulus_def (B : EuclideanSpace ℝ (Fin 3)) : magneticModulus B = ‖B‖ := rfl

@[simp, grind =] lemma magneticModulus_zero : magneticModulus 0 = 0 := by simp [magneticModulus_def]

/-- `magneticModulus B` is always nonnegative. -/
theorem magneticModulus_nonneg (B : EuclideanSpace ℝ (Fin 3)) : 0 ≤ magneticModulus B :=
  norm_nonneg B

/-- `magneticModulus B` is strictly positive if and only if `B ≠ 0`. -/
theorem magneticModulus_pos_iff {B : EuclideanSpace ℝ (Fin 3)} :
    0 < magneticModulus B ↔ B ≠ 0 := norm_pos_iff

/-- Coordinate-sum representation `magneticModulus B = √(∑ s : Fin 3, (B s) ^ 2)`. -/
theorem magneticModulus_eq_sqrt_sum (B : EuclideanSpace ℝ (Fin 3)) :
    magneticModulus B = √(∑ s : Fin 3, (B s) ^ 2) := by
  rw [magneticModulus_def, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal invariance of `magneticModulus` under any linear isometry equivalence of `ℝ³`. -/
@[simp, grind =] theorem magneticModulus_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3)) : magneticModulus (U B) = magneticModulus B := by
  simp [magneticModulus_def]

private lemma norm_smul_magneticKernel_le_of_dist (b0Hat : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    {r r' : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ) (hdist : δ ≤ ‖r - r'‖) :
    ‖c • magneticKernel b0Hat r r'‖ ≤ 2 * ‖b0Hat‖ * δ⁻¹ ^ 3 * |c| := by
  have hpow : ‖r - r'‖⁻¹ ^ 3 ≤ δ⁻¹ ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hδ hdist) 3
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖magneticKernel b0Hat r r'‖
      ≤ |c| * (2 * ‖b0Hat‖ * ‖r - r'‖⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_left (norm_magneticKernel_le b0Hat r r') (abs_nonneg _)
    _ ≤ |c| * (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (norm_nonneg _)))
          (abs_nonneg _)
    _ = 2 * ‖b0Hat‖ * δ⁻¹ ^ 3 * |c| := by ring

/-- If `Ω` is measurable, `r` is at distance at least `δ > 0` from every point of `Ω`, and `κ` is
integrable on `Ω`, then `r' ↦ κ r' • magneticKernel b0Hat r r'` is Bochner integrable on `Ω`. -/
theorem integrableOn_smul_magneticKernel_of_dist (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hΩ : MeasurableSet Ω) (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖) (hκ : IntegrableOn κ Ω) :
    IntegrableOn (fun r' ↦ κ r' • magneticKernel b0Hat r r') Ω := by
  have hsub : Ω ⊆ {r' | r ≠ r'} := fun r' hr' heq ↦ by
    have hle := hdist r' hr'; rw [heq, sub_self, norm_zero] at hle; linarith
  have haesm : AEStronglyMeasurable (fun r' ↦ κ r' • magneticKernel b0Hat r r')
      (volume.restrict Ω) :=
    hκ.aestronglyMeasurable.smul
      (((continuousOn_magneticKernel b0Hat r).mono hsub).aestronglyMeasurable hΩ)
  refine (hκ.norm.const_mul (2 * ‖b0Hat‖ * δ⁻¹ ^ 3)).mono' haesm ?_
  filter_upwards [ae_restrict_mem hΩ] with r' hr'
  simpa [Real.norm_eq_abs] using norm_smul_magneticKernel_le_of_dist b0Hat (κ r') hδ (hdist r' hr')

/-- Exterior $L^1$ bound on `magneticField` when `r` is separated from `Ω` by `δ > 0`. -/
theorem norm_magneticField_le_of_dist (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hΩ : MeasurableSet Ω) (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖) (hκ : IntegrableOn κ Ω) :
    ‖magneticField B0 b0Hat Ω κ r‖ ≤
      (|B0| / (4 * Real.pi)) * (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) * ∫ r' in Ω, |κ r'| := by
  have hdom : IntegrableOn (fun r' ↦ (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) * |κ r'|) Ω :=
    IntegrableOn.congr_fun (hκ.norm.const_mul (2 * ‖b0Hat‖ * δ⁻¹ ^ 3))
      (fun r' _ ↦ by simp [Real.norm_eq_abs]) hΩ
  have hint_le : ‖∫ r' in Ω, κ r' • magneticKernel b0Hat r r'‖ ≤
      ∫ r' in Ω, (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) * |κ r'| := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem hΩ] with r' hr'
    exact norm_smul_magneticKernel_le_of_dist b0Hat (κ r') hδ (hdist r' hr')
  rw [magneticField_def, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by rw [integral_const_mul]; ring)

/-! ### Piecewise and level-set susceptibility distributions -/

/-- Right-continuous Heaviside step function `H(x) = 1` for `0 ≤ x` and `H(x) = 0` for `x < 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

lemma heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := rfl

@[simp, grind =] lemma heaviside_zero : heaviside 0 = 1 := by simp [heaviside_def]
lemma heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by simp [heaviside_def, hx]
lemma heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, not_le.mpr hx]

lemma heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  by_cases hx : 0 ≤ x <;> simp [heaviside_def, hx]

lemma heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  by_cases hx : 0 ≤ x <;> simp [heaviside_def, hx]

/-- Piecewise-constant volume susceptibility `κ₀ * χ_D(r')` supported on an anomaly set `D ⊆ ℝ³`. -/
noncomputable def piecewiseSusceptibility (κ₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3)))
    (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  κ₀ * Set.indicator D (fun _ ↦ 1) r'

lemma piecewiseSusceptibility_def (κ₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3)))
    (r' : EuclideanSpace ℝ (Fin 3)) :
    piecewiseSusceptibility κ₀ D r' = κ₀ * Set.indicator D (fun _ ↦ 1) r' := rfl

@[simp, grind =] lemma piecewiseSusceptibility_zero_left (D : Set (EuclideanSpace ℝ (Fin 3)))
    (r' : EuclideanSpace ℝ (Fin 3)) : piecewiseSusceptibility 0 D r' = 0 := by
  simp [piecewiseSusceptibility_def]

@[simp, grind =] lemma piecewiseSusceptibility_empty (κ₀ : ℝ) (r' : EuclideanSpace ℝ (Fin 3)) :
    piecewiseSusceptibility κ₀ ∅ r' = 0 := by simp [piecewiseSusceptibility_def]

lemma piecewiseSusceptibility_of_mem (κ₀ : ℝ) {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∈ D) :
    piecewiseSusceptibility κ₀ D r' = κ₀ := by simp [piecewiseSusceptibility_def, hr']

lemma piecewiseSusceptibility_of_notMem (κ₀ : ℝ) {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∉ D) :
    piecewiseSusceptibility κ₀ D r' = 0 := by simp [piecewiseSusceptibility_def, hr']

/-- Level-set volume susceptibility `κ₀ * H(φ(r'))` parameterized by a level-set function `φ`. -/
noncomputable def levelSetSusceptibility (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  κ₀ * heaviside (φ r')

lemma levelSetSusceptibility_def (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) :
    levelSetSusceptibility κ₀ φ r' = κ₀ * heaviside (φ r') := rfl

@[simp, grind =] lemma levelSetSusceptibility_zero_left (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : levelSetSusceptibility 0 φ r' = 0 := by
  simp [levelSetSusceptibility_def]

lemma levelSetSusceptibility_of_nonneg (κ₀ : ℝ) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r' : EuclideanSpace ℝ (Fin 3)} (hφ : 0 ≤ φ r') :
    levelSetSusceptibility κ₀ φ r' = κ₀ := by
  simp [levelSetSusceptibility_def, heaviside_of_nonneg hφ]

lemma levelSetSusceptibility_of_neg (κ₀ : ℝ) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r' : EuclideanSpace ℝ (Fin 3)} (hφ : φ r' < 0) :
    levelSetSusceptibility κ₀ φ r' = 0 := by
  simp [levelSetSusceptibility_def, heaviside_of_neg hφ]

/-- Signed Euclidean distance to `frontier D`, positive inside `D` and nonpositive outside `D`. -/
noncomputable def signedDistAnomaly (D : Set (EuclideanSpace ℝ (Fin 3)))
    (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  have := Classical.propDecidable (r' ∈ D)
  if r' ∈ D then Metric.infDist r' (frontier D) else -Metric.infDist r' (frontier D)

lemma signedDistAnomaly_def (D : Set (EuclideanSpace ℝ (Fin 3)))
    (r' : EuclideanSpace ℝ (Fin 3)) :
    signedDistAnomaly D r' =
      have := Classical.propDecidable (r' ∈ D)
      if r' ∈ D then Metric.infDist r' (frontier D) else -Metric.infDist r' (frontier D) := rfl

lemma signedDistAnomaly_of_mem {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∈ D) :
    signedDistAnomaly D r' = Metric.infDist r' (frontier D) := by simp [signedDistAnomaly_def, hr']

lemma signedDistAnomaly_of_notMem {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∉ D) :
    signedDistAnomaly D r' = -Metric.infDist r' (frontier D) := by simp [signedDistAnomaly_def, hr']

/-- When `frontier D` is nonempty, `signedDistAnomaly D` is strictly positive on `interior D`. -/
theorem signedDistAnomaly_pos_of_mem_interior {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hfront : (frontier D).Nonempty) {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∈ interior D) :
    0 < signedDistAnomaly D r' := by
  rw [signedDistAnomaly_of_mem (interior_subset hr')]
  exact (isClosed_frontier.notMem_iff_infDist_pos hfront).mp fun hf ↦ hf.2 hr'

/-- When `frontier D` is nonempty, `signedDistAnomaly D` is strictly negative on `(closure D)ᶜ`. -/
theorem signedDistAnomaly_neg_of_mem_compl_closure {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hfront : (frontier D).Nonempty) {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∈ (closure D)ᶜ) :
    signedDistAnomaly D r' < 0 := by
  rw [signedDistAnomaly_of_notMem fun hD ↦ hr' (subset_closure hD), neg_lt_zero]
  exact (isClosed_frontier.notMem_iff_infDist_pos hfront).mp fun hf ↦ hr' hf.1

/-- `signedDistAnomaly D` vanishes identically on `frontier D`. -/
theorem signedDistAnomaly_eq_zero_of_mem_frontier {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∈ frontier D) : signedDistAnomaly D r' = 0 := by
  by_cases hr'D : r' ∈ D
  · rw [signedDistAnomaly_of_mem hr'D, Metric.infDist_zero_of_mem hr']
  · rw [signedDistAnomaly_of_notMem hr'D, Metric.infDist_zero_of_mem hr', neg_zero]

/-- For an open set `D` with nonempty boundary, the zero level set of `signedDistAnomaly D`
is `frontier D`. -/
theorem levelSet_signedDistAnomaly_zero_of_isOpen {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsOpen D) (hfront : (frontier D).Nonempty) :
    EuclideanGeometry.levelSet (signedDistAnomaly D) 0 = frontier D := by
  ext r'
  rw [EuclideanGeometry.mem_levelSet_iff]
  refine ⟨fun h0 ↦ ?_, signedDistAnomaly_eq_zero_of_mem_frontier⟩
  by_contra hnf
  by_cases hr'D : r' ∈ D
  · have hint : r' ∈ interior D := mem_interior_iff_mem_nhds.mpr (hD.mem_nhds hr'D)
    exact (signedDistAnomaly_pos_of_mem_interior hfront hint).ne' h0
  · have hnot_cl : r' ∈ (closure D)ᶜ := by
      rw [mem_compl_iff, closure_eq_self_union_frontier]; exact fun hcl ↦ hcl.elim hr'D hnf
    exact (signedDistAnomaly_neg_of_mem_compl_closure hfront hnot_cl).ne h0

/-- Away from a nonempty boundary `frontier D`, `levelSetSusceptibility κ₀ (signedDistAnomaly D)`
coincides pointwise with `piecewiseSusceptibility κ₀ D`. -/
theorem levelSetSusceptibility_signedDistAnomaly_eq (κ₀ : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hfront : (frontier D).Nonempty)
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : r' ∉ frontier D) :
    levelSetSusceptibility κ₀ (signedDistAnomaly D) r' = piecewiseSusceptibility κ₀ D r' := by
  by_cases hr'D : r' ∈ D
  · rw [piecewiseSusceptibility_of_mem κ₀ hr'D, levelSetSusceptibility_of_nonneg]
    rw [signedDistAnomaly_of_mem hr'D]; exact Metric.infDist_nonneg
  · rw [piecewiseSusceptibility_of_notMem κ₀ hr'D, levelSetSusceptibility_of_neg]
    rw [signedDistAnomaly_of_notMem hr'D, neg_lt_zero]
    exact (isClosed_frontier.notMem_iff_infDist_pos hfront).mp hr'

/-- `piecewiseSusceptibility κ₀ D` is integrable on `Ω` whenever `D` is measurable and
`volume (D ∩ Ω) ≠ ⊤`. -/
theorem integrableOn_piecewiseSusceptibility (κ₀ : ℝ)
    {D Ω : Set (EuclideanSpace ℝ (Fin 3))} (hD : MeasurableSet D) (hvol : volume (D ∩ Ω) ≠ ⊤) :
    IntegrableOn (piecewiseSusceptibility κ₀ D) Ω := by
  have heq : piecewiseSusceptibility κ₀ D = Set.indicator D (fun _ ↦ κ₀) := by
    ext r'; by_cases hr' : r' ∈ D <;> simp [piecewiseSusceptibility_def, hr']
  rw [heq, integrableOn_indicator_iff hD.nullMeasurableSet]
  exact integrableOn_const (hs := hvol)

/-! ### Geomagnetic inducing direction vector -/

/-- Unit vector `(cos incl * sin decl, cos incl * cos decl, -sin incl)` in `ℝ³` prescribing the
inducing geomagnetic field direction from inclination `incl` and declination `decl` (with east
`x`, north `y`, and upward `z`). -/
noncomputable def inducingDir (incl decl : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos incl * Real.sin decl, Real.cos incl * Real.cos decl, -Real.sin incl]

lemma inducingDir_def (incl decl : ℝ) :
    inducingDir incl decl =
      WithLp.toLp 2
        ![Real.cos incl * Real.sin decl, Real.cos incl * Real.cos decl, -Real.sin incl] := rfl

@[simp, grind =] lemma inducingDir_apply_zero (incl decl : ℝ) :
    inducingDir incl decl 0 = Real.cos incl * Real.sin decl := rfl
@[simp, grind =] lemma inducingDir_apply_one (incl decl : ℝ) :
    inducingDir incl decl 1 = Real.cos incl * Real.cos decl := rfl
@[simp, grind =] lemma inducingDir_apply_two (incl decl : ℝ) :
    inducingDir incl decl 2 = -Real.sin incl := rfl

/-- `inducingDir incl decl` has unit Euclidean norm for all inclination and declination angles. -/
@[simp, grind =] theorem norm_inducingDir (incl decl : ℝ) : ‖inducingDir incl decl‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [inducingDir_apply_zero, inducingDir_apply_one, inducingDir_apply_two,
    Real.norm_eq_abs, sq_abs]
  rw [show (Real.cos incl * Real.sin decl) ^ 2 + (Real.cos incl * Real.cos decl) ^ 2 +
      (-Real.sin incl) ^ 2 =
      Real.cos incl ^ 2 * (Real.sin decl ^ 2 + Real.cos decl ^ 2) + Real.sin incl ^ 2 by ring,
    Real.sin_sq_add_cos_sq, mul_one, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Vertical downward inducing direction at inclination `π / 2` and declination `0`. -/
theorem inducingDir_pi_div_two_zero :
    inducingDir (Real.pi / 2) 0 = -EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp

/-! ### Non-degenerate three-dimensional forward witness in the shallow survey geometry -/

/-- Shallow rectangular survey domain `[0, 1] × [0, 1] × [-0.5, 0]` in `ℝ³`. -/
def shallowSurveyDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r' : EuclideanSpace ℝ (Fin 3) |
    r' 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 2 ∈ Set.Icc (-0.5 : ℝ) 0}

lemma shallowSurveyDomain_def :
    shallowSurveyDomain =
      {r' : EuclideanSpace ℝ (Fin 3) |
        r' 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 2 ∈ Set.Icc (-0.5 : ℝ) 0} := rfl

/-- Center `(1 / 2, 1 / 2, -1 / 4)` of the spherical magnetic anomaly in `shallowSurveyDomain`. -/
noncomputable def shallowAnomalyCenter : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 4]

lemma shallowAnomalyCenter_def : shallowAnomalyCenter = WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 4] := rfl
@[simp, grind =] lemma shallowAnomalyCenter_apply_zero : shallowAnomalyCenter 0 = 1 / 2 := rfl
@[simp, grind =] lemma shallowAnomalyCenter_apply_one : shallowAnomalyCenter 1 = 1 / 2 := rfl
@[simp, grind =] lemma shallowAnomalyCenter_apply_two : shallowAnomalyCenter 2 = -1 / 4 := rfl

/-- Spherical magnetic anomaly `Metric.ball shallowAnomalyCenter (1 / 10)` in `ℝ³`. -/
noncomputable def shallowAnomalyBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball shallowAnomalyCenter (1 / 10)

lemma shallowAnomalyBall_def : shallowAnomalyBall = Metric.ball shallowAnomalyCenter (1 / 10) := rfl

/-- Surface observation point `(1 / 2, 1 / 2, 1 / 10)` on `z = 0.1` above `shallowAnomalyCenter`. -/
noncomputable def shallowSensorPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 10]

lemma shallowSensorPoint_def : shallowSensorPoint = WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 10] := rfl
@[simp, grind =] lemma shallowSensorPoint_apply_zero : shallowSensorPoint 0 = 1 / 2 := rfl
@[simp, grind =] lemma shallowSensorPoint_apply_one : shallowSensorPoint 1 = 1 / 2 := rfl
@[simp, grind =] lemma shallowSensorPoint_apply_two : shallowSensorPoint 2 = 1 / 10 := rfl

private lemma abs_coord_sub_lt_of_mem_shallowAnomalyBall {r' : EuclideanSpace ℝ (Fin 3)}
    (hr' : r' ∈ shallowAnomalyBall) (i : Fin 3) :
    |r' i - shallowAnomalyCenter i| < 1 / 10 := by
  rw [shallowAnomalyBall_def, Metric.mem_ball, dist_eq_norm] at hr'
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (r' - shallowAnomalyCenter) i).trans_lt hr'

/-- The spherical anomaly `shallowAnomalyBall` is contained in `shallowSurveyDomain`. -/
theorem shallowAnomalyBall_subset_shallowSurveyDomain :
    shallowAnomalyBall ⊆ shallowSurveyDomain := by
  intro r' hr'
  have hc0 := abs_lt.mp (by simpa using abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 0)
  have hc1 := abs_lt.mp (by simpa using abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 1)
  have hc2 := abs_lt.mp (by simpa [sub_neg_eq_add] using
    abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `shallowSurveyDomain` is measurable in `ℝ³`. -/
theorem measurableSet_shallowSurveyDomain : MeasurableSet shallowSurveyDomain :=
  ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)))).measurableSet

/-- `shallowSurveyDomain` has finite three-dimensional Lebesgue volume. -/
theorem volume_shallowSurveyDomain_ne_top : volume shallowSurveyDomain ≠ ⊤ := by
  have hsub : shallowSurveyDomain ⊆ Metric.ball 0 2 := fun r' ⟨h0, h1, h2⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : r' 0 ^ 2 + r' 1 ^ 2 + r' 2 ^ 2 < 2 ^ 2 := by
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq (by positivity))
  exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne

/-- `shallowAnomalyBall` has strictly positive three-dimensional Lebesgue volume. -/
theorem volume_shallowAnomalyBall_pos : 0 < volume shallowAnomalyBall :=
  Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))

/-- Every source point in `shallowSurveyDomain` lies at distance at least `1 / 10` from
`shallowSensorPoint`. -/
theorem dist_shallowSensorPoint_ge_of_mem_shallowSurveyDomain :
    ∀ r' ∈ shallowSurveyDomain, (1 / 10 : ℝ) ≤ ‖shallowSensorPoint - r'‖ := by
  intro r' ⟨_, _, h2⟩
  refine (?_ : (1 / 10 : ℝ) ≤ ‖(shallowSensorPoint - r') 2‖).trans
    (PiLp.norm_apply_le (shallowSensorPoint - r') 2)
  simp only [PiLp.sub_apply, shallowSensorPoint_apply_two, Real.norm_eq_abs]
  linarith [h2.2, le_abs_self (1 / 10 - r' 2)]

/-- On `shallowAnomalyBall`, the vertical component `magneticKernel (inducingDir (π / 2) 0)
shallowSensorPoint r' 2` is strictly negative. -/
theorem magneticKernel_shallowAnomalyBall_two_neg :
    ∀ r' ∈ shallowAnomalyBall,
      magneticKernel (inducingDir (Real.pi / 2) 0) shallowSensorPoint r' 2 < 0 := by
  intro r' hr'
  set d : EuclideanSpace ℝ (Fin 3) := shallowSensorPoint - r'
  have hd0 : |d 0| < 1 / 10 := by
    simpa [d, abs_sub_comm] using abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 0
  have hd1 : |d 1| < 1 / 10 := by
    simpa [d, abs_sub_comm] using abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 1
  have hd2 : 1 / 4 < d 2 := by
    have hc2 := abs_lt.mp (by simpa [sub_neg_eq_add] using
      abs_coord_sub_lt_of_mem_shallowAnomalyBall hr' 2)
    simp only [d, PiLp.sub_apply, shallowSensorPoint_apply_two]; linarith [hc2.2]
  have hd_norm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; exact Real.sq_sqrt (by positivity)
  have hd_pos : 0 < ‖d‖ := by
    have hle := PiLp.norm_apply_le d 2; rw [Real.norm_eq_abs] at hle; linarith [le_abs_self (d 2)]
  rw [inducingDir_pi_div_two_zero, magneticKernel_def]
  change ‖d‖⁻¹ ^ 3 * ((3 * ⟪-EuclideanSpace.single 2 (1 : ℝ), d⟫ / ‖d‖ ^ 2) * d 2 -
      (-(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2)) < 0
  simp only [inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
    one_mul, PiLp.single_apply, ↓reduceIte]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rw [show 3 * -d 2 / ‖d‖ ^ 2 * d 2 - -1 = (d 0 ^ 2 + d 1 ^ 2 - 2 * d 2 ^ 2) / ‖d‖ ^ 2 by
    have : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos hd_pos).ne'; field_simp; rw [hd_norm_sq]; ring]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hd_pos)
  nlinarith [sq_lt_sq.mpr (by simpa using hd0 : |d 0| < |1 / 10|),
    sq_lt_sq.mpr (by simpa using hd1 : |d 1| < |1 / 10|), hd2]

/-- Bochner integrability of the magnetic kernel weighted by `piecewiseSusceptibility 0.05
shallowAnomalyBall` over `shallowSurveyDomain` at `shallowSensorPoint`. -/
theorem integrableOn_shallowSurveyDomain_piecewiseSusceptibility :
    IntegrableOn
      (fun r' ↦ piecewiseSusceptibility 0.05 shallowAnomalyBall r' •
        magneticKernel (inducingDir (Real.pi / 2) 0) shallowSensorPoint r')
      shallowSurveyDomain :=
  integrableOn_smul_magneticKernel_of_dist (inducingDir (Real.pi / 2) 0)
    measurableSet_shallowSurveyDomain (by norm_num : (0 : ℝ) < 1 / 10)
    dist_shallowSensorPoint_ge_of_mem_shallowSurveyDomain
    (integrableOn_piecewiseSusceptibility 0.05 measurableSet_ball
      (ne_top_of_le_ne_top volume_shallowSurveyDomain_ne_top (measure_mono inter_subset_right)))

/-- In the shallow 3D benchmark (`B0 = 59500`, `κ₀ = 0.05`, vertical inducing field), the vertical
component `magneticComponent ... 2 shallowSensorPoint` is strictly negative. -/
theorem magneticComponent_shallowSurveyDomain_two_neg :
    magneticComponent 59500 (inducingDir (Real.pi / 2) 0) shallowSurveyDomain
      (piecewiseSusceptibility 0.05 shallowAnomalyBall) 2 shallowSensorPoint < 0 := by
  let b0Hat := inducingDir (Real.pi / 2) 0
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hint_ball : IntegrableOn
      (fun r' ↦ (0.05 : ℝ) * magneticKernel b0Hat shallowSensorPoint r' 2) shallowAnomalyBall :=
    IntegrableOn.congr_fun
      (IntegrableOn.mono_set
        (proj.integrable_comp integrableOn_shallowSurveyDomain_piecewiseSusceptibility)
        shallowAnomalyBall_subset_shallowSurveyDomain)
      (fun r' hr' ↦ by dsimp only; rw [piecewiseSusceptibility_of_mem 0.05 hr']; rfl)
      measurableSet_ball
  let g := fun r' ↦ -((0.05 : ℝ) * magneticKernel b0Hat shallowSensorPoint r' 2)
  have hg_int : IntegrableOn g shallowAnomalyBall := hint_ball.neg
  have hg_pos : 0 < ∫ r' in shallowAnomalyBall, g r' := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hg_int]
    · rw [inter_eq_self_of_subset_right fun r' hr' ↦ Function.mem_support.mpr <| by
        have hneg := magneticKernel_shallowAnomalyBall_two_neg r' hr'; dsimp [g]; linarith]
      exact volume_shallowAnomalyBall_pos
    · filter_upwards [ae_restrict_mem measurableSet_ball] with r' hr'
      have hneg := magneticKernel_shallowAnomalyBall_two_neg r' hr'; dsimp [g]; linarith
  have hfun : (fun r' ↦ piecewiseSusceptibility 0.05 shallowAnomalyBall r' *
      magneticKernel b0Hat shallowSensorPoint r' 2) =
      shallowAnomalyBall.indicator
        (fun r' ↦ (0.05 : ℝ) * magneticKernel b0Hat shallowSensorPoint r' 2) := by
    ext r'; by_cases hr' : r' ∈ shallowAnomalyBall <;> simp [piecewiseSusceptibility_def, hr']
  have hmeas : MeasurableSet shallowAnomalyBall := shallowAnomalyBall_def ▸ measurableSet_ball
  have hint_neg : ∫ r' in shallowSurveyDomain,
      piecewiseSusceptibility 0.05 shallowAnomalyBall r' *
        magneticKernel b0Hat shallowSensorPoint r' 2 < 0 := by
    rw [setIntegral_congr_fun measurableSet_shallowSurveyDomain (fun r' _ ↦ congrFun hfun r'),
      setIntegral_indicator hmeas,
      inter_eq_self_of_subset_right shallowAnomalyBall_subset_shallowSurveyDomain]
    have hneg_eq : ∫ r' in shallowAnomalyBall, g r' =
        -∫ r' in shallowAnomalyBall, (0.05 : ℝ) * magneticKernel b0Hat shallowSensorPoint r' 2 :=
      integral_neg _
    linarith
  rw [magneticComponent_def]
  exact mul_neg_of_pos_of_neg (by positivity) hint_neg

/-- In the shallow 3D benchmark (`B0 = 59500`, `κ₀ = 0.05`, vertical inducing field), the nonlinear
observable `magneticModulus` at `shallowSensorPoint` is strictly positive. -/
theorem magneticModulus_shallowSurveyDomain_pos :
    0 < magneticModulus (magneticField 59500 (inducingDir (Real.pi / 2) 0) shallowSurveyDomain
      (piecewiseSusceptibility 0.05 shallowAnomalyBall) shallowSensorPoint) := by
  rw [magneticModulus_pos_iff]
  intro hzero
  have h2 := magneticField_apply_eq_magneticComponent 59500 (inducingDir (Real.pi / 2) 0) 2
    integrableOn_shallowSurveyDomain_piecewiseSusceptibility
  have hlt := magneticComponent_shallowSurveyDomain_two_neg
  rw [hzero] at h2; rw [← h2] at hlt; simp at hlt

end Papers.arxiv_2201_03964
