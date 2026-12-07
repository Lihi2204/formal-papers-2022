module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.PlanarIndexAndMorse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 2: Finite Critical Points of the Planar Normal Map

Formalization of Section 2 (*Finite critical points*, Theorem 1 and its Corollary) and the
Section 5 signed-curvature extension of *The normal map as a vector field* (`arXiv:2209.04279`):

* **Planar normal map `planarNormalMap`**: for a regular `C²` planar curve
  `α : ℝ → EuclideanSpace ℝ (Fin 2)` and target point `p : EuclideanSpace ℝ (Fin 2)`, defines
  `F_p(s, ρ) = α(s) + ρ • n(s) - p` on `EuclideanSpace ℝ (Fin 2)` (with `s = q 0`, `ρ = q 1`).
* **Jacobian determinant (Equation (1)) & singular set**: computes the Fréchet derivative
  `planarNormalMapFDeriv` and proves `det DF_p(s, ρ) = ‖α'(s)‖ * (1 - ρ κ(s))` (so
  `det DF_p(s, ρ) = 1 - ρ κ(s)` in arc-length parametrization), whose singular set `ρ = 1/κ(s)`
  maps onto the evolute `β(s) = α(s) + κ(s)⁻¹ • n(s)`.
* **Distance-squared function & Theorem 1 (`theorem_one_finite_critical_points`)**: identifies
  finite critical points `(s*, ρ*)` of `F_p` with stationary points of `D²_p(s) = ‖α(s) - p‖²`
  and proves `(D²_p)''(s*) = 2 (1 - ρ* κ(s*))`. For a closed positively curved `L`-periodic
  unit-speed curve with `p ∉ range β`:
  - every finite critical point is nondegenerate with Poincaré index `+1` (**centre**,
    `ρ* < 1/κ(s*)`, local minimum of `D²_p`) or `-1` (**saddle**, `ρ* > 1/κ(s*)`, local maximum of
    `D²_p`);
  - the finite critical set on `[0, L) × ℝ` is finite, has equal numbers of saddles and centres,
    contains at least one of each, and has total Poincaré index `0`.
* **Signed-curvature generalization & Corollary (`corollary_normal_segments_to_curve`)**: proves
  the Section 5 signed-curvature saddle/centre characterization (`1 - ρ* κ(s*) < 0` vs `> 0`) and
  the Section 2 Corollary that for `p ∉ range α ∪ range β` (`κ > 0`), an even number `2 n_p ≥ 2` of
  normal segments reach `α` from `p`, with precisely half (`n_p` saddles) passing through their
  focal point `β(s*)` before reaching `α(s*)` and the other half (`n_p` centres) reaching `α(s*)`
  without meeting `β(s*)`.
* **Concrete non-circle ellipse witness**: instantiates the theory on an ellipse
  `(a cos t, b sin t)` with `0 < b < a` centered at `0` (`2` centres, `2` saddles, `N₀ = 4`).

## Main declarations

* `Papers.arxiv_2209_04279.planarNormalMap`,
  `Papers.arxiv_2209_04279.planarNormalMapFDeriv`,
  `Papers.arxiv_2209_04279.hasFDerivAt_planarNormalMap`,
  `Papers.arxiv_2209_04279.det_planarNormalMapFDeriv`.
* `Papers.arxiv_2209_04279.distSqCurve`, `Papers.arxiv_2209_04279.planarNormalMap_eq_zero_iff`,
  `Papers.arxiv_2209_04279.deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero`.
* `Papers.arxiv_2209_04279.normalCritSet`, `Papers.arxiv_2209_04279.normalSaddleSet`,
  `Papers.arxiv_2209_04279.normalCentreSet`, `Papers.arxiv_2209_04279.normalCritMinSet`,
  `Papers.arxiv_2209_04279.normalCritMaxSet`.
* `Papers.arxiv_2209_04279.theorem_one_finite_critical_points`,
  `Papers.arxiv_2209_04279.signed_curvature_finite_critical_points`,
  `Papers.arxiv_2209_04279.corollary_normal_segments_to_curve`.
* `Papers.arxiv_2209_04279.ellipseCurve`,
  `Papers.arxiv_2209_04279.ellipse_origin_critical_counts`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 2,
  Equation (1), Theorem 1, unlabelled Corollary at line 79, and Section 5 line 176).

## Formalization Notes

None.
-/

public section

noncomputable section

open EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

/-! ### Section 2.1: Planar Normal Map, Jacobian Determinant, and Singular Set -/

section PlanarNormalMapCalculus

/-- The planar normal map vector field `F_p(s, ρ) = α(s) + ρ • n(s) - p` on
`EuclideanSpace ℝ (Fin 2)` (with `s = q 0` and `ρ = q 1`). -/
def planarNormalMap (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  α (q 0) + (q 1 : ℝ) • planarUnitNormal α (q 0) - p

theorem planarNormalMap_def (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    planarNormalMap α p q = α (q 0) + (q 1 : ℝ) • planarUnitNormal α (q 0) - p := by rfl

@[simp, grind =]
theorem planarNormalMap_apply (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    planarNormalMap α p q = α (q 0) + (q 1 : ℝ) • planarUnitNormal α (q 0) - p := by rfl

theorem continuous_planarNormalMap {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (planarNormalMap α p) := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 := PiLp.continuous_apply 2 _ 1
  exact ((hα.continuous.comp h0).add
    (h1.smul ((continuous_planarUnitNormal hα hreg).comp h0))).sub continuous_const

theorem periodic_planarNormalMap_fst {T : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T)
    (p : EuclideanSpace ℝ (Fin 2)) (s ρ : ℝ) :
    planarNormalMap α p (WithLp.toLp 2 ![s + T, ρ]) =
      planarNormalMap α p (WithLp.toLp 2 ![s, ρ]) := by
  simp only [planarNormalMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hper s,
    periodic_planarUnitNormal hα hper s]

/-- Candidate Fréchet derivative `DF_p(s, ρ)` of `planarNormalMap α p` at `q = (s, ρ)`:
`v ↦ (v 0 * ‖α'(s)‖ * (1 - ρ * κ(s))) • T(s) + v 1 • N(s)`. -/
def planarNormalMapFDeriv (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s := q 0
  let ρ := q 1
  let c := ‖deriv α s‖ * (1 - ρ * planarSignedCurvature α s)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  (c • p₀).smulRight (planarUnitTangent α s) + p₁.smulRight (planarUnitNormal α s)

theorem planarNormalMapFDeriv_apply (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (q v : EuclideanSpace ℝ (Fin 2)) :
    planarNormalMapFDeriv α q v =
      (v 0 * ‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0))) •
        planarUnitTangent α (q 0) +
      (v 1 : ℝ) • planarUnitNormal α (q 0) := by
  change ((‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0))) * v 0) •
      planarUnitTangent α (q 0) + (v 1 : ℝ) • planarUnitNormal α (q 0) = _
  congr 1
  simp only [mul_comm, mul_left_comm]

/-- Exact Fréchet derivative of `planarNormalMap α p` at `q = (s, ρ)` for a regular `C²` curve. -/
theorem hasFDerivAt_planarNormalMap {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (p q : EuclideanSpace ℝ (Fin 2))
    (hα : ContDiffAt ℝ 2 α (q 0)) (hreg : deriv α (q 0) ≠ 0) :
    HasFDerivAt (planarNormalMap α p) (planarNormalMapFDeriv α q) q := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ q := p₀.hasFDerivAt
  have hαd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ α (x 0))
      (p₀.smulRight (deriv α (q 0))) q := by
    have h1 := ((hα.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt).comp q hp₀
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv α (q 0))).comp p₀ =
        p₀.smulRight (deriv α (q 0)) := by
      ext v
      simp
    rwa [hclm] at h1
  have hNd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarUnitNormal α (x 0))
      (p₀.smulRight
        ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) • planarUnitTangent α (q 0))) q := by
    have h1 := ((hasDerivAt_planarUnitNormal hα hreg).hasFDerivAt).comp q hp₀
    have hclm :
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) •
            planarUnitTangent α (q 0))).comp p₀ =
        p₀.smulRight
          ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) • planarUnitTangent α (q 0)) := by
      ext v
      simp
    rwa [hclm] at h1
  have hsmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℝ) • planarUnitNormal α (x 0))
      ((q 1 : ℝ) • p₀.smulRight
          ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) • planarUnitTangent α (q 0)) +
        p₁.smulRight (planarUnitNormal α (q 0))) q :=
    p₁.hasFDerivAt.smul hNd
  have hfderiv_eq :
      p₀.smulRight (deriv α (q 0)) +
        ((q 1 : ℝ) • p₀.smulRight
            ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) • planarUnitTangent α (q 0)) +
          p₁.smulRight (planarUnitNormal α (q 0))) =
      planarNormalMapFDeriv α q := by
    ext v : 1
    rw [planarNormalMapFDeriv_apply]
    change v 0 • deriv α (q 0) +
        ((q 1 : ℝ) • (v 0 • ((-(‖deriv α (q 0)‖ * planarSignedCurvature α (q 0))) •
          planarUnitTangent α (q 0))) + (v 1 : ℝ) • planarUnitNormal α (q 0)) = _
    have hderiv_tan : deriv α (q 0) = ‖deriv α (q 0)‖ • planarUnitTangent α (q 0) := by
      rw [planarUnitTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hreg), one_smul]
    conv_lhs => lhs; rw [hderiv_tan]
    rw [smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    ring
  rw [← hfderiv_eq]
  exact (hαd.add hsmul).sub_const p

/-- **Jacobian determinant of the normal map (Equation (1), Section 2)**:
`det DF_p(s, ρ) = ‖α'(s)‖ * (1 - ρ * κ(s))`. -/
theorem det_planarNormalMapFDeriv {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} (hreg : deriv α (q 0) ≠ 0) :
    (planarNormalMapFDeriv α q).det =
      ‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1,
    planarNormalMapFDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    zero_smul, zero_add, add_zero, one_mul, one_smul]
  have hcross := planarCross_planarUnitTangent_planarUnitNormal hreg
  rw [planarCross_def] at hcross
  calc
    (‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0)) *
          planarUnitTangent α (q 0) 0) * planarUnitNormal α (q 0) 1 -
        planarUnitNormal α (q 0) 0 *
          (‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0)) *
            planarUnitTangent α (q 0) 1)
      = ‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0)) *
          (planarUnitTangent α (q 0) 0 * planarUnitNormal α (q 0) 1 -
            planarUnitTangent α (q 0) 1 * planarUnitNormal α (q 0) 0) := by ring
    _ = ‖deriv α (q 0)‖ * (1 - q 1 * planarSignedCurvature α (q 0)) := by
      rw [hcross, mul_one]

/-- In arc-length parametrization (`‖α'(s)‖ = 1`), `det DF_p(s, ρ) = 1 - ρ * κ(s)`. -/
theorem det_planarNormalMapFDeriv_of_norm_deriv_eq_one {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} (hunit : ‖deriv α (q 0)‖ = 1) :
    (planarNormalMapFDeriv α q).det = 1 - q 1 * planarSignedCurvature α (q 0) := by
  have hreg : deriv α (q 0) ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit]; exact one_ne_zero)
  rw [det_planarNormalMapFDeriv hreg, hunit, one_mul]

/-- Along the singular curve `ρ = κ(s)⁻¹`, `planarNormalMap α p` evaluates to
`planarEvolute α s - p`. -/
theorem planarNormalMap_eq_planarEvolute_sub (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    planarNormalMap α p (WithLp.toLp 2 ![s, (planarSignedCurvature α s)⁻¹]) =
      planarEvolute α s - p := by
  simp [planarNormalMap_apply, planarEvolute_def]

end PlanarNormalMapCalculus

/-! ### Section 2.2: Distance-Squared Function `D²_p` and Stationary Point Correspondence -/

section DistanceSquared

/-- Squared Euclidean distance `D²_p(s) = ‖α(s) - p‖²` from `p` to `α(s)`. -/
def distSqCurve (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ‖α s - p‖ ^ 2

theorem distSqCurve_def (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    distSqCurve α p s = ‖α s - p‖ ^ 2 := by rfl

theorem contDiff_distSqCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (hα : ContDiff ℝ n α) (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (distSqCurve α p) := by
  have hfun : distSqCurve α p = fun s ↦ inner ℝ (α s - p) (α s - p) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (α s - p)).symm
  rw [hfun]
  exact (hα.sub contDiff_const).inner ℝ (hα.sub contDiff_const)

theorem periodic_distSqCurve {T : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic α T) (p : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (distSqCurve α p) T := fun s ↦ by
  simp [distSqCurve_def, hper s]

theorem hasDerivAt_distSqCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hα : HasDerivAt α v s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (distSqCurve α p) (2 * inner ℝ (α s - p) v) s := by
  have hfun : distSqCurve α p = fun t ↦ inner ℝ (α t - p) (α t - p) :=
    funext fun t ↦ (real_inner_self_eq_norm_sq (α t - p)).symm
  rw [hfun]
  convert (hα.sub_const p).inner ℝ (hα.sub_const p) using 1
  rw [real_inner_comm v (α s - p)]
  ring

theorem deriv_distSqCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hα : DifferentiableAt ℝ α s) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (distSqCurve α p) s = 2 * inner ℝ (α s - p) (deriv α s) :=
  (hasDerivAt_distSqCurve hα.hasDerivAt p).deriv

/-- Critical points of `planarNormalMap α p` at `q = (s, ρ)` coincide with stationary points of
`distSqCurve α p` with `ρ = -inner ℝ (α s - p) (N s)`. -/
theorem planarNormalMap_eq_zero_iff {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hα : DifferentiableAt ℝ α (q 0)) (hreg : deriv α (q 0) ≠ 0) :
    planarNormalMap α p q = 0 ↔
      deriv (distSqCurve α p) (q 0) = 0 ∧
        q 1 = -inner ℝ (α (q 0) - p) (planarUnitNormal α (q 0)) := by
  set s := q 0
  set ρ := q 1
  set T := planarUnitTangent α s
  set N := planarUnitNormal α s
  have hT_norm : ‖T‖ = 1 := norm_planarUnitTangent hreg
  have hN_norm : ‖N‖ = 1 := norm_planarUnitNormal hreg
  have hTN : inner ℝ T N = 0 := inner_planarUnitTangent_planarUnitNormal α s
  have hNT : inner ℝ N T = 0 := inner_planarUnitNormal_planarUnitTangent α s
  have hderiv_tan : deriv α s = ‖deriv α s‖ • T := by
    dsimp only [T]
    rw [planarUnitTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hreg), one_smul]
  constructor
  · intro h0
    have hvec : α s - p = (-ρ) • N := by
      have h1 : (α s - p) + ρ • N = 0 := by
        simpa [planarNormalMap_apply, s, ρ, N, sub_add_eq_add_sub] using h0
      exact eq_neg_of_add_eq_zero_left h1 |>.trans (neg_smul ρ N).symm
    have hdotT : inner ℝ (α s - p) T = 0 := by
      rw [hvec, real_inner_smul_left, hNT, mul_zero]
    have hd : deriv (distSqCurve α p) s = 0 := by
      rw [deriv_distSqCurve hα p, hderiv_tan, real_inner_smul_right, hdotT, mul_zero, mul_zero]
    have hrho : ρ = -inner ℝ (α s - p) N := by
      rw [hvec, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_norm]
      ring
    exact ⟨hd, hrho⟩
  · rintro ⟨hd, hrho⟩
    rw [deriv_distSqCurve hα p, hderiv_tan, real_inner_smul_right] at hd
    have hs_ne : ‖deriv α s‖ ≠ 0 := norm_ne_zero_iff.2 hreg
    have hdotT : inner ℝ (α s - p) T = 0 := by
      rcases mul_eq_zero.1 hd with h2 | hrest
      · norm_num at h2
      · exact (mul_eq_zero.1 hrest).resolve_left hs_ne
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hT_norm (α s - p)
    have hN_eq : rot90 T = N := by
      dsimp only [T, N]
      exact (planarUnitNormal_def α s).symm
    rw [hN_eq, hdotT, zero_smul, zero_add] at hdecomp
    have hvec : α s - p = (-ρ) • N := by
      rw [hdecomp, hrho, neg_neg]
    rw [planarNormalMap_apply]
    change (α s + ρ • N) - p = 0
    rw [add_sub_right_comm, hvec, neg_smul, neg_add_cancel]

/-- Second derivative of `distSqCurve α p` at a critical point `(s*, ρ*)` of `planarNormalMap α p`
in arc-length parametrization (`‖α'(s*)‖ = 1`): `(D²_p)''(s*) = 2 (1 - ρ* κ(s*))`. -/
theorem deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} {p q : EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiffAt ℝ 2 α (q 0)) (hunit : ‖deriv α (q 0)‖ = 1)
    (hcrit : planarNormalMap α p q = 0) :
    deriv (deriv (distSqCurve α p)) (q 0) =
      2 * (1 - q 1 * planarSignedCurvature α (q 0)) := by
  set s := q 0
  set ρ := q 1
  have hreg : deriv α s ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit]; exact one_ne_zero)
  have hvec : α s - p = (-ρ) • planarUnitNormal α s := by
    have h1 : (α s - p) + ρ • planarUnitNormal α s = 0 := by
      simpa [planarNormalMap_apply, s, ρ, sub_add_eq_add_sub] using hcrit
    exact (eq_neg_of_add_eq_zero_left h1).trans (neg_smul ρ _).symm
  have hd_ev : deriv (distSqCurve α p) =ᶠ[𝓝 s] fun t ↦ 2 * inner ℝ (α t - p) (deriv α t) := by
    filter_upwards [(hα.eventually (by norm_num)).mono fun t ht ↦
      ht.differentiableAt (by norm_num)] with t ht
    exact deriv_distSqCurve ht p
  have hd2_at : HasDerivAt (deriv α) (deriv (deriv α) s) s :=
    ((hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd1_at : HasDerivAt (fun t ↦ α t - p) (deriv α s) s :=
    ((hα.differentiableAt (by norm_num)).hasDerivAt).sub_const p
  have hprod : HasDerivAt (fun t ↦ 2 * inner ℝ (α t - p) (deriv α t))
      (2 * (inner ℝ (α s - p) (deriv (deriv α) s) + inner ℝ (deriv α s) (deriv α s))) s :=
    (hd1_at.inner ℝ hd2_at).const_mul 2
  rw [hd_ev.deriv_eq, hprod.deriv, hvec, real_inner_smul_left,
    planarSignedCurvature_eq_inner_planarUnitNormal hreg, hunit, one_pow, div_one,
    real_inner_self_eq_norm_sq, hunit, one_pow]
  ring

end DistanceSquared

/-! ### Section 2.3: Theorem 1, Signed-Curvature Extension, and Normal-Segment Corollary -/

section TheoremOneAndCorollary

/-- Set of finite critical points `q = (s, ρ) ∈ [0, L) × ℝ` of `planarNormalMap α p`. -/
@[expose] def normalCritSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Set.Ico 0 L ∧ planarNormalMap α p q = 0}

theorem normalCritSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalCritSet L α p = {q | q 0 ∈ Set.Ico 0 L ∧ planarNormalMap α p q = 0} := by rfl

/-- Saddle critical points (`ρ > 1/κ(s)`) of `planarNormalMap α p` on `[0, L) × ℝ`. -/
@[expose] def normalSaddleSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritSet L α p | (planarSignedCurvature α (q 0))⁻¹ < q 1}

theorem normalSaddleSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalSaddleSet L α p =
      {q ∈ normalCritSet L α p | (planarSignedCurvature α (q 0))⁻¹ < q 1} := by rfl

/-- Centre critical points (`ρ < 1/κ(s)`) of `planarNormalMap α p` on `[0, L) × ℝ`. -/
@[expose] def normalCentreSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritSet L α p | q 1 < (planarSignedCurvature α (q 0))⁻¹}

theorem normalCentreSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalCentreSet L α p =
      {q ∈ normalCritSet L α p | q 1 < (planarSignedCurvature α (q 0))⁻¹} := by rfl

/-- Morse-minimum critical points (`0 < 1 - ρ * κ(s)`) of `planarNormalMap α p` on `[0, L) × ℝ`
(valid for arbitrary signed curvature `κ`). -/
@[expose] def normalCritMinSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritSet L α p | 0 < 1 - q 1 * planarSignedCurvature α (q 0)}

theorem normalCritMinSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalCritMinSet L α p =
      {q ∈ normalCritSet L α p | 0 < 1 - q 1 * planarSignedCurvature α (q 0)} := by rfl

/-- Morse-maximum critical points (`1 - ρ * κ(s) < 0`) of `planarNormalMap α p` on `[0, L) × ℝ`
(valid for arbitrary signed curvature `κ`). -/
@[expose] def normalCritMaxSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritSet L α p | 1 - q 1 * planarSignedCurvature α (q 0) < 0}

theorem normalCritMaxSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalCritMaxSet L α p =
      {q ∈ normalCritSet L α p | 1 - q 1 * planarSignedCurvature α (q 0) < 0} := by rfl

theorem normalCentreSet_eq_normalCritMinSet {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hκ : ∀ s, 0 < planarSignedCurvature α s) (p : EuclideanSpace ℝ (Fin 2)) :
    normalCentreSet L α p = normalCritMinSet L α p := by
  ext q
  simp only [normalCentreSet_def, normalCritMinSet_def, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hk := hκ (q 0)
  constructor
  · intro hlt
    have hmul := mul_lt_mul_of_pos_right hlt hk
    rw [inv_mul_cancel₀ hk.ne'] at hmul
    linarith
  · intro hpos
    have hmul := mul_lt_mul_of_pos_right (show q 1 * planarSignedCurvature α (q 0) < 1 by linarith)
      (inv_pos.2 hk)
    rwa [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one, one_mul] at hmul

theorem normalSaddleSet_eq_normalCritMaxSet {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hκ : ∀ s, 0 < planarSignedCurvature α s) (p : EuclideanSpace ℝ (Fin 2)) :
    normalSaddleSet L α p = normalCritMaxSet L α p := by
  ext q
  simp only [normalSaddleSet_def, normalCritMaxSet_def, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hk := hκ (q 0)
  constructor
  · intro hgt
    have hmul := mul_lt_mul_of_pos_right hgt hk
    rw [inv_mul_cancel₀ hk.ne'] at hmul
    linarith
  · intro hneg
    have hmul := mul_lt_mul_of_pos_right (show 1 < q 1 * planarSignedCurvature α (q 0) by linarith)
      (inv_pos.2 hk)
    rwa [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one, one_mul] at hmul

/-- **Section 5 signed-curvature saddle/centre regions (line 176)**:
* where `κ(s) > 0`, saddles (`1 - ρ κ(s) < 0`) lie above `ρ = 1/κ(s)` and centres lie below it;
* where `κ(s) < 0`, saddles (`1 - ρ κ(s) < 0`) lie below `ρ = 1/κ(s)` and centres lie above it. -/
theorem signed_curvature_saddle_centre_regions {κ ρ : ℝ} :
    (0 < κ → (1 - ρ * κ < 0 ↔ κ⁻¹ < ρ) ∧ (0 < 1 - ρ * κ ↔ ρ < κ⁻¹)) ∧
    (κ < 0 → (1 - ρ * κ < 0 ↔ ρ < κ⁻¹) ∧ (0 < 1 - ρ * κ ↔ κ⁻¹ < ρ)) := by
  refine ⟨fun hk ↦ ⟨?_, ?_⟩, fun hk ↦ ⟨?_, ?_⟩⟩
  · constructor
    · intro hneg
      have hmul := mul_lt_mul_of_pos_right (show 1 < ρ * κ by linarith) (inv_pos.2 hk)
      rwa [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one, one_mul] at hmul
    · intro hgt
      have hmul := mul_lt_mul_of_pos_right hgt hk
      rw [inv_mul_cancel₀ hk.ne'] at hmul
      linarith
  · constructor
    · intro hpos
      have hmul := mul_lt_mul_of_pos_right (show ρ * κ < 1 by linarith) (inv_pos.2 hk)
      rwa [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one, one_mul] at hmul
    · intro hlt
      have hmul := mul_lt_mul_of_pos_right hlt hk
      rw [inv_mul_cancel₀ hk.ne'] at hmul
      linarith
  · have hnegk : 0 < -κ := neg_pos.2 hk
    constructor
    · intro hneg
      have hmul := mul_lt_mul_of_pos_right (show 1 < (-ρ) * (-κ) by linarith) (inv_pos.2 hnegk)
      rw [mul_assoc, mul_inv_cancel₀ hnegk.ne', mul_one, one_mul, inv_neg] at hmul
      linarith
    · intro hlt
      have hmul := mul_lt_mul_of_pos_right (show -κ⁻¹ < -ρ by linarith) hnegk
      rw [← inv_neg, inv_mul_cancel₀ hnegk.ne'] at hmul
      linarith
  · have hnegk : 0 < -κ := neg_pos.2 hk
    constructor
    · intro hpos
      have hmul := mul_lt_mul_of_pos_right (show (-ρ) * (-κ) < 1 by linarith) (inv_pos.2 hnegk)
      rw [mul_assoc, mul_inv_cancel₀ hnegk.ne', mul_one, one_mul, inv_neg] at hmul
      linarith
    · intro hgt
      have hmul := mul_lt_mul_of_pos_right (show -ρ < -κ⁻¹ by linarith) hnegk
      rw [← inv_neg, inv_mul_cancel₀ hnegk.ne'] at hmul
      linarith

/-- Canonical bijection between `normalCritSet L α p` and `periodicCritSet (distSqCurve α p) L`. -/
def normalCritSetEquivPeriodicCritSet {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : Differentiable ℝ α) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalCritSet L α p ≃ periodicCritSet (distSqCurve α p) L where
  toFun q :=
    ⟨q.1 0, mem_periodicCritSet.2
      ⟨q.2.1, ((planarNormalMap_eq_zero_iff (hα (q.1 0)) (hreg (q.1 0))).1 q.2.2).1⟩⟩
  invFun s :=
    ⟨WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)],
      ⟨(mem_periodicCritSet.1 s.2).1,
        (planarNormalMap_eq_zero_iff (hα s.1) (hreg s.1)).2
          ⟨(mem_periodicCritSet.1 s.2).2, rfl⟩⟩⟩
  left_inv q := by
    obtain ⟨hq_mem, hq_crit⟩ := q.2
    have hrho := ((planarNormalMap_eq_zero_iff (hα (q.1 0)) (hreg (q.1 0))).1 hq_crit).2
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · exact hrho.symm
  right_inv s := Subtype.ext rfl

/-- Signed-curvature classification and Morse index count of finite critical points: for any
`C²`, `L`-periodic (`0 < L`), unit-speed planar curve `α` whose normal map `planarNormalMap α p`
has only nondegenerate critical points (`1 - ρ * κ(s) ≠ 0` at zeros):
* critical points with `0 < 1 - ρ * κ(s)` (`normalCritMinSet`, local minima of `D²_p`) have
  Poincaré index `+1`;
* critical points with `1 - ρ * κ(s) < 0` (`normalCritMaxSet`, local maxima of `D²_p`) have
  Poincaré index `-1`;
* `normalCritSet L α p` is finite, partitioned into equal numbers of index-`+1` and index-`-1`
  critical points (`≥ 1` of each), and the sum of their Poincaré indices is `0`. -/
theorem signed_curvature_finite_critical_points {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hnondeg : ∀ q : EuclideanSpace ℝ (Fin 2), planarNormalMap α p q = 0 →
      1 - q 1 * planarSignedCurvature α (q 0) ≠ 0) :
    let hcont := continuous_planarNormalMap (hα.of_le (by norm_num))
      (fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)) p
    (∀ q ∈ normalCritMinSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = 1) ∧
    (∀ q ∈ normalCritMaxSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = -1) ∧
    (normalCritSet L α p).Finite ∧
    (normalCritMinSet L α p).ncard = (normalCritMaxSet L α p).ncard ∧
    1 ≤ (normalCritMinSet L α p).ncard ∧
    ∀ hfin : (normalCritSet L α p).Finite,
      ∑ q ∈ hfin.toFinset, planarPoincareIndexR2 (planarNormalMap α p) hcont q = 0 := by
  intro hcont
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hα_diff : Differentiable ℝ α := hα1.differentiable one_ne_zero
  have hreg : ∀ s, deriv α s ≠ 0 := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
  have hf_cd : ContDiff ℝ 2 (distSqCurve α p) := contDiff_distSqCurve hα p
  have hf_per : Function.Periodic (distSqCurve α p) L := periodic_distSqCurve hper p
  have hf_nondeg : ∀ s, deriv (distSqCurve α p) s = 0 →
      deriv (deriv (distSqCurve α p)) s ≠ 0 := by
    intro s hs
    let q : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![s, -inner ℝ (α s - p) (planarUnitNormal α s)]
    have hq_crit : planarNormalMap α p q = 0 :=
      (planarNormalMap_eq_zero_iff (hα_diff s) (hreg s)).2 ⟨hs, rfl⟩
    have hαq : ContDiffAt ℝ 2 α (q 0) := hα.contDiffAt
    have hd2 := deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero hαq (hunit s) hq_crit
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one] at hd2
    rw [hd2]
    exact mul_ne_zero (by norm_num) (hnondeg q hq_crit)
  obtain ⟨hf_fin, hf_eq, hf_pos, hf_two⟩ :=
    finite_periodicCritSet_and_counts hL hf_cd hf_per hf_nondeg
  have hidx_min : ∀ q ∈ normalCritMinSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = 1 := by
    rintro q ⟨hq_crit, hpos⟩
    have hdet : (planarNormalMapFDeriv α q).det = 1 - q 1 * planarSignedCurvature α (q 0) :=
      det_planarNormalMapFDeriv_of_norm_deriv_eq_one (hunit (q 0))
    rw [planarPoincareIndexR2_eq_sign_det hcont hq_crit.2
      (hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))) (by rw [hdet]; exact hpos.ne'),
      hdet, sign_pos hpos]
    rfl
  have hidx_max : ∀ q ∈ normalCritMaxSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = -1 := by
    rintro q ⟨hq_crit, hneg⟩
    have hdet : (planarNormalMapFDeriv α q).det = 1 - q 1 * planarSignedCurvature α (q 0) :=
      det_planarNormalMapFDeriv_of_norm_deriv_eq_one (hunit (q 0))
    rw [planarPoincareIndexR2_eq_sign_det hcont hq_crit.2
      (hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))) (by rw [hdet]; exact hneg.ne),
      hdet, sign_neg hneg]
    rfl
  let eqv := normalCritSetEquivPeriodicCritSet (L := L) hα_diff hreg p
  have hfin_all : (normalCritSet L α p).Finite := by
    have : Finite (periodicCritSet (distSqCurve α p) L) := hf_fin
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ eqv.symm)
  let eqvMin : normalCritMinSet L α p ≃ periodicCritPos (distSqCurve α p) L :=
    { toFun := fun q ↦ ⟨q.1 0, mem_periodicCritPos.2 ⟨q.2.1.1,
        ((planarNormalMap_eq_zero_iff (hα_diff (q.1 0)) (hreg (q.1 0))).1 q.2.1.2).1, by
          have hαq : ContDiffAt ℝ 2 α (q.1 0) := hα.contDiffAt
          have hd2 := deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero hαq
            (hunit (q.1 0)) q.2.1.2
          linarith [q.2.2]⟩⟩
      invFun := fun s ↦ ⟨WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)],
        ⟨⟨(mem_periodicCritPos.1 s.2).1,
            (planarNormalMap_eq_zero_iff (p := p)
              (q := WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)])
              (hα_diff s.1) (hreg s.1)).2
              ⟨(mem_periodicCritPos.1 s.2).2.1, by simp⟩⟩, by
          have hcrit := (planarNormalMap_eq_zero_iff (p := p)
            (q := WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)])
            (hα_diff s.1) (hreg s.1)).2
            ⟨(mem_periodicCritPos.1 s.2).2.1, by simp⟩
          have hαs : ContDiffAt ℝ 2 α
              ((WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)] :
                EuclideanSpace ℝ (Fin 2)) 0) := hα.contDiffAt
          have hd2 := deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero hαs (hunit s.1) hcrit
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd2 ⊢
          linarith [(mem_periodicCritPos.1 s.2).2.2]⟩⟩
      left_inv := fun q ↦ by
        have hrho := ((planarNormalMap_eq_zero_iff (hα_diff (q.1 0)) (hreg (q.1 0))).1 q.2.1.2).2
        apply Subtype.ext; ext i; fin_cases i
        · rfl
        · exact hrho.symm
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eqvMax : normalCritMaxSet L α p ≃ periodicCritNeg (distSqCurve α p) L :=
    { toFun := fun q ↦ ⟨q.1 0, mem_periodicCritNeg.2 ⟨q.2.1.1,
        ((planarNormalMap_eq_zero_iff (hα_diff (q.1 0)) (hreg (q.1 0))).1 q.2.1.2).1, by
          have hαq : ContDiffAt ℝ 2 α (q.1 0) := hα.contDiffAt
          have hd2 := deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero hαq
            (hunit (q.1 0)) q.2.1.2
          linarith [q.2.2]⟩⟩
      invFun := fun s ↦ ⟨WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)],
        ⟨⟨(mem_periodicCritNeg.1 s.2).1,
            (planarNormalMap_eq_zero_iff (p := p)
              (q := WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)])
              (hα_diff s.1) (hreg s.1)).2
              ⟨(mem_periodicCritNeg.1 s.2).2.1, by simp⟩⟩, by
          have hcrit := (planarNormalMap_eq_zero_iff (p := p)
            (q := WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)])
            (hα_diff s.1) (hreg s.1)).2
            ⟨(mem_periodicCritNeg.1 s.2).2.1, by simp⟩
          have hαs : ContDiffAt ℝ 2 α
              ((WithLp.toLp 2 ![s.1, -inner ℝ (α s.1 - p) (planarUnitNormal α s.1)] :
                EuclideanSpace ℝ (Fin 2)) 0) := hα.contDiffAt
          have hd2 := deriv_deriv_distSqCurve_of_planarNormalMap_eq_zero hαs (hunit s.1) hcrit
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd2 ⊢
          linarith [(mem_periodicCritNeg.1 s.2).2.2]⟩⟩
      left_inv := fun q ↦ by
        have hrho := ((planarNormalMap_eq_zero_iff (hα_diff (q.1 0)) (hreg (q.1 0))).1 q.2.1.2).2
        apply Subtype.ext; ext i; fin_cases i
        · rfl
        · exact hrho.symm
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hnc_min : (normalCritMinSet L α p).ncard = (periodicCritPos (distSqCurve α p) L).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eqvMin
  have hnc_max : (normalCritMaxSet L α p).ncard = (periodicCritNeg (distSqCurve α p) L).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eqvMax
  have hnc_eq : (normalCritMinSet L α p).ncard = (normalCritMaxSet L α p).ncard := by
    rw [hnc_min, hnc_max, hf_eq]
  have hnc_pos : 1 ≤ (normalCritMinSet L α p).ncard := by
    rw [hnc_min]; exact hf_pos
  refine ⟨hidx_min, hidx_max, hfin_all, hnc_eq, hnc_pos, fun hfin ↦ ?_⟩
  let Smin : Finset (EuclideanSpace ℝ (Fin 2)) :=
    hfin.toFinset.filter fun q ↦ 0 < 1 - q 1 * planarSignedCurvature α (q 0)
  let Smax : Finset (EuclideanSpace ℝ (Fin 2)) :=
    hfin.toFinset.filter fun q ↦ ¬ 0 < 1 - q 1 * planarSignedCurvature α (q 0)
  have hSmin_coe : (Smin : Set (EuclideanSpace ℝ (Fin 2))) = normalCritMinSet L α p := by
    ext q; simp [Smin, normalCritMinSet_def, hfin.mem_toFinset]
  have hSmax_coe : (Smax : Set (EuclideanSpace ℝ (Fin 2))) = normalCritMaxSet L α p := by
    ext q
    simp only [Smax, Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset, normalCritMaxSet_def,
      Set.mem_ofPred_eq, not_lt]
    refine and_congr_right fun hq ↦ ⟨fun hle ↦ lt_of_le_of_ne hle (hnondeg q hq.2), le_of_lt⟩
  rw [← Finset.sum_filter_add_sum_filter_not hfin.toFinset
    (fun q ↦ 0 < 1 - q 1 * planarSignedCurvature α (q 0))]
  have hsum_min : ∑ q ∈ Smin, planarPoincareIndexR2 (planarNormalMap α p) hcont q =
      (Smin.card : ℤ) := by
    have h1 : ∑ q ∈ Smin, planarPoincareIndexR2 (planarNormalMap α p) hcont q =
        ∑ _q ∈ Smin, (1 : ℤ) := Finset.sum_congr rfl fun q hq ↦ by
      apply hidx_min
      rw [← hSmin_coe]; exact hq
    rw [h1, Finset.sum_const]
    simp
  have hsum_max : ∑ q ∈ Smax, planarPoincareIndexR2 (planarNormalMap α p) hcont q =
      -(Smax.card : ℤ) := by
    have h1 : ∑ q ∈ Smax, planarPoincareIndexR2 (planarNormalMap α p) hcont q =
        ∑ _q ∈ Smax, (-1 : ℤ) := Finset.sum_congr rfl fun q hq ↦ by
      apply hidx_max
      rw [← hSmax_coe]; exact hq
    rw [h1, Finset.sum_const]
    simp
  change ∑ q ∈ Smin, planarPoincareIndexR2 (planarNormalMap α p) hcont q +
    ∑ q ∈ Smax, planarPoincareIndexR2 (planarNormalMap α p) hcont q = 0
  rw [hsum_min, hsum_max]
  have hcards : Smin.card = Smax.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hSmin_coe, hSmax_coe, hnc_eq]
  rw [hcards, add_neg_cancel]

/-- For a closed, unit-speed, `C²`, `L`-periodic (`0 < L`) planar curve `α` with strictly
positive curvature (`0 < κ(s)`), in generic position relative to `p` (`∀ s, planarEvolute α s ≠ p`):
1. every finite critical point `q = (s*, ρ*)` on `[0, L) × ℝ` has Poincaré index `+1` (**centre**,
   `ρ* < 1/κ(s*)`) or `-1` (**saddle**, `ρ* > 1/κ(s*)`);
2. there are finitely many finite critical points, with equal numbers of saddles and centres
   (`(normalSaddleSet L α p).ncard = (normalCentreSet L α p).ncard`) and at least one of each;
3. the sum of the Poincaré indices of all finite critical points is `0`. -/
theorem theorem_one_finite_critical_points {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_ev : ∀ s, planarEvolute α s ≠ p) :
    let hcont := continuous_planarNormalMap (hα.of_le (by norm_num))
      (fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)) p
    (∀ q ∈ normalCentreSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = 1) ∧
    (∀ q ∈ normalSaddleSet L α p,
      planarPoincareIndexR2 (planarNormalMap α p) hcont q = -1) ∧
    (normalCritSet L α p).Finite ∧
    (normalSaddleSet L α p).ncard = (normalCentreSet L α p).ncard ∧
    1 ≤ (normalCentreSet L α p).ncard ∧
    ∀ hfin : (normalCritSet L α p).Finite,
      ∑ q ∈ hfin.toFinset, planarPoincareIndexR2 (planarNormalMap α p) hcont q = 0 := by
  have hnondeg : ∀ q : EuclideanSpace ℝ (Fin 2), planarNormalMap α p q = 0 →
      1 - q 1 * planarSignedCurvature α (q 0) ≠ 0 := by
    intro q hcrit hzero
    have hrho : q 1 = (planarSignedCurvature α (q 0))⁻¹ := by
      have hmul : q 1 * planarSignedCurvature α (q 0) = 1 := by linarith
      exact eq_inv_of_mul_eq_one_left hmul
    have hq_eq : q = WithLp.toLp 2 ![q 0, (planarSignedCurvature α (q 0))⁻¹] := by
      ext i; fin_cases i
      · rfl
      · exact hrho
    rw [hq_eq, planarNormalMap_eq_planarEvolute_sub] at hcrit
    exact hp_ev (q 0) (sub_eq_zero.1 hcrit)
  have hmain := signed_curvature_finite_critical_points hL hα hper hunit hnondeg
  rw [← normalCentreSet_eq_normalCritMinSet hκ p,
    ← normalSaddleSet_eq_normalCritMaxSet hκ p] at hmain
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1.symm, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-- Second-order Taylor jet of the perturbed normal map: for a unit-speed `C³` plane curve `α`
and a singular point `q₀ = (s₀, ρ₀)` on the caustic (`ρ₀ = 1/κ(s₀)`, `κ(s₀) ≠ 0`,
`p₀ = α(s₀) + ρ₀ • n(s₀)`), translating the curve perpendicular to the normal line via
`α_ε(t) = α(t) + ε • t(s₀)` gives the perturbed normal map `F_ε = planarNormalMap α_ε p₀`.
Its second-order Fréchet Taylor jet `F_ε(q₀) + DF_ε(q₀)(δq) + (1/2) • D²F_ε(q₀)(δq, δq)` at
`q₀ = (s₀, ρ₀)` along `δq = (δs, δρ)` equals
`δρ • n(s₀) + (ε - (1/2) * ρ₀ * κ'(s₀) * δs^2 - κ(s₀) * δs * δρ) • t(s₀)`, whose zeros satisfy
`δρ = 0` and `δs^2 = 2 * ε / (ρ₀ * κ'(s₀))`. -/
theorem normalMap_perturbation_quadratic_jet
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 3 α)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    {s₀ ρ₀ ε δs δρ : ℝ}
    (hρ₀ : ρ₀ = (planarSignedCurvature α s₀)⁻¹)
    (hκ₀ : planarSignedCurvature α s₀ ≠ 0) :
    let t₀ := planarUnitTangent α s₀
    let n₀ := planarUnitNormal α s₀
    let αε : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ α t + ε • t₀
    let p₀ : EuclideanSpace ℝ (Fin 2) := α s₀ + ρ₀ • n₀
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, ρ₀]
    let δq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δs, δρ]
    let jet := planarNormalMap αε p₀ q₀ +
      fderiv ℝ (planarNormalMap αε p₀) q₀ δq +
      (1 / 2 : ℝ) • fderiv ℝ (fun q ↦ fderiv ℝ (planarNormalMap αε p₀) q δq) q₀ δq
    jet = δρ • n₀ +
      (ε - (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 -
        planarSignedCurvature α s₀ * δs * δρ) • t₀ ∧
    inner ℝ jet n₀ = δρ ∧
    inner ℝ jet t₀ =
      ε - (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 -
        planarSignedCurvature α s₀ * δs * δρ ∧
    (jet = 0 ↔ δρ = 0 ∧ (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 = ε) ∧
    (deriv (planarSignedCurvature α) s₀ ≠ 0 →
      (jet = 0 ↔ δρ = 0 ∧ δs ^ 2 = 2 * ε / (ρ₀ * deriv (planarSignedCurvature α) s₀))) := by
  intro t₀ n₀ αε p₀ q₀ δq jet
  have hα2 : ContDiff ℝ 2 α := hα.of_le (by norm_num)
  have hreg : ∀ s, deriv α s ≠ 0 :=
    fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
  have hderiv_αε : ∀ t, deriv αε t = deriv α t := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ α s + ε • t₀) (deriv α t) t :=
      ((hα2.differentiable (by norm_num)) t).hasDerivAt.add_const (ε • t₀)
    exact hd.deriv
  have hαε2 : ContDiff ℝ 2 αε := hα2.add contDiff_const
  have hreg_αε : ∀ t, deriv αε t ≠ 0 := fun t ↦ by rw [hderiv_αε t]; exact hreg t
  have hT_αε : ∀ t, planarUnitTangent αε t = planarUnitTangent α t := fun t ↦ by
    simp only [planarUnitTangent_def, hderiv_αε t]
  have hN_αε : ∀ t, planarUnitNormal αε t = planarUnitNormal α t := fun t ↦ by
    simp only [planarUnitNormal_def, hT_αε t]
  have hκ_αε : ∀ t, planarSignedCurvature αε t = planarSignedCurvature α t := fun t ↦ by
    have hd2 : deriv (deriv αε) t = deriv (deriv α) t := by
      have hfun : deriv αε = deriv α := funext hderiv_αε
      rw [hfun]
    simp only [planarSignedCurvature_def, hderiv_αε t, hd2]
  have hfderiv_all : ∀ q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (planarNormalMap αε p₀) q δq = planarNormalMapFDeriv α q δq := by
    intro q
    have hfd := (hasFDerivAt_planarNormalMap p₀ q (hαε2.contDiffAt) (hreg_αε (q 0))).fderiv
    rw [hfd]
    simp only [planarNormalMapFDeriv_apply, hderiv_αε, hT_αε, hN_αε, hκ_αε]
  have hF0 : planarNormalMap αε p₀ q₀ = ε • t₀ := by
    simp only [planarNormalMap_apply, q₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      αε, p₀, hN_αε, n₀]
    abel
  have hDF0 : fderiv ℝ (planarNormalMap αε p₀) q₀ δq = δρ • n₀ := by
    rw [hfderiv_all q₀, planarNormalMapFDeriv_apply]
    simp only [q₀, δq, Matrix.cons_val_zero, Matrix.cons_val_one, hunit s₀, mul_one, hρ₀,
      inv_mul_cancel₀ hκ₀, sub_self, mul_zero, zero_smul, zero_add, n₀]
  let p₀_proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁_proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hp₀_proj : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p₀_proj q₀ :=
    p₀_proj.hasFDerivAt
  have hp₁_proj : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p₁_proj q₀ :=
    p₁_proj.hasFDerivAt
  have hκ_cd : ContDiff ℝ 1 (planarSignedCurvature α) := by
    have hd1 : ContDiff ℝ 2 (deriv α) :=
      (hα.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have hd2 : ContDiff ℝ 1 (deriv (deriv α)) :=
      (hd1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hc0 : ContDiff ℝ 1 (fun t ↦ deriv α t 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp (hd1.of_le (by norm_num))
    have hc1 : ContDiff ℝ 1 (fun t ↦ deriv α t 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp (hd1.of_le (by norm_num))
    have hcc0 : ContDiff ℝ 1 (fun t ↦ deriv (deriv α) t 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp hd2
    have hcc1 : ContDiff ℝ 1 (fun t ↦ deriv (deriv α) t 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hd2
    have heq : planarSignedCurvature α = fun t ↦
        deriv α t 0 * deriv (deriv α) t 1 - deriv α t 1 * deriv (deriv α) t 0 := by
      ext t; rw [planarSignedCurvature_def, hunit t, one_pow, div_one, planarCross_def]
    rw [heq]; exact (hc0.mul hcc1).sub (hc1.mul hcc0)
  have hκ_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ planarSignedCurvature α (q 0))
      (deriv (planarSignedCurvature α) s₀ • p₀_proj) q₀ := by
    have h1 : HasDerivAt (planarSignedCurvature α) (deriv (planarSignedCurvature α) s₀) (q₀ 0) :=
      ((hκ_cd.differentiable one_ne_zero) (q₀ 0)).hasDerivAt
    have h2 := h1.hasFDerivAt.comp q₀ hp₀_proj
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (planarSignedCurvature α) s₀)).comp
        p₀_proj = deriv (planarSignedCurvature α) s₀ • p₀_proj := by
      ext v; simp [smul_eq_mul, mul_comm]
    rwa [hclm] at h2
  have hprod_d :
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 * planarSignedCurvature α (q 0))
        (q₀ 1 • (deriv (planarSignedCurvature α) s₀ • p₀_proj) +
          planarSignedCurvature α (q₀ 0) • p₁_proj) q₀ := hp₁_proj.mul hκ_d
  have hcoeff_d :
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
          δs * (1 - q 1 * planarSignedCurvature α (q 0)))
        (δs • (-(q₀ 1 • (deriv (planarSignedCurvature α) s₀ • p₀_proj) +
          planarSignedCurvature α (q₀ 0) • p₁_proj))) q₀ := (hprod_d.const_sub 1).const_smul δs
  have hT_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ planarUnitTangent α (q 0))
      (p₀_proj.smulRight (planarSignedCurvature α (q₀ 0) • planarUnitNormal α (q₀ 0))) q₀ := by
    have h1 := ((hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hα2.contDiffAt
      (hunit (q₀ 0))).hasFDerivAt).comp q₀ hp₀_proj
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ
          (planarSignedCurvature α (q₀ 0) • planarUnitNormal α (q₀ 0))).comp p₀_proj =
        p₀_proj.smulRight (planarSignedCurvature α (q₀ 0) • planarUnitNormal α (q₀ 0)) := by
      ext v; simp
    rwa [hclm] at h1
  have hN_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ planarUnitNormal α (q 0))
      (p₀_proj.smulRight (-(planarSignedCurvature α (q₀ 0)) • planarUnitTangent α (q₀ 0))) q₀ := by
    have h1 := ((hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one hα2.contDiffAt
      (hunit (q₀ 0))).hasFDerivAt).comp q₀ hp₀_proj
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ
          (-(planarSignedCurvature α (q₀ 0)) • planarUnitTangent α (q₀ 0))).comp p₀_proj =
        p₀_proj.smulRight (-(planarSignedCurvature α (q₀ 0)) • planarUnitTangent α (q₀ 0)) := by
      ext v; simp
    rwa [hclm] at h1
  have hfun_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (planarNormalMap αε p₀) q δq) =
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        (δs * (1 - q 1 * planarSignedCurvature α (q 0))) • planarUnitTangent α (q 0) +
          δρ • planarUnitNormal α (q 0) :=
    funext fun q ↦ by
      rw [hfderiv_all q, planarNormalMapFDeriv_apply, hunit (q 0), mul_one]; simp [δq]
  have hD2_has : HasFDerivAt (fun q ↦ fderiv ℝ (planarNormalMap αε p₀) q δq)
      (((δs * (1 - q₀ 1 * planarSignedCurvature α (q₀ 0))) •
          p₀_proj.smulRight (planarSignedCurvature α (q₀ 0) • planarUnitNormal α (q₀ 0)) +
        (δs • (-(q₀ 1 • (deriv (planarSignedCurvature α) s₀ • p₀_proj) +
          planarSignedCurvature α (q₀ 0) • p₁_proj))).smulRight (planarUnitTangent α (q₀ 0))) +
        δρ • p₀_proj.smulRight
          (-(planarSignedCurvature α (q₀ 0)) • planarUnitTangent α (q₀ 0))) q₀ := by
    rw [hfun_eq]; exact (hcoeff_d.smul hT_d).add (hN_d.const_smul δρ)
  have hD2_val : fderiv ℝ (fun q ↦ fderiv ℝ (planarNormalMap αε p₀) q δq) q₀ δq =
      (-ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 -
        2 * planarSignedCurvature α s₀ * δs * δρ) • t₀ := by
    rw [hD2_has.fderiv]
    have h0 : p₀_proj δq = δs := rfl
    have h1 : p₁_proj δq = δρ := rfl
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      q₀, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, hρ₀, inv_mul_cancel₀ hκ₀, sub_self,
      mul_zero, zero_smul, zero_add, t₀, smul_eq_mul, smul_smul]
    module
  have hjet_eq : jet = δρ • n₀ +
      (ε - (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 -
        planarSignedCurvature α s₀ * δs * δρ) • t₀ := by
    dsimp only [jet]
    rw [hF0, hDF0, hD2_val, smul_smul]
    module
  have ht_norm : ‖t₀‖ = 1 := norm_planarUnitTangent (hreg s₀)
  have hn_norm : ‖n₀‖ = 1 := norm_planarUnitNormal (hreg s₀)
  have htn : inner ℝ t₀ n₀ = 0 := inner_planarUnitTangent_planarUnitNormal α s₀
  have hnt : inner ℝ n₀ t₀ = 0 := inner_planarUnitNormal_planarUnitTangent α s₀
  have hjn : inner ℝ jet n₀ = δρ := by
    rw [hjet_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn_norm, htn]
    ring
  have hjt : inner ℝ jet t₀ =
      ε - (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 -
        planarSignedCurvature α s₀ * δs * δρ := by
    rw [hjet_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ht_norm, hnt]
    ring
  have hzero_iff : jet = 0 ↔
      δρ = 0 ∧ (1 / 2) * ρ₀ * deriv (planarSignedCurvature α) s₀ * δs ^ 2 = ε := by
    constructor
    · intro h0
      have hn0 : inner ℝ jet n₀ = 0 := by rw [h0, inner_zero_left]
      have ht0 : inner ℝ jet t₀ = 0 := by rw [h0, inner_zero_left]
      rw [hjn] at hn0
      rw [hjt, hn0] at ht0
      refine ⟨hn0, ?_⟩
      linarith
    · rintro ⟨h1, h2⟩
      rw [hjet_eq, h1, mul_zero, sub_zero, ← h2, sub_self, zero_smul, zero_smul, add_zero]
  refine ⟨hjet_eq, hjn, hjt, hzero_iff, fun hkDot ↦ ?_⟩
  rw [hzero_iff]
  have hρ_ne : ρ₀ ≠ 0 := by rw [hρ₀]; exact inv_ne_zero hκ₀
  have hprod_ne : ρ₀ * deriv (planarSignedCurvature α) s₀ ≠ 0 := mul_ne_zero hρ_ne hkDot
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    rw [← heq]
    field_simp [hprod_ne]
  · intro heq
    rw [heq]
    field_simp [hprod_ne]

/-- If `p` does not lie on `α` or its evolute `β` (`0 < κ(s)`), then an even number `2 * n_p ≥ 2`
of normal lines from `p` reach `α`; precisely half (`normalSaddleSet`, `ρ* > 1/κ(s*)`) pass
through the focal point `β(s*)` strictly on the way from `p` to `α(s*)`, while the other half
(`normalCentreSet`, `ρ* < 1/κ(s*)`) reach `α(s*)` without meeting `β(s*)`. -/
theorem corollary_normal_segments_to_curve {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp_curve : ∀ s, α s ≠ p) (hp_ev : ∀ s, planarEvolute α s ≠ p) :
    (normalCritSet L α p).ncard = 2 * (normalCentreSet L α p).ncard ∧
    1 ≤ (normalCentreSet L α p).ncard ∧
    ∀ q ∈ normalCritSet L α p,
      (q ∈ normalSaddleSet L α p ↔ planarEvolute α (q 0) ∈ openSegment ℝ p (α (q 0))) ∧
      (q ∈ normalCentreSet L α p ↔ planarEvolute α (q 0) ∉ segment ℝ p (α (q 0))) := by
  obtain ⟨_, _, hfin, hsc_eq, hc_pos, _⟩ :=
    theorem_one_finite_critical_points hL hα hper hunit hκ hp_ev
  have hunion : normalCritSet L α p = normalCentreSet L α p ∪ normalSaddleSet L α p := by
    ext q
    simp only [normalCentreSet_def, normalSaddleSet_def, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hq
      have hne : q 1 ≠ (planarSignedCurvature α (q 0))⁻¹ := by
        intro heq
        have hq_eq : q = WithLp.toLp 2 ![q 0, (planarSignedCurvature α (q 0))⁻¹] := by
          ext i; fin_cases i
          · rfl
          · exact heq
        have hcrit := hq.2
        rw [hq_eq, planarNormalMap_eq_planarEvolute_sub] at hcrit
        exact hp_ev (q 0) (sub_eq_zero.1 hcrit)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hq, hlt⟩
      · exact Or.inr ⟨hq, hgt⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (normalCentreSet L α p) (normalSaddleSet L α p) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_gt h2.2 h1.2
  have hcard_two : (normalCritSet L α p).ncard = 2 * (normalCentreSet L α p).ncard := by
    rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1),
      hsc_eq, two_mul]
  refine ⟨hcard_two, hc_pos, fun q hq ↦ ?_⟩
  set s := q 0
  set ρ := q 1
  have hk : 0 < planarSignedCurvature α s := hκ s
  have hinv_pos : 0 < (planarSignedCurvature α s)⁻¹ := inv_pos.2 hk
  have hreg : deriv α s ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
  have hN_ne : planarUnitNormal α s ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_planarUnitNormal hreg]; exact one_ne_zero)
  have hp_eq : p = α s + ρ • planarUnitNormal α s := by
    have h1 : α s + ρ • planarUnitNormal α s - p = 0 := hq.2
    exact (sub_eq_zero.1 h1).symm
  have hρ_ne_zero : ρ ≠ 0 := by
    intro h0
    apply hp_curve s
    rw [hp_eq, h0, zero_smul, add_zero]
  have hρ_ne_inv : ρ ≠ (planarSignedCurvature α s)⁻¹ := by
    intro hinv
    apply hp_ev s
    rw [hp_eq, hinv, planarEvolute_def]
  have hpt (t : ℝ) : (1 - t) • p + t • α s = α s + ((1 - t) * ρ) • planarUnitNormal α s := by
    rw [hp_eq, smul_add, smul_smul, add_right_comm, ← add_smul, sub_add_cancel, one_smul]
  have hseg_iff : planarEvolute α s ∈ segment ℝ p (α s) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * ρ = (planarSignedCurvature α s)⁻¹ := by
    simp only [segment_eq_image, Set.mem_image, hpt, planarEvolute_def, add_right_inj]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ smul_left_injective ℝ hN_ne |>.eq_iff
  have hopenseg_iff : planarEvolute α s ∈ openSegment ℝ p (α s) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * ρ = (planarSignedCurvature α s)⁻¹ := by
    simp only [openSegment_eq_image, Set.mem_image, hpt, planarEvolute_def, add_right_inj]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ smul_left_injective ℝ hN_ne |>.eq_iff
  refine ⟨?_, ?_⟩
  · constructor
    · intro hsaddle
      rw [hopenseg_iff]
      have hgt : (planarSignedCurvature α s)⁻¹ < ρ := hsaddle.2
      have hρ_pos : 0 < ρ := lt_trans hinv_pos hgt
      refine ⟨1 - (planarSignedCurvature α s)⁻¹ / ρ, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_pos, div_lt_one hρ_pos]
        exact hgt
      · rw [sub_lt_self_iff]
        exact div_pos hinv_pos hρ_pos
      · rw [sub_sub_cancel, div_mul_cancel₀ _ hρ_pos.ne']
    · intro hopen
      rw [hopenseg_iff] at hopen
      obtain ⟨t, ht, hteq⟩ := hopen
      refine ⟨hq, ?_⟩
      have h1t_pos : 0 < 1 - t := sub_pos.2 ht.2
      have h1t_lt : 1 - t < 1 := by linarith [ht.1]
      have hρ_pos : 0 < ρ := by
        by_contra hle
        have hnonpos : (1 - t) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1t_pos.le (not_lt.1 hle)
        linarith
      calc
        (planarSignedCurvature α s)⁻¹ = (1 - t) * ρ := hteq.symm
        _ < 1 * ρ := mul_lt_mul_of_pos_right h1t_lt hρ_pos
        _ = ρ := one_mul ρ
  · constructor
    · intro hcentre hseg
      rw [hseg_iff] at hseg
      obtain ⟨t, ht, hteq⟩ := hseg
      have hlt : ρ < (planarSignedCurvature α s)⁻¹ := hcentre.2
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
      rcases lt_or_gt_of_ne hρ_ne_zero with hρ_neg | hρ_pos
      · have hnonpos : (1 - t) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1t_nn hρ_neg.le
        linarith
      · have hle : (1 - t) * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1t_le hρ_pos.le
        linarith
    · intro hnotseg
      refine ⟨hq, ?_⟩
      rcases lt_or_gt_of_ne hρ_ne_inv with hlt | hgt
      · exact hlt
      · exfalso
        apply hnotseg
        rw [hseg_iff]
        have hρ_pos : 0 < ρ := lt_trans hinv_pos hgt
        refine ⟨1 - (planarSignedCurvature α s)⁻¹ / ρ, ⟨?_, ?_⟩, ?_⟩
        · rw [sub_nonneg]
          exact (div_le_one hρ_pos).2 hgt.le
        · rw [sub_le_self_iff]
          exact (div_pos hinv_pos hρ_pos).le
        · rw [sub_sub_cancel, div_mul_cancel₀ _ hρ_pos.ne']

end TheoremOneAndCorollary

/-! ### Section 2.4: Concrete Non-Circle Ellipse Witness (`0 < b < a`) -/

section EllipseWitness

/-- Parametric ellipse `t ↦ (a cos t, b sin t)` in `EuclideanSpace ℝ (Fin 2)`. -/
def ellipseCurve (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * Real.cos t, b * Real.sin t]

theorem ellipseCurve_def (a b t : ℝ) :
    ellipseCurve a b t = WithLp.toLp 2 ![a * Real.cos t, b * Real.sin t] := by rfl

theorem contDiff_ellipseCurve (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ellipseCurve a b) := by
  have hfun : ellipseCurve a b = fun t ↦
      (a * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (b * Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext t i; fin_cases i <;> simp [ellipseCurve, EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)

theorem periodic_ellipseCurve (a b : ℝ) :
    Function.Periodic (ellipseCurve a b) (2 * π) := fun t ↦ by
  ext i; fin_cases i <;> simp [ellipseCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem deriv_ellipseCurve (a b t : ℝ) :
    deriv (ellipseCurve a b) t = WithLp.toLp 2 ![-(a * Real.sin t), b * Real.cos t] := by
  have hfun : ellipseCurve a b = fun s ↦
      (a * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (b * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [ellipseCurve, EuclideanSpace.basisFun_apply]
  rw [hfun]
  have hd : HasDerivAt (fun s ↦
      (a * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (b * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1)
      ((a * -Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (b * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 1) t :=
    (((Real.hasDerivAt_cos t).const_mul a).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      (((Real.hasDerivAt_sin t).const_mul b).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  rw [hd.deriv]
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem deriv_ellipseCurve_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    deriv (ellipseCurve a b) t ≠ 0 := by
  intro h
  have h0 : (deriv (ellipseCurve a b) t) 0 = 0 := by rw [h]; rfl
  have h1 : (deriv (ellipseCurve a b) t) 1 = 0 := by rw [h]; rfl
  rw [deriv_ellipseCurve] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero, mul_eq_zero, ha, hb,
    false_or] at h0 h1
  have hid := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at hid
  norm_num at hid

theorem planarSignedCurvature_ellipseCurve {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (t : ℝ) :
    planarSignedCurvature (ellipseCurve a b) t =
      (a * b) / ‖deriv (ellipseCurve a b) t‖ ^ 3 := by
  have hd2 : deriv (deriv (ellipseCurve a b)) t =
      WithLp.toLp 2 ![-(a * Real.cos t), -(b * Real.sin t)] := by
    have hfun : deriv (ellipseCurve a b) = fun s ↦
        (-(a * Real.sin s)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (b * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [deriv_ellipseCurve, EuclideanSpace.basisFun_apply]
    rw [hfun]
    have hd : HasDerivAt (fun s ↦
        (-(a * Real.sin s)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (b * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 1)
        ((-(a * Real.cos t)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (b * -Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 1) t :=
      ((((Real.hasDerivAt_sin t).const_mul a).neg).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
        (((Real.hasDerivAt_cos t).const_mul b).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    rw [hd.deriv]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [planarSignedCurvature_def, planarCross_def, deriv_ellipseCurve, hd2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  calc
    -(a * Real.sin t) * -(b * Real.sin t) - b * Real.cos t * -(a * Real.cos t)
      = a * b * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ = a * b := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem planarSignedCurvature_ellipseCurve_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < planarSignedCurvature (ellipseCurve a b) t := by
  rw [planarSignedCurvature_ellipseCurve ha hb t]
  have hreg := deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t
  exact div_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.2 hreg) 3)

private lemma surjective_of_strictMono_shift {τ : ℝ → ℝ} {L T : ℝ} (_hL : 0 < L) (hT : 0 < T)
    (hcont : Continuous τ) (hmono : StrictMono τ) (hper : ∀ s, τ (s + L) = τ s + T) :
    Function.Surjective τ := by
  refine hcont.surjective (tendsto_atTop_atTop.2 fun b ↦ ?_) (tendsto_atBot_atBot.2 fun b ↦ ?_)
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ τ (n * L)) Filter.atTop Filter.atTop := by
      have heq : (fun n : ℕ ↦ τ (n * L)) = fun n : ℕ ↦ τ 0 + n * T := by
        ext n; induction n with
        | zero => simp
        | succ n ih =>
          have harg : ((n + 1 : ℕ) : ℝ) * L = (n : ℝ) * L + L := by push_cast; ring
          rw [harg, hper, ih]
          push_cast
          ring
      rw [heq]
      exact Filter.tendsto_atTop_add_const_left Filter.atTop (τ 0)
        (Filter.Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_gt_atTop b)
    exact ⟨N * L, fun x hx ↦ (hN N le_rfl).le.trans (hmono.monotone hx)⟩
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ τ (-(n : ℝ) * L)) Filter.atTop Filter.atBot := by
      have heq : (fun n : ℕ ↦ τ (-(n : ℝ) * L)) = fun n : ℕ ↦ τ 0 - n * T := by
        ext n; induction n with
        | zero => simp
        | succ n ih =>
          have hstep : τ (-(n : ℝ) * L) = τ (-((n + 1 : ℕ) : ℝ) * L) + T := by
            have harg : -((n + 1 : ℕ) : ℝ) * L + L = -(n : ℝ) * L := by push_cast; ring
            rw [← hper, harg]
          have hsub : τ 0 - ((n + 1 : ℕ) : ℝ) * T = (τ 0 - (n : ℝ) * T) - T := by push_cast; ring
          linarith
      have heq2 : (fun n : ℕ ↦ τ (-(n : ℝ) * L)) = fun n : ℕ ↦ τ 0 + -((n : ℝ) * T) := by
        ext n; rw [congrFun heq n]; ring
      rw [heq2]
      exact Filter.Tendsto.add_atBot tendsto_const_nhds
        (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_lt_atBot b)
    exact ⟨-(N : ℝ) * L, fun x hx ↦ (hmono.monotone hx).trans (hN N le_rfl).le⟩

/-- Non-degenerate ellipse witness (`0 < b < a`, centered at `0`): reparametrizing
`ellipseCurve a b` by arc length yields a closed unit-speed `C²` curve of positive curvature
whose evolute avoids `0`, satisfying all hypotheses of `theorem_one_finite_critical_points` and
`corollary_normal_segments_to_curve` with `2` centres, `2` saddles, and `4` normal segments
through `0`. -/
theorem ellipse_origin_critical_counts {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ L > 0, ∃ α : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 3 α ∧ Function.Periodic α L ∧
      (∀ s, ‖deriv α s‖ = 1) ∧
      (∀ s, 0 < planarSignedCurvature α s) ∧
      (∀ s, α s ≠ 0) ∧
      (∀ s, planarEvolute α s ≠ 0) ∧
      (normalCentreSet L α 0).ncard = 2 ∧
      (normalSaddleSet L α 0).ncard = 2 ∧
      (normalCritSet L α 0).ncard = 4 := by
  have ha : 0 < a := lt_trans hb hba
  obtain ⟨L, hL, τ, hτ_cd, hτ_mono, hτ_per, hτ_pos, hα_cd, hα_per, hα_unit⟩ :=
    exists_unitSpeed_reparam Real.two_pi_pos (ellipseCurve a b) (by norm_num)
      (contDiff_ellipseCurve a b 3) (periodic_ellipseCurve a b)
      (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')
  have hκ_pos : ∀ s, 0 < planarSignedCurvature (ellipseCurve a b ∘ τ) s := by
    intro s
    rw [planarSignedCurvature_comp_of_pos (hτ_cd.differentiable (by norm_num) s).hasDerivAt
      (hτ_pos s) (hτ_cd.of_le (by norm_num)).contDiffAt
      (contDiff_ellipseCurve a b 2).contDiffAt]
    exact planarSignedCurvature_ellipseCurve_pos ha hb (τ s)
  have hcurve_ne : ∀ s, (ellipseCurve a b ∘ τ) s ≠ 0 := by
    intro s h0
    have hx : (ellipseCurve a b (τ s)) 0 = 0 := by rw [Function.comp_apply] at h0; rw [h0]; rfl
    have hy : (ellipseCurve a b (τ s)) 1 = 0 := by rw [Function.comp_apply] at h0; rw [h0]; rfl
    simp only [ellipseCurve, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, ha.ne',
      hb.ne', false_or] at hx hy
    have hid := Real.sin_sq_add_cos_sq (τ s)
    rw [hx, hy] at hid
    norm_num at hid
  have hev_ne : ∀ s, planarEvolute (ellipseCurve a b ∘ τ) s ≠ 0 := by
    intro s h0
    rw [planarEvolute_comp_of_pos (hτ_cd.differentiable (by norm_num) s).hasDerivAt
      (hτ_pos s) (hτ_cd.of_le (by norm_num)).contDiffAt
      (contDiff_ellipseCurve a b 2).contDiffAt] at h0
    set t := τ s
    set v := deriv (ellipseCurve a b) t
    have hv_ne : v ≠ 0 := deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t
    have hκt := planarSignedCurvature_ellipseCurve ha hb t
    have hN : planarUnitNormal (ellipseCurve a b) t =
        ‖v‖⁻¹ • WithLp.toLp 2 ![-(b * Real.cos t), -(a * Real.sin t)] := by
      rw [planarUnitNormal_def, planarUnitTangent_def, rot90_smul]
      congr 1
      apply euclideanFin2EquivComplex.injective
      apply Complex.ext <;> simp [deriv_ellipseCurve]
    have hnorm_sq : ‖v‖ ^ 2 = a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, deriv_ellipseCurve, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have hsc : (planarSignedCurvature (ellipseCurve a b) t)⁻¹ * ‖v‖⁻¹ =
        ‖v‖ ^ 2 / (a * b) := by
      rw [hκt, inv_div]
      dsimp only [v]
      have hvn : ‖deriv (ellipseCurve a b) t‖ ≠ 0 := norm_ne_zero_iff.2 hv_ne
      field_simp [ha.ne', hb.ne', hvn]
    have hx : (planarEvolute (ellipseCurve a b) t) 0 = 0 := by rw [h0]; rfl
    have hy : (planarEvolute (ellipseCurve a b) t) 1 = 0 := by rw [h0]; rfl
    rw [planarEvolute_def, hN, smul_smul, hsc] at hx hy
    simp only [ellipseCurve, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hx hy
    rw [hnorm_sq] at hx hy
    have hcos_eq : Real.cos t * (a ^ 2 - b ^ 2) * Real.cos t ^ 2 = 0 := by
      have hx' : a * Real.cos t + (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) / (a * b) *
          -(b * Real.cos t) = 0 := hx
      have hid := Real.sin_sq_add_cos_sq t
      field_simp [ha.ne', hb.ne'] at hx'
      simp only [mul_zero] at hx'
      linear_combination hx' + a ^ 2 * Real.cos t * hid
    have hsin_eq : Real.sin t * (a ^ 2 - b ^ 2) * Real.sin t ^ 2 = 0 := by
      have hy' : b * Real.sin t + (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) / (a * b) *
          -(a * Real.sin t) = 0 := hy
      have hid := Real.sin_sq_add_cos_sq t
      field_simp [ha.ne', hb.ne'] at hy'
      simp only [mul_zero] at hy'
      linear_combination -hy' - b ^ 2 * Real.sin t * hid
    have hab_ne : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
    have hcos0 : Real.cos t = 0 := by
      rcases mul_eq_zero.1 hcos_eq with h1 | h2
      · exact (mul_eq_zero.1 h1).resolve_right hab_ne
      · exact sq_eq_zero_iff.1 h2
    have hsin0 : Real.sin t = 0 := by
      rcases mul_eq_zero.1 hsin_eq with h1 | h2
      · exact (mul_eq_zero.1 h1).resolve_right hab_ne
      · exact sq_eq_zero_iff.1 h2
    have hid := Real.sin_sq_add_cos_sq t
    rw [hsin0, hcos0] at hid
    norm_num at hid
  let α := ellipseCurve a b ∘ τ
  have hbij_tau : ∃ S_t : Set ℝ,
      S_t = {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
        deriv (distSqCurve (ellipseCurve a b) 0) t = 0} ∧
      S_t.ncard = 4 := by
    let St : Set ℝ := {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
      deriv (distSqCurve (ellipseCurve a b) 0) t = 0}
    have hderiv_eq (t : ℝ) : deriv (distSqCurve (ellipseCurve a b) 0) t =
        2 * (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t := by
      rw [deriv_distSqCurve ((contDiff_ellipseCurve a b 1).differentiable one_ne_zero t) 0,
        deriv_ellipseCurve, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ellipseCurve, sub_zero, dotProduct, star_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hSt_eq : St = {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
        Real.sin t = 0 ∨ Real.cos t = 0} := by
      ext t
      simp only [St, Set.mem_ofPred_eq, hderiv_eq, mul_eq_zero, or_assoc]
      refine and_congr_right fun _ ↦ ?_
      have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
      simp [hba_ne]
    have hsin_eq : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0} =
        {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0} ∪
        {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        rcases lt_or_ge t (τ 0 + π) with hlt | hge
        · exact Or.inl ⟨⟨h1, hlt⟩, hs⟩
        · exact Or.inr ⟨⟨hge, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, hs⟩
        · exact ⟨⟨by linarith [Real.pi_pos], h2⟩, hs⟩
    have hcos_eq : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} =
        {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0} ∪
        {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        rcases lt_or_ge t (τ 0 + π) with hlt | hge
        · exact Or.inl ⟨⟨h1, hlt⟩, hs⟩
        · exact Or.inr ⟨⟨hge, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, hs⟩
        · exact ⟨⟨by linarith [Real.pi_pos], h2⟩, hs⟩
    have huniq_sin (c : ℝ) : ∃! t, t ∈ Set.Ico c (c + π) ∧ Real.sin t = 0 := by
      let k : ℤ := ⌈c / π⌉
      refine ⟨(k : ℝ) * π, ⟨⟨?_, ?_⟩, Real.sin_int_mul_pi k⟩, ?_⟩
      · have hk := (mul_le_mul_iff_left₀ Real.pi_pos).2 (Int.le_ceil (c / π))
        rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
      · have hk := (mul_lt_mul_iff_left₀ Real.pi_pos).2 (Int.ceil_lt_add_one (c / π))
        rw [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
        exact hk
      · rintro t ⟨⟨h1, h2⟩, hs⟩
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.1 hs
        have hm1 : (k : ℝ) < m + 1 := by
          have hk := (mul_lt_mul_iff_left₀ Real.pi_pos).2 (Int.ceil_lt_add_one (c / π))
          rw [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
          refine (mul_lt_mul_iff_left₀ Real.pi_pos).1 ?_
          dsimp only [k]
          linarith
        have hm2 : (m : ℝ) < k + 1 := by
          have hk := (mul_le_mul_iff_left₀ Real.pi_pos).2 (Int.le_ceil (c / π))
          rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
          refine (mul_lt_mul_iff_left₀ Real.pi_pos).1 ?_
          dsimp only [k]
          linarith
        have hmk : m = k := by
          have : k < m + 1 := by exact_mod_cast hm1
          have : m < k + 1 := by exact_mod_cast hm2
          omega
        rw [hmk]
    have huniq_cos (c : ℝ) : ∃! t, t ∈ Set.Ico c (c + π) ∧ Real.cos t = 0 := by
      obtain ⟨u, ⟨hu_mem, hu_sin⟩, hu_uniq⟩ := huniq_sin (c + π / 2)
      refine ⟨u - π / 2, ⟨⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩, ?_⟩, ?_⟩
      · rw [← Real.sin_add_pi_div_two, sub_add_cancel]
        exact hu_sin
      · rintro t ⟨⟨h1, h2⟩, hc⟩
        have ht' := hu_uniq (t + π / 2)
          ⟨⟨by linarith, by linarith⟩, by rw [Real.sin_add_pi_div_two]; exact hc⟩
        linarith
    have hcard_sin1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0}.ncard = 1 := by
      obtain ⟨t₁, ht₁, huniq⟩ := huniq_sin (τ 0)
      have heq : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0} = {t₁} := by
        ext t; exact ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₁⟩
      rw [heq, Set.ncard_singleton]
    have hcard_sin2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0}.ncard = 1 := by
      obtain ⟨t₂, ht₂, huniq⟩ := huniq_sin (τ 0 + π)
      have heq : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0} = {t₂} := by
        ext t
        refine ⟨fun h ↦ huniq t ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩, fun h ↦ ?_⟩
        rw [h]
        exact ⟨⟨ht₂.1.1, by linarith [ht₂.1.2]⟩, ht₂.2⟩
      rw [heq, Set.ncard_singleton]
    have hcard_cos1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0}.ncard = 1 := by
      obtain ⟨t₁, ht₁, huniq⟩ := huniq_cos (τ 0)
      have heq : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0} = {t₁} := by
        ext t; exact ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₁⟩
      rw [heq, Set.ncard_singleton]
    have hcard_cos2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0}.ncard = 1 := by
      obtain ⟨t₂, ht₂, huniq⟩ := huniq_cos (τ 0 + π)
      have heq : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0} = {t₂} := by
        ext t
        refine ⟨fun h ↦ huniq t ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩, fun h ↦ ?_⟩
        rw [h]
        exact ⟨⟨ht₂.1.1, by linarith [ht₂.1.2]⟩, ht₂.2⟩
      rw [heq, Set.ncard_singleton]
    have hfin_s1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_s2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_c1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_c2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hcard_sin : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}.ncard = 2 := by
      rw [hsin_eq,
        Set.ncard_union_eq (Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.1.2, h2.1.1])
          hfin_s1 hfin_s2,
        hcard_sin1, hcard_sin2]
    have hcard_cos : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0}.ncard = 2 := by
      rw [hcos_eq,
        Set.ncard_union_eq (Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.1.2, h2.1.1])
          hfin_c1 hfin_c2,
        hcard_cos1, hcard_cos2]
    have hdisj_sc : Disjoint {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}
        {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} :=
      Set.disjoint_left.2 fun t h1 h2 ↦ by
        have hid := Real.sin_sq_add_cos_sq t
        rw [h1.2, h2.2] at hid
        norm_num at hid
    have hSt_union : St = {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0} ∪
        {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} := by
      rw [hSt_eq]; ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    have hfin_s : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}.Finite := by
      rw [hsin_eq]; exact hfin_s1.union hfin_s2
    have hfin_c : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0}.Finite := by
      rw [hcos_eq]; exact hfin_c1.union hfin_c2
    refine ⟨St, rfl, ?_⟩
    rw [hSt_union, Set.ncard_union_eq hdisj_sc hfin_s hfin_c, hcard_sin, hcard_cos]
  obtain ⟨St, hSt_def, hSt_card⟩ := hbij_tau
  have hα_reg : ∀ s, deriv α s ≠ 0 :=
    fun s ↦ norm_ne_zero_iff.1 (by rw [hα_unit s]; exact one_ne_zero)
  have hτ_surj : Function.Surjective τ :=
    surjective_of_strictMono_shift hL Real.two_pi_pos hτ_cd.continuous hτ_mono hτ_per
  have hcrit_card : (normalCritSet L α 0).ncard = 4 := by
    have h1 := (Nat.card_congr (normalCritSetEquivPeriodicCritSet (L := L)
      (hα_cd.differentiable (by norm_num)) hα_reg 0)).symm
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
    let eqvTau : periodicCritSet (distSqCurve α 0) L ≃ St :=
      { toFun := fun s ↦ ⟨τ s.1, by
          have hs := mem_periodicCritSet.1 s.2
          rw [hSt_def]
          refine ⟨⟨hτ_mono.monotone hs.1.1, by
            have hlt : τ s.1 < τ (0 + L) := hτ_mono (by linarith [hs.1.2])
            rwa [hτ_per 0] at hlt⟩, ?_⟩
          have hd_comp : deriv (distSqCurve α 0) s.1 =
              deriv (distSqCurve (ellipseCurve a b) 0) (τ s.1) * deriv τ s.1 := by
            change deriv (distSqCurve (ellipseCurve a b) 0 ∘ τ) s.1 = _
            exact deriv_comp s.1
              ((contDiff_distSqCurve (contDiff_ellipseCurve a b 1) 0).differentiable one_ne_zero _)
              (hτ_cd.differentiable (by norm_num) s.1)
          have hdz := hs.2
          rw [hd_comp] at hdz
          exact (mul_eq_zero.1 hdz).resolve_right (hτ_pos s.1).ne'⟩
        invFun := fun t ↦ ⟨Function.invFun τ t.1, by
          have ht_eq : τ (Function.invFun τ t.1) = t.1 := Function.invFun_eq (hτ_surj t.1)
          have ht_mem : t.1 ∈ {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
              deriv (distSqCurve (ellipseCurve a b) 0) t = 0} := hSt_def ▸ t.2
          change Function.invFun τ t.1 ∈ periodicCritSet (distSqCurve (ellipseCurve a b) 0 ∘ τ) L
          refine mem_periodicCritSet.2 ⟨⟨?_, ?_⟩, ?_⟩
          · by_contra hlt
            have h1 := hτ_mono (not_le.1 hlt)
            rw [ht_eq] at h1
            linarith [ht_mem.1.1]
          · by_contra hge
            have h1 : τ (0 + L) ≤ τ (Function.invFun τ t.1) :=
              hτ_mono.monotone (by linarith [not_lt.1 hge])
            rw [ht_eq, hτ_per 0] at h1
            linarith [ht_mem.1.2]
          · have hd_comp :
                deriv (distSqCurve (ellipseCurve a b) 0 ∘ τ) (Function.invFun τ t.1) =
                  deriv (distSqCurve (ellipseCurve a b) 0) (τ (Function.invFun τ t.1)) *
                    deriv τ (Function.invFun τ t.1) :=
              deriv_comp _
                ((contDiff_distSqCurve (contDiff_ellipseCurve a b 1) 0).differentiable
                  one_ne_zero _)
                (hτ_cd.differentiable (by norm_num) _)
            rw [hd_comp, ht_eq, ht_mem.2, zero_mul]⟩
        left_inv := fun s ↦ Subtype.ext (Function.leftInverse_invFun hτ_mono.injective s.1)
        right_inv := fun t ↦ Subtype.ext (Function.invFun_eq (hτ_surj t.1)) }
    have h2 := Nat.card_congr eqvTau
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hSt_card] at h2
    exact h1.symm.trans h2
  dsimp only [α] at hcrit_card
  obtain ⟨_, _, _, hsc_eq, _, _⟩ :=
    theorem_one_finite_critical_points hL (hα_cd.of_le (by norm_num)) hα_per hα_unit hκ_pos hev_ne
  obtain ⟨htwo, _, _⟩ :=
    corollary_normal_segments_to_curve hL (hα_cd.of_le (by norm_num)) hα_per hα_unit hκ_pos
      hcurve_ne hev_ne
  refine ⟨L, hL, ellipseCurve a b ∘ τ, hα_cd, hα_per, hα_unit, hκ_pos, hcurve_ne, hev_ne,
    ?_, ?_, hcrit_card⟩ <;> omega

end EllipseWitness

end Papers.arxiv_2209_04279
