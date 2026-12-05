module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Ivan Izmestiev, Matteo
   Raffaelli, Gudrun Szewieczek, Serge Tabachnikov, "Differential geometry of space curves:
   Forgotten chapters", arXiv:2212.09716v1, https://arxiv.org/abs/2212.09716v1, DOI:
   https://doi.org/10.1007/s00283-023-10280-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Papers.arxiv_2212_09716.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Pseudo-Evolutes and the Rectifying Developable Surface

Section 4 of D. Fuchs, I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov,
*Differential geometry of space curves: forgotten chapters* (`arXiv:2212.09716v1`,
`evolutes8.tex`, lines 470–553):

1. **Rectifying developable surface and Proposition `\label{geodesic}`**: parametrization
   `rectifyingDevelopable` along the Darboux vector $\tau T + \kappa B$, coordinate tangents,
   normal cross product, vanishing Gaussian curvature, constant tangent plane equal to the
   rectifying plane along regular rulings, and the geodesic property of $\gamma$.
2. **Equation of the pseudo-evolute (Proposition `\label{equation-pseudo}`)**: `pseudoEvolute`
   as the unique solution to the regression-edge system of `rectifyingPlaneFamily` and
   identification with the singular locus of `rectifyingDevelopable`.
3. **Escapes to infinity, cusps (Proposition `\label{infcusp}`), and tangent indicatrix**:
   non-existence of finite regression-edge points and divergence `‖pseudoEvolute γ t‖ → ∞` when
   $(\tau/\kappa)' = 0$, exact derivative formula for `pseudoEvolute` showing cusps occur iff
   $(\tau/\kappa)'' = 0$, and the geodesic curvature $\tau/\kappa$ of the spherical tangent
   indicatrix.
4. **Cone and cylinder characterizations (Corollary)**: `rectifyingRuling`,
   `IsRectifyingDevelopableConeOn`, and `IsRectifyingDevelopableCylinderOn`, proved equivalent
   on an open interval to $\tau/\kappa$ being non-constant affine ($m t + c$, $m \neq 0$, with
   unique apex `pseudoEvolute γ t`) and constant (generalized helices via Lancret's theorem),
   respectively.

## Main declarations

- `rectifyingDevelopable`, `paramTangent_rectifyingDevelopable_zero`,
  `paramTangent_rectifyingDevelopable_one`, `normalCross_rectifyingDevelopable`,
  `gaussCurvature_rectifyingDevelopable`, `curve_is_geodesic_on_rectifyingDevelopable`.
- `pseudoEvolute`, `pseudoEvolute_eq_sub_inv_deriv_ratio`,
  `isOnRegressionEdge_rectifyingPlaneFamily_iff_eq_pseudoEvolute`,
  `normalCross_rectifyingDevelopable_eq_zero_iff`.
- `not_exists_isOnRegressionEdge_rectifyingPlaneFamily_of_deriv_ratio_eq_zero`,
  `tendsto_norm_pseudoEvolute_atTop`, `hasDerivAt_pseudoEvolute`,
  `deriv_pseudoEvolute_eq_zero_iff`,
  `tangentIndicatrix_geodesicCurvature_eq_torsion_div_curvature`.
- `rectifyingRuling`, `IsRectifyingDevelopableConeOn`, `IsRectifyingDevelopableCylinderOn`,
  `eq_pseudoEvolute_of_mem_rectifyingRuling_Ioo`, `isRectifyingDevelopableConeOn_Ioo_iff`,
  `isRectifyingDevelopableCylinderOn_Ioo_iff_isGeneralizedHelixOn`,
  `isRectifyingDevelopableCylinderOn_Ioo_iff`.

## Source correspondence

- `evolutes8.tex`, Section 4 `\label{pseudo}`:
  - Proposition `\label{geodesic}` (lines 473–485): `rectifyingDevelopable`,
    `curve_is_geodesic_on_rectifyingDevelopable`, `gaussCurvature_rectifyingDevelopable`,
    `range_fderiv_rectifyingDevelopable_eq_direction`.
  - Proposition `\label{equation-pseudo}` (lines 486–507): `pseudoEvolute`,
    `isOnRegressionEdge_rectifyingPlaneFamily_iff_eq_pseudoEvolute`,
    `normalCross_rectifyingDevelopable_eq_zero_iff_eq_pseudoEvolute`.
  - Proposition `\label{infcusp}` (lines 509–542):
    `not_exists_isOnRegressionEdge_rectifyingPlaneFamily_of_deriv_ratio_eq_zero`,
    `tendsto_norm_pseudoEvolute_atTop`, `hasDerivAt_pseudoEvolute`,
    `deriv_pseudoEvolute_eq_zero_iff`.
  - Tangent indicatrix remark (line 546):
    `tangentIndicatrix_geodesicCurvature_eq_torsion_div_curvature`.
  - Cone/cylinder Corollary (lines 548–553): `rectifyingRuling`,
    `IsRectifyingDevelopableConeOn`, `IsRectifyingDevelopableCylinderOn`,
    `eq_pseudoEvolute_of_mem_rectifyingRuling_Ioo`, `isRectifyingDevelopableConeOn_Ioo_iff`,
    `isRectifyingDevelopableCylinderOn_Ioo_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Rectifying Developable Surface and Proposition `\label{geodesic}` -/

section RectifyingDevelopable

/-- The **rectifying developable surface** of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$,
parametrized by $\sigma(t, u) = \gamma(t) + u \cdot \omega_\gamma(t)$ where
$\omega_\gamma(t) = \tau_\gamma(t) T_\gamma(t) + \kappa_\gamma(t) B_\gamma(t)$ is the Darboux
vector (`darbouxVector`). -/
noncomputable def rectifyingDevelopable (γ : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  γ (p 0) + p 1 • darbouxVector γ (p 0)

/-- Definitional unfolding of `rectifyingDevelopable`. -/
lemma rectifyingDevelopable_def (γ : ℝ → ℝ³) (p : ℝ²) :
    rectifyingDevelopable γ p = γ (p 0) + p 1 • darbouxVector γ (p 0) := by rfl

/-- Along the base parameter $u = 0$, the rectifying developable traces the curve $\gamma$. -/
@[simp, grind =] lemma rectifyingDevelopable_zero (γ : ℝ → ℝ³) (t : ℝ) :
    rectifyingDevelopable γ (toLp 2 ![t, 0]) = γ t := by
  simp [rectifyingDevelopable_def]

/-- Frenet-regular $C^{n+3}$ smoothness of the Darboux vector `darbouxVector γ` at $t$. -/
theorem contDiffAt_darbouxVector {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 3) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (darbouxVector γ) t := by
  rw [funext (darbouxVector_def γ)]
  have hγ1 : ContDiffAt ℝ ((n + 2) + 1) γ t := by rwa [add_assoc]
  have hγ2 : ContDiffAt ℝ ((n + 1) + 2) γ t := by rwa [add_assoc]
  exact (contDiffAt_frenetTorsion hγ hreg hacc).smul
    ((contDiffAt_curveTangent hγ1 hreg).of_le le_self_add) |>.add
    (((contDiffAt_frenetCurvature hγ2 hreg hacc).of_le le_self_add).smul
      ((contDiffAt_curveBinormal hγ2 hreg hacc).of_le le_self_add))

/-- **Unit-speed derivative of the Darboux vector**:
$(\tau T + \kappa B)' = \tau' T + \kappa' B$ because $\tau T' + \kappa B' =
\tau \kappa N - \kappa \tau N = 0$. -/
theorem hasDerivAt_darbouxVector_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (darbouxVector γ)
      (deriv (frenetTorsion γ) t • curveTangent γ t +
        deriv (frenetCurvature γ) t • curveBinormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [funext (darbouxVector_def γ)]
  have hτ := ((contDiffAt_frenetTorsion (n := 1) hγ hreg hacc).differentiableAt
    one_ne_zero).hasDerivAt
  have hκ' := ((contDiffAt_frenetCurvature (n := 2) hγ hreg hacc).differentiableAt
    (by norm_num)).hasDerivAt
  have hT := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit
  have hB := hasDerivAt_curveBinormal_of_unitSpeed (hγ.of_le (by norm_num)) hunit hκ
  refine ((hτ.smul hT).add (hκ'.smul hB)).congr_deriv ?_
  simp only [smul_smul, smul_neg, neg_smul]
  module

/-- Wherever $\kappa_\gamma(t) > 0$, the Darboux vector `darbouxVector γ t` is nonzero. -/
theorem darbouxVector_ne_zero {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    darbouxVector γ t ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  intro h0
  have hin : ⟪darbouxVector γ t, curveBinormal γ t⟫ = frenetCurvature γ t := by
    rw [darbouxVector_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_t_b, hf.inner_b_b, mul_zero, zero_add, mul_one]
  rw [h0, inner_zero_left] at hin
  exact hκ.ne hin

private lemma hasFDerivAt_rectifyingDevelopable {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hκ : 0 < frenetCurvature γ (p 0)) :
    HasFDerivAt (rectifyingDevelopable γ)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (deriv γ (p 0) + p 1 • deriv (darbouxVector γ) (p 0)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (darbouxVector γ (p 0))) p := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hγ_has : HasDerivAt γ (deriv γ (p 0)) (p 0) :=
    (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd_has : HasDerivAt (darbouxVector γ) (deriv (darbouxVector γ) (p 0)) (p 0) :=
    ((contDiffAt_darbouxVector (n := 1) hγ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  have h1 : HasFDerivAt (fun q : ℝ² ↦ γ (q 0)) (P0.smulRight (deriv γ (p 0))) p :=
    (hγ_has.hasFDerivAt.comp p P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])
  have hd_fderiv : HasFDerivAt (fun q : ℝ² ↦ darbouxVector γ (q 0))
      (P0.smulRight (deriv (darbouxVector γ) (p 0))) p :=
    (hd_has.hasFDerivAt.comp p P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])
  have h2 : HasFDerivAt (fun q : ℝ² ↦ q 1 • darbouxVector γ (q 0))
      (p 1 • P0.smulRight (deriv (darbouxVector γ) (p 0)) +
        P1.smulRight (darbouxVector γ (p 0))) p := by
    simpa only [P1, P0, PiLp.proj_apply] using P1.hasFDerivAt.fun_smul hd_fderiv
  rw [funext (rectifyingDevelopable_def γ)]
  refine (h1.fun_add h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_add, smul_smul,
    P0, P1, PiLp.proj_apply]
  module

/-- First coordinate tangent $\partial_0 \sigma(t, u) = (1 + u \tau'(t)) T(t) + (u \kappa'(t)) B(t)$
of the rectifying developable surface. -/
theorem paramTangent_rectifyingDevelopable_zero {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hunit : ‖deriv γ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature γ (p 0)) :
    ParametricSurface.paramTangent (rectifyingDevelopable γ) p 0 =
      (1 + p 1 * deriv (frenetTorsion γ) (p 0)) • curveTangent γ (p 0) +
        (p 1 * deriv (frenetCurvature γ) (p 0)) • curveBinormal γ (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_rectifyingDevelopable hγ hκ).fderiv]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.single_apply,
    Fin.isValue, h10, ↓reduceIte, one_smul, zero_smul, add_zero]
  rw [← curveTangent_of_unitSpeed hunit,
    (hasDerivAt_darbouxVector_of_unitSpeed hγ hunit hκ).deriv]
  simp only [smul_add, smul_smul]
  module

/-- Second coordinate tangent $\partial_1 \sigma(t, u) = \omega_\gamma(t)$ (the Darboux vector)
of the rectifying developable surface. -/
theorem paramTangent_rectifyingDevelopable_one {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hκ : 0 < frenetCurvature γ (p 0)) :
    ParametricSurface.paramTangent (rectifyingDevelopable γ) p 1 = darbouxVector γ (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_rectifyingDevelopable hγ hκ).fderiv]
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.single_apply,
    Fin.isValue, h01, ↓reduceIte, zero_smul, one_smul, zero_add]

/-- Normal cross product of the rectifying developable surface:
$\partial_0 \sigma \times \partial_1 \sigma = -(\kappa + u (\kappa \tau' - \kappa' \tau)) N$. -/
theorem normalCross_rectifyingDevelopable {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hunit : ‖deriv γ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature γ (p 0)) :
    ParametricSurface.normalCross (rectifyingDevelopable γ) p =
      -(frenetCurvature γ (p 0) +
          p 1 * (frenetCurvature γ (p 0) * deriv (frenetTorsion γ) (p 0) -
            deriv (frenetCurvature γ) (p 0) * frenetTorsion γ (p 0))) •
        principalNormal γ (p 0) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [ParametricSurface.normalCross_def, ← cross3_def,
    paramTangent_rectifyingDevelopable_zero hγ hunit hκ,
    paramTangent_rectifyingDevelopable_one hγ hκ, darbouxVector_def]
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_self, hf.cross3_t_b, hf.cross3_b_t, smul_zero, smul_neg, smul_smul, zero_add, add_zero]
  rw [← neg_smul, ← add_smul]
  congr 1
  ring

/-- Along $\gamma$ ($u = 0$), the normal cross product of `rectifyingDevelopable γ` equals
$-\kappa_\gamma(t) N_\gamma(t)$. -/
theorem normalCross_rectifyingDevelopable_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    ParametricSurface.normalCross (rectifyingDevelopable γ) (toLp 2 ![t, 0]) =
      -frenetCurvature γ t • principalNormal γ t := by
  have h := normalCross_rectifyingDevelopable (p := toLp 2 ![t, 0]) (by simpa using hγ)
    (by simpa using hunit) (by simpa using hκ)
  simpa using h

/-- Along $\gamma$ ($u = 0$), the unit normal of `rectifyingDevelopable γ` is $-N_\gamma(t)$. -/
theorem unitNormal_rectifyingDevelopable_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    ParametricSurface.unitNormal (rectifyingDevelopable γ) (toLp 2 ![t, 0]) =
      -principalNormal γ t := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [ParametricSurface.unitNormal_def, normalCross_rectifyingDevelopable_zero hγ hunit hκ,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ, norm_principalNormal hacc, mul_one,
    smul_smul, mul_neg, inv_mul_cancel₀ hκ.ne', neg_one_smul]

/-- Both coordinate tangents of `rectifyingDevelopable γ` lie in the direction of
`rectifyingPlane γ (p 0)`. -/
theorem paramTangent_rectifyingDevelopable_mem_direction {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hunit : ‖deriv γ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature γ (p 0)) (i : Fin 2) :
    ParametricSurface.paramTangent (rectifyingDevelopable γ) p i ∈
      (rectifyingPlane γ (p 0)).direction := by
  rw [rectifyingPlane_def, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  fin_cases i
  · rw [Fin.zero_eta, paramTangent_rectifyingDevelopable_zero hγ hunit hκ, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_curveTangent_principalNormal,
      inner_curveBinormal_principalNormal]
    ring
  · rw [Fin.mk_one, paramTangent_rectifyingDevelopable_one hγ hκ, darbouxVector_def,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal]
    ring

/-- At every regular point of `rectifyingDevelopable γ`, the tangent plane equals the direction of
the rectifying plane `rectifyingPlane γ (p 0)` (constant along each ruling). -/
theorem range_fderiv_rectifyingDevelopable_eq_direction {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hunit : ‖deriv γ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature γ (p 0))
    (hreg_p : frenetCurvature γ (p 0) +
      p 1 * (frenetCurvature γ (p 0) * deriv (frenetTorsion γ) (p 0) -
        deriv (frenetCurvature γ) (p 0) * frenetTorsion γ (p 0)) ≠ 0) :
    (fderiv ℝ (rectifyingDevelopable γ) p).range = (rectifyingPlane γ (p 0)).direction := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  ext w
  rw [ParametricSurface.mem_range_fderiv_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨c₀, c₁, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (paramTangent_rectifyingDevelopable_mem_direction hγ hunit hκ 0))
      (Submodule.smul_mem _ _ (paramTangent_rectifyingDevelopable_mem_direction hγ hunit hκ 1))
  · rw [rectifyingPlane_def, AffineSubspace.direction_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
    let d := frenetCurvature γ (p 0) +
      p 1 * (frenetCurvature γ (p 0) * deriv (frenetTorsion γ) (p 0) -
        deriv (frenetCurvature γ) (p 0) * frenetTorsion γ (p 0))
    let a := ⟪curveTangent γ (p 0), w⟫
    let b := ⟪curveBinormal γ (p 0), w⟫
    refine ⟨(frenetCurvature γ (p 0) * a - frenetTorsion γ (p 0) * b) / d,
      (-(p 1 * deriv (frenetCurvature γ) (p 0)) * a +
        (1 + p 1 * deriv (frenetTorsion γ) (p 0)) * b) / d, ?_⟩
    rw [paramTangent_rectifyingDevelopable_zero hγ hunit hκ,
      paramTangent_rectifyingDevelopable_one hγ hκ, darbouxVector_def]
    have hexp := hf.eq_inner_smul_add w
    rw [real_inner_comm] at hw
    rw [hw, zero_smul, add_zero] at hexp
    nth_rw 1 [hexp]
    have hcoeffT :
        a = ((frenetCurvature γ (p 0) * a - frenetTorsion γ (p 0) * b) / d) *
            (1 + p 1 * deriv (frenetTorsion γ) (p 0)) +
          ((-(p 1 * deriv (frenetCurvature γ) (p 0)) * a +
            (1 + p 1 * deriv (frenetTorsion γ) (p 0)) * b) / d) * frenetTorsion γ (p 0) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hreg_p]
      dsimp only [d]; ring
    have hcoeffB :
        b = ((frenetCurvature γ (p 0) * a - frenetTorsion γ (p 0) * b) / d) *
            (p 1 * deriv (frenetCurvature γ) (p 0)) +
          ((-(p 1 * deriv (frenetCurvature γ) (p 0)) * a +
            (1 + p 1 * deriv (frenetTorsion γ) (p 0)) * b) / d) * frenetCurvature γ (p 0) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hreg_p]
      dsimp only [d]; ring
    change a • curveTangent γ (p 0) + b • curveBinormal γ (p 0) = _
    conv_lhs => rw [hcoeffT, hcoeffB]
    simp only [add_smul, smul_add, smul_smul]
    module

/-- **Developability of `rectifyingDevelopable`**: the Gaussian curvature vanishes identically at
every point $(t, u)$ above a $C^4$ unit-speed Frenet-regular point $t$. -/
theorem gaussCurvature_rectifyingDevelopable {γ : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 4 γ (p 0)) (hunit : ‖deriv γ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature γ (p 0)) :
    ParametricSurface.gaussCurvature (rectifyingDevelopable γ) p = 0 := by
  by_cases hnc : ParametricSurface.normalCross (rectifyingDevelopable γ) p = 0
  · exact ParametricSurface.gaussCurvature_of_normalCross_eq_zero hnc
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
    let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have hP0_cont : ContinuousAt P0 p := P0.continuous.continuousAt
    have hκ_cont : ContinuousAt (frenetCurvature γ) (P0 p) :=
      (contDiffAt_frenetCurvature (n := 2) hγ hreg hacc).continuousAt
    have hev : (fun q ↦ ParametricSurface.paramTangent (rectifyingDevelopable γ) q 1) =ᶠ[𝓝 p]
        fun q ↦ darbouxVector γ (q 0) := by
      filter_upwards [hP0_cont.eventually (hγ.eventually (by simp)),
        (hκ_cont.comp hP0_cont).eventually (lt_mem_nhds hκ)] with q hγq hκq
      exact paramTangent_rectifyingDevelopable_one hγq hκq
    have hd_has := hasDerivAt_darbouxVector_of_unitSpeed hγ hunit hκ
    have hd_fderiv : HasFDerivAt (fun q : ℝ² ↦ darbouxVector γ (q 0))
        (P0.smulRight (deriv (frenetTorsion γ) (p 0) • curveTangent γ (p 0) +
          deriv (frenetCurvature γ) (p 0) • curveBinormal γ (p 0))) p :=
      (hd_has.hasFDerivAt.comp p P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])
    have hfderiv : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (rectifyingDevelopable γ) q 1) p
        = P0.smulRight (deriv (frenetTorsion γ) (p 0) • curveTangent γ (p 0) +
            deriv (frenetCurvature γ) (p 0) • curveBinormal γ (p 0)) :=
      (hd_fderiv.congr_of_eventuallyEq hev).fderiv
    have h11 : ParametricSurface.paramSecondDeriv (rectifyingDevelopable γ) p 1 1 = 0 := by
      rw [ParametricSurface.paramSecondDeriv_def, hfderiv]
      simp [P0]
    have h01 : ParametricSurface.paramSecondDeriv (rectifyingDevelopable γ) p 0 1 =
        deriv (frenetTorsion γ) (p 0) • curveTangent γ (p 0) +
          deriv (frenetCurvature γ) (p 0) • curveBinormal γ (p 0) := by
      rw [ParametricSurface.paramSecondDeriv_def, hfderiv]
      simp [P0]
    have hII11 : ParametricSurface.secondFundFormMat (rectifyingDevelopable γ) p 1 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, h11, inner_zero_left]
    have hII01 : ParametricSurface.secondFundFormMat (rectifyingDevelopable γ) p 0 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, h01, ParametricSurface.unitNormal_def,
        normalCross_rectifyingDevelopable hγ hunit hκ, real_inner_smul_right,
        real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal]
      ring
    rw [ParametricSurface.gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII11, hII01]
    simp

/-- **Space curve as a geodesic on its rectifying developable**:
a $C^4$ unit-speed space curve $\gamma$ with $\kappa_\gamma(t) > 0$ is a geodesic on its
rectifying developable surface $S = \mathrm{rectifyingDevelopable}\,\gamma$:
(a) the principal normal $N_\gamma(t)$ coincides (up to orientation) with the surface unit normal
    along $\gamma$,
(b) the acceleration $\gamma''(t)$ is orthogonal to the tangent plane of $S$ along $\gamma$, and
(c) at every regular point $(t, u)$ along the ruling, both partial tangents lie in
    `(rectifyingPlane γ t).direction`, the tangent plane equals `(rectifyingPlane γ t).direction`,
    and the Gaussian curvature vanishes. -/
theorem curve_is_geodesic_on_rectifyingDevelopable {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    principalNormal γ t =
        -ParametricSurface.unitNormal (rectifyingDevelopable γ) (toLp 2 ![t, 0]) ∧
      (⟪deriv (deriv γ) t,
          ParametricSurface.paramTangent (rectifyingDevelopable γ) (toLp 2 ![t, 0]) 0⟫ = 0 ∧
        ⟪deriv (deriv γ) t,
          ParametricSurface.paramTangent (rectifyingDevelopable γ) (toLp 2 ![t, 0]) 1⟫ = 0) ∧
      ∀ u : ℝ,
        frenetCurvature γ t +
            u * (frenetCurvature γ t * deriv (frenetTorsion γ) t -
              deriv (frenetCurvature γ) t * frenetTorsion γ t) ≠ 0 →
          ParametricSurface.paramTangent (rectifyingDevelopable γ) (toLp 2 ![t, u]) 0 ∈
              (rectifyingPlane γ t).direction ∧
            ParametricSurface.paramTangent (rectifyingDevelopable γ) (toLp 2 ![t, u]) 1 ∈
              (rectifyingPlane γ t).direction ∧
            (fderiv ℝ (rectifyingDevelopable γ) (toLp 2 ![t, u])).range =
              (rectifyingPlane γ t).direction ∧
            ParametricSurface.gaussCurvature (rectifyingDevelopable γ) (toLp 2 ![t, u]) = 0 := by
  have hu0 : ‖deriv γ t‖ = 1 := hunit.self_of_nhds
  have hdd : deriv (deriv γ) t = frenetCurvature γ t • principalNormal γ t :=
    deriv_deriv_eq_of_unitSpeed (hγ.of_le (by norm_num)) hunit
  refine ⟨?_, ⟨?_, ?_⟩, fun u hreg_u ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [unitNormal_rectifyingDevelopable_zero hγ hu0 hκ, neg_neg]
  · rw [hdd, real_inner_smul_left, real_inner_comm]
    have hmem := paramTangent_rectifyingDevelopable_mem_direction (p := toLp 2 ![t, 0])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ) 0
    rw [rectifyingPlane_def, AffineSubspace.direction_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simpa [mul_zero] using congrArg (frenetCurvature γ t * ·) hmem
  · rw [hdd, real_inner_smul_left, real_inner_comm]
    have hmem := paramTangent_rectifyingDevelopable_mem_direction (p := toLp 2 ![t, 0])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ) 1
    rw [rectifyingPlane_def, AffineSubspace.direction_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simpa [mul_zero] using congrArg (frenetCurvature γ t * ·) hmem
  · simpa using paramTangent_rectifyingDevelopable_mem_direction (p := toLp 2 ![t, u])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ) 0
  · simpa using paramTangent_rectifyingDevelopable_mem_direction (p := toLp 2 ![t, u])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ) 1
  · simpa using range_fderiv_rectifyingDevelopable_eq_direction (p := toLp 2 ![t, u])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ) (by simpa using hreg_u)
  · exact gaussCurvature_rectifyingDevelopable (p := toLp 2 ![t, u])
      (by simpa using hγ) (by simpa using hu0) (by simpa using hκ)

end RectifyingDevelopable

/-! ### Section 2: Equation of the Pseudo-Evolute (Proposition `\label{equation-pseudo}`) -/

section PseudoEvoluteEquation

/-- The **pseudo-evolute** $\varepsilon_\gamma(t) = \gamma(t) +
\frac{\kappa_\gamma(t)}{\kappa'_\gamma(t) \tau_\gamma(t) - \kappa_\gamma(t) \tau'_\gamma(t)}
\omega_\gamma(t)$ of a unit-speed space curve $\gamma$, the regression edge of the rectifying
plane family. -/
noncomputable def pseudoEvolute (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t +
    (frenetCurvature γ t /
      (deriv (frenetCurvature γ) t * frenetTorsion γ t -
        frenetCurvature γ t * deriv (frenetTorsion γ) t)) • darbouxVector γ t

/-- Definitional unfolding of `pseudoEvolute`. -/
lemma pseudoEvolute_def (γ : ℝ → ℝ³) (t : ℝ) :
    pseudoEvolute γ t =
      γ t +
        (frenetCurvature γ t /
          (deriv (frenetCurvature γ) t * frenetTorsion γ t -
            frenetCurvature γ t * deriv (frenetTorsion γ) t)) • darbouxVector γ t := by rfl

/-- Derivative of the torsion-to-curvature ratio $\tau / \kappa$ at a $C^4$ Frenet-regular point. -/
theorem hasDerivAt_frenetTorsion_div_frenetCurvature {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (fun s ↦ frenetTorsion γ s / frenetCurvature γ s)
      ((deriv (frenetTorsion γ) t * frenetCurvature γ t -
        frenetTorsion γ t * deriv (frenetCurvature γ) t) / frenetCurvature γ t ^ 2) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hτ := ((contDiffAt_frenetTorsion (n := 1) hγ hreg hacc).differentiableAt
    one_ne_zero).hasDerivAt
  have hκ' := ((contDiffAt_frenetCurvature (n := 2) hγ hreg hacc).differentiableAt
    (by norm_num)).hasDerivAt
  exact hτ.div hκ' hκ.ne'

/-- Quotient-rule formula for `deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t`. -/
theorem deriv_frenetTorsion_div_frenetCurvature {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t =
      (deriv (frenetTorsion γ) t * frenetCurvature γ t -
        frenetTorsion γ t * deriv (frenetCurvature γ) t) / frenetCurvature γ t ^ 2 :=
  (hasDerivAt_frenetTorsion_div_frenetCurvature hγ hκ).deriv

/-- Vanishing of $(\tau/\kappa)'$ is equivalent to vanishing of $\kappa' \tau - \kappa \tau'$. -/
theorem deriv_frenetTorsion_div_frenetCurvature_eq_zero_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t = 0 ↔
      deriv (frenetCurvature γ) t * frenetTorsion γ t -
        frenetCurvature γ t * deriv (frenetTorsion γ) t = 0 := by
  rw [deriv_frenetTorsion_div_frenetCurvature hγ hκ, div_eq_zero_iff]
  have hsq : frenetCurvature γ t ^ 2 ≠ 0 := pow_ne_zero 2 hκ.ne'
  simp only [hsq, or_false]
  constructor <;> intro h <;> linarith

/-- Equivalent ratio-derivative form of the pseudo-evolute:
$\varepsilon_\gamma(t) = \gamma(t) - (\kappa_\gamma(t) (\tau_\gamma / \kappa_\gamma)'(t))^{-1}
\omega_\gamma(t)$. -/
theorem pseudoEvolute_eq_sub_inv_deriv_ratio {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    pseudoEvolute γ t =
      γ t - (frenetCurvature γ t *
        deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t)⁻¹ • darbouxVector γ t := by
  rw [pseudoEvolute_def, deriv_frenetTorsion_div_frenetCurvature hγ hκ]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  have hκ0 : frenetCurvature γ t ≠ 0 := hκ.ne'
  by_cases hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t = 0
  · have hnum : deriv (frenetTorsion γ) t * frenetCurvature γ t -
        frenetTorsion γ t * deriv (frenetCurvature γ) t = 0 := by linarith
    simp [hΔ, hnum]
  · have hneg : deriv (frenetTorsion γ) t * frenetCurvature γ t -
        frenetTorsion γ t * deriv (frenetCurvature γ) t =
        -(deriv (frenetCurvature γ) t * frenetTorsion γ t -
          frenetCurvature γ t * deriv (frenetTorsion γ) t) := by ring
    rw [hneg]
    field_simp [hκ0, hΔ]

/-- **Equation of the pseudo-evolute**: for a $C^4$ unit-speed space curve $\gamma$ with
$\kappa_\gamma(t) > 0$ and $\kappa'_\gamma(t) \tau_\gamma(t) - \kappa_\gamma(t) \tau'_\gamma(t)
\neq 0$, a point $P \in \mathbb{R}^3$ lies on the regression edge of the rectifying plane family
at $t$ if and only if $P = \mathrm{pseudoEvolute}\,\gamma\,t$. -/
theorem isOnRegressionEdge_rectifyingPlaneFamily_iff_eq_pseudoEvolute {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t ≠ 0) :
    IsOnRegressionEdge (rectifyingPlaneFamily γ) P t ↔ P = pseudoEvolute γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hu0 : ‖deriv γ t‖ = 1 := hunit.self_of_nhds
  have hd1 := (hasDerivAt_rectifyingPlaneFamily_of_unitSpeed P
    (hγ.of_le (by norm_num)) hu0 hκ).deriv
  have hd2 := (hasDerivAt_deriv_rectifyingPlaneFamily_of_unitSpeed P hγ hunit hκ).deriv
  rw [isOnRegressionEdge_iff, rectifyingPlaneFamily_def, hd1, hd2]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hP ↦ ?_⟩
  · have hka : frenetCurvature γ t * ⟪curveTangent γ t, P - γ t⟫ =
        frenetTorsion γ t * ⟪curveBinormal γ t, P - γ t⟫ := by linarith
    have h2' : deriv (frenetCurvature γ) t * ⟪curveTangent γ t, P - γ t⟫ -
        deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫ = frenetCurvature γ t := by
      rw [h0, mul_zero, sub_zero] at h2; linarith
    have hmul : (deriv (frenetCurvature γ) t * frenetTorsion γ t -
        frenetCurvature γ t * deriv (frenetTorsion γ) t) * ⟪curveBinormal γ t, P - γ t⟫ =
        frenetCurvature γ t ^ 2 :=
      calc
        (deriv (frenetCurvature γ) t * frenetTorsion γ t -
            frenetCurvature γ t * deriv (frenetTorsion γ) t) * ⟪curveBinormal γ t, P - γ t⟫
          = deriv (frenetCurvature γ) t * (frenetTorsion γ t * ⟪curveBinormal γ t, P - γ t⟫) -
            frenetCurvature γ t * (deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by
            ring
        _ = deriv (frenetCurvature γ) t * (frenetCurvature γ t * ⟪curveTangent γ t, P - γ t⟫) -
            frenetCurvature γ t * (deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by
            rw [← hka]
        _ = frenetCurvature γ t *
              (deriv (frenetCurvature γ) t * ⟪curveTangent γ t, P - γ t⟫ -
                deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by ring
        _ = frenetCurvature γ t ^ 2 := by rw [h2', sq]
    let Δ := deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t
    have hB : ⟪curveBinormal γ t, P - γ t⟫ = frenetCurvature γ t ^ 2 / Δ :=
      eq_div_of_mul_eq hΔ (by rw [mul_comm]; exact hmul)
    have hT : ⟪curveTangent γ t, P - γ t⟫ = frenetCurvature γ t * frenetTorsion γ t / Δ := by
      apply mul_left_cancel₀ hκ.ne'
      rw [hka, hB]; field_simp [hΔ]
    have hexp := hf.eq_inner_smul_add (P - γ t)
    rw [hT, h0, hB, zero_smul, add_zero] at hexp
    have hdiff : P - γ t = (frenetCurvature γ t / Δ) • darbouxVector γ t := by
      rw [hexp, darbouxVector_def, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [pseudoEvolute_def]
    exact eq_add_of_sub_eq' (by rw [sub_eq_add_neg]; exact hdiff)
  · subst hP
    rw [pseudoEvolute_def, add_sub_cancel_left, darbouxVector_def, smul_add, smul_smul, smul_smul]
    simp only [inner_add_right, real_inner_smul_right, hf.inner_n_t, hf.inner_n_b, hf.inner_t_t,
      hf.inner_t_b, hf.inner_b_t, hf.inner_b_b, mul_zero, mul_one, add_zero, zero_add]
    refine ⟨trivial, ?_, ?_⟩
    · field_simp [hΔ]; ring
    · field_simp [hΔ]; ring

/-- Singular locus of `rectifyingDevelopable γ`: `normalCross` vanishes at $(t, u)$ iff
$u = \kappa / (\kappa' \tau - \kappa \tau')$. -/
theorem normalCross_rectifyingDevelopable_eq_zero_iff {γ : ℝ → ℝ³} {t u : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t)
    (hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t ≠ 0) :
    ParametricSurface.normalCross (rectifyingDevelopable γ) (toLp 2 ![t, u]) = 0 ↔
      u = frenetCurvature γ t /
        (deriv (frenetCurvature γ) t * frenetTorsion γ t -
          frenetCurvature γ t * deriv (frenetTorsion γ) t) := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN0 : principalNormal γ t ≠ 0 := by
    intro h0; have := norm_principalNormal hacc; rw [h0, norm_zero] at this; norm_num at this
  have hnc := normalCross_rectifyingDevelopable (p := toLp 2 ![t, u]) (by simpa using hγ)
    (by simpa using hunit) (by simpa using hκ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hnc
  rw [hnc, smul_eq_zero, neg_eq_zero]
  simp only [hN0, or_false]
  constructor
  · intro h
    have hmul : u * (deriv (frenetCurvature γ) t * frenetTorsion γ t -
        frenetCurvature γ t * deriv (frenetTorsion γ) t) = frenetCurvature γ t := by linarith
    exact eq_div_of_mul_eq hΔ hmul
  · intro hu
    rw [hu]; field_simp [hΔ]; ring

/-- The singular locus of `rectifyingDevelopable γ` coincides identically with `pseudoEvolute γ`. -/
theorem normalCross_rectifyingDevelopable_eq_zero_iff_eq_pseudoEvolute {γ : ℝ → ℝ³} {t u : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t)
    (hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t ≠ 0) :
    ParametricSurface.normalCross (rectifyingDevelopable γ) (toLp 2 ![t, u]) = 0 ↔
      rectifyingDevelopable γ (toLp 2 ![t, u]) = pseudoEvolute γ t := by
  rw [normalCross_rectifyingDevelopable_eq_zero_iff hγ hunit hκ hΔ, rectifyingDevelopable_def,
    pseudoEvolute_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_right_inj]
  exact (smul_left_injective ℝ (darbouxVector_ne_zero hκ)).eq_iff.symm

end PseudoEvoluteEquation

/-! ### Section 3: Escapes to Infinity, Cusps (Proposition `\label{infcusp}`), and Indicatrix -/

section EscapesCuspsAndTangentIndicatrix

/-- **No finite regression-edge point when $(\tau/\kappa)' = 0$**: for a $C^4$ unit-speed
curve $\gamma$ with $\kappa_\gamma(t) > 0$, if $(\tau_\gamma / \kappa_\gamma)'(t) = 0$ then no
point $P \in \mathbb{R}^3$ lies on the regression edge of `rectifyingPlaneFamily γ` at $t$. -/
theorem not_exists_isOnRegressionEdge_rectifyingPlaneFamily_of_deriv_ratio_eq_zero
    {γ : ℝ → ℝ³} {t : ℝ} (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (h0 : deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t = 0) :
    ¬ ∃ P : ℝ³, IsOnRegressionEdge (rectifyingPlaneFamily γ) P t := by
  have hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t = 0 :=
    (deriv_frenetTorsion_div_frenetCurvature_eq_zero_iff hγ hκ).mp h0
  rintro ⟨P, hP⟩
  have hu0 : ‖deriv γ t‖ = 1 := hunit.self_of_nhds
  have hd1 := (hasDerivAt_rectifyingPlaneFamily_of_unitSpeed P
    (hγ.of_le (by norm_num)) hu0 hκ).deriv
  have hd2 := (hasDerivAt_deriv_rectifyingPlaneFamily_of_unitSpeed P hγ hunit hκ).deriv
  rw [isOnRegressionEdge_iff, rectifyingPlaneFamily_def, hd1, hd2] at hP
  rcases hP with ⟨he0, he1, he2⟩
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at he1 he2
  rw [he0, mul_zero, sub_zero] at he2
  have hka : frenetCurvature γ t * ⟪curveTangent γ t, P - γ t⟫ =
      frenetTorsion γ t * ⟪curveBinormal γ t, P - γ t⟫ := by linarith
  have h2' : deriv (frenetCurvature γ) t * ⟪curveTangent γ t, P - γ t⟫ -
      deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫ = frenetCurvature γ t := by linarith
  have hmul : (deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t) * ⟪curveBinormal γ t, P - γ t⟫ =
      frenetCurvature γ t ^ 2 :=
    calc
      (deriv (frenetCurvature γ) t * frenetTorsion γ t -
          frenetCurvature γ t * deriv (frenetTorsion γ) t) * ⟪curveBinormal γ t, P - γ t⟫
        = deriv (frenetCurvature γ) t * (frenetTorsion γ t * ⟪curveBinormal γ t, P - γ t⟫) -
          frenetCurvature γ t * (deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by
          ring
      _ = deriv (frenetCurvature γ) t * (frenetCurvature γ t * ⟪curveTangent γ t, P - γ t⟫) -
          frenetCurvature γ t * (deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by
          rw [← hka]
      _ = frenetCurvature γ t *
            (deriv (frenetCurvature γ) t * ⟪curveTangent γ t, P - γ t⟫ -
              deriv (frenetTorsion γ) t * ⟪curveBinormal γ t, P - γ t⟫) := by ring
      _ = frenetCurvature γ t ^ 2 := by rw [h2', sq]
  rw [hΔ, zero_mul] at hmul
  nlinarith

/-- **Escape to infinity of the pseudo-evolute**: if $(\tau/\kappa)'(t_0) = 0$
and $(\tau/\kappa)'(t) \neq 0$ for $t \neq t_0$ near $t_0$, then `‖pseudoEvolute γ t‖ → ∞` as
$t \to t_0$ ($t \neq t_0$). -/
theorem tendsto_norm_pseudoEvolute_atTop {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t₀) (hκ : 0 < frenetCurvature γ t₀)
    (h0 : deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t₀ = 0)
    (hne : ∀ᶠ t in 𝓝[≠] t₀, deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t ≠ 0) :
    Tendsto (fun t ↦ ‖pseudoEvolute γ t‖) (𝓝[≠] t₀) atTop := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  let q : ℝ → ℝ := fun s ↦ frenetTorsion γ s / frenetCurvature γ s
  have hκ_c2 : ContDiffAt ℝ 2 (frenetCurvature γ) t₀ :=
    contDiffAt_frenetCurvature (n := 2) hγ hreg hacc
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t₀ :=
    contDiffAt_frenetTorsion (n := 1) hγ hreg hacc
  have hq_c1 : ContDiffAt ℝ 1 q t₀ := hτ_c1.div (hκ_c2.of_le (by norm_num)) hκ.ne'
  have hq'_cont : ContinuousAt (deriv q) t₀ :=
    (hq_c1.derivWithin (m := 0) (by norm_num)).continuousAt
  have hd_cont : ContinuousAt (darbouxVector γ) t₀ :=
    (contDiffAt_darbouxVector (n := 1) hγ hreg hacc).continuousAt
  have hγ_cont : ContinuousAt γ t₀ := hγ.continuousAt
  have hκ_cont : ContinuousAt (frenetCurvature γ) t₀ := hκ_c2.continuousAt
  have hden_tendsto : Tendsto (fun t ↦ |frenetCurvature γ t * deriv q t|) (𝓝[≠] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t ↦ |frenetCurvature γ t * deriv q t|) t₀ :=
        (hκ_cont.mul hq'_cont).abs
      have hv : |frenetCurvature γ t₀ * deriv q t₀| = 0 := by simp [q, h0]
      rw [← hv]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (hκ_cont.eventually (lt_mem_nhds hκ)), hne] with t hκt hnt
      exact abs_pos.mpr (mul_ne_zero hκt.ne' hnt)
  have hinv : Tendsto (fun t ↦ |frenetCurvature γ t * deriv q t|⁻¹) (𝓝[≠] t₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_tendsto
  have hprod : Tendsto (fun t ↦ |frenetCurvature γ t * deriv q t|⁻¹ * ‖darbouxVector γ t‖)
      (𝓝[≠] t₀) atTop :=
    hinv.atTop_mul_pos (norm_pos_iff.mpr (darbouxVector_ne_zero hκ))
      (hd_cont.norm.tendsto.mono_left nhdsWithin_le_nhds)
  have hsub : Tendsto
      (fun t ↦ |frenetCurvature γ t * deriv q t|⁻¹ * ‖darbouxVector γ t‖ - ‖γ t‖)
      (𝓝[≠] t₀) atTop := by
    have hle : ∀ᶠ t in 𝓝[≠] t₀,
        |frenetCurvature γ t * deriv q t|⁻¹ * ‖darbouxVector γ t‖ - (‖γ t₀‖ + 1) ≤
          |frenetCurvature γ t * deriv q t|⁻¹ * ‖darbouxVector γ t‖ - ‖γ t‖ := by
      filter_upwards [nhdsWithin_le_nhds
        (hγ_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖γ t₀‖)))] with t ht
      linarith
    exact tendsto_atTop_mono' _ hle (hprod.atTop_add (tendsto_const_nhds (x := -(‖γ t₀‖ + 1))))
  refine tendsto_atTop_mono' _ ?_ hsub
  filter_upwards [nhdsWithin_le_nhds (hγ.eventually (by simp)),
    nhdsWithin_le_nhds (hκ_cont.eventually (lt_mem_nhds hκ))] with t hγt hκt
  rw [pseudoEvolute_eq_sub_inv_deriv_ratio hγt hκt]
  have htri := norm_sub_norm_le ((frenetCurvature γ t * deriv q t)⁻¹ • darbouxVector γ t) (γ t)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_inv] at htri
  exact htri

/-- **Derivative of the pseudo-evolute**:
for a $C^5$ unit-speed space curve $\gamma$ with $\kappa > 0$ and
$\Delta = \kappa' \tau - \kappa \tau' \neq 0$,
$\varepsilon'(t) = \frac{\kappa(t)^3}{\Delta(t)^2} \left(\frac{\tau}{\kappa}\right)''(t)
\omega_\gamma(t)$. -/
theorem hasDerivAt_pseudoEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t)
    (hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t ≠ 0) :
    HasDerivAt (pseudoEvolute γ)
      ((frenetCurvature γ t ^ 3 /
          (deriv (frenetCurvature γ) t * frenetTorsion γ t -
            frenetCurvature γ t * deriv (frenetTorsion γ) t) ^ 2 *
          deriv (deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s)) t) •
        darbouxVector γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  let q : ℝ → ℝ := fun s ↦ frenetTorsion γ s / frenetCurvature γ s
  have hκ_c3 : ContDiffAt ℝ 3 (frenetCurvature γ) t :=
    contDiffAt_frenetCurvature (n := 3) hγ hreg hacc
  have hτ_c2 : ContDiffAt ℝ 2 (frenetTorsion γ) t :=
    contDiffAt_frenetTorsion (n := 2) hγ hreg hacc
  have hq_c2 : ContDiffAt ℝ 2 q t := hτ_c2.div (hκ_c3.of_le (by norm_num)) hκ.ne'
  have hq'_has : HasDerivAt (deriv q) (deriv (deriv q) t) t :=
    ((hq_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hκ_has : HasDerivAt (frenetCurvature γ) (deriv (frenetCurvature γ) t) t :=
    (hκ_c3.differentiableAt (by norm_num)).hasDerivAt
  have hγ4 : ContDiffAt ℝ 4 γ t := hγ.of_le (by norm_num)
  have hγ_has : HasDerivAt γ (curveTangent γ t) t := by
    rw [curveTangent_of_unitSpeed hunit]
    exact (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd_has := hasDerivAt_darbouxVector_of_unitSpeed hγ4 hunit hκ
  let Δ := deriv (frenetCurvature γ) t * frenetTorsion γ t -
    frenetCurvature γ t * deriv (frenetTorsion γ) t
  have hq'_val : deriv q t = -Δ / frenetCurvature γ t ^ 2 := by
    rw [deriv_frenetTorsion_div_frenetCurvature hγ4 hκ]; dsimp only [Δ]; ring
  have hq'_ne : deriv q t ≠ 0 := by
    rw [ne_eq, deriv_frenetTorsion_div_frenetCurvature_eq_zero_iff hγ4 hκ]; exact hΔ
  have hmul_ne : frenetCurvature γ t * deriv q t ≠ 0 := mul_ne_zero hκ.ne' hq'_ne
  have hev : pseudoEvolute γ =ᶠ[𝓝 t]
      fun s ↦ γ s - (frenetCurvature γ s * deriv q s)⁻¹ • darbouxVector γ s := by
    filter_upwards [hγ.eventually (by simp),
      hκ_c3.continuousAt.eventually (lt_mem_nhds hκ)] with s hγs hκs
    exact pseudoEvolute_eq_sub_inv_deriv_ratio (hγs.of_le (by norm_num)) hκs
  have hinv_has : HasDerivAt (fun s ↦ (frenetCurvature γ s * deriv q s)⁻¹)
      (-((deriv (frenetCurvature γ) t * deriv q t +
          frenetCurvature γ t * deriv (deriv q) t) /
        (frenetCurvature γ t * deriv q t) ^ 2)) t :=
    ((hκ_has.fun_mul hq'_has).fun_inv hmul_ne).congr_deriv (by ring)
  refine ((hγ_has.sub (hinv_has.smul hd_has)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [darbouxVector_def]
  simp only [smul_add, smul_smul]
  have hκ0 : frenetCurvature γ t ≠ 0 := hκ.ne'
  have halgT : ∀ (k τ k' τ' q'' D : ℝ), k ≠ 0 → D ≠ 0 → D = k' * τ - k * τ' →
      1 - (-((k' * (-D / k ^ 2) + k * q'') / (k * (-D / k ^ 2)) ^ 2) * τ +
        (k * (-D / k ^ 2))⁻¹ * τ') = k ^ 3 / D ^ 2 * q'' * τ := by
    intro k τ k' τ' q'' D hk hD hdef; field_simp [hk, hD]; rw [hdef]; ring
  have halgB : ∀ (k τ k' τ' q'' D : ℝ), k ≠ 0 → D ≠ 0 → D = k' * τ - k * τ' →
      -(-((k' * (-D / k ^ 2) + k * q'') / (k * (-D / k ^ 2)) ^ 2) * k +
        (k * (-D / k ^ 2))⁻¹ * k') = k ^ 3 / D ^ 2 * q'' * k := by
    intro k τ k' τ' q'' D hk hD hdef; field_simp [hk, hD]; rw [hdef]; ring
  have hT := hq'_val ▸ halgT (frenetCurvature γ t) (frenetTorsion γ t)
    (deriv (frenetCurvature γ) t) (deriv (frenetTorsion γ) t) (deriv (deriv q) t) Δ hκ0 hΔ rfl
  have hB := hq'_val ▸ halgB (frenetCurvature γ t) (frenetTorsion γ t)
    (deriv (frenetCurvature γ) t) (deriv (frenetTorsion γ) t) (deriv (deriv q) t) Δ hκ0 hΔ rfl
  change _ = (frenetCurvature γ t ^ 3 / Δ ^ 2 * deriv (deriv q) t * frenetTorsion γ t) •
      curveTangent γ t +
    (frenetCurvature γ t ^ 3 / Δ ^ 2 * deriv (deriv q) t * frenetCurvature γ t) •
      curveBinormal γ t
  rw [← hT, ← hB]
  simp only [sub_smul, add_smul, neg_smul, one_smul]
  module

/-- **Cusps of the pseudo-evolute**: at a generic $C^5$
unit-speed point ($\kappa > 0$, $\kappa' \tau - \kappa \tau' \neq 0$), the velocity of
`pseudoEvolute γ` vanishes if and only if $(\tau_\gamma / \kappa_\gamma)''(t) = 0$. -/
theorem deriv_pseudoEvolute_eq_zero_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t)
    (hΔ : deriv (frenetCurvature γ) t * frenetTorsion γ t -
      frenetCurvature γ t * deriv (frenetTorsion γ) t ≠ 0) :
    deriv (pseudoEvolute γ) t = 0 ↔
      deriv (deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s)) t = 0 := by
  rw [(hasDerivAt_pseudoEvolute hγ hunit hκ hΔ).deriv, smul_eq_zero]
  have hfac : frenetCurvature γ t ^ 3 /
      (deriv (frenetCurvature γ) t * frenetTorsion γ t -
        frenetCurvature γ t * deriv (frenetTorsion γ) t) ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 hκ.ne') (pow_ne_zero 2 hΔ)
  simp [darbouxVector_ne_zero hκ, hfac]

/-- **Geodesic curvature of the spherical tangent indicatrix**:
for a $C^3$ unit-speed space curve $\gamma$ with $\kappa_\gamma(t) > 0$, the geodesic curvature
$[T, T', T''] / \|T'\|^3$ of the tangent indicatrix $T_\gamma : \mathbb{R} \to S^2$ equals
$\tau_\gamma(t) / \kappa_\gamma(t)$. -/
theorem tangentIndicatrix_geodesicCurvature_eq_torsion_div_curvature {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    tripleProduct3 (curveTangent γ t) (deriv (curveTangent γ) t)
        (deriv (deriv (curveTangent γ)) t) / ‖deriv (curveTangent γ) t‖ ^ 3 =
      frenetTorsion γ t / frenetCurvature γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hu0 : ‖deriv γ t‖ = 1 := hunit.self_of_nhds
  have hd1 : deriv (curveTangent γ) t = frenetCurvature γ t • principalNormal γ t :=
    (hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hu0).deriv
  have hev : deriv (curveTangent γ) =ᶠ[𝓝 t]
      fun s ↦ frenetCurvature γ s • principalNormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit] with s hγs hus
    exact (hasDerivAt_curveTangent_of_unitSpeed (hγs.of_le (by norm_num)) hus).deriv
  have hκ_has : HasDerivAt (frenetCurvature γ) (deriv (frenetCurvature γ) t) t :=
    ((contDiffAt_frenetCurvature (n := 1) hγ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ hu0 hκ
  have hd2 : deriv (deriv (curveTangent γ)) t =
      frenetCurvature γ t •
          (-frenetCurvature γ t • curveTangent γ t + frenetTorsion γ t • curveBinormal γ t) +
        deriv (frenetCurvature γ) t • principalNormal γ t :=
    ((hκ_has.smul hN_has).congr_of_eventuallyEq hev).deriv
  rw [hd1, hd2]
  simp only [smul_add, smul_smul, tripleProduct3_add_right, tripleProduct3_smul_mid,
    tripleProduct3_smul_right, tripleProduct3_self_right, tripleProduct3_self_outer,
    hf.tripleProduct3_eq_one, mul_zero, add_zero, zero_add, mul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos hκ, hf.norm_n]
  field_simp [hκ.ne']

end EscapesCuspsAndTangentIndicatrix

/-! ### Section 4: Cone and Cylinder Characterizations of the Rectifying Developable -/

section ConeAndCylinder

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

/-- The **rectifying ruling line** through $\gamma(t)$ spanned by the Darboux vector
`darbouxVector γ t`. -/
noncomputable def rectifyingRuling (γ : ℝ → ℝ³) (t : ℝ) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (γ t) (Submodule.span ℝ {darbouxVector γ t})

/-- Definitional unfolding of `rectifyingRuling`. -/
lemma rectifyingRuling_def (γ : ℝ → ℝ³) (t : ℝ) :
    rectifyingRuling γ t = AffineSubspace.mk' (γ t) (Submodule.span ℝ {darbouxVector γ t}) := by
  rfl

/-- Membership characterization for `rectifyingRuling γ t`. -/
@[simp, grind =] theorem mem_rectifyingRuling_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ rectifyingRuling γ t ↔ ∃ u : ℝ, P = γ t + u • darbouxVector γ t := by
  rw [rectifyingRuling_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, eq_add_of_sub_eq' (by rw [sub_eq_add_neg]; exact hu.symm)⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [hu, add_sub_cancel_left]⟩⟩

/-- The rectifying developable of $\gamma$ is a **cone** on $s \subseteq \mathbb{R}$ if all ruling
lines `rectifyingRuling γ t` ($t \in s$) pass through a common apex $P_0 \in \mathbb{R}^3$. -/
def IsRectifyingDevelopableConeOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ P₀ : ℝ³, ∀ t ∈ s, P₀ ∈ rectifyingRuling γ t

/-- Definitional unfolding of `IsRectifyingDevelopableConeOn`. -/
lemma isRectifyingDevelopableConeOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsRectifyingDevelopableConeOn γ s = (∃ P₀ : ℝ³, ∀ t ∈ s, P₀ ∈ rectifyingRuling γ t) := by rfl

/-- Logical characterization of `IsRectifyingDevelopableConeOn`. -/
@[simp, grind =] lemma isRectifyingDevelopableConeOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsRectifyingDevelopableConeOn γ s ↔ ∃ P₀ : ℝ³, ∀ t ∈ s, P₀ ∈ rectifyingRuling γ t := by rfl

/-- The rectifying developable of $\gamma$ is a **cylinder** on $s \subseteq \mathbb{R}$ if all
ruling directions `darbouxVector γ t` ($t \in s$) are parallel to a fixed nonzero vector $v$. -/
def IsRectifyingDevelopableCylinderOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ v : ℝ³, v ≠ 0 ∧ ∀ t ∈ s, ∃ c : ℝ, darbouxVector γ t = c • v

/-- Definitional unfolding of `IsRectifyingDevelopableCylinderOn`. -/
lemma isRectifyingDevelopableCylinderOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsRectifyingDevelopableCylinderOn γ s =
      (∃ v : ℝ³, v ≠ 0 ∧ ∀ t ∈ s, ∃ c : ℝ, darbouxVector γ t = c • v) := by rfl

/-- Logical characterization of `IsRectifyingDevelopableCylinderOn`. -/
@[simp, grind =] lemma isRectifyingDevelopableCylinderOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsRectifyingDevelopableCylinderOn γ s ↔
      ∃ v : ℝ³, v ≠ 0 ∧ ∀ t ∈ s, ∃ c : ℝ, darbouxVector γ t = c • v := by rfl

private lemma cone_apex_coordinates {γ : ℝ → ℝ³} {P₀ : ℝ³} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hP₀ : ∀ t ∈ Ioo a b, P₀ ∈ rectifyingRuling γ t) :
    ⟪P₀ - γ t₀, curveBinormal γ t₀⟫ ≠ 0 ∧
      ∀ t ∈ Ioo a b,
        ⟪P₀ - γ t, curveBinormal γ t⟫ = ⟪P₀ - γ t₀, curveBinormal γ t₀⟫ ∧
        frenetTorsion γ t / frenetCurvature γ t =
          (-(⟪P₀ - γ t₀, curveBinormal γ t₀⟫)⁻¹) * t +
            (⟪P₀ - γ t₀, curveTangent γ t₀⟫ + t₀) / ⟪P₀ - γ t₀, curveBinormal γ t₀⟫ := by
  let f : ℝ → ℝ := fun s ↦ ⟪P₀ - γ s, curveBinormal γ s⟫
  let g : ℝ → ℝ := fun s ↦ ⟪P₀ - γ s, curveTangent γ s⟫
  have hcoord : ∀ s ∈ Ioo a b,
      ⟪P₀ - γ s, principalNormal γ s⟫ = 0 ∧
        frenetCurvature γ s * g s = frenetTorsion γ s * f s := fun s hs ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hf := isRightHandedFrame3_frenetFrame hreg hacc
    obtain ⟨u, hu⟩ := mem_rectifyingRuling_iff.mp (hP₀ s hs)
    have hdiff : P₀ - γ s = (u * frenetTorsion γ s) • curveTangent γ s +
        (u * frenetCurvature γ s) • curveBinormal γ s := by
      rw [hu, add_sub_cancel_left, darbouxVector_def, smul_add, smul_smul, smul_smul]
    refine ⟨?_, ?_⟩
    · rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hf.inner_t_n, hf.inner_b_n]; ring
    · dsimp only [f, g]
      rw [hdiff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hf.inner_t_t, hf.inner_b_t, hf.inner_t_b,
        hf.inner_b_b]; ring
  have hf_has : ∀ s ∈ Ioo a b, HasDerivAt f 0 s := fun s hs ↦ by
    have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hdγ : HasDerivAt (fun r ↦ P₀ - γ r) (-curveTangent γ s) s := by
      rw [curveTangent_of_unitSpeed (hunit s hs)]
      exact ((hγs.differentiableAt (by norm_num)).hasDerivAt).const_sub P₀
    have hB := hasDerivAt_curveBinormal_of_unitSpeed hγs (hunit s hs) (hκ s hs)
    refine (hdγ.inner ℝ hB).congr_deriv ?_
    rw [inner_neg_left, inner_curveTangent_curveBinormal, neg_zero, real_inner_smul_right,
      (hcoord s hs).1, mul_zero, add_zero]
  have hg_has : ∀ s ∈ Ioo a b, HasDerivAt g (-1) s := fun s hs ↦ by
    have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hdγ : HasDerivAt (fun r ↦ P₀ - γ r) (-curveTangent γ s) s := by
      rw [curveTangent_of_unitSpeed (hunit s hs)]
      exact ((hγs.differentiableAt (by norm_num)).hasDerivAt).const_sub P₀
    have hT := hasDerivAt_curveTangent_of_unitSpeed (hγs.of_le (by norm_num)) (hunit s hs)
    refine (hdγ.inner ℝ hT).congr_deriv ?_
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_curveTangent hreg, one_pow,
      real_inner_smul_right, (hcoord s hs).1, mul_zero, zero_add]
  have hf_const : ∀ t ∈ Ioo a b, f t = f t₀ := fun t ht ↦
    apply_eq_of_hasDerivAt_zero_Ioo hf_has ht ht₀
  have hg_lin : ∀ t ∈ Ioo a b, g t = -t + (g t₀ + t₀) := fun t ht ↦ by
    have hlin : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ g r + r) 0 s := fun s hs ↦ by
      simpa using (hg_has s hs).fun_add (hasDerivAt_id s)
    have heq := apply_eq_of_hasDerivAt_zero_Ioo hlin ht ht₀
    linarith
  have hf0 : f t₀ ≠ 0 := by
    intro h0
    have hg0 : g =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs
      have hrel := (hcoord s hs).2
      rw [hf_const s hs, h0, mul_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (hκ s hs).ne'
    have hcontra := (hg_has t₀ ht₀).unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hg0)
    norm_num at hcontra
  refine ⟨hf0, fun t ht ↦ ⟨hf_const t ht, ?_⟩⟩
  have hrel := (hcoord t ht).2
  rw [hf_const t ht, hg_lin t ht] at hrel
  dsimp only [f, g] at hrel hf0
  have hκt : frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
  field_simp [hκt, hf0]
  linarith

/-- **Unique apex of a conical rectifying developable**: if a $C^4$ unit-speed curve $\gamma$
with $\kappa > 0$ on $(a, b)$ has all rectifying rulings passing through $P_0$, then
$P_0 = \mathrm{pseudoEvolute}\,\gamma\,t$ for every $t \in (a, b)$. -/
theorem eq_pseudoEvolute_of_mem_rectifyingRuling_Ioo {γ : ℝ → ℝ³} {P₀ : ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hP₀ : ∀ t ∈ Ioo a b, P₀ ∈ rectifyingRuling γ t) :
    ∀ t ∈ Ioo a b, P₀ = pseudoEvolute γ t := fun t ht ↦ by
  have hγ3 : ContDiffOn ℝ 3 γ (Ioo a b) := hγ.of_le (by norm_num)
  obtain ⟨hf0, hlin⟩ := cone_apex_coordinates ht hγ3 hunit hκ hP₀
  have hq_ev : (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) =ᶠ[𝓝 t]
      fun s ↦ (-(⟪P₀ - γ t, curveBinormal γ t⟫)⁻¹) * s +
        (⟪P₀ - γ t, curveTangent γ t⟫ + t) / ⟪P₀ - γ t, curveBinormal γ t⟫ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hlin s hs).2
  have hdq : deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t =
      -(⟪P₀ - γ t, curveBinormal γ t⟫)⁻¹ := by
    have haff : HasDerivAt
        (fun s ↦ (-(⟪P₀ - γ t, curveBinormal γ t⟫)⁻¹) * s +
          (⟪P₀ - γ t, curveTangent γ t⟫ + t) / ⟪P₀ - γ t, curveBinormal γ t⟫)
        (-(⟪P₀ - γ t, curveBinormal γ t⟫)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(⟪P₀ - γ t, curveBinormal γ t⟫)⁻¹)).add_const
        ((⟪P₀ - γ t, curveTangent γ t⟫ + t) / ⟪P₀ - γ t, curveBinormal γ t⟫)
    exact (haff.congr_of_eventuallyEq hq_ev).deriv
  rw [pseudoEvolute_eq_sub_inv_deriv_ratio (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)) (hκ t ht), hdq]
  obtain ⟨u, hu⟩ := mem_rectifyingRuling_iff.mp (hP₀ t ht)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hu_val : ⟪P₀ - γ t, curveBinormal γ t⟫ = u * frenetCurvature γ t := by
    rw [hu, add_sub_cancel_left, darbouxVector_def, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b]; ring
  rw [hu_val, hu, sub_eq_add_neg, ← neg_smul]
  congr 2
  have hκ0 : frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
  have hu0 : u ≠ 0 := fun h0 ↦ hf0 (by rw [hu_val, h0, zero_mul])
  field_simp [hκ0, hu0]

/-- **Cone characterization of the rectifying developable**: on a nonempty open interval
$(a, b)$ for a $C^3$ unit-speed space curve $\gamma$ with $\kappa_\gamma > 0$, the rectifying
developable is a cone if and only if $\tau_\gamma / \kappa_\gamma$ is a non-constant affine
function $t \mapsto m t + c$ ($m \neq 0$) on $(a, b)$. -/
theorem isRectifyingDevelopableConeOn_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsRectifyingDevelopableConeOn γ (Ioo a b) ↔
      ∃ m c : ℝ, m ≠ 0 ∧ ∀ t ∈ Ioo a b, frenetTorsion γ t / frenetCurvature γ t = m * t + c := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨P₀, hP₀⟩ ↦ ?_, fun ⟨m, c, hm, haff⟩ ↦ ?_⟩
  · obtain ⟨hf0, hlin⟩ := cone_apex_coordinates ht₀ hγ hunit hκ hP₀
    exact ⟨-(⟪P₀ - γ t₀, curveBinormal γ t₀⟫)⁻¹,
      (⟪P₀ - γ t₀, curveTangent γ t₀⟫ + t₀) / ⟪P₀ - γ t₀, curveBinormal γ t₀⟫,
      neg_ne_zero.mpr (inv_ne_zero hf0), fun t ht ↦ (hlin t ht).2⟩
  · let P : ℝ → ℝ³ := fun s ↦ γ s - m⁻¹ • ((m * s + c) • curveTangent γ s + curveBinormal γ s)
    have hP_has : ∀ s ∈ Ioo a b, HasDerivAt P 0 s := fun s hs ↦ by
      have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hdγ : HasDerivAt γ (curveTangent γ s) s := by
        rw [curveTangent_of_unitSpeed (hunit s hs)]
        exact (hγs.differentiableAt (by norm_num)).hasDerivAt
      have hT := hasDerivAt_curveTangent_of_unitSpeed (hγs.of_le (by norm_num)) (hunit s hs)
      have hB := hasDerivAt_curveBinormal_of_unitSpeed hγs (hunit s hs) (hκ s hs)
      have hlin : HasDerivAt (fun r ↦ m * r + c) m s := by
        simpa using ((hasDerivAt_id s).const_mul m).add_const c
      have hτ : frenetTorsion γ s = (m * s + c) * frenetCurvature γ s :=
        (div_eq_iff (hκ s hs).ne').mp (haff s hs)
      refine (hdγ.sub (((hlin.smul hT).add hB).const_smul m⁻¹)).congr_deriv ?_
      rw [hτ]
      simp only [smul_add, smul_smul, smul_neg, neg_smul, inv_mul_cancel₀ hm, one_smul]
      module
    refine ⟨P t₀, fun t ht ↦ mem_rectifyingRuling_iff.mpr ?_⟩
    refine ⟨-(m * frenetCurvature γ t)⁻¹, ?_⟩
    rw [← apply_eq_of_hasDerivAt_zero_Ioo hP_has ht ht₀]
    dsimp only [P]
    have hτ : frenetTorsion γ t = (m * t + c) * frenetCurvature γ t :=
      (div_eq_iff (hκ t ht).ne').mp (haff t ht)
    rw [darbouxVector_def, hτ, sub_eq_add_neg, ← neg_smul]
    congr 1
    simp only [smul_add, smul_smul]
    have hκ0 : frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
    congr 1
    · congr 1; field_simp [hm, hκ0]
    · congr 1; field_simp [hm, hκ0]

/-- **Cylinder ↔ Generalized Helix**: on a nonempty open interval $(a, b)$ for a $C^3$ space curve
$\gamma$ with $\kappa_\gamma > 0$, the rectifying developable is a cylinder if and only if
$\gamma$ is a generalized helix (`IsGeneralizedHelixOn`). -/
theorem isRectifyingDevelopableCylinderOn_Ioo_iff_isGeneralizedHelixOn {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsRectifyingDevelopableCylinderOn γ (Ioo a b) ↔ IsGeneralizedHelixOn γ (Ioo a b) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨v, hv, hpar⟩ ↦ ?_, fun hhel ↦ ?_⟩
  · let u : ℝ³ := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hNu : ∀ s ∈ Ioo a b, ⟪principalNormal γ s, u⟫ = 0 := fun s hs ↦ by
      obtain ⟨c, hc⟩ := hpar s hs
      have hc0 : c ≠ 0 := fun h0 ↦ darbouxVector_ne_zero (hκ s hs) (by rw [hc, h0, zero_smul])
      have hdn : ⟪principalNormal γ s, darbouxVector γ s⟫ = 0 := by
        rw [darbouxVector_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_principalNormal_curveTangent, inner_principalNormal_curveBinormal]; ring
      rw [hc, real_inner_smul_right] at hdn
      have hnv : ⟪principalNormal γ s, v⟫ = 0 := (mul_eq_zero.mp hdn).resolve_left hc0
      dsimp only [u]; rw [real_inner_smul_right, hnv, mul_zero]
    have hTu_has : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ ⟪curveTangent γ r, u⟫) 0 s := fun s hs ↦ by
      obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hT := hasDerivAt_curveTangent
        ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num)) hreg
      simpa [real_inner_smul_left, hNu s hs] using hT.inner ℝ (hasDerivAt_const s u)
    exact isGeneralizedHelixOn_iff.mpr ⟨u, hu1, ⟪curveTangent γ t₀, u⟫, fun t ht ↦
      apply_eq_of_hasDerivAt_zero_Ioo hTu_has ht ht₀⟩
  · obtain ⟨r, hr⟩ := (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const hab hγ hκ).mp hhel
    let w : ℝ → ℝ³ := fun s ↦ r • curveTangent γ s + curveBinormal γ s
    have hw_has : ∀ s ∈ Ioo a b, HasDerivAt w 0 s := fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hT := hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hreg
      have hB := hasDerivAt_curveBinormal hγs hreg hacc
      have hτ : frenetTorsion γ s = r * frenetCurvature γ s :=
        (div_eq_iff (hκ s hs).ne').mp (hr s hs)
      refine ((hT.const_smul r).add hB).congr_deriv ?_
      rw [hτ]; simp only [smul_smul, neg_smul]; module
    have hw0 : w t₀ ≠ 0 := by
      intro h0
      obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
      have hf₀ := isRightHandedFrame3_frenetFrame hreg₀ hacc₀
      have hin : ⟪w t₀, curveBinormal γ t₀⟫ = 1 := by
        dsimp only [w]
        rw [inner_add_left, real_inner_smul_left, hf₀.inner_t_b, hf₀.inner_b_b]; ring
      rw [h0, inner_zero_left] at hin
      norm_num at hin
    refine ⟨w t₀, hw0, fun t ht ↦ ⟨frenetCurvature γ t, ?_⟩⟩
    rw [← apply_eq_of_hasDerivAt_zero_Ioo hw_has ht ht₀]
    dsimp only [w]
    have hτ : frenetTorsion γ t = r * frenetCurvature γ t :=
      (div_eq_iff (hκ t ht).ne').mp (hr t ht)
    rw [darbouxVector_def, hτ, smul_add, smul_smul, mul_comm]

/-- **Cylinder characterization of the rectifying developable**: on a nonempty open interval
$(a, b)$ for a $C^3$ space curve $\gamma$ with $\kappa_\gamma > 0$, the rectifying developable is
a cylinder if and only if $\tau_\gamma / \kappa_\gamma$ is constant on $(a, b)$. -/
theorem isRectifyingDevelopableCylinderOn_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsRectifyingDevelopableCylinderOn γ (Ioo a b) ↔
      ∃ c : ℝ, ∀ t ∈ Ioo a b, frenetTorsion γ t / frenetCurvature γ t = c :=
  (isRectifyingDevelopableCylinderOn_Ioo_iff_isGeneralizedHelixOn hab hγ hκ).trans
    (isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const hab hγ hκ)

/-- The rectifying developable of any circular helix with $r > 0$ is a cylinder on any nonempty
open interval. -/
theorem isRectifyingDevelopableCylinderOn_circularHelix {r : ℝ} (hr : 0 < r) (h : ℝ)
    {a b : ℝ} (hab : a < b) :
    IsRectifyingDevelopableCylinderOn (circularHelix r h) (Ioo a b) :=
  (isRectifyingDevelopableCylinderOn_Ioo_iff_isGeneralizedHelixOn hab
    (contDiff_circularHelix r h).contDiffOn
    (fun t _ ↦ by rw [frenetCurvature_circularHelix hr]; positivity)).mpr
    (isGeneralizedHelixOn_circularHelix r h (Ioo a b))

end ConeAndCylinder

end Papers.arxiv_2212_09716
