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

public import Papers.arxiv_2212_09716.InvoluteMonodromy
public import Papers.arxiv_2212_09716.PseudoEvolute

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.Compact

/-!
# Pseudo-Involutes, the Tangent Developable, and Closed Equidistant Families

Formalization of `\paragraph{Pseudo-involutes}` in Section 4 of D. Fuchs, I. Izmestiev,
M. Raffaelli, G. Szewieczek, and S. Tabachnikov, *Differential geometry of space curves:
forgotten chapters* (`arXiv:2212.09716v1`, `evolutes8.tex`,
lines 591–597):

1. **Tangent developable surface of a space curve $\eta$**: parametrization
   `tangentDevelopable`, coordinate tangents, normal cross product `-(u * κ_η) • B_η` vanishing
   precisely on $\eta$ ($u = 0$), constant tangent plane equal to `osculatingPlane η t` along
   regular rulings ($u \neq 0$), and vanishing Gaussian curvature.
2. **Two-parameter family of geodesics as pseudo-involutes with non-perpendicular cusps**:
   geodesic family `tangentDevelopableGeodesic` obtained from straight lines in the planar
   development `planarDevelopment η`, velocity formula, cusps precisely on $\eta$, geodesic
   property ($N_\gamma = \pm B_\eta$, rectifying plane equal to `osculatingPlane η t`),
   identification of the pseudo-evolute with $\eta$, one-sided limiting cuspidal tangents,
   non-perpendicularity at cusps, and an explicit witness on `circularHelix (3 / 5) (4 / 5)`.
3. **One-parameter family of smooth closed equidistant pseudo-involutes**:
   `equidistantPseudoInvolute` on `rectifyingDevelopable γ` at constant perpendicular offset $c$
   along $B_\gamma$, velocity $(1 + c (\tau/\kappa)') T_\gamma$, geodesic and shared-pseudo-evolute
   invariance, and existence of an open interval $(-\varepsilon, \varepsilon)$ of regular closed
   geodesic pseudo-involutes around any smooth $L$-periodic unit-speed curve with $\kappa > 0$.

## Main declarations

- `tangentDevelopable`, `paramTangent_tangentDevelopable_zero`,
  `paramTangent_tangentDevelopable_one`, `normalCross_tangentDevelopable`,
  `normalCross_tangentDevelopable_eq_zero_iff`, `range_fderiv_tangentDevelopable_eq_direction`,
  `gaussCurvature_tangentDevelopable`.
- `tangentDevelopableGeodesicParam`, `tangentDevelopableGeodesic`,
  `hasDerivAt_tangentDevelopableGeodesic`, `deriv_tangentDevelopableGeodesic_eq_zero_iff`,
  `principalNormal_tangentDevelopableGeodesic`, `rectifyingPlane_tangentDevelopableGeodesic`,
  `isOnRegressionEdge_rectifyingPlaneFamily_tangentDevelopableGeodesic_iff`,
  `inner_cuspDirection_curveTangent_ne_zero`,
  `tendsto_curveTangent_tangentDevelopableGeodesic_at_cusp`,
  `circularHelix_tangentDevelopableGeodesic_nonperpendicular_cusp`.
- `equidistantPseudoInvolute`, `equidistantPseudoInvolute_eq_rectifyingDevelopable`,
  `inner_equidistantPseudoInvolute_sub_curveBinormal`, `hasDerivAt_equidistantPseudoInvolute`,
  `principalNormal_equidistantPseudoInvolute_of_pos`, `rectifyingPlane_equidistantPseudoInvolute`,
  `isOnRegressionEdge_rectifyingPlaneFamily_equidistantPseudoInvolute_iff`,
  `exists_pos_closed_equidistantPseudoInvolute_family`.

## Source correspondence

- `evolutes8.tex`, Section 4 `\paragraph{Pseudo-involutes}`
  (lines 591–597):
  - Tangent developable with regression edge $\eta$ (line 592): `tangentDevelopable`,
    `normalCross_tangentDevelopable_eq_zero_iff`, `gaussCurvature_tangentDevelopable`,
    `range_fderiv_tangentDevelopable_eq_direction`.
  - Two-parameter geodesic family of pseudo-involutes (line 592): `tangentDevelopableGeodesic`,
    `principalNormal_tangentDevelopableGeodesic`, `rectifyingPlane_tangentDevelopableGeodesic`,
    `isOnRegressionEdge_rectifyingPlaneFamily_tangentDevelopableGeodesic_iff`.
  - Cusps on $\eta$ and non-perpendicular cuspidal approach (line 594):
    `deriv_tangentDevelopableGeodesic_eq_zero_iff`, `inner_cuspDirection_curveTangent_ne_zero`,
    `tendsto_curveTangent_tangentDevelopableGeodesic_at_cusp`,
    `circularHelix_tangentDevelopableGeodesic_nonperpendicular_cusp`.
  - One-parameter family of smooth closed equidistant pseudo-involutes (line 596):
    `equidistantPseudoInvolute`, `equidistantPseudoInvolute_eq_rectifyingDevelopable`,
    `hasDerivAt_equidistantPseudoInvolute`, `principalNormal_equidistantPseudoInvolute_of_pos`,
    `rectifyingPlane_equidistantPseudoInvolute`,
    `isOnRegressionEdge_rectifyingPlaneFamily_equidistantPseudoInvolute_iff`,
    `exists_pos_closed_equidistantPseudoInvolute_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09716

open EuclideanGeometry Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Real RealInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Auxiliary Lemmas -/

private lemma inv_norm_smul_unit {a : ℝ} {v : ℝ³} (ha : a ≠ 0) (hv : ‖v‖ = 1) :
    ‖a • v‖⁻¹ • (a • v) = (if 0 < a then (1 : ℝ) else -1) • v := by
  rw [norm_smul, Real.norm_eq_abs, hv, mul_one, smul_smul]
  congr 1
  split_ifs with hp
  · rw [abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  · have hn : a < 0 := lt_of_le_of_ne (not_lt.mp hp) ha
    rw [abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne]

private lemma eventually_sign_ite {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (hf0 : f t ≠ 0) :
    ∀ᶠ s in 𝓝 t, (if 0 < f s then (1 : ℝ) else -1) = (if 0 < f t then (1 : ℝ) else -1) := by
  by_cases hp : 0 < f t
  · exact (hf.eventually (lt_mem_nhds hp)).mono fun s hs ↦ by simp [hp, hs]
  · have hn : f t < 0 := lt_of_le_of_ne (not_lt.mp hp) hf0
    exact (hf.eventually (gt_mem_nhds hn)).mono fun s hs ↦ by simp [hp, not_lt.mpr hs.le]

private lemma curveNormalAccel_of_deriv_eq_smul {γ v : ℝ → ℝ³} {lam : ℝ → ℝ} {lam' t : ℝ} {v' : ℝ³}
    (hderiv : deriv γ =ᶠ[𝓝 t] fun s ↦ lam s • v s)
    (hlam : HasDerivAt lam lam' t) (hlam0 : lam t ≠ 0)
    (hv : HasDerivAt v v' t) (hv1 : ‖v t‖ = 1) (horth : ⟪v', v t⟫ = 0) :
    curveNormalAccel γ t = lam t • v' := by
  have hd1 : deriv γ t = lam t • v t := hderiv.self_of_nhds
  have hd2 : deriv (deriv γ) t = lam' • v t + lam t • v' := by
    rw [((hlam.smul hv).congr_of_eventuallyEq hderiv).deriv, add_comm]
  have hnorm_sq : ‖deriv γ t‖ ^ 2 = lam t ^ 2 := by
    rw [hd1, norm_smul, Real.norm_eq_abs, hv1, mul_one, sq_abs]
  have hinner : ⟪deriv (deriv γ) t, deriv γ t⟫ = lam' * lam t := by
    rw [hd1, hd2, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1, horth]; ring
  rw [curveNormalAccel_def, hnorm_sq, hinner, hd2, hd1, smul_smul, smul_smul]
  rw [show (lam t ^ 2)⁻¹ * (lam' * lam t) * lam t = lam' by field_simp [hlam0]]
  abel

private lemma isOnRegressionEdge_congr_const_mul {F G : ℝ³ → ℝ → ℝ} {P : ℝ³} {t σ : ℝ}
    (hσ : σ ≠ 0) (hev : F P =ᶠ[𝓝 t] fun s ↦ σ * G P s) :
    IsOnRegressionEdge F P t ↔ IsOnRegressionEdge G P t := by
  have h0 : F P t = σ * G P t := hev.self_of_nhds
  have hd1_ev : deriv (F P) =ᶠ[𝓝 t] fun s ↦ σ * deriv (G P) s :=
    hev.eventually_nhds.mono fun s hs ↦ by
      rw [Filter.EventuallyEq.deriv_eq hs, deriv_const_mul_field]
  have h1 : deriv (F P) t = σ * deriv (G P) t := hd1_ev.self_of_nhds
  have h2 : deriv (deriv (F P)) t = σ * deriv (deriv (G P)) t := by
    rw [hd1_ev.deriv_eq, deriv_const_mul_field]
  simp only [isOnRegressionEdge_iff, h0, h1, h2, mul_eq_zero, hσ, false_or]

/-! ### Section 1: Tangent Developable of a Space Curve -/

section TangentDevelopable

/-- The **tangent developable surface** of a space curve $\eta : \mathbb{R} \to \mathbb{R}^3$,
parametrized by $\sigma(t, u) = \eta(t) + u \cdot T_\eta(t)$ along its unit tangent lines. -/
noncomputable def tangentDevelopable (η : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  η (p 0) + p 1 • curveTangent η (p 0)

/-- Definitional unfolding of `tangentDevelopable`. -/
lemma tangentDevelopable_def (η : ℝ → ℝ³) (p : ℝ²) :
    tangentDevelopable η p = η (p 0) + p 1 • curveTangent η (p 0) := by rfl

/-- Along $u = 0$, the tangent developable traces the base curve $\eta$. -/
@[simp, grind =] lemma tangentDevelopable_zero (η : ℝ → ℝ³) (t : ℝ) :
    tangentDevelopable η (toLp 2 ![t, 0]) = η t := by simp [tangentDevelopable_def]

private lemma hasFDerivAt_tangentDevelopable {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hreg : deriv η (p 0) ≠ 0) :
    HasFDerivAt (tangentDevelopable η)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (deriv η (p 0) + p 1 • deriv (curveTangent η) (p 0)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (curveTangent η (p 0))) p := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : HasFDerivAt (fun q : ℝ² ↦ η (q 0)) (P0.smulRight (deriv η (p 0))) p :=
    (((hη.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])
  have hT : HasFDerivAt (fun q : ℝ² ↦ curveTangent η (q 0))
      (P0.smulRight (deriv (curveTangent η) (p 0))) p :=
    (((hasDerivAt_curveTangent hη hreg).differentiableAt.hasDerivAt).hasFDerivAt.comp p
      P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0])
  have h2 : HasFDerivAt (fun q : ℝ² ↦ q 1 • curveTangent η (q 0))
      (p 1 • P0.smulRight (deriv (curveTangent η) (p 0)) + P1.smulRight (curveTangent η (p 0))) p :=
    by simpa only [P1, P0, PiLp.proj_apply] using P1.hasFDerivAt.fun_smul hT
  rw [funext (tangentDevelopable_def η)]
  refine (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_add, smul_smul,
    P0, P1, PiLp.proj_apply]
  module

/-- First coordinate tangent $\partial_0 \sigma(t, u) = T_\eta(t) + (u \kappa_\eta(t)) N_\eta(t)$
of `tangentDevelopable η`. -/
theorem paramTangent_tangentDevelopable_zero {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hunit : ‖deriv η (p 0)‖ = 1) :
    ParametricSurface.paramTangent (tangentDevelopable η) p 0 =
      curveTangent η (p 0) + (p 1 * frenetCurvature η (p 0)) • principalNormal η (p 0) := by
  have hreg : deriv η (p 0) ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_tangentDevelopable hη hreg).fderiv]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.single_apply,
    Fin.isValue, h10, ↓reduceIte, one_smul, zero_smul, add_zero]
  rw [← curveTangent_of_unitSpeed hunit, (hasDerivAt_curveTangent_of_unitSpeed hη hunit).deriv,
    smul_smul]

/-- Second coordinate tangent $\partial_1 \sigma(t, u) = T_\eta(t)$ of `tangentDevelopable η`. -/
theorem paramTangent_tangentDevelopable_one {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hreg : deriv η (p 0) ≠ 0) :
    ParametricSurface.paramTangent (tangentDevelopable η) p 1 = curveTangent η (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_tangentDevelopable hη hreg).fderiv]
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.single_apply,
    Fin.isValue, h01, ↓reduceIte, zero_smul, one_smul, zero_add]

/-- Normal cross product of `tangentDevelopable η`:
$\partial_0 \sigma \times \partial_1 \sigma = -(u \kappa_\eta) B_\eta$. -/
theorem normalCross_tangentDevelopable {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hunit : ‖deriv η (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature η (p 0)) :
    ParametricSurface.normalCross (tangentDevelopable η) p =
      -(p 1 * frenetCurvature η (p 0)) • curveBinormal η (p 0) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [ParametricSurface.normalCross_def, ← cross3_def,
    paramTangent_tangentDevelopable_zero hη hunit,
    paramTangent_tangentDevelopable_one hη hreg, cross3_add_left, cross3_self, zero_add,
    cross3_smul_left, hf.cross3_n_t, smul_neg, neg_smul]

/-- Singular locus of `tangentDevelopable η`: `normalCross` vanishes at $(t, u)$ iff $u = 0$,
showing that $\eta$ is the regression edge of its tangent developable. -/
theorem normalCross_tangentDevelopable_eq_zero_iff {η : ℝ → ℝ³} {t u : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) (hκ : 0 < frenetCurvature η t) :
    ParametricSurface.normalCross (tangentDevelopable η) (toLp 2 ![t, u]) = 0 ↔ u = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hB0 : curveBinormal η t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  have hnc := normalCross_tangentDevelopable (p := toLp 2 ![t, u]) (by simpa using hη)
    (by simpa using hunit) (by simpa using hκ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hnc
  rw [hnc, smul_eq_zero, neg_eq_zero, mul_eq_zero]; simp [hB0, hκ.ne']

/-- The singular locus of `tangentDevelopable η` coincides identically with the curve $\eta$. -/
theorem normalCross_tangentDevelopable_eq_zero_iff_eq {η : ℝ → ℝ³} {t u : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) (hκ : 0 < frenetCurvature η t) :
    ParametricSurface.normalCross (tangentDevelopable η) (toLp 2 ![t, u]) = 0 ↔
      tangentDevelopable η (toLp 2 ![t, u]) = η t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hT0 : curveTangent η t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero)
  rw [normalCross_tangentDevelopable_eq_zero_iff hη hunit hκ, tangentDevelopable_def]; simp [hT0]

/-- Both coordinate tangents of `tangentDevelopable η` lie in `(osculatingPlane η (p 0)).direction`.
-/
theorem paramTangent_tangentDevelopable_mem_direction {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hunit : ‖deriv η (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature η (p 0)) (i : Fin 2) :
    ParametricSurface.paramTangent (tangentDevelopable η) p i ∈
      (osculatingPlane η (p 0)).direction := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  rw [osculatingPlane_def, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  fin_cases i
  · rw [Fin.zero_eta, paramTangent_tangentDevelopable_zero hη hunit, inner_add_left,
      real_inner_smul_left, inner_curveTangent_curveBinormal, inner_principalNormal_curveBinormal]
    ring
  · rw [Fin.mk_one, paramTangent_tangentDevelopable_one hη hreg, inner_curveTangent_curveBinormal]

/-- Along every regular point ($u \neq 0$) of `tangentDevelopable η`, the tangent plane equals
`(osculatingPlane η (p 0)).direction`. -/
theorem range_fderiv_tangentDevelopable_eq_direction {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hunit : ‖deriv η (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature η (p 0)) (hu : p 1 ≠ 0) :
    (fderiv ℝ (tangentDevelopable η) p).range = (osculatingPlane η (p 0)).direction := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  ext w; rw [ParametricSurface.mem_range_fderiv_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨c₀, c₁, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (paramTangent_tangentDevelopable_mem_direction hη hunit hκ 0))
      (Submodule.smul_mem _ _ (paramTangent_tangentDevelopable_mem_direction hη hunit hκ 1))
  · rw [osculatingPlane_def, AffineSubspace.direction_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
    let a := ⟪curveTangent η (p 0), w⟫; let b := ⟪principalNormal η (p 0), w⟫
    let d := p 1 * frenetCurvature η (p 0)
    have hd : d ≠ 0 := mul_ne_zero hu hκ.ne'
    refine ⟨b / d, a - b / d, ?_⟩
    rw [paramTangent_tangentDevelopable_zero hη hunit,
      paramTangent_tangentDevelopable_one hη hreg]
    have hexp := hf.eq_inner_smul_add w
    rw [real_inner_comm] at hw; rw [hw, zero_smul, add_zero] at hexp
    change w = (b / d) • (curveTangent η (p 0) + d • principalNormal η (p 0)) +
      (a - b / d) • curveTangent η (p 0)
    rw [smul_add, smul_smul, div_mul_cancel₀ b hd]; nth_rw 1 [hexp]
    change a • curveTangent η (p 0) + b • principalNormal η (p 0) = _
    rw [sub_smul]; module

/-- **Developability of `tangentDevelopable`**: the Gaussian curvature vanishes identically at every
point $(t, u)$ above a $C^2$ unit-speed Frenet-regular point $t$. -/
theorem gaussCurvature_tangentDevelopable {η : ℝ → ℝ³} {p : ℝ²}
    (hη : ContDiffAt ℝ 2 η (p 0)) (hunit : ‖deriv η (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature η (p 0)) :
    ParametricSurface.gaussCurvature (tangentDevelopable η) p = 0 := by
  by_cases hnc : ParametricSurface.normalCross (tangentDevelopable η) p = 0
  · exact ParametricSurface.gaussCurvature_of_normalCross_eq_zero hnc
  · obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
    let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have hP0_cont : ContinuousAt P0 p := P0.continuous.continuousAt
    have hd_cont : ContinuousAt (deriv η) (P0 p) :=
      (hη.derivWithin (m := 1) (by norm_num)).continuousAt
    have hev : (fun q ↦ ParametricSurface.paramTangent (tangentDevelopable η) q 1) =ᶠ[𝓝 p]
        fun q ↦ curveTangent η (q 0) := by
      filter_upwards [hP0_cont.eventually (hη.eventually (by simp)),
        (hd_cont.comp hP0_cont).eventually_ne hreg] with q hηq hregq
      exact paramTangent_tangentDevelopable_one hηq hregq
    have hfderiv : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (tangentDevelopable η) q 1) p =
        P0.smulRight (frenetCurvature η (p 0) • principalNormal η (p 0)) :=
      (((hasDerivAt_curveTangent_of_unitSpeed hη hunit).hasFDerivAt.comp p
        P0.hasFDerivAt).congr_fderiv (by ext v; simp [P0]) |>.congr_of_eventuallyEq hev).fderiv
    have hII11 : ParametricSurface.secondFundFormMat (tangentDevelopable η) p 1 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def,
        hfderiv]; simp [P0]
    have hII01 : ParametricSurface.secondFundFormMat (tangentDevelopable η) p 0 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def,
        hfderiv]
      simp only [ContinuousLinearMap.smulRight_apply, P0, PiLp.proj_apply, PiLp.single_apply,
        ↓reduceIte, one_smul, ParametricSurface.unitNormal_def,
        normalCross_tangentDevelopable hη hunit hκ, real_inner_smul_left, real_inner_smul_right,
        inner_principalNormal_curveBinormal]
      ring
    rw [ParametricSurface.gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII11, hII01]; simp

end TangentDevelopable

/-! ### Section 2: Two-Parameter Geodesic Family of Pseudo-Involutes -/

section GeodesicPseudoInvolutes

/-- Ruling parameter $u(t) = (c - \langle \eta_H(t), R_\alpha e_1 \rangle) / \sin(\theta(t) -
\alpha)$ realizing the straight line $\langle p, R_\alpha e_1 \rangle = c$ of the planar
development on `tangentDevelopable η`. -/
noncomputable def tangentDevelopableGeodesicParam (η : ℝ → ℝ³) (c α t : ℝ) : ℝ :=
  (c - ⟪planarDevelopment η t, planarRot α (EuclideanSpace.single 1 1)⟫) /
    Real.sin (cumulativeCurvature η t - α)

/-- Definitional unfolding of `tangentDevelopableGeodesicParam`. -/
lemma tangentDevelopableGeodesicParam_def (η : ℝ → ℝ³) (c α t : ℝ) :
    tangentDevelopableGeodesicParam η c α t =
      (c - ⟪planarDevelopment η t, planarRot α (EuclideanSpace.single 1 1)⟫) /
        Real.sin (cumulativeCurvature η t - α) := by rfl

/-- Two-parameter family of geodesics on `tangentDevelopable η` indexed by $(c, \alpha) \in
\mathbb{R}^2$, forming pseudo-involutes of $\eta$. -/
noncomputable def tangentDevelopableGeodesic (η : ℝ → ℝ³) (c α t : ℝ) : ℝ³ :=
  tangentDevelopable η (toLp 2 ![t, tangentDevelopableGeodesicParam η c α t])

/-- Definitional unfolding of `tangentDevelopableGeodesic`. -/
lemma tangentDevelopableGeodesic_def (η : ℝ → ℝ³) (c α t : ℝ) :
    tangentDevelopableGeodesic η c α t =
      tangentDevelopable η (toLp 2 ![t, tangentDevelopableGeodesicParam η c α t]) := by rfl

/-- Explicit tangent-line expansion of `tangentDevelopableGeodesic`. -/
lemma tangentDevelopableGeodesic_eq_add (η : ℝ → ℝ³) (c α t : ℝ) :
    tangentDevelopableGeodesic η c α t =
      η t + tangentDevelopableGeodesicParam η c α t • curveTangent η t := by
  simp [tangentDevelopableGeodesic_def, tangentDevelopable_def]

/-- At a regular point of $\eta$, `tangentDevelopableGeodesic η c α` meets $\eta(t)$ if and only if
its ruling parameter vanishes. -/
theorem tangentDevelopableGeodesic_eq_iff {η : ℝ → ℝ³} {c α t : ℝ} (hreg : deriv η t ≠ 0) :
    tangentDevelopableGeodesic η c α t = η t ↔ tangentDevelopableGeodesicParam η c α t = 0 := by
  have hT0 : curveTangent η t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero)
  rw [tangentDevelopableGeodesic_eq_add]; simp [hT0]

private lemma inner_planarRot_single_zero_single_one (θ α : ℝ) :
    ⟪planarRot θ (EuclideanSpace.single (0 : Fin 2) 1),
      planarRot α (EuclideanSpace.single (1 : Fin 2) 1)⟫ = Real.sin (θ - α) := by
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, planarRot_apply_zero, planarRot_apply_one,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, h01, h10, Real.sin_sub]
  ring

/-- Derivative of the ruling parameter $u(t)$:
$u'(t) = -1 - u(t) \kappa_\eta(t) \cos(\theta(t) - \alpha) / \sin(\theta(t) - \alpha)$. -/
theorem hasDerivAt_tangentDevelopableGeodesicParam {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 2 η) (hunit : ∀ s, ‖deriv η s‖ = 1)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0) :
    HasDerivAt (tangentDevelopableGeodesicParam η c α)
      (-1 - tangentDevelopableGeodesicParam η c α t * frenetCurvature η t *
        Real.cos (cumulativeCurvature η t - α) / Real.sin (cumulativeCurvature η t - α)) t := by
  rw [funext (tangentDevelopableGeodesicParam_def η c α)]
  let e1α : ℝ² := planarRot α (EuclideanSpace.single 1 1)
  have hnum : HasDerivAt (fun s ↦ c - ⟪planarDevelopment η s, e1α⟫)
      (-Real.sin (cumulativeCurvature η t - α)) t := by
    refine (((hasDerivAt_planarDevelopment hη hunit t).inner ℝ
      (hasDerivAt_const t e1α)).const_sub c).congr_deriv ?_
    simp [e1α, inner_planarRot_single_zero_single_one]
  have hψ : HasDerivAt (fun s ↦ cumulativeCurvature η s - α) (frenetCurvature η t) t :=
    (hasDerivAt_cumulativeCurvature hη hunit t).sub_const α
  refine (hnum.div hψ.sin hsin).congr_deriv ?_
  dsimp only; field_simp [hsin]; ring

/-- **Velocity formula for `tangentDevelopableGeodesic`**:
$\gamma'(t) = (u(t) \kappa_\eta(t) / \sin \psi(t)) \cdot (-\cos \psi(t) T_\eta(t) +
\sin \psi(t) N_\eta(t))$, where $\psi(t) = \theta(t) - \alpha$. -/
theorem hasDerivAt_tangentDevelopableGeodesic {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 2 η) (hunit : ∀ s, ‖deriv η s‖ = 1)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0) :
    HasDerivAt (tangentDevelopableGeodesic η c α)
      ((tangentDevelopableGeodesicParam η c α t * frenetCurvature η t /
          Real.sin (cumulativeCurvature η t - α)) •
        (-Real.cos (cumulativeCurvature η t - α) • curveTangent η t +
          Real.sin (cumulativeCurvature η t - α) • principalNormal η t)) t := by
  rw [funext (tangentDevelopableGeodesic_eq_add η c α)]
  have hη_d : HasDerivAt η (curveTangent η t) t := by
    rw [curveTangent_of_unitSpeed (hunit t)]
    exact (hη.differentiable (by norm_num) t).hasDerivAt
  have hu_d := hasDerivAt_tangentDevelopableGeodesicParam (c := c) hη hunit hsin
  have hT_d := hasDerivAt_curveTangent_of_unitSpeed hη.contDiffAt (hunit t)
  refine (hη_d.add (hu_d.smul hT_d)).congr_deriv ?_
  set u := tangentDevelopableGeodesicParam η c α t
  set κ := frenetCurvature η t
  set ψ := cumulativeCurvature η t - α
  have hT : 1 + (-1 - u * κ * Real.cos ψ / Real.sin ψ) = -(u * κ / Real.sin ψ * Real.cos ψ) := by
    field_simp [hsin]; ring
  have hN : u * κ = u * κ / Real.sin ψ * Real.sin ψ := by field_simp [hsin]
  simp only [smul_add, smul_smul, neg_smul, smul_neg]
  rw [← hN, ← neg_smul, ← hT, add_smul, one_smul]; abel

private lemma norm_geodesicDir {η : ℝ → ℝ³} {t ψ : ℝ} (hκ : 0 < frenetCurvature η t) :
    ‖-Real.cos ψ • curveTangent η t + Real.sin ψ • principalNormal η t‖ = 1 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]
  linear_combination Real.sin_sq_add_cos_sq ψ

/-- **Cusps occur precisely on $\eta$**: whenever $\kappa_\eta(t) > 0$ and
$\sin(\theta(t) - \alpha) \neq 0$, the geodesic pseudo-involute has zero velocity at $t$ if and
only if it meets $\eta(t)$. -/
theorem deriv_tangentDevelopableGeodesic_eq_zero_iff {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 2 η) (hunit : ∀ s, ‖deriv η s‖ = 1)
    (hκ : 0 < frenetCurvature η t) (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0) :
    deriv (tangentDevelopableGeodesic η c α) t = 0 ↔ tangentDevelopableGeodesic η c α t = η t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hv0 : -Real.cos (cumulativeCurvature η t - α) • curveTangent η t +
      Real.sin (cumulativeCurvature η t - α) • principalNormal η t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_geodesicDir hκ]; exact one_ne_zero)
  rw [(hasDerivAt_tangentDevelopableGeodesic hη hunit hsin).deriv, smul_eq_zero, or_iff_left hv0,
    div_eq_zero_iff, or_iff_left hsin, mul_eq_zero, or_iff_left hκ.ne',
    tangentDevelopableGeodesic_eq_iff hreg]

private lemma hasDerivAt_geodesicDir {η : ℝ → ℝ³} {α t : ℝ}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t) :
    HasDerivAt
      (fun s ↦ -Real.cos (cumulativeCurvature η s - α) • curveTangent η s +
        Real.sin (cumulativeCurvature η s - α) • principalNormal η s)
      ((Real.sin (cumulativeCurvature η t - α) * frenetTorsion η t) • curveBinormal η t) t := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hψ : HasDerivAt (fun s ↦ cumulativeCurvature η s - α) (frenetCurvature η t) t :=
    (hasDerivAt_cumulativeCurvature hη2 hunit t).sub_const α
  have hcos := hψ.cos.neg.congr_deriv (by ring :
    -(-Real.sin (cumulativeCurvature η t - α) * frenetCurvature η t) =
      Real.sin (cumulativeCurvature η t - α) * frenetCurvature η t)
  have hT := hasDerivAt_curveTangent_of_unitSpeed hη2.contDiffAt (hunit t)
  have hN := hasDerivAt_principalNormal_of_unitSpeed hη.contDiffAt (hunit t) hκ
  refine ((hcos.smul hT).add (hψ.sin.smul hN)).congr_deriv ?_
  simp only [Pi.neg_apply, smul_add, smul_smul, neg_smul, smul_neg]; module

/-- Normal acceleration of `tangentDevelopableGeodesic η c α` at a non-cuspidal point:
$(\gamma''(t))^\perp = (u(t) \kappa_\eta(t) \tau_\eta(t)) B_\eta(t)$. -/
theorem curveNormalAccel_tangentDevelopableGeodesic {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t ≠ 0) :
    curveNormalAccel (tangentDevelopableGeodesic η c α) t =
      (tangentDevelopableGeodesicParam η c α t * frenetCurvature η t * frenetTorsion η t) •
        curveBinormal η t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hsin_cont : ContinuousAt (fun s ↦ Real.sin (cumulativeCurvature η s - α)) t :=
    (Real.continuous_sin.comp ((continuous_cumulativeCurvature hη2 hunit).sub
      continuous_const)).continuousAt
  have hderiv_ev : deriv (tangentDevelopableGeodesic η c α) =ᶠ[𝓝 t]
      fun s ↦ (tangentDevelopableGeodesicParam η c α s * frenetCurvature η s /
          Real.sin (cumulativeCurvature η s - α)) •
        (-Real.cos (cumulativeCurvature η s - α) • curveTangent η s +
          Real.sin (cumulativeCurvature η s - α) • principalNormal η s) :=
    (hsin_cont.eventually_ne hsin).mono fun s hs ↦
      (hasDerivAt_tangentDevelopableGeodesic hη2 hunit hs).deriv
  have hlam_diff : DifferentiableAt ℝ
      (fun s ↦ tangentDevelopableGeodesicParam η c α s * frenetCurvature η s /
        Real.sin (cumulativeCurvature η s - α)) t :=
    (((hasDerivAt_tangentDevelopableGeodesicParam hη2 hunit hsin).differentiableAt).mul
      ((contDiffAt_frenetCurvature (n := 1) hη.contDiffAt hreg hacc).differentiableAt
        one_ne_zero)).div
      (((hasDerivAt_cumulativeCurvature hη2 hunit t).sub_const α).sin.differentiableAt) hsin
  have hlam0 : tangentDevelopableGeodesicParam η c α t * frenetCurvature η t /
      Real.sin (cumulativeCurvature η t - α) ≠ 0 :=
    div_ne_zero (mul_ne_zero hu hκ.ne') hsin
  have horth : ⟪(Real.sin (cumulativeCurvature η t - α) * frenetTorsion η t) • curveBinormal η t,
      -Real.cos (cumulativeCurvature η t - α) • curveTangent η t +
        Real.sin (cumulativeCurvature η t - α) • principalNormal η t⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_curveBinormal_curveTangent, inner_curveBinormal_principalNormal]; ring
  rw [curveNormalAccel_of_deriv_eq_smul hderiv_ev hlam_diff.hasDerivAt hlam0
    (hasDerivAt_geodesicDir hη hunit hκ) (norm_geodesicDir hκ) horth, smul_smul]
  congr 1; field_simp [hsin]

/-- **Geodesic property of `tangentDevelopableGeodesic`**: at any regular point with
$\tau_\eta(t) \neq 0$, the principal normal equals $\pm B_\eta(t)$, which is orthogonal to the
tangent plane `osculatingPlane η t` of `tangentDevelopable η`. -/
theorem principalNormal_tangentDevelopableGeodesic {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t ≠ 0) (hτ : frenetTorsion η t ≠ 0) :
    principalNormal (tangentDevelopableGeodesic η c α) t =
      (if 0 < tangentDevelopableGeodesicParam η c α t * frenetTorsion η t then (1 : ℝ) else -1) •
        curveBinormal η t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hne : tangentDevelopableGeodesicParam η c α t * frenetCurvature η t * frenetTorsion η t ≠ 0
    := mul_ne_zero (mul_ne_zero hu hκ.ne') hτ
  rw [principalNormal_def, curveNormalAccel_tangentDevelopableGeodesic hη hunit hκ hsin hu,
    inv_norm_smul_unit hne (norm_curveBinormal hreg hacc)]
  congr 1
  have hiff : 0 < tangentDevelopableGeodesicParam η c α t * frenetCurvature η t * frenetTorsion η t
      ↔ 0 < tangentDevelopableGeodesicParam η c α t * frenetTorsion η t := by
    rw [show tangentDevelopableGeodesicParam η c α t * frenetCurvature η t * frenetTorsion η t =
      (tangentDevelopableGeodesicParam η c α t * frenetTorsion η t) * frenetCurvature η t by ring,
      mul_pos_iff_of_pos_right hκ]
  simp [hiff]

/-- The principal normal of `tangentDevelopableGeodesic η c α` is orthogonal to the tangent plane
of `tangentDevelopable η` along the geodesic. -/
theorem principalNormal_tangentDevelopableGeodesic_mem_orthogonal {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t ≠ 0) (hτ : frenetTorsion η t ≠ 0) :
    principalNormal (tangentDevelopableGeodesic η c α) t ∈
      (fderiv ℝ (tangentDevelopable η)
        (toLp 2 ![t, tangentDevelopableGeodesicParam η c α t])).rangeᗮ := by
  rw [range_fderiv_tangentDevelopable_eq_direction (hη.of_le (by norm_num)).contDiffAt
    (by simpa using hunit t) (by simpa using hκ) (by simpa using hu),
    principalNormal_tangentDevelopableGeodesic hη hunit hκ hsin hu hτ]
  refine Submodule.smul_mem _ _ ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
  rw [osculatingPlane_def, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
  exact hw

/-- At every non-cuspidal point with $\tau_\eta(t) \neq 0$, the rectifying plane of
`tangentDevelopableGeodesic η c α` coincides with `osculatingPlane η t`. -/
theorem rectifyingPlane_tangentDevelopableGeodesic {η : ℝ → ℝ³} {c α t : ℝ}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t ≠ 0) (hτ : frenetTorsion η t ≠ 0) :
    rectifyingPlane (tangentDevelopableGeodesic η c α) t = osculatingPlane η t := by
  let σ : ℝ := if 0 < tangentDevelopableGeodesicParam η c α t * frenetTorsion η t then 1 else -1
  have hσ : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  ext P
  rw [mem_rectifyingPlane_iff, mem_osculatingPlane_iff,
    principalNormal_tangentDevelopableGeodesic hη hunit hκ hsin hu hτ,
    tangentDevelopableGeodesic_eq_add]
  change ⟪P - (η t + tangentDevelopableGeodesicParam η c α t • curveTangent η t),
      σ • curveBinormal η t⟫ = 0 ↔ _
  rw [show P - (η t + tangentDevelopableGeodesicParam η c α t • curveTangent η t) =
      (P - η t) - tangentDevelopableGeodesicParam η c α t • curveTangent η t by abel,
    inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_curveTangent_curveBinormal, mul_zero, mul_zero, sub_zero, mul_eq_zero, or_iff_right hσ]

/-- **Every geodesic on `tangentDevelopable η` is a pseudo-involute of $\eta$**: at any
non-cuspidal point with $\kappa_\eta(t) > 0$, $\tau_\eta(t) \neq 0$, and
$\sin(\theta(t) - \alpha) \neq 0$, the regression edge of `rectifyingPlaneFamily` is $\eta(t)$. -/
theorem isOnRegressionEdge_rectifyingPlaneFamily_tangentDevelopableGeodesic_iff
    {η : ℝ → ℝ³} {c α t : ℝ} {P : ℝ³}
    (hη : ContDiff ℝ 3 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t)
    (hsin : Real.sin (cumulativeCurvature η t - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t ≠ 0) (hτ : frenetTorsion η t ≠ 0) :
    IsOnRegressionEdge (rectifyingPlaneFamily (tangentDevelopableGeodesic η c α)) P t ↔
      P = η t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hκ_c : ContinuousAt (frenetCurvature η) t :=
    (continuous_frenetCurvature_of_unitSpeed hη2 hunit).continuousAt
  have hsin_c : ContinuousAt (fun s ↦ Real.sin (cumulativeCurvature η s - α)) t :=
    (Real.continuous_sin.comp ((continuous_cumulativeCurvature hη2 hunit).sub
      continuous_const)).continuousAt
  have hu_c : ContinuousAt (tangentDevelopableGeodesicParam η c α) t :=
    (hasDerivAt_tangentDevelopableGeodesicParam hη2 hunit hsin).continuousAt
  have hτ_c : ContinuousAt (frenetTorsion η) t :=
    (contDiffAt_frenetTorsion (n := 0) hη.contDiffAt hreg hacc).continuousAt
  let σ : ℝ := if 0 < tangentDevelopableGeodesicParam η c α t * frenetTorsion η t then 1 else -1
  have hσ : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hsign_ev := eventually_sign_ite (f := fun s ↦ tangentDevelopableGeodesicParam η c α s *
    frenetTorsion η s) (hu_c.mul hτ_c) (mul_ne_zero hu hτ)
  have hev : rectifyingPlaneFamily (tangentDevelopableGeodesic η c α) P =ᶠ[𝓝 t]
      fun s ↦ σ * osculatingPlaneFamily η P s := by
    filter_upwards [hκ_c.eventually (lt_mem_nhds hκ), hsin_c.eventually_ne hsin,
      hu_c.eventually_ne hu, hτ_c.eventually_ne hτ, hsign_ev] with s hsκ hssin hsu hsτ hssign
    rw [rectifyingPlaneFamily_def, osculatingPlaneFamily_def,
      principalNormal_tangentDevelopableGeodesic hη hunit hsκ hssin hsu hsτ, hssign,
      tangentDevelopableGeodesic_eq_add,
      show P - (η s + tangentDevelopableGeodesicParam η c α s • curveTangent η s) =
        (P - η s) - tangentDevelopableGeodesicParam η c α s • curveTangent η s by abel,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      inner_curveBinormal_curveTangent, mul_zero, mul_zero, sub_zero]
  exact (isOnRegressionEdge_congr_const_mul hσ hev).trans
    (isOnRegressionEdge_osculatingPlaneFamily_iff hη.contDiffAt (Eventually.of_forall hunit) hκ hτ)

/-- **Non-perpendicular cuspidal direction**: whenever $\cos(\theta(t_0) - \alpha) \neq 0$, the
unit cuspidal direction $v = -\cos \psi(t_0) T_\eta(t_0) + \sin \psi(t_0) N_\eta(t_0)$ satisfies
$\langle v, T_\eta(t_0) \rangle = -\cos \psi(t_0) \neq 0$. -/
theorem inner_cuspDirection_curveTangent_ne_zero {η : ℝ → ℝ³} {α t₀ : ℝ}
    (hκ : 0 < frenetCurvature η t₀) (hcos : Real.cos (cumulativeCurvature η t₀ - α) ≠ 0) :
    let v := -Real.cos (cumulativeCurvature η t₀ - α) • curveTangent η t₀ +
      Real.sin (cumulativeCurvature η t₀ - α) • principalNormal η t₀
    ‖v‖ = 1 ∧ ⟪v, curveTangent η t₀⟫ = -Real.cos (cumulativeCurvature η t₀ - α) ∧
      ⟪v, curveTangent η t₀⟫ ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  intro v
  have hin : ⟪v, curveTangent η t₀⟫ = -Real.cos (cumulativeCurvature η t₀ - α) := by
    dsimp only [v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_t_t, hf.inner_n_t]
    ring
  exact ⟨norm_geodesicDir hκ, hin, by rw [hin]; exact neg_ne_zero.mpr hcos⟩

/-- **One-sided limiting tangents at a cusp**: at any cusp $u(t_0) = 0$ with
$\sin(\theta(t_0) - \alpha) \neq 0$ and $\kappa_\eta(t_0) > 0$, the geodesic meets $\eta(t_0)$ with
zero velocity and reverses unit tangent across $t_0$ along the line spanned by
$v = -\cos \psi(t_0) T_\eta(t_0) + \sin \psi(t_0) N_\eta(t_0)$. -/
theorem tendsto_curveTangent_tangentDevelopableGeodesic_at_cusp {η : ℝ → ℝ³} {c α t₀ : ℝ}
    (hη : ContDiff ℝ 2 η) (hunit : ∀ s, ‖deriv η s‖ = 1) (hκ : 0 < frenetCurvature η t₀)
    (hsin : Real.sin (cumulativeCurvature η t₀ - α) ≠ 0)
    (hu : tangentDevelopableGeodesicParam η c α t₀ = 0) :
    let v := -Real.cos (cumulativeCurvature η t₀ - α) • curveTangent η t₀ +
      Real.sin (cumulativeCurvature η t₀ - α) • principalNormal η t₀
    let sgn : ℝ := if 0 < Real.sin (cumulativeCurvature η t₀ - α) then -1 else 1
    tangentDevelopableGeodesic η c α t₀ = η t₀ ∧
      deriv (tangentDevelopableGeodesic η c α) t₀ = 0 ∧
      Tendsto (curveTangent (tangentDevelopableGeodesic η c α)) (𝓝[>] t₀) (𝓝 (sgn • v)) ∧
      Tendsto (curveTangent (tangentDevelopableGeodesic η c α)) (𝓝[<] t₀) (𝓝 ((-sgn) • v)) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  intro v sgn
  have hmeet := (tangentDevelopableGeodesic_eq_iff hreg).mpr hu
  have hcusp := (deriv_tangentDevelopableGeodesic_eq_zero_iff hη hunit hκ hsin).mpr hmeet
  let u := tangentDevelopableGeodesicParam η c α
  have hu_d : HasDerivAt u (-1) t₀ := by
    simpa [u, hu] using hasDerivAt_tangentDevelopableGeodesicParam (c := c) (α := α) hη hunit hsin
  have hsl : Tendsto (fun t ↦ (t - t₀)⁻¹ * u t) (𝓝[≠] t₀) (𝓝 (-1)) := by
    have hfun : slope u t₀ = fun t ↦ (t - t₀)⁻¹ * u t :=
      funext fun t ↦ by simp [slope_def_field, u, hu, div_eq_inv_mul]
    rw [← hfun]; exact hasDerivAt_iff_tendsto_slope.mp hu_d
  have hsl_neg := hsl.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hu_right : ∀ᶠ t in 𝓝[>] t₀, u t < 0 := by
    filter_upwards [nhdsWithin_mono t₀ (fun _ ht ↦ ne_of_gt ht) hsl_neg,
      self_mem_nhdsWithin] with t ht htgt
    exact (mul_neg_iff.mp ht).resolve_right (fun h ↦ (inv_pos.mpr (sub_pos.mpr htgt)).not_gt h.1)
      |>.2
  have hu_left : ∀ᶠ t in 𝓝[<] t₀, 0 < u t := by
    filter_upwards [nhdsWithin_mono t₀ (fun _ ht ↦ ne_of_lt ht) hsl_neg,
      self_mem_nhdsWithin] with t ht htlt
    exact (mul_neg_iff.mp ht).resolve_left (fun h ↦ (inv_lt_zero.mpr (sub_neg.mpr htlt)).not_gt h.1)
      |>.2
  let dir : ℝ → ℝ³ := fun s ↦ -Real.cos (cumulativeCurvature η s - α) • curveTangent η s +
    Real.sin (cumulativeCurvature η s - α) • principalNormal η s
  have hθ_c := continuous_cumulativeCurvature hη hunit
  have hκ_c : ContinuousAt (frenetCurvature η) t₀ :=
    (continuous_frenetCurvature_of_unitSpeed hη hunit).continuousAt
  have hdir_c : ContinuousAt dir t₀ :=
    (((Real.continuous_cos.comp (hθ_c.sub continuous_const)).neg.continuousAt.smul
      (contDiffAt_curveTangent (n := 0) (hη.of_le (by norm_num)).contDiffAt hreg).continuousAt).add
      ((Real.continuous_sin.comp (hθ_c.sub continuous_const)).continuousAt.smul
        (contDiffAt_principalNormal (n := 0) hη.contDiffAt hreg hacc).continuousAt))
  have hsin_c : ContinuousAt (fun s ↦ Real.sin (cumulativeCurvature η s - α)) t₀ :=
    (Real.continuous_sin.comp (hθ_c.sub continuous_const)).continuousAt
  have htan_eq : ∀ s, 0 < frenetCurvature η s → Real.sin (cumulativeCurvature η s - α) ≠ 0 →
      u s ≠ 0 → curveTangent (tangentDevelopableGeodesic η c α) s =
        (if 0 < u s * frenetCurvature η s / Real.sin (cumulativeCurvature η s - α)
          then (1 : ℝ) else -1) • dir s := fun s hsκ hssin hsu ↦ by
    rw [curveTangent_def, (hasDerivAt_tangentDevelopableGeodesic hη hunit hssin).deriv,
      inv_norm_smul_unit (div_ne_zero (mul_ne_zero hsu hsκ.ne') hssin) (norm_geodesicDir hsκ)]
  have hsin_ev := eventually_sign_ite hsin_c hsin
  refine ⟨hmeet, hcusp, ?_, ?_⟩
  · refine ((hdir_c.const_smul sgn).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hκ_c.eventually (lt_mem_nhds hκ)),
      nhdsWithin_le_nhds (hsin_c.eventually_ne hsin), nhdsWithin_le_nhds hsin_ev,
      hu_right] with s hsκ hssin hssgn hsu
    rw [htan_eq s hsκ hssin hsu.ne]; dsimp only [sgn]
    by_cases hp : 0 < Real.sin (cumulativeCurvature η t₀ - α)
    · have hsp : 0 < Real.sin (cumulativeCurvature η s - α) := by
        by_contra hle; simp [hp, hle] at hssgn; norm_num at hssgn
      simp [hp, (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsu hsκ) hsp).not_gt]
    · have hsn : Real.sin (cumulativeCurvature η s - α) < 0 := by
        refine lt_of_le_of_ne (not_lt.mp fun hsp ↦ ?_) hssin
        simp [hp, hsp] at hssgn; norm_num at hssgn
      simp [hp, div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hsu hsκ) hsn]
  · refine ((hdir_c.const_smul (-sgn)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hκ_c.eventually (lt_mem_nhds hκ)),
      nhdsWithin_le_nhds (hsin_c.eventually_ne hsin), nhdsWithin_le_nhds hsin_ev,
      hu_left] with s hsκ hssin hssgn hsu
    rw [htan_eq s hsκ hssin hsu.ne']; dsimp only [sgn]
    by_cases hp : 0 < Real.sin (cumulativeCurvature η t₀ - α)
    · have hsp : 0 < Real.sin (cumulativeCurvature η s - α) := by
        by_contra hle; simp [hp, hle] at hssgn; norm_num at hssgn
      simp [hp, div_pos (mul_pos hsu hsκ) hsp]
    · have hsn : Real.sin (cumulativeCurvature η s - α) < 0 := by
        refine lt_of_le_of_ne (not_lt.mp fun hsp ↦ ?_) hssin
        simp [hp, hsp] at hssgn; norm_num at hssgn
      simp [hp, (div_neg_of_pos_of_neg (mul_pos hsu hsκ) hsn).not_gt]

private lemma unitSpeed_circularHelix_three_fifths_four_fifths (s : ℝ) :
    ‖deriv (circularHelix (3 / 5) (4 / 5)) s‖ = 1 := by
  have hderiv : HasDerivAt (circularHelix (3 / 5) (4 / 5))
      (toLp 2 ![-(3 / 5) * Real.sin s, (3 / 5) * Real.cos s, 4 / 5]) s := by
    rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
      hasFDerivWithinAt_euclidean]
    intro i
    have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
        ContinuousLinearMap.toSpanSingleton ℝ
          (toLp 2 ![-(3 / 5) * Real.sin s, (3 / 5) * Real.cos s, 4 / 5] : ℝ³) =
        ContinuousLinearMap.toSpanSingleton ℝ
          ((![-(3 / 5) * Real.sin s, (3 / 5) * Real.cos s, 4 / 5] : Fin 3 → ℝ) i) := by ext; simp
    rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val, circularHelix_def, WithLp.ofLp_toLp]
      refine ((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ)).congr_deriv (by ring)
    · simp only [Fin.mk_one, Matrix.cons_val, circularHelix_def, WithLp.ofLp_toLp]
      refine ((Real.hasDerivAt_sin s).const_mul (3 / 5 : ℝ)).congr_deriv (by ring)
    · simp only [Fin.reduceFinMk, Matrix.cons_val, circularHelix_def, WithLp.ofLp_toLp]
      refine ((hasDerivAt_id' s).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)
  rw [hderiv.deriv]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Matrix.cons_val]
  linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq s

/-- **Concrete witness of a non-perpendicular cusp on a pseudo-involute**: on the unit-speed
circular helix $\eta = \mathrm{circularHelix}\,(3/5)\,(4/5)$, the geodesic pseudo-involute with
$(c, \alpha) = (0, \pi / 4)$ meets $\eta(0)$ in a cusp at $t_0 = 0$ whose limiting unit tangent
direction $v = \cos(\pi/4) T_\eta(0) + \sin(\pi/4) N_\eta(0)$ makes angle $\pi / 4 \neq \pi / 2$
with $T_\eta(0)$. -/
theorem circularHelix_tangentDevelopableGeodesic_nonperpendicular_cusp :
    let η := circularHelix (3 / 5) (4 / 5)
    let γ := tangentDevelopableGeodesic η 0 (π / 4)
    let v := Real.cos (π / 4) • curveTangent η 0 + Real.sin (π / 4) • principalNormal η 0
    γ 0 = η 0 ∧ deriv γ 0 = 0 ∧
      Tendsto (curveTangent γ) (𝓝[<] 0) (𝓝 v) ∧
      Tendsto (curveTangent γ) (𝓝[>] 0) (𝓝 (-v)) ∧
      ‖v‖ = 1 ∧ ⟪v, curveTangent η 0⟫ = √2 / 2 ∧
      InnerProductGeometry.angle v (curveTangent η 0) = π / 4 ∧
      InnerProductGeometry.angle v (curveTangent η 0) ≠ π / 2 := by
  intro η γ v
  have hη : ContDiff ℝ 2 η := contDiff_circularHelix (3 / 5) (4 / 5)
  have hunit := unitSpeed_circularHelix_three_fifths_four_fifths
  have hκ : 0 < frenetCurvature η 0 := by
    dsimp only [η]; rw [frenetCurvature_circularHelix (by norm_num)]; norm_num
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hψ0 : cumulativeCurvature η 0 - π / 4 = -(π / 4) := by simp
  have hsin_neg : Real.sin (cumulativeCurvature η 0 - π / 4) < 0 := by
    rw [hψ0, Real.sin_neg, Real.sin_pi_div_four]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hu0 : tangentDevelopableGeodesicParam η 0 (π / 4) 0 = 0 := by
    simp [tangentDevelopableGeodesicParam_def]
  have hcusp := tendsto_curveTangent_tangentDevelopableGeodesic_at_cusp (c := 0) (α := π / 4)
    hη hunit hκ hsin_neg.ne hu0
  have hv_neg : -Real.cos (cumulativeCurvature η 0 - π / 4) • curveTangent η 0 +
      Real.sin (cumulativeCurvature η 0 - π / 4) • principalNormal η 0 = -v := by
    rw [hψ0, Real.cos_neg, Real.sin_neg]; dsimp only [v]; simp only [neg_add, neg_smul]
  have hsgn : (if 0 < Real.sin (cumulativeCurvature η 0 - π / 4) then (-1 : ℝ) else 1) = 1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hsin_neg.not_gt
  have hnorm_v : ‖v‖ = 1 := by
    rw [← norm_neg, ← hv_neg]; exact norm_geodesicDir hκ
  have hin_v : ⟪v, curveTangent η 0⟫ = √2 / 2 := by
    dsimp only [v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_t_t, hf.inner_n_t,
      Real.cos_pi_div_four]; ring
  have hang : InnerProductGeometry.angle v (curveTangent η 0) = π / 4 := by
    rw [InnerProductGeometry.angle, hin_v, hnorm_v, norm_curveTangent hreg, mul_one, div_one,
      ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨hcusp.1, hcusp.2.1, ?_, ?_, hnorm_v, hin_v, hang, ?_⟩
  · have h := hcusp.2.2.2; rwa [hsgn, hv_neg, neg_one_smul, neg_neg] at h
  · have h := hcusp.2.2.1; rwa [hsgn, hv_neg, one_smul] at h
  · rw [hang]; linarith [Real.pi_pos]

end GeodesicPseudoInvolutes

/-! ### Section 3: One-Parameter Family of Smooth Closed Equidistant Pseudo-Involutes -/

section EquidistantPseudoInvolutes

/-- The **equidistant pseudo-involute** at signed perpendicular offset $c \in \mathbb{R}$ on the
rectifying developable of $\gamma$:
$\gamma_c(t) = \gamma(t) + (c / \kappa_\gamma(t)) \omega_\gamma(t)$. -/
noncomputable def equidistantPseudoInvolute (γ : ℝ → ℝ³) (c t : ℝ) : ℝ³ :=
  γ t + (c / frenetCurvature γ t) • darbouxVector γ t

/-- Definitional unfolding of `equidistantPseudoInvolute`. -/
lemma equidistantPseudoInvolute_def (γ : ℝ → ℝ³) (c t : ℝ) :
    equidistantPseudoInvolute γ c t = γ t + (c / frenetCurvature γ t) • darbouxVector γ t := by
  rfl

/-- At zero offset $c = 0$, `equidistantPseudoInvolute γ 0` recovers $\gamma$. -/
@[simp, grind =] lemma equidistantPseudoInvolute_zero (γ : ℝ → ℝ³) (t : ℝ) :
    equidistantPseudoInvolute γ 0 t = γ t := by simp [equidistantPseudoInvolute_def]

/-- `equidistantPseudoInvolute γ c` lies on `rectifyingDevelopable γ` at ruling coordinate
$u = c / \kappa_\gamma(t)$. -/
theorem equidistantPseudoInvolute_eq_rectifyingDevelopable (γ : ℝ → ℝ³) (c t : ℝ) :
    equidistantPseudoInvolute γ c t =
      rectifyingDevelopable γ (toLp 2 ![t, c / frenetCurvature γ t]) := by
  simp [equidistantPseudoInvolute_def, rectifyingDevelopable_def]

/-- Tangent-binormal expansion of `equidistantPseudoInvolute γ c` when $\kappa_\gamma(t) \neq 0$:
$\gamma_c(t) = \gamma(t) + c (\tau_\gamma(t) / \kappa_\gamma(t)) T_\gamma(t) + c B_\gamma(t)$. -/
theorem equidistantPseudoInvolute_eq_add_tangent_binormal {γ : ℝ → ℝ³} {c t : ℝ}
    (hκ : frenetCurvature γ t ≠ 0) :
    equidistantPseudoInvolute γ c t =
      γ t + (c * (frenetTorsion γ t / frenetCurvature γ t)) • curveTangent γ t +
        c • curveBinormal γ t := by
  rw [equidistantPseudoInvolute_def, darbouxVector_def, smul_add, smul_smul, smul_smul,
    div_mul_cancel₀ c hκ, ← add_assoc]
  congr 2; ring

/-- Constant perpendicular offset along the binormal $B_\gamma(t)$:
$\langle \gamma_c(t) - \gamma(t), B_\gamma(t) \rangle = c$. -/
theorem inner_equidistantPseudoInvolute_sub_curveBinormal {γ : ℝ → ℝ³} {c t : ℝ}
    (hκ : 0 < frenetCurvature γ t) :
    ⟪equidistantPseudoInvolute γ c t - γ t, curveBinormal γ t⟫ = c := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [equidistantPseudoInvolute_eq_add_tangent_binormal hκ.ne',
    show γ t + (c * (frenetTorsion γ t / frenetCurvature γ t)) • curveTangent γ t +
        c • curveBinormal γ t - γ t =
      (c * (frenetTorsion γ t / frenetCurvature γ t)) • curveTangent γ t +
        c • curveBinormal γ t by abel,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b]; ring

/-- Every point of `equidistantPseudoInvolute γ c` lies in `rectifyingPlane γ t`. -/
theorem equidistantPseudoInvolute_mem_rectifyingPlane (γ : ℝ → ℝ³) (c t : ℝ) :
    equidistantPseudoInvolute γ c t ∈ rectifyingPlane γ t := by
  rw [mem_rectifyingPlane_iff, equidistantPseudoInvolute_def, add_sub_cancel_left,
    darbouxVector_def, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal]
  ring

/-- Regularity transfer: if $\gamma$ is $C^{n+3}$ at $t$ with $\kappa_\gamma(t) > 0$, then
`equidistantPseudoInvolute γ c` is $C^n$ at $t$. -/
theorem contDiffAt_equidistantPseudoInvolute {n : ℕ∞ω} {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ (n + 3) γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ n (equidistantPseudoInvolute γ c) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [funext (equidistantPseudoInvolute_def γ c)]
  have hγ2 : ContDiffAt ℝ ((n + 1) + 2) γ t := by rwa [add_assoc]
  exact (hγ.of_le le_self_add).add
    ((contDiffAt_const.div ((contDiffAt_frenetCurvature hγ2 hreg hacc).of_le le_self_add)
      hκ.ne').smul (contDiffAt_darbouxVector hγ hreg hacc))

/-- **Velocity formula for `equidistantPseudoInvolute`**:
$\gamma_c'(t) = (1 + c (\tau_\gamma / \kappa_\gamma)'(t)) T_\gamma(t)$. -/
theorem hasDerivAt_equidistantPseudoInvolute {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (equidistantPseudoInvolute γ c)
      ((1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t) • curveTangent γ t)
      t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hev : equidistantPseudoInvolute γ c =ᶠ[𝓝 t]
      fun s ↦ γ s + (c * (frenetTorsion γ s / frenetCurvature γ s)) • curveTangent γ s +
        c • curveBinormal γ s :=
    ((contDiffAt_frenetCurvature (n := 2) hγ hreg hacc).continuousAt.eventually
      (lt_mem_nhds hκ)).mono fun s hsκ ↦ equidistantPseudoInvolute_eq_add_tangent_binormal hsκ.ne'
  have hγ_d : HasDerivAt γ (curveTangent γ t) t := by
    rw [curveTangent_of_unitSpeed hunit]; exact (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hq_d := (hasDerivAt_frenetTorsion_div_frenetCurvature hγ hκ).const_mul c
  have hT_d := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit
  have hB_d := (hasDerivAt_curveBinormal_of_unitSpeed (hγ.of_le (by norm_num)) hunit hκ).const_smul
    c
  refine (((hγ_d.add (hq_d.smul hT_d)).add hB_d).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← deriv_frenetTorsion_div_frenetCurvature hγ hκ]
  simp only [smul_smul, smul_neg, neg_smul, add_smul, one_smul]
  rw [show c * (frenetTorsion γ t / frenetCurvature γ t) * frenetCurvature γ t =
    c * frenetTorsion γ t by field_simp [hκ.ne']]
  module

/-- Normal cross product of `rectifyingDevelopable γ` along `equidistantPseudoInvolute γ c`
equals $-(\kappa_\gamma(t) (1 + c (\tau_\gamma / \kappa_\gamma)'(t))) N_\gamma(t)$. -/
theorem normalCross_rectifyingDevelopable_equidistantPseudoInvolute {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    ParametricSurface.normalCross (rectifyingDevelopable γ)
        (toLp 2 ![t, c / frenetCurvature γ t]) =
      -(frenetCurvature γ t *
          (1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t)) •
        principalNormal γ t := by
  have hnc := normalCross_rectifyingDevelopable (p := toLp 2 ![t, c / frenetCurvature γ t])
    (by simpa using hγ) (by simpa using hunit) (by simpa using hκ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hnc
  rw [hnc, deriv_frenetTorsion_div_frenetCurvature hγ hκ]; congr 2; field_simp [hκ.ne']

/-- Normal acceleration of `equidistantPseudoInvolute γ c` at a regular point:
$(\gamma_c''(t))^\perp = ((1 + c (\tau_\gamma / \kappa_\gamma)'(t)) \kappa_\gamma(t)) N_\gamma(t)$.
-/
theorem curveNormalAccel_equidistantPseudoInvolute {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hreg_c : 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t ≠ 0) :
    curveNormalAccel (equidistantPseudoInvolute γ c) t =
      ((1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t) *
        frenetCurvature γ t) • principalNormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_c3 := contDiffAt_frenetCurvature (n := 3) hγ hreg hacc
  have hq_c2 : ContDiffAt ℝ 2 (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t :=
    (contDiffAt_frenetTorsion (n := 2) hγ hreg hacc).div (hκ_c3.of_le (by norm_num)) hκ.ne'
  have hlam_diff : DifferentiableAt ℝ
      (fun s ↦ 1 + c * deriv (fun r ↦ frenetTorsion γ r / frenetCurvature γ r) s) t :=
    (differentiableAt_const 1).add
      (((hq_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).const_mul c)
  have hderiv_ev : deriv (equidistantPseudoInvolute γ c) =ᶠ[𝓝 t]
      fun s ↦ (1 + c * deriv (fun r ↦ frenetTorsion γ r / frenetCurvature γ r) s) •
        curveTangent γ s := by
    filter_upwards [hγ.eventually (by simp), hunit,
      hκ_c3.continuousAt.eventually (lt_mem_nhds hκ)] with s hs5 hs_u hs_κ
    exact (hasDerivAt_equidistantPseudoInvolute (hs5.of_le (by norm_num)) hs_u hs_κ).deriv
  have hT_d := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  have horth : ⟪frenetCurvature γ t • principalNormal γ t, curveTangent γ t⟫ = 0 := by
    rw [real_inner_smul_left, inner_principalNormal_curveTangent, mul_zero]
  rw [curveNormalAccel_of_deriv_eq_smul hderiv_ev hlam_diff.hasDerivAt hreg_c hT_d
    (norm_curveTangent hreg) horth, smul_smul]

/-- Signed principal normal of `equidistantPseudoInvolute γ c` at any regular point. -/
theorem principalNormal_equidistantPseudoInvolute {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hreg_c : 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t ≠ 0) :
    principalNormal (equidistantPseudoInvolute γ c) t =
      (if 0 < 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t
        then (1 : ℝ) else -1) • principalNormal γ t := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [principalNormal_def, curveNormalAccel_equidistantPseudoInvolute hγ hunit hκ hreg_c,
    inv_norm_smul_unit (mul_ne_zero hreg_c hκ.ne') (norm_principalNormal hacc)]
  simp [mul_pos_iff_of_pos_right hκ]

/-- When $1 + c (\tau_\gamma / \kappa_\gamma)'(t) > 0$, `equidistantPseudoInvolute γ c` has the
exact same principal normal as $\gamma$, hence is a geodesic on `rectifyingDevelopable γ`. -/
theorem principalNormal_equidistantPseudoInvolute_of_pos {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hpos : 0 < 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t) :
    principalNormal (equidistantPseudoInvolute γ c) t = principalNormal γ t := by
  rw [principalNormal_equidistantPseudoInvolute hγ hunit hκ hpos.ne']; simp [hpos]

/-- When $1 + c (\tau_\gamma / \kappa_\gamma)'(t) > 0$, the principal normal of
`equidistantPseudoInvolute γ c` equals minus the unit normal of `rectifyingDevelopable γ` along
the curve. -/
theorem principalNormal_equidistantPseudoInvolute_eq_neg_unitNormal {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hpos : 0 < 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t) :
    principalNormal (equidistantPseudoInvolute γ c) t =
      -ParametricSurface.unitNormal (rectifyingDevelopable γ)
        (toLp 2 ![t, c / frenetCurvature γ t]) := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [principalNormal_equidistantPseudoInvolute_of_pos hγ hunit hκ hpos,
    ParametricSurface.unitNormal_def,
    normalCross_rectifyingDevelopable_equidistantPseudoInvolute (hγ.of_le (by norm_num))
      hunit.self_of_nhds hκ,
    inv_norm_smul_unit (neg_ne_zero.mpr (mul_pos hκ hpos).ne') (norm_principalNormal hacc)]
  simp [(neg_lt_zero.mpr (mul_pos hκ hpos)).not_gt]

/-- At every regular point of `equidistantPseudoInvolute γ c`, its rectifying plane coincides with
`rectifyingPlane γ t`. -/
theorem rectifyingPlane_equidistantPseudoInvolute {γ : ℝ → ℝ³} {c t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hreg_c : 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t ≠ 0) :
    rectifyingPlane (equidistantPseudoInvolute γ c) t = rectifyingPlane γ t := by
  let σ : ℝ := if 0 < 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t
    then 1 else -1
  have hσ : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hmem := mem_rectifyingPlane_iff.mp (equidistantPseudoInvolute_mem_rectifyingPlane γ c t)
  ext P
  rw [mem_rectifyingPlane_iff, mem_rectifyingPlane_iff,
    principalNormal_equidistantPseudoInvolute hγ hunit hκ hreg_c]
  change ⟪P - equidistantPseudoInvolute γ c t, σ • principalNormal γ t⟫ = 0 ↔ _
  rw [show P - equidistantPseudoInvolute γ c t =
      (P - γ t) - (equidistantPseudoInvolute γ c t - γ t) by abel,
    inner_sub_left, real_inner_smul_right, real_inner_smul_right, hmem, mul_zero, sub_zero,
    mul_eq_zero, or_iff_right hσ]

/-- **Shared pseudo-evolute invariance**: at any regular point of `equidistantPseudoInvolute γ c`,
the regression edge of its rectifying planes coincides identically with that of $\gamma$. -/
theorem isOnRegressionEdge_rectifyingPlaneFamily_equidistantPseudoInvolute_iff
    {γ : ℝ → ℝ³} {c t : ℝ} {P : ℝ³}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t)
    (hreg_c : 1 + c * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t ≠ 0) :
    IsOnRegressionEdge (rectifyingPlaneFamily (equidistantPseudoInvolute γ c)) P t ↔
      IsOnRegressionEdge (rectifyingPlaneFamily γ) P t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_c3 := contDiffAt_frenetCurvature (n := 3) hγ hreg hacc
  have hq_c2 : ContDiffAt ℝ 2 (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t :=
    (contDiffAt_frenetTorsion (n := 2) hγ hreg hacc).div (hκ_c3.of_le (by norm_num)) hκ.ne'
  let μ : ℝ → ℝ := fun s ↦ 1 + c * deriv (fun r ↦ frenetTorsion γ r / frenetCurvature γ r) s
  have hμ_c : ContinuousAt μ t :=
    continuousAt_const.add ((hq_c2.derivWithin (m := 1) (by norm_num)).continuousAt.const_mul c)
  let σ : ℝ := if 0 < μ t then 1 else -1
  have hσ : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hev : rectifyingPlaneFamily (equidistantPseudoInvolute γ c) P =ᶠ[𝓝 t]
      fun s ↦ σ * rectifyingPlaneFamily γ P s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds,
      hκ_c3.continuousAt.eventually (lt_mem_nhds hκ), hμ_c.eventually_ne hreg_c,
      eventually_sign_ite hμ_c hreg_c] with s hs5 hsu hsκ hsμ hssign
    have hmem : ⟪principalNormal γ s, equidistantPseudoInvolute γ c s - γ s⟫ = 0 := by
      rw [real_inner_comm]
      exact mem_rectifyingPlane_iff.mp (equidistantPseudoInvolute_mem_rectifyingPlane γ c s)
    rw [rectifyingPlaneFamily_def, rectifyingPlaneFamily_def,
      principalNormal_equidistantPseudoInvolute hs5 hsu hsκ hsμ]
    change ⟪(if 0 < μ s then (1 : ℝ) else -1) • principalNormal γ s,
        P - equidistantPseudoInvolute γ c s⟫ = _
    rw [hssign, show P - equidistantPseudoInvolute γ c s =
        (P - γ s) - (equidistantPseudoInvolute γ c s - γ s) by abel,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, hmem, mul_zero, sub_zero]
  exact isOnRegressionEdge_congr_const_mul hσ hev

private lemma deriv_add_period_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hper : ∀ t, f (t + L) = f t) (t : ℝ) : deriv f (t + L) = deriv f t := by
  rw [← deriv_comp_add_const f L t, show (fun u ↦ f (u + L)) = f from funext hper]

private lemma frenetInvariants_add_period {γ : ℝ → ℝ³} {L : ℝ}
    (hper : ∀ t, γ (t + L) = γ t) (t : ℝ) :
    frenetCurvature γ (t + L) = frenetCurvature γ t ∧
      frenetTorsion γ (t + L) = frenetTorsion γ t ∧
      darbouxVector γ (t + L) = darbouxVector γ t := by
  have hd1 := deriv_add_period_local hper; have hd2 := deriv_add_period_local hd1
  have hT : ∀ s, curveTangent γ (s + L) = curveTangent γ s := fun s ↦ by
    simp only [curveTangent_def, hd1 s]
  have hN : ∀ s, principalNormal γ (s + L) = principalNormal γ s := fun s ↦ by
    simp only [principalNormal_def, curveNormalAccel_def, hd1 s, hd2 s]
  have hB : ∀ s, curveBinormal γ (s + L) = curveBinormal γ s := fun s ↦ by
    simp only [curveBinormal_def, hT s, hN s]
  have hκ : frenetCurvature γ (t + L) = frenetCurvature γ t := by
    simp only [frenetCurvature_def, curveNormalAccel_def, hd1 t, hd2 t]
  have hτ : frenetTorsion γ (t + L) = frenetTorsion γ t := by
    simp only [frenetTorsion_def, hd1 t, deriv_add_period_local hB t, hN t]
  exact ⟨hκ, hτ, by simp only [darbouxVector_def, hτ, hT t, hκ, hB t]⟩

/-- If $\gamma$ is $L$-periodic, then every equidistant curve `equidistantPseudoInvolute γ c` is
also $L$-periodic. -/
theorem equidistantPseudoInvolute_add_period {γ : ℝ → ℝ³} {L : ℝ} (c : ℝ)
    (hper : ∀ t, γ (t + L) = γ t) (t : ℝ) :
    equidistantPseudoInvolute γ c (t + L) = equidistantPseudoInvolute γ c t := by
  have hin := frenetInvariants_add_period hper t
  simp only [equidistantPseudoInvolute_def, hper t, hin.1, hin.2.2]

/-- **One-parameter family of smooth closed equidistant pseudo-involutes**: for any $C^5$
$L$-periodic unit-speed space curve $\gamma$ ($L > 0$) with everywhere positive curvature, there
exists $\varepsilon > 0$ such that for every $c \in (-\varepsilon, \varepsilon)$,
`equidistantPseudoInvolute γ c` is a $C^2$ $L$-periodic regular geodesic on
`rectifyingDevelopable γ` at constant perpendicular offset $c$ sharing all rectifying planes and
the exact same pseudo-evolute with $\gamma$. -/
theorem exists_pos_closed_equidistantPseudoInvolute_family {γ : ℝ → ℝ³} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 5 γ) (hunit : ∀ t, ‖deriv γ t‖ = 1)
    (hper : ∀ t, γ (t + L) = γ t) (hκ : ∀ t, 0 < frenetCurvature γ t) :
    ∃ ε > 0, ∀ c ∈ Ioo (-ε) ε,
      ContDiff ℝ 2 (equidistantPseudoInvolute γ c) ∧
      (∀ t, equidistantPseudoInvolute γ c (t + L) = equidistantPseudoInvolute γ c t) ∧
      (∀ t, deriv (equidistantPseudoInvolute γ c) t ≠ 0) ∧
      (∀ t, ⟪equidistantPseudoInvolute γ c t - γ t, curveBinormal γ t⟫ = c) ∧
      (∀ t, principalNormal (equidistantPseudoInvolute γ c) t = principalNormal γ t) ∧
      (∀ t, principalNormal (equidistantPseudoInvolute γ c) t =
        -ParametricSurface.unitNormal (rectifyingDevelopable γ)
          (toLp 2 ![t, c / frenetCurvature γ t])) ∧
      (∀ t, rectifyingPlane (equidistantPseudoInvolute γ c) t = rectifyingPlane γ t) ∧
      (∀ t P, IsOnRegressionEdge (rectifyingPlaneFamily (equidistantPseudoInvolute γ c)) P t ↔
        IsOnRegressionEdge (rectifyingPlaneFamily γ) P t) := by
  let q : ℝ → ℝ := fun s ↦ frenetTorsion γ s / frenetCurvature γ s
  have hdq_per : Function.Periodic (deriv q) L := deriv_add_period_local fun t ↦ by
    have hin := frenetInvariants_add_period hper t; simp only [q, hin.1, hin.2.1]
  have hdq_cont : Continuous (deriv q) := continuous_iff_continuousAt.mpr fun t ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t)
    have hq_c2 : ContDiffAt ℝ 2 q t := (contDiffAt_frenetTorsion (n := 2) hγ.contDiffAt hreg
      hacc).div ((contDiffAt_frenetCurvature (n := 3) hγ.contDiffAt hreg hacc).of_le
      (by norm_num)) (hκ t).ne'
    exact (hq_c2.derivWithin (m := 1) (by norm_num)).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hdq_cont.continuousOn
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hbound : ∀ t : ℝ, |deriv q t| ≤ M := fun t ↦ by
    let n : ℤ := ⌊t / L⌋; let s : ℝ := t - (n : ℝ) * L
    have hs0 : 0 ≤ s := by
      have := (le_div_iff₀ hL).mp (Int.floor_le (t / L)); dsimp only [s]; linarith
    have hsL : s ≤ L := by
      have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L)); dsimp only [s]; linarith
    have hts : deriv q t = deriv q s := by
      have h := hdq_per.int_mul n s; rwa [show s + (n : ℝ) * L = t by dsimp only [s]; ring] at h
    rw [hts, ← Real.norm_eq_abs]; exact (hC s ⟨hs0, hsL⟩).trans (le_max_left C 0)
  refine ⟨(M + 1)⁻¹, by positivity, fun c hc ↦ ?_⟩
  have hpos_all : ∀ t : ℝ, 0 < 1 + c * deriv q t := fun t ↦ by
    have hmul_lt : |c * deriv q t| < 1 := by
      rw [abs_mul]
      calc |c| * |deriv q t| ≤ |c| * M := mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg c)
        _ ≤ |c| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
        _ < (M + 1)⁻¹ * (M + 1) := mul_lt_mul_of_pos_right (abs_lt.mpr hc) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith [(abs_lt.mp hmul_lt).1]
  refine ⟨contDiff_iff_contDiffAt.mpr fun t ↦
      contDiffAt_equidistantPseudoInvolute (n := 2) hγ.contDiffAt (hκ t),
    equidistantPseudoInvolute_add_period c hper,
    fun t ↦ ?_,
    fun t ↦ inner_equidistantPseudoInvolute_sub_curveBinormal (hκ t),
    fun t ↦ principalNormal_equidistantPseudoInvolute_of_pos hγ.contDiffAt
      (Eventually.of_forall hunit) (hκ t) (hpos_all t),
    fun t ↦ principalNormal_equidistantPseudoInvolute_eq_neg_unitNormal hγ.contDiffAt
      (Eventually.of_forall hunit) (hκ t) (hpos_all t),
    fun t ↦ rectifyingPlane_equidistantPseudoInvolute hγ.contDiffAt
      (Eventually.of_forall hunit) (hκ t) (hpos_all t).ne',
    fun t P ↦ isOnRegressionEdge_rectifyingPlaneFamily_equidistantPseudoInvolute_iff hγ.contDiffAt
      (Eventually.of_forall hunit) (hκ t) (hpos_all t).ne'⟩
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ t)
  have hT0 : curveTangent γ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero)
  rw [(hasDerivAt_equidistantPseudoInvolute (hγ.of_le (by norm_num)).contDiffAt (hunit t)
    (hκ t)).deriv]
  exact smul_ne_zero (hpos_all t).ne' hT0

end EquidistantPseudoInvolutes

end Papers.arxiv_2212_09716
