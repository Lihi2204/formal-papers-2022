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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Space Curves: Curvature Radius, Jet Expansions, Canonical Planes, and Envelopes

Section 2 textbook foundations and core differential-geometric infrastructure for space curves
$\gamma : \mathbb{R} \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) underlying D. Fuchs,
I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov, *Differential geometry of space
curves: forgotten chapters* (`arXiv:2212.09716v1`):

1. **Radius of curvature and $C^n$ Frenet regularity**: `curvatureRadius` ($r = \kappa^{-1}$),
   local $C^n$ smoothness (`ContDiffAt`) of the Frenet apparatus, and $r' = -\kappa'/\kappa^2$.
2. **Unit-speed Frenet equations, higher-order jets, and torsion formulas**: unit-speed Frenet
   derivatives, expansions of $\gamma''$, $\gamma'''$, and $\gamma''''$ in $(T, N, B)$, and
   scalar-triple-product formulas for $\tau$.
3. **Osculating, normal, and rectifying planes**: `osculatingPlane`, `normalPlane`, and
   `rectifyingPlane` in `AffineSubspace ℝ ℝ³` with normal equations and Frenet span equalities.
4. **One-parameter plane family envelope systems**: `IsOnEnvelopeSurface`, `IsOnRegressionEdge`,
   `IsEnvelopeCusp`, `normalPlaneFamily`, `osculatingPlaneFamily`, `rectifyingPlaneFamily`, their
   parameter derivatives, and the theorem that the regression edge of osculating planes is $\gamma$.

## Main declarations

- `curvatureRadius`, `hasDerivAt_curvatureRadius`, `deriv_curvatureRadius`.
- `contDiffAt_curveTangent`, `contDiffAt_frenetCurvature`, `contDiffAt_curvatureRadius`,
  `contDiffAt_frenetTorsion`, `contDiffAt_curveNormalAccel`, `contDiffAt_principalNormal`,
  `contDiffAt_curveBinormal`.
- `deriv_deriv_eq_of_unitSpeed`, `deriv3_eq_of_unitSpeed`, `deriv4_eq_of_unitSpeed`,
  `frenetTorsion_eq_tripleProduct3_div_norm_sq_of_unitSpeed`,
  `frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq`.
- `osculatingPlane`, `normalPlane`, `rectifyingPlane`.
- `IsOnEnvelopeSurface`, `IsOnRegressionEdge`, `IsEnvelopeCusp`, `normalPlaneFamily`,
  `osculatingPlaneFamily`, `rectifyingPlaneFamily`,
  `isOnRegressionEdge_osculatingPlaneFamily_iff`.

## Source correspondence

- `evolutes8.tex`, `\label{textbook}` (Section 2):
  `curvatureRadius`, `hasDerivAt_curvatureRadius`, `deriv_curvatureRadius`,
  `hasDerivAt_curveTangent_of_unitSpeed`, `hasDerivAt_curveTangent_comp_unitSpeed`,
  `hasDerivAt_principalNormal_of_unitSpeed`, `hasDerivAt_curveBinormal_of_unitSpeed`,
  `osculatingPlane`, `osculatingPlane_eq_mk'`, `normalPlane`, `normalPlane_eq_mk'`,
  `rectifyingPlane`, `rectifyingPlane_eq_mk'`.
- `\label{eqn:CurvTorsUnit}`: `curvatureRadius_of_unitSpeed`, `deriv_deriv_eq_of_unitSpeed`,
  `deriv3_eq_of_unitSpeed`, `deriv4_eq_of_unitSpeed`,
  `frenetTorsion_eq_tripleProduct3_div_norm_sq_of_unitSpeed`.
- `\label{eqn:CurvTors}`: `frenetCurvature_eq_norm_cross3_div`,
  `frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq`.
- `\label{eqn:Envelope}` (eq. (2)): `IsOnEnvelopeSurface`, `IsOnRegressionEdge`, `IsEnvelopeCusp`,
  `normalPlaneFamily`, `osculatingPlaneFamily`, `rectifyingPlaneFamily`,
  `hasDerivAt_normalPlaneFamily`, `hasDerivAt_deriv_normalPlaneFamily`,
  `hasDerivAt_deriv2_normalPlaneFamily`,
  `isOnRegressionEdge_normalPlaneFamily_iff_of_unitSpeed`.
- `\label{evolutes}` (Section 3, p. 4): `isOnRegressionEdge_osculatingPlaneFamily_iff`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2212_09716

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Radius of Curvature and $C^n$ Regularity of the Frenet–Serret Apparatus -/

section CurvatureRadiusAndRegularity

/-- Radius of curvature $r_\gamma(t) = \kappa_\gamma(t)^{-1}$ of $\gamma : \mathbb{R} \to
\mathbb{R}^3$. -/
noncomputable def curvatureRadius (γ : ℝ → ℝ³) (t : ℝ) : ℝ := (frenetCurvature γ t)⁻¹
lemma curvatureRadius_def (γ : ℝ → ℝ³) (t : ℝ) :
    curvatureRadius γ t = (frenetCurvature γ t)⁻¹ := by rfl
@[simp] lemma curvatureRadius_const (x : ℝ³) (t : ℝ) : curvatureRadius (fun _ ↦ x) t = 0 := by
  simp [curvatureRadius_def]

/-- The radius of curvature $r_\gamma(t)$ is nonnegative everywhere. -/
theorem curvatureRadius_nonneg (γ : ℝ → ℝ³) (t : ℝ) : 0 ≤ curvatureRadius γ t := by
  rw [curvatureRadius_def]; exact inv_nonneg.mpr (frenetCurvature_nonneg γ t)

/-- At any parameter where $\kappa_\gamma(t) > 0$, the radius of curvature is strictly positive. -/
theorem curvatureRadius_pos {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    0 < curvatureRadius γ t := by rw [curvatureRadius_def]; exact inv_pos.mpr hκ

/-- At any parameter where $\kappa_\gamma(t) \neq 0$, the radius of curvature is nonzero. -/
theorem curvatureRadius_ne_zero {γ : ℝ → ℝ³} {t : ℝ} (hκ : frenetCurvature γ t ≠ 0) :
    curvatureRadius γ t ≠ 0 := by rw [curvatureRadius_def]; exact inv_ne_zero hκ

/-- Reciprocal identity $\kappa_\gamma(t) \cdot r_\gamma(t) = 1$ when $\kappa_\gamma(t) \neq 0$. -/
theorem frenetCurvature_mul_curvatureRadius {γ : ℝ → ℝ³} {t : ℝ} (hκ : frenetCurvature γ t ≠ 0) :
    frenetCurvature γ t * curvatureRadius γ t = 1 := by
  rw [curvatureRadius_def]; exact mul_inv_cancel₀ hκ

/-- Reciprocal identity $r_\gamma(t) \cdot \kappa_\gamma(t) = 1$ when $\kappa_\gamma(t) \neq 0$. -/
theorem curvatureRadius_mul_frenetCurvature {γ : ℝ → ℝ³} {t : ℝ} (hκ : frenetCurvature γ t ≠ 0) :
    curvatureRadius γ t * frenetCurvature γ t = 1 := by
  rw [curvatureRadius_def]; exact inv_mul_cancel₀ hκ

/-- For a $C^2$ space curve with unit speed near $t$, $r_\gamma(t) = \|\gamma''(t)\|^{-1}$. -/
theorem curvatureRadius_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    curvatureRadius γ t = ‖deriv (deriv γ) t‖⁻¹ := by
  rw [curvatureRadius_def, frenetCurvature_of_unitSpeed hγ hunit]

/-- For $r > 0$, the circular helix $\gamma_{r, h}$ has radius of curvature $(r^2 + h^2) / r$. -/
@[simp, grind =] theorem curvatureRadius_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    curvatureRadius (circularHelix r h) t = (r ^ 2 + h ^ 2) / r := by
  rw [curvatureRadius_def, frenetCurvature_circularHelix hr, inv_div]

private lemma contDiffAt_cross3 {n : ℕ∞ω} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf; have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma contDiffAt_deriv_of_add_two {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) : ContDiffAt ℝ (n + 1) (deriv γ) t :=
  hγ.derivWithin (by rw [add_assoc]; exact le_refl _)

private lemma contDiffAt_deriv2_of_add_two {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) : ContDiffAt ℝ n (deriv (deriv γ)) t :=
  (contDiffAt_deriv_of_add_two hγ).derivWithin (le_refl _)

/-- If $\gamma$ is $C^{n+1}$ at $t$ with $\gamma'(t) \neq 0$, `curveTangent γ` is $C^n$ at $t$. -/
theorem contDiffAt_curveTangent {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 1) γ t) (hreg : deriv γ t ≠ 0) :
    ContDiffAt ℝ n (curveTangent γ) t := by
  rw [funext (curveTangent_def γ)]; have hd := hγ.derivWithin (le_refl _)
  exact ((hd.norm ℝ hreg).inv (norm_ne_zero_iff.mpr hreg)).smul hd

/-- If $\gamma$ is $C^{n+2}$ at $t$ with $\gamma'(t) \neq 0$, `curveNormalAccel γ` is $C^n$. -/
theorem contDiffAt_curveNormalAccel {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) :
    ContDiffAt ℝ n (curveNormalAccel γ) t := by
  rw [funext (curveNormalAccel_def γ)]
  have hd1 := (contDiffAt_deriv_of_add_two hγ).of_le le_self_add
  have hd2 := contDiffAt_deriv2_of_add_two hγ
  exact hd2.sub (((hd1.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))).smul
    ((hd2.inner ℝ hd1).smul hd1))

/-- Frenet-regular $C^{n+2}$ smoothness of `frenetCurvature γ` at $t$. -/
theorem contDiffAt_frenetCurvature {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (frenetCurvature γ) t := by
  rw [funext (frenetCurvature_def γ)]
  have hd1 := (contDiffAt_deriv_of_add_two hγ).of_le le_self_add
  exact ((hd1.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))).mul
    ((contDiffAt_curveNormalAccel hγ hreg).norm ℝ hacc)

/-- Frenet-regular $C^{n+2}$ smoothness of `curvatureRadius γ` at $t$. -/
theorem contDiffAt_curvatureRadius {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (curvatureRadius γ) t := by
  rw [funext (curvatureRadius_def γ)]
  exact (contDiffAt_frenetCurvature hγ hreg hacc).inv (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩).ne'

/-- Frenet-regular $C^{n+2}$ smoothness of `principalNormal γ` at $t$. -/
theorem contDiffAt_principalNormal {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (principalNormal γ) t := by
  rw [funext (principalNormal_def γ)]; have hna := contDiffAt_curveNormalAccel hγ hreg
  exact ((hna.norm ℝ hacc).inv (norm_ne_zero_iff.mpr hacc)).smul hna

/-- Frenet-regular $C^{n+2}$ smoothness of `curveBinormal γ` at $t$. -/
theorem contDiffAt_curveBinormal {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (curveBinormal γ) t := by
  rw [funext (curveBinormal_eq_cross3 γ)]
  have hγ1 : ContDiffAt ℝ ((n + 1) + 1) γ t := by rwa [add_assoc]
  exact contDiffAt_cross3 ((contDiffAt_curveTangent hγ1 hreg).of_le le_self_add)
    (contDiffAt_principalNormal hγ hreg hacc)

/-- Frenet-regular $C^{n+3}$ smoothness of `frenetTorsion γ` at $t$. -/
theorem contDiffAt_frenetTorsion {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 3) γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ContDiffAt ℝ n (frenetTorsion γ) t := by
  rw [funext (frenetTorsion_def γ)]
  have hγ2 : ContDiffAt ℝ ((n + 1) + 2) γ t := by rwa [add_assoc]
  have hd1 := ((contDiffAt_deriv_of_add_two hγ2).of_le le_self_add).of_le le_self_add
  have hinv := ((hd1.norm ℝ hreg).inv (norm_ne_zero_iff.mpr hreg)).neg
  have hdB := (contDiffAt_curveBinormal hγ2 hreg hacc).derivWithin (le_refl _)
  exact hinv.mul (hdB.inner ℝ ((contDiffAt_principalNormal hγ2 hreg hacc).of_le le_self_add))

/-- Derivative of `curvatureRadius` from a given derivative of `frenetCurvature`. -/
theorem hasDerivAt_curvatureRadius_of_hasDerivAt {γ : ℝ → ℝ³} {κ' t : ℝ}
    (hκ' : HasDerivAt (frenetCurvature γ) κ' t) (hκ : frenetCurvature γ t ≠ 0) :
    HasDerivAt (curvatureRadius γ) (-κ' / frenetCurvature γ t ^ 2) t := by
  rw [funext (curvatureRadius_def γ)]; exact hκ'.inv hκ

/-- **Derivative of the radius of curvature** (`HasDerivAt` form): $r' = -\kappa' / \kappa^2$. -/
theorem hasDerivAt_curvatureRadius {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    HasDerivAt (curvatureRadius γ) (-deriv (frenetCurvature γ) t / frenetCurvature γ t ^ 2) t :=
  hasDerivAt_curvatureRadius_of_hasDerivAt
    (((contDiffAt_frenetCurvature (n := 1) hγ hreg hacc).differentiableAt one_ne_zero).hasDerivAt)
    (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩).ne'

/-- **Derivative of the radius of curvature**: $r'_\gamma = -\kappa'_\gamma / \kappa_\gamma^2$. -/
theorem deriv_curvatureRadius {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (curvatureRadius γ) t = -deriv (frenetCurvature γ) t / frenetCurvature γ t ^ 2 :=
  (hasDerivAt_curvatureRadius hγ hreg hacc).deriv

end CurvatureRadiusAndRegularity

/-! ### Section 2: Unit-Speed Frenet Equations, Higher-Order Jets, and Torsion Formulas -/

section UnitSpeedAndTorsionFormulas

/-- At a unit-speed parameter ($\|\gamma'(t)\| = 1$), `curveTangent γ t = deriv γ t`. -/
theorem curveTangent_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (hunit : ‖deriv γ t‖ = 1) :
    curveTangent γ t = deriv γ t := by rw [curveTangent_def, hunit, inv_one, one_smul]

/-- **Unit-speed first Frenet–Serret equation**: $T'_\gamma(t) = \kappa_\gamma(t) N_\gamma(t)$. -/
theorem hasDerivAt_curveTangent_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ‖deriv γ t‖ = 1) :
    HasDerivAt (curveTangent γ) (frenetCurvature γ t • principalNormal γ t) t := by
  have hreg : deriv γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  simpa [hunit] using hasDerivAt_curveTangent hγ hreg

/-- **Chain-rule unit-speed first Frenet–Serret equation**:
$(T_\gamma \circ \varphi)'(s) = (\varphi' \kappa_\gamma(\varphi(s))) N_\gamma(\varphi(s))$. -/
theorem hasDerivAt_curveTangent_comp_unitSpeed {γ : ℝ → ℝ³} {φ : ℝ → ℝ} {φ' s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (φ s)) (hunit : ‖deriv γ (φ s)‖ = 1) (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun u ↦ curveTangent γ (φ u))
      ((φ' * frenetCurvature γ (φ s)) • principalNormal γ (φ s)) s :=
  ((hasDerivAt_curveTangent_of_unitSpeed hγ hunit).scomp s hφ).congr_deriv (smul_smul _ _ _)

/-- **Unit-speed second Frenet–Serret equation**:
$N'_\gamma(t) = -\kappa_\gamma(t) T_\gamma(t) + \tau_\gamma(t) B_\gamma(t)$. -/
theorem hasDerivAt_principalNormal_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (principalNormal γ)
      (-frenetCurvature γ t • curveTangent γ t + frenetTorsion γ t • curveBinormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  simpa [hunit] using hasDerivAt_principalNormal hγ hreg hacc

/-- **Unit-speed third Frenet–Serret equation**: $B'_\gamma(t) = -\tau_\gamma(t) N_\gamma(t)$. -/
theorem hasDerivAt_curveBinormal_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (curveBinormal γ) (-frenetTorsion γ t • principalNormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  simpa [hunit] using hasDerivAt_curveBinormal hγ hreg hacc

/-- **Second-derivative Frenet expansion** for unit speed near $t$:
$\gamma''(t) = \kappa_\gamma(t) N_\gamma(t)$. -/
theorem deriv_deriv_eq_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    deriv (deriv γ) t = frenetCurvature γ t • principalNormal γ t := by
  rw [frenetCurvature_of_unitSpeed hγ hunit, principalNormal_def,
    curveNormalAccel_of_unitSpeed hγ hunit]
  by_cases h0 : deriv (deriv γ) t = 0
  · simp [h0]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]

/-- **Third-derivative Frenet expansion**:
$\gamma''' = -\kappa^2 T_\gamma + \kappa' N_\gamma + (\kappa \tau) B_\gamma$. -/
theorem deriv3_eq_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    deriv (deriv (deriv γ)) t =
      -(frenetCurvature γ t ^ 2) • curveTangent γ t +
        deriv (frenetCurvature γ) t • principalNormal γ t +
        (frenetCurvature γ t * frenetTorsion γ t) • curveBinormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hev : deriv (deriv γ) =ᶠ[𝓝 t] fun s ↦ frenetCurvature γ s • principalNormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds] with s hs3 hs_unit
    exact deriv_deriv_eq_of_unitSpeed (hs3.of_le (by norm_num)) hs_unit
  have hκ_has : HasDerivAt (frenetCurvature γ) (deriv (frenetCurvature γ) t) t :=
    ((contDiffAt_frenetCurvature (n := 1) hγ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ hunit.self_of_nhds hκ
  refine (((hκ_has.smul hN_has).congr_of_eventuallyEq hev).congr_deriv ?_).deriv
  simp only [smul_add, smul_smul, smul_neg, neg_smul, ← sq]; abel

/-- **Fourth-derivative Frenet expansion**: $\gamma'''' = (-3 \kappa \kappa') T_\gamma +
(\kappa'' - \kappa^3 - \kappa \tau^2) N_\gamma + (2 \kappa' \tau + \kappa \tau') B_\gamma$. -/
theorem deriv4_eq_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    deriv (deriv (deriv (deriv γ))) t =
      (-3 * frenetCurvature γ t * deriv (frenetCurvature γ) t) • curveTangent γ t +
        (deriv (deriv (frenetCurvature γ)) t - frenetCurvature γ t ^ 3 -
          frenetCurvature γ t * frenetTorsion γ t ^ 2) • principalNormal γ t +
        (2 * deriv (frenetCurvature γ) t * frenetTorsion γ t +
          frenetCurvature γ t * deriv (frenetTorsion γ) t) • curveBinormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  have hκ_c2 : ContDiffAt ℝ 2 (frenetCurvature γ) t :=
    contDiffAt_frenetCurvature (n := 2) hγ hreg hacc
  have hev : deriv (deriv (deriv γ)) =ᶠ[𝓝 t] fun s ↦
      -(frenetCurvature γ s ^ 2) • curveTangent γ s +
        deriv (frenetCurvature γ) s • principalNormal γ s +
        (frenetCurvature γ s * frenetTorsion γ s) • curveBinormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds,
      hκ_c2.continuousAt.eventually (lt_mem_nhds hκ)] with s hs4 hs_unit hs_κ
    exact deriv3_eq_of_unitSpeed (hs4.of_le (by norm_num)) hs_unit hs_κ
  have hκ_has := (hκ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdκ_has := ((hκ_c2.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt
  have hτ_has := ((contDiffAt_frenetTorsion (n := 1) hγ hreg hacc).differentiableAt
    one_ne_zero).hasDerivAt
  have hT_has := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  have hB_has := hasDerivAt_curveBinormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  have hsum := ((((hκ_has.pow 2).fun_neg.smul hT_has).add (hdκ_has.smul hN_has)).add
    ((hκ_has.mul hτ_has).smul hB_has)).congr_of_eventuallyEq
    (hev.trans (Eventually.of_forall fun _ ↦ rfl))
  refine (hsum.congr_deriv ?_).deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_add,
    smul_smul, neg_smul, smul_neg]
  module

/-- Cross-product formula $\kappa_\gamma(t) = \|\gamma'(t) \times \gamma''(t)\| / \|\gamma'(t)\|^3$
in `InnerProductGeometry.cross3` notation. -/
theorem frenetCurvature_eq_norm_cross3_div (γ : ℝ → ℝ³) (t : ℝ) :
    frenetCurvature γ t = ‖cross3 (deriv γ t) (deriv (deriv γ) t)‖ / ‖deriv γ t‖ ^ 3 := by
  rw [frenetCurvature_eq_norm_crossProduct_div, cross3_def]

/-- **Arbitrary-speed scalar-triple-product formula for torsion**:
$\tau_\gamma(t) = [\gamma'(t), \gamma''(t), \gamma'''(t)] / \|\gamma'(t) \times \gamma''(t)\|^2$. -/
theorem frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetTorsion γ t =
      tripleProduct3 (deriv γ t) (deriv (deriv γ) t) (deriv (deriv (deriv γ)) t) /
        ‖cross3 (deriv γ t) (deriv (deriv γ) t)‖ ^ 2 := by
  rw [frenetTorsion_eq_inner_crossProduct_div hγ hreg hacc, tripleProduct3_eq_inner_cross3_left,
    cross3_def]

/-- **Unit-speed scalar-triple-product formula for torsion**:
$\tau_\gamma(t) = [\gamma'(t), \gamma''(t), \gamma'''(t)] / \|\gamma''(t)\|^2$. -/
theorem frenetTorsion_eq_tripleProduct3_div_norm_sq_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    frenetTorsion γ t =
      tripleProduct3 (deriv γ t) (deriv (deriv γ) t) (deriv (deriv (deriv γ)) t) /
        ‖deriv (deriv γ) t‖ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq hγ hreg hacc]
  have horth : ⟪deriv γ t, deriv (deriv γ) t⟫ = 0 := by
    rw [real_inner_comm, inner_deriv_deriv_of_unitSpeed (hγ.of_le (by norm_num)) hunit]
  rw [norm_cross3_sq, hunit.self_of_nhds, horth, one_pow, one_mul, zero_pow two_ne_zero, sub_zero]

end UnitSpeedAndTorsionFormulas

/-! ### Section 3: Osculating, Normal, and Rectifying Planes -/

section CanonicalPlanes

private lemma orthogonal_span_singleton_eq_span_pair {u v w : ℝ³} (hf : IsRightHandedFrame3 u v w) :
    (Submodule.span ℝ {w})ᗮ = Submodule.span ℝ {u, v} := by
  ext x; rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  refine ⟨fun hxw ↦ ?_, fun hx ↦ ?_⟩
  · have hexp := hf.eq_inner_smul_add x
    rw [real_inner_comm x w, hxw, zero_smul, add_zero] at hexp; rw [hexp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hx
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact hf.inner_t_b
    · rw [Set.mem_singleton_iff.mp hy']; exact hf.inner_n_b

/-- The **osculating plane** of $\gamma$ at $t$: affine plane through $\gamma(t)$ orthogonal to
$B_\gamma(t)$. -/
noncomputable def osculatingPlane (γ : ℝ → ℝ³) (t : ℝ) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveBinormal γ t})ᗮ
lemma osculatingPlane_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingPlane γ t = AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveBinormal γ t})ᗮ := by
  rfl
@[simp, grind =] theorem mem_osculatingPlane_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ osculatingPlane γ t ↔ ⟪P - γ t, curveBinormal γ t⟫ = 0 := by
  rw [osculatingPlane_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- At a Frenet-regular point, `osculatingPlane γ t` is spanned by $T_\gamma(t)$ and $N_\gamma(t)$
through $\gamma(t)$. -/
theorem osculatingPlane_eq_mk' {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    osculatingPlane γ t =
      AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveTangent γ t, principalNormal γ t}) := by
  rw [osculatingPlane_def,
    orthogonal_span_singleton_eq_span_pair (isRightHandedFrame3_frenetFrame hreg hacc)]

/-- The **normal plane** of $\gamma$ at $t$: affine plane through $\gamma(t)$ orthogonal to
$T_\gamma(t)$. -/
noncomputable def normalPlane (γ : ℝ → ℝ³) (t : ℝ) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveTangent γ t})ᗮ
lemma normalPlane_def (γ : ℝ → ℝ³) (t : ℝ) :
    normalPlane γ t = AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveTangent γ t})ᗮ := by rfl
@[simp, grind =] theorem mem_normalPlane_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ normalPlane γ t ↔ ⟪P - γ t, curveTangent γ t⟫ = 0 := by
  rw [normalPlane_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- At a regular parameter, $P \in \mathrm{normalPlane}\,\gamma\,t \leftrightarrow
\langle \gamma'(t), P - \gamma(t) \rangle = 0$. -/
theorem mem_normalPlane_iff_inner_deriv {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} (hreg : deriv γ t ≠ 0) :
    P ∈ normalPlane γ t ↔ ⟪deriv γ t, P - γ t⟫ = 0 := by
  rw [mem_normalPlane_iff, curveTangent_def, real_inner_smul_right, real_inner_comm (P - γ t)]
  exact mul_eq_zero_iff_left (inv_ne_zero (norm_ne_zero_iff.mpr hreg))

/-- At a Frenet-regular point, `normalPlane γ t` is spanned by $N_\gamma(t)$ and $B_\gamma(t)$
through $\gamma(t)$. -/
theorem normalPlane_eq_mk' {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    normalPlane γ t =
      AffineSubspace.mk' (γ t) (Submodule.span ℝ {principalNormal γ t, curveBinormal γ t}) := by
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hf_cyc := (isRightHandedFrame3_iff (principalNormal γ t) (curveBinormal γ t)
    (curveTangent γ t)).mpr ⟨hf.norm_n, hf.norm_b, hf.inner_n_b, hf.cross3_n_b.symm⟩
  rw [normalPlane_def, orthogonal_span_singleton_eq_span_pair hf_cyc]

/-- The **rectifying plane** of $\gamma$ at $t$: affine plane through $\gamma(t)$ orthogonal to
$N_\gamma(t)$. -/
noncomputable def rectifyingPlane (γ : ℝ → ℝ³) (t : ℝ) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (γ t) (Submodule.span ℝ {principalNormal γ t})ᗮ
lemma rectifyingPlane_def (γ : ℝ → ℝ³) (t : ℝ) :
    rectifyingPlane γ t = AffineSubspace.mk' (γ t) (Submodule.span ℝ {principalNormal γ t})ᗮ := by
  rfl
@[simp, grind =] theorem mem_rectifyingPlane_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ rectifyingPlane γ t ↔ ⟪P - γ t, principalNormal γ t⟫ = 0 := by
  rw [rectifyingPlane_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- At a Frenet-regular point, `rectifyingPlane γ t` is spanned by $T_\gamma(t)$ and $B_\gamma(t)$
through $\gamma(t)$. -/
theorem rectifyingPlane_eq_mk' {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    rectifyingPlane γ t =
      AffineSubspace.mk' (γ t) (Submodule.span ℝ {curveTangent γ t, curveBinormal γ t}) := by
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hf_cyc := (isRightHandedFrame3_iff (curveBinormal γ t) (curveTangent γ t)
    (principalNormal γ t)).mpr ⟨hf.norm_b, hf.norm_t, hf.inner_b_t, hf.cross3_b_t.symm⟩
  rw [rectifyingPlane_def, orthogonal_span_singleton_eq_span_pair hf_cyc, Set.pair_comm]

end CanonicalPlanes

/-! ### Section 4: One-Parameter Plane Family Envelopes and Regression Edges -/

section PlaneFamilyEnvelopes

/-- Envelope surface condition $F(P, t) = 0 \wedge \partial_t F(P, t) = 0$. -/
def IsOnEnvelopeSurface (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) : Prop := F P t = 0 ∧ deriv (F P) t = 0
lemma isOnEnvelopeSurface_def (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) :
    IsOnEnvelopeSurface F P t = (F P t = 0 ∧ deriv (F P) t = 0) := by rfl
@[simp, grind =] lemma isOnEnvelopeSurface_iff {F : ℝ³ → ℝ → ℝ} {P : ℝ³} {t : ℝ} :
    IsOnEnvelopeSurface F P t ↔ F P t = 0 ∧ deriv (F P) t = 0 := by rfl

/-- Regression edge condition $F(P, t) = \partial_t F(P, t) = \partial_t^2 F(P, t) = 0$. -/
def IsOnRegressionEdge (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) : Prop :=
  IsOnEnvelopeSurface F P t ∧ deriv (deriv (F P)) t = 0
lemma isOnRegressionEdge_def (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) :
    IsOnRegressionEdge F P t = (IsOnEnvelopeSurface F P t ∧ deriv (deriv (F P)) t = 0) := by rfl
@[simp, grind =] lemma isOnRegressionEdge_iff {F : ℝ³ → ℝ → ℝ} {P : ℝ³} {t : ℝ} :
    IsOnRegressionEdge F P t ↔ F P t = 0 ∧ deriv (F P) t = 0 ∧ deriv (deriv (F P)) t = 0 := by
  rw [isOnRegressionEdge_def, isOnEnvelopeSurface_def, and_assoc]

/-- Every point on the regression edge at $t$ lies on the envelope surface at $t$. -/
theorem IsOnRegressionEdge.isOnEnvelopeSurface {F : ℝ³ → ℝ → ℝ} {P : ℝ³} {t : ℝ}
    (h : IsOnRegressionEdge F P t) : IsOnEnvelopeSurface F P t := by
  rw [isOnRegressionEdge_def] at h; exact h.1

/-- Cuspidal locus condition $F = \partial_t F = \partial_t^2 F = \partial_t^3 F = 0$. -/
def IsEnvelopeCusp (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) : Prop :=
  IsOnRegressionEdge F P t ∧ deriv (deriv (deriv (F P))) t = 0
lemma isEnvelopeCusp_def (F : ℝ³ → ℝ → ℝ) (P : ℝ³) (t : ℝ) :
    IsEnvelopeCusp F P t = (IsOnRegressionEdge F P t ∧ deriv (deriv (deriv (F P))) t = 0) := by rfl
@[simp, grind =] lemma isEnvelopeCusp_iff {F : ℝ³ → ℝ → ℝ} {P : ℝ³} {t : ℝ} :
    IsEnvelopeCusp F P t ↔ F P t = 0 ∧ deriv (F P) t = 0 ∧ deriv (deriv (F P)) t = 0 ∧
      deriv (deriv (deriv (F P))) t = 0 := by
  rw [isEnvelopeCusp_def, isOnRegressionEdge_iff, and_assoc, and_assoc]

/-- Every cuspidal point of the regression edge lies on the regression edge. -/
theorem IsEnvelopeCusp.isOnRegressionEdge {F : ℝ³ → ℝ → ℝ} {P : ℝ³} {t : ℝ}
    (h : IsEnvelopeCusp F P t) : IsOnRegressionEdge F P t := by
  rw [isEnvelopeCusp_def] at h; exact h.1

/-- Defining equation $F(P, t) = \langle \gamma'(t), P - \gamma(t) \rangle$ of normal planes. -/
noncomputable def normalPlaneFamily (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) : ℝ := ⟪deriv γ t, P - γ t⟫
lemma normalPlaneFamily_def (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) :
    normalPlaneFamily γ P t = ⟪deriv γ t, P - γ t⟫ := by rfl
theorem normalPlaneFamily_eq_zero_iff {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    normalPlaneFamily γ P t = 0 ↔ P ∈ normalPlane γ t := by
  rw [normalPlaneFamily_def, mem_normalPlane_iff_inner_deriv hreg]

/-- Defining equation $F(P, t) = \langle B_\gamma(t), P - \gamma(t) \rangle$ of osculating
planes. -/
noncomputable def osculatingPlaneFamily (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) : ℝ :=
  ⟪curveBinormal γ t, P - γ t⟫
lemma osculatingPlaneFamily_def (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) :
    osculatingPlaneFamily γ P t = ⟪curveBinormal γ t, P - γ t⟫ := by rfl
theorem osculatingPlaneFamily_eq_zero_iff {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ} :
    osculatingPlaneFamily γ P t = 0 ↔ P ∈ osculatingPlane γ t := by
  rw [osculatingPlaneFamily_def, mem_osculatingPlane_iff, real_inner_comm]

/-- Defining equation $F(P, t) = \langle N_\gamma(t), P - \gamma(t) \rangle$ of rectifying
planes. -/
noncomputable def rectifyingPlaneFamily (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) : ℝ :=
  ⟪principalNormal γ t, P - γ t⟫
lemma rectifyingPlaneFamily_def (γ : ℝ → ℝ³) (P : ℝ³) (t : ℝ) :
    rectifyingPlaneFamily γ P t = ⟪principalNormal γ t, P - γ t⟫ := by rfl
theorem rectifyingPlaneFamily_eq_zero_iff {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ} :
    rectifyingPlaneFamily γ P t = 0 ↔ P ∈ rectifyingPlane γ t := by
  rw [rectifyingPlaneFamily_def, mem_rectifyingPlane_iff, real_inner_comm]

/-- **First parameter derivative of `normalPlaneFamily`**:
$\partial_t F(P, t) = \langle \gamma''(t), P - \gamma(t) \rangle - \|\gamma'(t)\|^2$. -/
theorem hasDerivAt_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³) (hγ : ContDiffAt ℝ 2 γ t) :
    HasDerivAt (normalPlaneFamily γ P) (⟪deriv (deriv γ) t, P - γ t⟫ - ‖deriv γ t‖ ^ 2) t := by
  rw [funext (normalPlaneFamily_def γ P)]
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd1 := ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine (hd1.inner ℝ (hd0.const_sub P)).congr_deriv ?_
  rw [inner_neg_right, real_inner_self_eq_norm_sq]; ring

/-- **First parameter derivative of `normalPlaneFamily`** (`deriv` form). -/
theorem deriv_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³) (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (normalPlaneFamily γ P) t = ⟪deriv (deriv γ) t, P - γ t⟫ - ‖deriv γ t‖ ^ 2 :=
  (hasDerivAt_normalPlaneFamily P hγ).deriv

/-- **Unit-speed first derivative of `normalPlaneFamily`**: $\partial_t F(P, t) =
\langle \gamma''(t), P - \gamma(t) \rangle - 1$. -/
theorem hasDerivAt_normalPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ‖deriv γ t‖ = 1) :
    HasDerivAt (normalPlaneFamily γ P) (⟪deriv (deriv γ) t, P - γ t⟫ - 1) t := by
  simpa [hunit] using hasDerivAt_normalPlaneFamily P hγ

/-- **Second parameter derivative of `normalPlaneFamily`**: $\partial_t^2 F(P, t) =
\langle \gamma'''(t), P - \gamma(t) \rangle - 3 \langle \gamma''(t), \gamma'(t) \rangle$. -/
theorem hasDerivAt_deriv_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    HasDerivAt (deriv (normalPlaneFamily γ P))
      (⟪deriv (deriv (deriv γ)) t, P - γ t⟫ - 3 * ⟪deriv (deriv γ) t, deriv γ t⟫) t := by
  have hev : deriv (normalPlaneFamily γ P) =ᶠ[𝓝 t]
      fun s ↦ ⟪deriv (deriv γ) s, P - γ s⟫ - ‖deriv γ s‖ ^ 2 := by
    filter_upwards [hγ.eventually (by simp)] with s hs3
    exact deriv_normalPlaneFamily P (hs3.of_le (by norm_num))
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd1c : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hd1 := (hd1c.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := ((hd1c.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine (((hd2.inner ℝ (hd0.const_sub P)).sub hd1.norm_sq).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [inner_neg_right, real_inner_comm (deriv γ t)]; ring

theorem deriv2_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (normalPlaneFamily γ P)) t =
      ⟪deriv (deriv (deriv γ)) t, P - γ t⟫ - 3 * ⟪deriv (deriv γ) t, deriv γ t⟫ :=
  (hasDerivAt_deriv_normalPlaneFamily P hγ).deriv

/-- **Unit-speed second derivative of `normalPlaneFamily`**:
$\partial_t^2 F(P, t) = \langle \gamma'''(t), P - \gamma(t) \rangle$. -/
theorem hasDerivAt_deriv_normalPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    HasDerivAt (deriv (normalPlaneFamily γ P)) ⟪deriv (deriv (deriv γ)) t, P - γ t⟫ t := by
  simpa [inner_deriv_deriv_of_unitSpeed (hγ.of_le (by norm_num)) hunit] using
    hasDerivAt_deriv_normalPlaneFamily P hγ

/-- **Third parameter derivative of `normalPlaneFamily`**: $\partial_t^3 F(P, t) =
\langle \gamma''''(t), P - \gamma(t) \rangle - 4 \langle \gamma''', \gamma' \rangle -
3 \|\gamma''\|^2$. -/
theorem hasDerivAt_deriv2_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 4 γ t) :
    HasDerivAt (deriv (deriv (normalPlaneFamily γ P)))
      (⟪deriv (deriv (deriv (deriv γ))) t, P - γ t⟫ -
        4 * ⟪deriv (deriv (deriv γ)) t, deriv γ t⟫ - 3 * ‖deriv (deriv γ) t‖ ^ 2) t := by
  have hev : deriv (deriv (normalPlaneFamily γ P)) =ᶠ[𝓝 t]
      fun s ↦ ⟪deriv (deriv (deriv γ)) s, P - γ s⟫ - 3 * ⟪deriv (deriv γ) s, deriv γ s⟫ := by
    filter_upwards [hγ.eventually (by simp)] with s hs4
    exact deriv2_normalPlaneFamily P (hs4.of_le (by norm_num))
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd1_c : ContDiffAt ℝ 3 (deriv γ) t := hγ.derivWithin (m := 3) (by norm_num)
  have hd2_c : ContDiffAt ℝ 2 (deriv (deriv γ)) t := hd1_c.derivWithin (m := 2) (by norm_num)
  have hd3 := ((hd2_c.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 := (hd1_c.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (hd2_c.differentiableAt (by norm_num)).hasDerivAt
  refine (((hd3.inner ℝ (hd0.const_sub P)).sub
    ((hd2.inner ℝ hd1).const_mul 3)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [inner_neg_right, real_inner_self_eq_norm_sq]; ring

theorem deriv3_normalPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³) (hγ : ContDiffAt ℝ 4 γ t) :
    deriv (deriv (deriv (normalPlaneFamily γ P))) t =
      ⟪deriv (deriv (deriv (deriv γ))) t, P - γ t⟫ -
        4 * ⟪deriv (deriv (deriv γ)) t, deriv γ t⟫ - 3 * ‖deriv (deriv γ) t‖ ^ 2 :=
  (hasDerivAt_deriv2_normalPlaneFamily P hγ).deriv

/-- **Unit-speed third derivative of `normalPlaneFamily`**:
$\partial_t^3 F(P, t) = \langle \gamma''''(t), P - \gamma(t) \rangle + \kappa_\gamma(t)^2$. -/
theorem hasDerivAt_deriv2_normalPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    HasDerivAt (deriv (deriv (normalPlaneFamily γ P)))
      (⟪deriv (deriv (deriv (deriv γ))) t, P - γ t⟫ + frenetCurvature γ t ^ 2) t := by
  have hd1_c : ContDiffAt ℝ 3 (deriv γ) t := hγ.derivWithin (m := 3) (by norm_num)
  have hd2_c : ContDiffAt ℝ 2 (deriv (deriv γ)) t := hd1_c.derivWithin (m := 2) (by norm_num)
  have hd1 := (hd1_c.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (hd2_c.differentiableAt (by norm_num)).hasDerivAt
  have horth_ev : (fun s ↦ ⟪deriv (deriv γ) s, deriv γ s⟫) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds] with s hs4 hs_unit
    exact inner_deriv_deriv_of_unitSpeed (hs4.of_le (by norm_num)) hs_unit
  have hrel := (hd2.inner ℝ hd1).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq horth_ev)
  have hκu := frenetCurvature_of_unitSpeed (hγ.of_le (by norm_num)) hunit
  rw [real_inner_self_eq_norm_sq, ← hκu] at hrel
  refine (hasDerivAt_deriv2_normalPlaneFamily P hγ).congr_deriv ?_
  rw [← hκu]; linarith

/-- **Unit-speed normal-plane regression edge system**: $P$ lies on the regression edge of
`normalPlaneFamily γ` at $t$ iff $\langle \gamma'(t), P - \gamma(t) \rangle = 0$,
$\langle \gamma''(t), P - \gamma(t) \rangle = 1$, and
$\langle \gamma'''(t), P - \gamma(t) \rangle = 0$. -/
theorem isOnRegressionEdge_normalPlaneFamily_iff_of_unitSpeed {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    IsOnRegressionEdge (normalPlaneFamily γ) P t ↔
      ⟪deriv γ t, P - γ t⟫ = 0 ∧
        ⟪deriv (deriv γ) t, P - γ t⟫ = 1 ∧
        ⟪deriv (deriv (deriv γ)) t, P - γ t⟫ = 0 := by
  rw [isOnRegressionEdge_iff, normalPlaneFamily_def,
    (hasDerivAt_normalPlaneFamily_of_unitSpeed P (hγ.of_le (by norm_num)) hunit.self_of_nhds).deriv,
    (hasDerivAt_deriv_normalPlaneFamily_of_unitSpeed P hγ hunit).deriv, sub_eq_zero]

/-- **First parameter derivative of `rectifyingPlaneFamily`**: $\partial_t F(P, t) = \|\gamma'(t)\|
\langle -\kappa_\gamma(t) T_\gamma(t) + \tau_\gamma(t) B_\gamma(t), P - \gamma(t) \rangle$. -/
theorem hasDerivAt_rectifyingPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    HasDerivAt (rectifyingPlaneFamily γ P) (‖deriv γ t‖ *
      ⟪-frenetCurvature γ t • curveTangent γ t + frenetTorsion γ t • curveBinormal γ t,
        P - γ t⟫) t := by
  rw [funext (rectifyingPlaneFamily_def γ P)]
  have hN := hasDerivAt_principalNormal hγ hreg hacc
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  refine (hN.inner ℝ (hd0.const_sub P)).congr_deriv ?_
  have hNd : ⟪principalNormal γ t, -deriv γ t⟫ = 0 := by
    rw [inner_neg_right, principalNormal_def, real_inner_smul_left, inner_curveNormalAccel_deriv,
      mul_zero, neg_zero]
  rw [hNd, zero_add]; simp only [inner_add_left, real_inner_smul_left]; ring

/-- **Unit-speed first derivative of `rectifyingPlaneFamily`**. -/
theorem hasDerivAt_rectifyingPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (rectifyingPlaneFamily γ P)
      ⟪-frenetCurvature γ t • curveTangent γ t + frenetTorsion γ t • curveBinormal γ t,
        P - γ t⟫ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  simpa [hunit] using hasDerivAt_rectifyingPlaneFamily P hγ hreg hacc

/-- **Unit-speed second derivative of `rectifyingPlaneFamily`**:
$F'' = \kappa + \langle -\kappa' T - (\kappa^2 + \tau^2) N + \tau' B, P - \gamma\rangle$. -/
theorem hasDerivAt_deriv_rectifyingPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (deriv (rectifyingPlaneFamily γ P)) (frenetCurvature γ t +
      ⟪-deriv (frenetCurvature γ) t • curveTangent γ t -
          (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) • principalNormal γ t +
          deriv (frenetTorsion γ) t • curveBinormal γ t, P - γ t⟫) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  have hκ_c2 : ContDiffAt ℝ 2 (frenetCurvature γ) t :=
    contDiffAt_frenetCurvature (n := 2) hγ hreg hacc
  have hev : deriv (rectifyingPlaneFamily γ P) =ᶠ[𝓝 t] fun s ↦
      ⟪-frenetCurvature γ s • curveTangent γ s + frenetTorsion γ s • curveBinormal γ s,
        P - γ s⟫ := by
    filter_upwards [hγ.eventually (by simp), hunit,
      hκ_c2.continuousAt.eventually (lt_mem_nhds hκ)] with s hs4 hs_u hs_κ
    exact (hasDerivAt_rectifyingPlaneFamily_of_unitSpeed P (hs4.of_le (by norm_num)) hs_u
      hs_κ).deriv
  have hκ_has := (hκ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hτ_has := ((contDiffAt_frenetTorsion (n := 1) hγ hreg hacc).differentiableAt
    one_ne_zero).hasDerivAt
  have hT_has := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  have hB_has := hasDerivAt_curveBinormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hvec : HasDerivAt
      (fun s ↦ -frenetCurvature γ s • curveTangent γ s + frenetTorsion γ s • curveBinormal γ s)
      ((-frenetCurvature γ t • (frenetCurvature γ t • principalNormal γ t) +
          -deriv (frenetCurvature γ) t • curveTangent γ t) +
        (frenetTorsion γ t • (-frenetTorsion γ t • principalNormal γ t) +
          deriv (frenetTorsion γ) t • curveBinormal γ t)) t :=
    (hκ_has.fun_neg.smul hT_has).add (hτ_has.smul hB_has)
  refine ((hvec.inner ℝ (hd0.const_sub P)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← curveTangent_of_unitSpeed hunit.self_of_nhds]
  simp only [inner_add_left, inner_sub_left, inner_neg_right, real_inner_smul_left,
    inner_curveBinormal_curveTangent, real_inner_self_eq_norm_sq, norm_curveTangent hreg]; ring

/-- **First parameter derivative of `osculatingPlaneFamily`**:
$\partial_t F(P, t) = -(\|\gamma'\| \tau_\gamma) \langle N_\gamma(t), P - \gamma(t) \rangle$. -/
theorem hasDerivAt_osculatingPlaneFamily {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    HasDerivAt (osculatingPlaneFamily γ P)
      (-(‖deriv γ t‖ * frenetTorsion γ t) * ⟪principalNormal γ t, P - γ t⟫) t := by
  rw [funext (osculatingPlaneFamily_def γ P)]
  have hB := hasDerivAt_curveBinormal hγ hreg hacc
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  refine (hB.inner ℝ (hd0.const_sub P)).congr_deriv ?_
  have hdv : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
    rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  rw [inner_neg_right, hdv, real_inner_smul_right, inner_curveBinormal_curveTangent, mul_zero,
    neg_zero, zero_add, real_inner_smul_left]

/-- **Unit-speed first derivative of `osculatingPlaneFamily`**. -/
theorem hasDerivAt_osculatingPlaneFamily_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ‖deriv γ t‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (osculatingPlaneFamily γ P)
      (-frenetTorsion γ t * ⟪principalNormal γ t, P - γ t⟫) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  simpa [hunit] using hasDerivAt_osculatingPlaneFamily P hγ hreg hacc

private lemma hasDerivAt_mul_of_eq_zero {f g : ℝ → ℝ} {g' t : ℝ}
    (hf : ContinuousAt f t) (hg : HasDerivAt g g' t) (hg0 : g t = 0) :
    HasDerivAt (fun s ↦ f s * g s) (f t * g') t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl : slope (fun s ↦ f s * g s) t = fun s ↦ f s * slope g t s := by
    ext s; simp [slope_def_field, hg0, mul_div_assoc]
  rw [hsl]; exact (hf.tendsto.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp hg)

/-- **Regression edge of osculating planes is the curve itself**: for a $C^3$ space curve $\gamma$
with unit speed near $t$, $\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$,
$P$ lies on the regression edge of `osculatingPlaneFamily γ` at $t$ iff $P = \gamma(t)$. -/
theorem isOnRegressionEdge_osculatingPlaneFamily_iff {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    IsOnRegressionEdge (osculatingPlaneFamily γ) P t ↔ P = γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hκ_cont : ContinuousAt (frenetCurvature γ) t :=
    (contDiffAt_frenetCurvature (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hτ_cont : ContinuousAt (fun s ↦ -frenetTorsion γ s) t :=
    (contDiffAt_frenetTorsion (n := 0) hγ hreg hacc).continuousAt.neg
  have hev_d1 : deriv (osculatingPlaneFamily γ P) =ᶠ[𝓝 t]
      fun s ↦ -frenetTorsion γ s * rectifyingPlaneFamily γ P s := by
    filter_upwards [hγ.eventually (by simp), hunit,
      hκ_cont.eventually (lt_mem_nhds hκ)] with s hs3 hs_u hs_κ
    rw [rectifyingPlaneFamily_def]
    exact (hasDerivAt_osculatingPlaneFamily_of_unitSpeed P hs3 hs_u hs_κ).deriv
  have hrect_has := hasDerivAt_rectifyingPlaneFamily_of_unitSpeed P hγ hunit.self_of_nhds hκ
  refine ⟨fun hreg_edge ↦ ?_, fun hP ↦ ?_⟩
  · rcases isOnRegressionEdge_iff.mp hreg_edge with ⟨hF0, hF1, hF2⟩
    rw [osculatingPlaneFamily_def] at hF0
    rw [(hasDerivAt_osculatingPlaneFamily_of_unitSpeed P hγ hunit.self_of_nhds hκ).deriv] at hF1
    have hNP := (mul_eq_zero.mp hF1).resolve_left (neg_ne_zero.mpr hτ)
    have hF2_has := (hasDerivAt_mul_of_eq_zero hτ_cont hrect_has
      (by rwa [rectifyingPlaneFamily_def])).congr_of_eventuallyEq hev_d1
    have hprod0 := hF2_has.deriv.symm.trans hF2
    have hin0 := (mul_eq_zero.mp hprod0).resolve_left (neg_ne_zero.mpr hτ)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hF0, mul_zero, add_zero,
      neg_mul, neg_eq_zero] at hin0
    have hTP := (mul_eq_zero.mp hin0).resolve_left hκ.ne'
    have hexp := hf.eq_inner_smul_add (P - γ t)
    rw [hTP, hNP, hF0, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hexp
    exact sub_eq_zero.mp hexp
  · subst hP
    rw [isOnRegressionEdge_iff, osculatingPlaneFamily_def, sub_self, inner_zero_right,
      (hasDerivAt_osculatingPlaneFamily_of_unitSpeed (γ t) hγ hunit.self_of_nhds hκ).deriv,
      sub_self, inner_zero_right, mul_zero]
    have hF2_has := (hasDerivAt_mul_of_eq_zero hτ_cont hrect_has
      (by simp [rectifyingPlaneFamily_def])).congr_of_eventuallyEq hev_d1
    exact ⟨rfl, rfl, hF2_has.deriv.trans (by simp)⟩

end PlaneFamilyEnvelopes

end Papers.arxiv_2212_09716
