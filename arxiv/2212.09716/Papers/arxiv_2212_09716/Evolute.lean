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

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Papers.arxiv_2212_09716.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Evolutes, Osculating Spheres, Singularities, and Interior/Exterior Points

Section 3 core results on space-curve evolutes from D. Fuchs, I. Izmestiev, M. Raffaelli,
G. Szewieczek, and S. Tabachnikov, *Differential geometry of space curves: forgotten chapters*
(`arXiv:2212.09716v1`, `evolutes8.tex`, lines 115–280):

1. **Equation of the evolute**: `spaceEvolute`, normal-plane and Frenet-coordinate identities,
   characterization as the regression edge of the normal-plane family, and $C^n$ regularity.
2. **Osculating spheres and three neighboring normal planes**: `osculatingSphereRadius`,
   `osculatingSphere`, order-$3$ sphere contact (`IsOsculatingSphere`), uniqueness of the osculating
   sphere (establishing both center = `spaceEvolute` and $R^2 = r^2 + (r'/\tau)^2$), and the limit
   of intersections of three neighboring normal planes at $t - \varepsilon, t, t + \varepsilon$.
3. **Singularities of the evolute, spherical curves, and conformal torsion**: `evoluteSpeedFactor`
   ($\sigma = r\tau + (r'/\tau)'$), the derivative $e' = \sigma B$, cusp characterizations,
   $(R^2)' = 2 (r'/\tau) \sigma$, non-cuspidal extrema of $R$ with $r' = 0$ (witnessed on circular
   helices), spherical-curve characterization on open intervals, and `conformalTorsion`.
4. **Interior and exterior points**: the third derivative of `normalPlaneFamily` at `spaceEvolute`,
   the scalar triple product $[T, T'', T'''] = \kappa^3 \tau^2 \sigma + \kappa^4 \tau$, local
   exterior/interior criteria in terms of $\sigma \tau$, and the circular helix witness.

## Main declarations

- `spaceEvolute`, `isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute`,
  `contDiffAt_spaceEvolute`.
- `osculatingSphereRadius`, `osculatingSphere`, `IsOsculatingSphere`,
  `isOsculatingSphere_iff_eq_osculatingSphere`,
  `exists_unique_threeNormalPlane_inter_tendsto_spaceEvolute`.
- `evoluteSpeedFactor`, `hasDerivAt_spaceEvolute`, `deriv_spaceEvolute`,
  `deriv_spaceEvolute_eq_zero_iff`, `isEnvelopeCusp_normalPlaneFamily_iff`,
  `hasDerivAt_osculatingSphereRadius_sq`,
  `osculatingSphereRadius_eq_curvatureRadius_of_deriv_eq_zero`,
  `evoluteSpeedFactor_eq_zero_on_Ioo_iff_on_sphere`, `conformalTorsion`.
- `deriv3_normalPlaneFamily_spaceEvolute`, `tripleProduct3_tangent_deriv2_deriv3`,
  `local_exterior_of_evoluteSpeedFactor_mul_torsion_pos`,
  `local_interior_of_evoluteSpeedFactor_mul_torsion_neg`,
  `unitSpeed_circularHelix_three_fifths_four_fifths_exterior`.

## Source correspondence

- `evolutes8.tex`, `\label{e=}` (Proposition, lines 127–171):
  `spaceEvolute`, `spaceEvolute_mem_normalPlane`, `inner_spaceEvolute_sub_principalNormal`,
  `inner_spaceEvolute_sub_curveBinormal`,
  `isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute`, `contDiffAt_spaceEvolute`.
- `\label{locus}` & `\label{Radius}` (Proposition and Corollary, lines 173–207):
  `osculatingSphereRadius`, `osculatingSphere`, `IsOsculatingSphere`,
  `isOsculatingSphere_iff_eq_osculatingSphere`,
  `exists_unique_threeNormalPlane_inter_tendsto_spaceEvolute`.
- `\label{evolutes}` (Singularities of the evolute and Remark, lines 209–236):
  `evoluteSpeedFactor`, `hasDerivAt_spaceEvolute`, `deriv_spaceEvolute`,
  `deriv_spaceEvolute_eq_zero_iff`, `isEnvelopeCusp_normalPlaneFamily_iff`,
  `hasDerivAt_osculatingSphereRadius_sq`, `deriv_osculatingSphereRadius_sq`,
  `osculatingSphereRadius_eq_curvatureRadius_of_deriv_eq_zero`,
  `evoluteSpeedFactor_eq_zero_on_Ioo_iff_on_sphere`, `conformalTorsion`,
  `conformalTorsion_eq_zero_iff`.
- `\label{evolutes}` (Circular helix example, line 256):
  `spaceEvolute_circularHelix`, `evoluteSpeedFactor_circularHelix`,
  `osculatingSphereRadius_circularHelix`.
- `\label{evolutes}` (Interior and exterior points, lines 266–280):
  `deriv3_normalPlaneFamily_spaceEvolute`, `tripleProduct3_tangent_deriv2_deriv3`,
  `tripleProduct3_tangent_div_gt_sq_iff`, `tripleProduct3_tangent_div_lt_sq_iff`,
  `local_exterior_of_evoluteSpeedFactor_mul_torsion_pos`,
  `local_interior_of_evoluteSpeedFactor_mul_torsion_neg`,
  `circularHelix_exterior_of_ne`, `unitSpeed_circularHelix_three_fifths_four_fifths_exterior`.

## Formalization Notes

In `evolutes8.tex` (lines 270–279), the local interior/exterior
criterion has reversed inequality direction: since $f(s) = \|\gamma(s) - e(t)\|^2 - R(t)^2$ has
$f'(s) = -2 F(e(t), s)$ and $F'''(e(t), t) = -\kappa \tau \sigma$, one obtains
$f''''(t) = 2 \kappa \tau \sigma$. Thus $\sigma \tau > 0$ (equivalently
$[T, T'', T'''] / (\kappa^2 \tau) > \kappa^2$) implies that $\gamma$ locally lies strictly
*outside* its osculating sphere (exterior point), whereas $\sigma \tau < 0$ implies that $\gamma$
locally lies strictly *inside* its osculating sphere (interior point). This is explicitly witnessed
by the unit-speed circular helix `circularHelix (3 / 5) (4 / 5)`, which has $\kappa = 3/5$,
$\tau = 4/5$, $\sigma = 4/3$, $\sigma \tau = 16/15 > 0$, and satisfies
$R(t) < \|\gamma(s) - e(t)\|$ for all $s \neq t$
(`unitSpeed_circularHelix_three_fifths_four_fifths_exterior`).
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Equation of the Evolute -/

section EquationOfEvolute

/-- The **space evolute** (focal curve) of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$:
$e_\gamma(t) = \gamma(t) + r_\gamma(t) N_\gamma(t) + (r'_\gamma(t) / \tau_\gamma(t)) B_\gamma(t)$.
-/
noncomputable def spaceEvolute (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t + curvatureRadius γ t • principalNormal γ t +
    (deriv (curvatureRadius γ) t / frenetTorsion γ t) • curveBinormal γ t

lemma spaceEvolute_def (γ : ℝ → ℝ³) (t : ℝ) :
    spaceEvolute γ t =
      γ t + curvatureRadius γ t • principalNormal γ t +
        (deriv (curvatureRadius γ) t / frenetTorsion γ t) • curveBinormal γ t := by rfl

@[simp] lemma spaceEvolute_const (x : ℝ³) (t : ℝ) : spaceEvolute (fun _ ↦ x) t = x := by
  simp [spaceEvolute_def]

private lemma spaceEvolute_sub_eq (γ : ℝ → ℝ³) (t : ℝ) :
    spaceEvolute γ t - γ t =
      curvatureRadius γ t • principalNormal γ t +
        (deriv (curvatureRadius γ) t / frenetTorsion γ t) • curveBinormal γ t := by
  rw [spaceEvolute_def]; abel

/-- The space evolute point $e_\gamma(t)$ always lies in the normal plane of $\gamma$ at $t$. -/
theorem spaceEvolute_mem_normalPlane (γ : ℝ → ℝ³) (t : ℝ) :
    spaceEvolute γ t ∈ normalPlane γ t := by
  rw [mem_normalPlane_iff, spaceEvolute_sub_eq, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_principalNormal_curveTangent, inner_curveBinormal_curveTangent]
  ring

/-- The $N$-coordinate of $e_\gamma(t) - \gamma(t)$ equals the radius of curvature $r_\gamma(t)$. -/
theorem inner_spaceEvolute_sub_principalNormal {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) :
    ⟪spaceEvolute γ t - γ t, principalNormal γ t⟫ = curvatureRadius γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [spaceEvolute_sub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hf.inner_n_n, hf.inner_b_n]; ring

/-- The $B$-coordinate of $e_\gamma(t) - \gamma(t)$ equals $r'_\gamma(t) / \tau_\gamma(t)$. -/
theorem inner_spaceEvolute_sub_curveBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) :
    ⟪spaceEvolute γ t - γ t, curveBinormal γ t⟫ =
      deriv (curvatureRadius γ) t / frenetTorsion γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [spaceEvolute_sub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hf.inner_n_b, hf.inner_b_b]; ring

/-- **Equation of the evolute**: for a $C^3$ space curve $\gamma$ with unit speed near $t$,
$\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$, a point $P \in \mathbb{R}^3$ lies on the
regression edge of the family of normal planes at $t$ if and only if $P = e_\gamma(t)$. -/
theorem isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily γ) P t ↔ P = spaceEvolute γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hT : deriv γ t = curveTangent γ t := (curveTangent_of_unitSpeed hunit.self_of_nhds).symm
  have hd2 := deriv_deriv_eq_of_unitSpeed (hγ.of_le (by norm_num)) hunit
  have hd3 := deriv3_eq_of_unitSpeed hγ hunit hκ
  have hr' := deriv_curvatureRadius hγ hreg hacc
  have hkr := frenetCurvature_mul_curvatureRadius hκ.ne'
  rw [isOnRegressionEdge_normalPlaneFamily_iff_of_unitSpeed hγ hunit, hT, hd2, hd3]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hP ↦ ?_⟩
  · rw [real_inner_smul_left] at h1
    have hne : frenetCurvature γ t ≠ 0 := hκ.ne'
    have hNP : ⟪principalNormal γ t, P - γ t⟫ = curvatureRadius γ t := by
      rw [curvatureRadius_def]; field_simp [hne]; linarith
    simp only [inner_add_left, real_inner_smul_left, h0, hNP] at h2
    have hBP : ⟪curveBinormal γ t, P - γ t⟫ =
        deriv (curvatureRadius γ) t / frenetTorsion γ t := by
      rw [hr']; rw [curvatureRadius_def] at h2
      field_simp [hne, hτ] at h2 ⊢; linarith
    have hexp := hf.eq_inner_smul_add (P - γ t)
    rw [h0, hNP, hBP, zero_smul, zero_add] at hexp
    rw [spaceEvolute_def]
    calc
      P = γ t + (P - γ t) := (add_sub_cancel _ _).symm
      _ = γ t + (curvatureRadius γ t • principalNormal γ t +
            (deriv (curvatureRadius γ) t / frenetTorsion γ t) • curveBinormal γ t) := by
          rw [← hexp]
      _ = _ := (add_assoc _ _ _).symm
  · subst hP
    have hT0 : ⟪curveTangent γ t, spaceEvolute γ t - γ t⟫ = 0 := by
      rw [real_inner_comm]; exact mem_normalPlane_iff.mp (spaceEvolute_mem_normalPlane γ t)
    have hN0 : ⟪principalNormal γ t, spaceEvolute γ t - γ t⟫ = curvatureRadius γ t := by
      rw [real_inner_comm]; exact inner_spaceEvolute_sub_principalNormal hκ
    have hB0 : ⟪curveBinormal γ t, spaceEvolute γ t - γ t⟫ =
        deriv (curvatureRadius γ) t / frenetTorsion γ t := by
      rw [real_inner_comm]; exact inner_spaceEvolute_sub_curveBinormal hκ
    refine ⟨hT0, by rw [real_inner_smul_left, hN0, hkr], ?_⟩
    simp only [inner_add_left, real_inner_smul_left, hT0, hN0, hB0, hr', curvatureRadius_def]
    have hne : frenetCurvature γ t ≠ 0 := hκ.ne'
    field_simp [hne, hτ]; ring

/-- **Regularity of the space evolute**: if $\gamma$ is $C^{n+3}$ at $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then `spaceEvolute γ` is $C^n$ at $t$. -/
theorem contDiffAt_spaceEvolute {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 3) γ t) (hκ : 0 < frenetCurvature γ t)
    (hτ : frenetTorsion γ t ≠ 0) :
    ContDiffAt ℝ n (spaceEvolute γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ12 : ContDiffAt ℝ ((n + 1) + 2) γ t := by rwa [add_assoc]
  have hr1 := contDiffAt_curvatureRadius hγ12 hreg hacc
  rw [funext (spaceEvolute_def γ)]
  exact ((hγ.of_le le_self_add).add ((hr1.of_le le_self_add).smul
    ((contDiffAt_principalNormal hγ12 hreg hacc).of_le le_self_add))).add
    (((hr1.derivWithin (le_refl _)).div (contDiffAt_frenetTorsion hγ hreg hacc) hτ).smul
      ((contDiffAt_curveBinormal hγ12 hreg hacc).of_le le_self_add))

end EquationOfEvolute

/-! ### Section 2: Osculating Spheres and Limit of Three Neighboring Normal Planes -/

section OsculatingSpheres

/-- Radius of the osculating sphere of $\gamma$ at $t$:
$R_\gamma(t) = \sqrt{r_\gamma(t)^2 + (r'_\gamma(t) / \tau_\gamma(t))^2}$. -/
noncomputable def osculatingSphereRadius (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  Real.sqrt (curvatureRadius γ t ^ 2 + (deriv (curvatureRadius γ) t / frenetTorsion γ t) ^ 2)

lemma osculatingSphereRadius_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphereRadius γ t =
      Real.sqrt
        (curvatureRadius γ t ^ 2 + (deriv (curvatureRadius γ) t / frenetTorsion γ t) ^ 2) := by
  rfl

/-- The osculating sphere radius $R_\gamma(t)$ is nonnegative everywhere. -/
theorem osculatingSphereRadius_nonneg (γ : ℝ → ℝ³) (t : ℝ) :
    0 ≤ osculatingSphereRadius γ t := by
  rw [osculatingSphereRadius_def]; exact Real.sqrt_nonneg _

/-- Squared osculating sphere radius:
$R_\gamma(t)^2 = r_\gamma(t)^2 + (r'_\gamma(t) / \tau_\gamma(t))^2$. -/
theorem osculatingSphereRadius_sq (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphereRadius γ t ^ 2 =
      curvatureRadius γ t ^ 2 + (deriv (curvatureRadius γ) t / frenetTorsion γ t) ^ 2 := by
  rw [osculatingSphereRadius_def]; exact Real.sq_sqrt (by positivity)

/-- When $\kappa_\gamma(t) > 0$, the osculating sphere radius $R_\gamma(t)$ is strictly positive. -/
theorem osculatingSphereRadius_pos {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    0 < osculatingSphereRadius γ t := by
  rw [osculatingSphereRadius_def]
  have hr : 0 < curvatureRadius γ t := curvatureRadius_pos hκ
  exact Real.sqrt_pos.mpr (by positivity)

/-- Distance from $\gamma(t)$ to the space evolute $e_\gamma(t)$ equals $R_\gamma(t)$. -/
theorem norm_gamma_sub_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    ‖γ t - spaceEvolute γ t‖ = osculatingSphereRadius γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  refine (sq_eq_sq₀ (norm_nonneg _) (osculatingSphereRadius_nonneg γ t)).mp ?_
  rw [norm_sub_rev, ← real_inner_self_eq_norm_sq, spaceEvolute_sub_eq, osculatingSphereRadius_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n]; ring

/-- The **osculating sphere** of $\gamma$ at $t$, centered at `spaceEvolute γ t` with radius
`osculatingSphereRadius γ t`. -/
noncomputable def osculatingSphere (γ : ℝ → ℝ³) (t : ℝ) : EuclideanGeometry.Sphere ℝ³ :=
  ⟨spaceEvolute γ t, osculatingSphereRadius γ t⟩

lemma osculatingSphere_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphere γ t = ⟨spaceEvolute γ t, osculatingSphereRadius γ t⟩ := by rfl

@[simp, grind =] lemma osculatingSphere_center (γ : ℝ → ℝ³) (t : ℝ) :
    (osculatingSphere γ t).center = spaceEvolute γ t := by rfl

@[simp, grind =] lemma osculatingSphere_radius (γ : ℝ → ℝ³) (t : ℝ) :
    (osculatingSphere γ t).radius = osculatingSphereRadius γ t := by rfl

/-- At every parameter with $\kappa_\gamma(t) > 0$, $\gamma(t)$ lies on its osculating sphere. -/
theorem mem_osculatingSphere_self {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    γ t ∈ osculatingSphere γ t := by
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm, osculatingSphere_center, osculatingSphere_radius,
    norm_gamma_sub_spaceEvolute hκ]

/-- Order-$3$ sphere contact predicate: $S$ is an **osculating sphere** of $\gamma$ at $t$ if
$S.\mathrm{radius} \ge 0$ and the squared-distance function
$f(s) = \|\gamma(s) - S.\mathrm{center}\|^2 - S.\mathrm{radius}^2$ vanishes to order at least $3$
at $t$ ($f(t) = f'(t) = f''(t) = f'''(t) = 0$). -/
def IsOsculatingSphere (γ : ℝ → ℝ³) (t : ℝ) (S : EuclideanGeometry.Sphere ℝ³) : Prop :=
  0 ≤ S.radius ∧
    let f := fun s ↦ ‖γ s - S.center‖ ^ 2 - S.radius ^ 2
    f t = 0 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 ∧ deriv (deriv (deriv f)) t = 0

lemma isOsculatingSphere_def (γ : ℝ → ℝ³) (t : ℝ) (S : EuclideanGeometry.Sphere ℝ³) :
    IsOsculatingSphere γ t S = (0 ≤ S.radius ∧
      let f := fun s ↦ ‖γ s - S.center‖ ^ 2 - S.radius ^ 2
      f t = 0 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 ∧ deriv (deriv (deriv f)) t = 0) := by rfl

@[simp, grind =] lemma isOsculatingSphere_iff {γ : ℝ → ℝ³} {t : ℝ}
    {S : EuclideanGeometry.Sphere ℝ³} :
    IsOsculatingSphere γ t S ↔
      0 ≤ S.radius ∧
        ‖γ t - S.center‖ ^ 2 = S.radius ^ 2 ∧
        deriv (fun s ↦ ‖γ s - S.center‖ ^ 2) t = 0 ∧
        deriv (deriv (fun s ↦ ‖γ s - S.center‖ ^ 2)) t = 0 ∧
        deriv (deriv (deriv (fun s ↦ ‖γ s - S.center‖ ^ 2))) t = 0 := by
  rw [isOsculatingSphere_def]; dsimp only
  simp only [sub_eq_zero, deriv_sub_const_fun]

private lemma hasDerivAt_norm_sq_sub {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s ↦ ‖γ s - P‖ ^ 2) (-2 * normalPlaneFamily γ P t) t := by
  refine (hγ.hasDerivAt.sub_const P).norm_sq.congr_deriv ?_
  rw [normalPlaneFamily_def, real_inner_comm (deriv γ t), ← neg_sub (γ t) P, inner_neg_right]; ring

private lemma norm_sq_sub_derivs {γ : ℝ → ℝ³} {t : ℝ} (P : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    let f := fun s ↦ ‖γ s - P‖ ^ 2
    deriv f t = -2 * normalPlaneFamily γ P t ∧
      deriv (deriv f) t = -2 * deriv (normalPlaneFamily γ P) t ∧
      deriv (deriv (deriv f)) t = -2 * deriv (deriv (normalPlaneFamily γ P)) t := by
  intro f
  have hev1 : deriv f =ᶠ[𝓝 t] fun s ↦ -2 * normalPlaneFamily γ P s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact (hasDerivAt_norm_sq_sub P (hs.differentiableAt (by norm_num))).deriv
  have hev2 : deriv (deriv f) =ᶠ[𝓝 t] fun s ↦ -2 * deriv (normalPlaneFamily γ P) s := by
    filter_upwards [hev1.deriv] with s hs; rw [hs, deriv_const_mul_field]
  exact ⟨hev1.self_of_nhds, hev2.self_of_nhds,
    by rw [hev2.deriv.self_of_nhds, deriv_const_mul_field]⟩

/-- **Uniqueness of the osculating sphere** (locus of centers and radius formula): for a $C^3$
space curve $\gamma$ with unit speed near $t$, $\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$,
a sphere $S$ has order-$\ge 3$ contact with $\gamma$ at $t$ if and only if
$S = \mathrm{osculatingSphere}\,\gamma\,t$. In particular, its center is $e_\gamma(t)$ and its
radius satisfies $R^2 = r^2 + (r'/\tau)^2$. -/
theorem isOsculatingSphere_iff_eq_osculatingSphere {γ : ℝ → ℝ³} {t : ℝ}
    {S : EuclideanGeometry.Sphere ℝ³} (hγ : ContDiffAt ℝ 3 γ t)
    (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) (hκ : 0 < frenetCurvature γ t)
    (hτ : frenetTorsion γ t ≠ 0) :
    IsOsculatingSphere γ t S ↔ S = osculatingSphere γ t := by
  obtain ⟨hd1, hd2, hd3⟩ := norm_sq_sub_derivs S.center hγ
  rw [isOsculatingSphere_iff, hd1, hd2, hd3]
  have h2 : (-2 : ℝ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h2, false_or]
  have hreg_iff : normalPlaneFamily γ S.center t = 0 ∧
      deriv (normalPlaneFamily γ S.center) t = 0 ∧
      deriv (deriv (normalPlaneFamily γ S.center)) t = 0 ↔
      S.center = spaceEvolute γ t := by
    rw [← isOnRegressionEdge_iff]
    exact isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute hγ hunit hκ hτ
  refine ⟨fun ⟨hR0, hsq, hF⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have hC : S.center = spaceEvolute γ t := hreg_iff.mp hF
    rw [hC, norm_gamma_sub_spaceEvolute hκ] at hsq
    exact EuclideanGeometry.Sphere.ext hC
      ((sq_eq_sq₀ (osculatingSphereRadius_nonneg γ t) hR0).mp hsq).symm
  · subst hS
    refine ⟨osculatingSphereRadius_nonneg γ t, ?_, hreg_iff.mpr rfl⟩
    rw [osculatingSphere_center, osculatingSphere_radius, norm_gamma_sub_spaceEvolute hκ]

private lemma tendsto_symm_first_diff {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    Tendsto (fun ε ↦ (f (t + ε) - f (t - ε)) / (2 * ε)) (𝓝[≠] 0) (𝓝 f') := by
  have h1 : Tendsto (fun ε ↦ ε⁻¹ * (f (t + ε) - f t)) (𝓝[≠] 0) (𝓝 f') := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_ne_zero.mpr hε)
  have hsum := (h1.const_mul (1 / 2 : ℝ)).add ((h1.comp hneg).const_mul (1 / 2 : ℝ))
  rw [show (1 / 2 : ℝ) * f' + (1 / 2 : ℝ) * f' = f' by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  dsimp only [Function.comp_apply]
  rw [← sub_eq_add_neg]; field_simp [hε']; ring

private lemma tendsto_symm_second_diff {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    Tendsto (fun ε ↦ (f (t + ε) - 2 * f t + f (t - ε)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) t)) := by
  have hd1 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hsymm := tendsto_symm_first_diff hd1
  rw [Metric.tendsto_nhdsWithin_nhds] at hsymm ⊢
  obtain ⟨δ₀, hδ₀, hdiff⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  intro η hη
  obtain ⟨δ₁, hδ₁, hsymm'⟩ := hsymm η hη
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun ε hε0 hε ↦ ?_⟩
  have hε_ne : ε ≠ 0 := hε0
  have hε_pos : 0 < |ε| := abs_pos.mpr hε_ne
  have hε_lt0 : |ε| < δ₀ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hε) (min_le_left _ _)
  have hε_lt1 : |ε| < δ₁ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hε) (min_le_right _ _)
  let ψ : ℝ → ℝ := fun u ↦ f (t + u) + f (t - u) - 2 * f t
  have hψ_has : ∀ u ∈ Icc (0 : ℝ) |ε|,
      HasDerivAt ψ (deriv f (t + u) - deriv f (t - u)) u := fun u hu ↦ by
    have hdu : |u| < δ₀ := by rw [abs_of_nonneg hu.1]; exact lt_of_le_of_lt hu.2 hε_lt0
    have hplus : DifferentiableAt ℝ f (t + u) :=
      (hdiff (by simpa [Real.dist_eq] using hdu)).differentiableAt (by norm_num)
    have hminus : DifferentiableAt ℝ f (t - u) :=
      (hdiff (by simpa [Real.dist_eq, abs_neg] using hdu)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun x ↦ f (t + x)) (deriv f (t + u)) u := by
      simpa only [Function.comp_def, mul_one] using
        hplus.hasDerivAt.comp u ((hasDerivAt_id u).const_add t)
    have h2 : HasDerivAt (fun x ↦ f (t - x)) (-deriv f (t - u)) u := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        hminus.hasDerivAt.comp u ((hasDerivAt_id u).const_sub t)
    exact ((h1.add h2).sub_const (2 * f t)).congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ _ hε_pos
    (fun u hu ↦ (hψ_has u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hψ_has u (Ioo_subset_Icc_self hu))
    (fun u : ℝ ↦ u ^ 2) _ (continuous_pow 2).continuousOn
    (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
  have hc_ne : c ≠ 0 := ne_of_gt hc.1
  have hψ0 : ψ 0 = 0 := by simp only [ψ, add_zero, sub_zero]; ring
  have hψ_abs : ψ |ε| = f (t + ε) - 2 * f t + f (t - ε) := by
    dsimp only [ψ]
    rcases le_or_gt 0 ε with h | h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg h, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [hψ_abs, hψ0, sub_zero, sq_abs, zero_pow two_ne_zero, sub_zero] at hratio
  have heq : (f (t + ε) - 2 * f t + f (t - ε)) / ε ^ 2 =
      (deriv f (t + c) - deriv f (t - c)) / (2 * c) := by
    field_simp [hε_ne, hc_ne]; linarith
  rw [heq]
  exact hsymm' hc_ne (by simpa [Real.dist_eq, abs_of_pos hc.1] using lt_trans hc.2 hε_lt1)

private lemma hasDerivAt_ofLp_coord {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ (f s).ofLp j) (f'.ofLp j) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt] at hf ⊢
  have hj := (hasFDerivWithinAt_euclidean.mp hf) j
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp j) := by ext; simp
  rwa [hclm] at hj

private def rowsMatrix (u v w : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i with | 0 => u.ofLp j | 1 => v.ofLp j | 2 => w.ofLp j

private lemma det_rowsMatrix (u v w : ℝ³) : (rowsMatrix u v w).det = tripleProduct3 u v w := by
  rw [Matrix.det_fin_three, tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm, Matrix.vec3_dotProduct]
  dsimp only [rowsMatrix, Matrix.of_apply]
  rw [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

private lemma mulVec_rowsMatrix (u v w Q : ℝ³) :
    rowsMatrix u v w *ᵥ ofLp Q = ![⟪u, Q⟫, ⟪v, Q⟫, ⟪w, Q⟫] := by
  ext i
  fin_cases i <;>
  · simp only [rowsMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma normalPlane_three_iff_mulVec (γ : ℝ → ℝ³) (t ε : ℝ) (hε : ε ≠ 0) (P : ℝ³) :
    let g : ℝ → ℝ := fun s ↦ ⟪deriv γ s, γ s - γ t⟫
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i with
      | 0 => (deriv γ t).ofLp j
      | 1 => ((deriv γ (t + ε)).ofLp j - (deriv γ (t - ε)).ofLp j) / (2 * ε)
      | 2 => ((deriv γ (t + ε)).ofLp j - 2 * (deriv γ t).ofLp j + (deriv γ (t - ε)).ofLp j) / ε ^ 2
    let b : Fin 3 → ℝ :=
      ![0, (g (t + ε) - g (t - ε)) / (2 * ε), (g (t + ε) - 2 * g t + g (t - ε)) / ε ^ 2]
    (normalPlaneFamily γ P (t - ε) = 0 ∧ normalPlaneFamily γ P t = 0 ∧
      normalPlaneFamily γ P (t + ε) = 0) ↔ A *ᵥ ofLp (P - γ t) = b := by
  intro g A b
  have hF_eq : ∀ s : ℝ, normalPlaneFamily γ P s = ⟪deriv γ s, P - γ t⟫ - g s := fun s ↦ by
    rw [normalPlaneFamily_def, show P - γ s = (P - γ t) - (γ s - γ t) by abel, inner_sub_right]
  have hdot : ∀ u : ℝ³, (∑ j : Fin 3, u.ofLp j * (P - γ t).ofLp j) = ⟪u, P - γ t⟫ := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]
  have hrow0 : (A *ᵥ ofLp (P - γ t)) 0 - b 0 = normalPlaneFamily γ P t := by
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, sub_zero,
      hdot, hF_eq t]
    have hgt : g t = 0 := by simp [g]
    rw [hgt, sub_zero]
  have hrow1 : (A *ᵥ ofLp (P - γ t)) 1 - b 1 =
      (normalPlaneFamily γ P (t + ε) - normalPlaneFamily γ P (t - ε)) / (2 * ε) := by
    have h1 := hdot (deriv γ (t + ε)); have h2 := hdot (deriv γ (t - ε))
    simp only [Fin.sum_univ_three] at h1 h2
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.sum_univ_three, hF_eq (t + ε), hF_eq (t - ε)]
    rw [← h1, ← h2]; ring
  have hrow2 : (A *ᵥ ofLp (P - γ t)) 2 - b 2 =
      (normalPlaneFamily γ P (t + ε) - 2 * normalPlaneFamily γ P t +
        normalPlaneFamily γ P (t - ε)) / ε ^ 2 := by
    have h1 := hdot (deriv γ (t + ε)); have h0 := hdot (deriv γ t)
    have h2 := hdot (deriv γ (t - ε))
    simp only [Fin.sum_univ_three] at h1 h0 h2
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, hF_eq (t + ε), hF_eq t,
      hF_eq (t - ε)]
    rw [← h1, ← h0, ← h2]; ring
  have hiff : A *ᵥ ofLp (P - γ t) = b ↔
      (A *ᵥ ofLp (P - γ t)) 0 = b 0 ∧
      (A *ᵥ ofLp (P - γ t)) 1 = b 1 ∧
      (A *ᵥ ofLp (P - γ t)) 2 = b 2 :=
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
      fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hiff, ← sub_eq_zero (a := (A *ᵥ ofLp (P - γ t)) 0),
    ← sub_eq_zero (a := (A *ᵥ ofLp (P - γ t)) 1), ← sub_eq_zero (a := (A *ᵥ ofLp (P - γ t)) 2),
    hrow0, hrow1, hrow2, div_eq_zero_iff, div_eq_zero_iff]
  have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  simp only [h2ε, hε2, or_false]
  exact ⟨fun ⟨hm, h0, hp⟩ ↦ ⟨h0, by linarith, by linarith⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, h0, by linarith⟩⟩

/-- **Three neighboring normal planes limit**: for a $C^3$ space curve $\gamma$ with unit speed
near $t$, $\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$, for all sufficiently small
$\varepsilon \neq 0$, the three normal planes at $t - \varepsilon$, $t$, and $t + \varepsilon$
intersect in a unique point $P(\varepsilon) \in \mathbb{R}^3$, and any solution family
$P(\varepsilon)$ converges to the space evolute $e_\gamma(t)$ as $\varepsilon \to 0$
($\varepsilon \neq 0$). -/
theorem exists_unique_threeNormalPlane_inter_tendsto_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∃! P : ℝ³,
      P ∈ normalPlane γ (t - ε) ∧ P ∈ normalPlane γ t ∧ P ∈ normalPlane γ (t + ε)) ∧
    ∀ P : ℝ → ℝ³,
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        normalPlaneFamily γ (P ε) (t - ε) = 0 ∧
        normalPlaneFamily γ (P ε) t = 0 ∧
        normalPlaneFamily γ (P ε) (t + ε) = 0) →
      Tendsto P (𝓝[≠] 0) (𝓝 (spaceEvolute γ t)) := by
  let g : ℝ → ℝ := fun s ↦ ⟪deriv γ s, γ s - γ t⟫
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ Matrix.of fun i j ↦ match i with
    | 0 => (deriv γ t).ofLp j
    | 1 => ((deriv γ (t + ε)).ofLp j - (deriv γ (t - ε)).ofLp j) / (2 * ε)
    | 2 => ((deriv γ (t + ε)).ofLp j - 2 * (deriv γ t).ofLp j + (deriv γ (t - ε)).ofLp j) / ε ^ 2
  let A₀ := rowsMatrix (deriv γ t) (deriv (deriv γ) t) (deriv (deriv (deriv γ)) t)
  let b : ℝ → Fin 3 → ℝ := fun ε ↦
    ![0, (g (t + ε) - g (t - ε)) / (2 * ε), (g (t + ε) - 2 * g t + g (t - ε)) / ε ^ 2]
  let b₀ : Fin 3 → ℝ := ![0, 1, 0]
  have hd1_c2 : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hg_c2 : ContDiffAt ℝ 2 g t := hd1_c2.inner ℝ ((hγ.of_le (by norm_num)).sub contDiffAt_const)
  have hg_d1 : HasDerivAt g 1 t := by
    have h0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
    have h1 := (hd1_c2.differentiableAt (by norm_num)).hasDerivAt
    refine (h1.inner ℝ (h0.sub_const (γ t))).congr_deriv ?_
    rw [sub_self, inner_zero_right, add_zero, real_inner_self_eq_norm_sq, hunit.self_of_nhds,
      one_pow]
  have hg_d2 : deriv (deriv g) t = 0 := by
    have hev : deriv g =ᶠ[𝓝 t] fun s ↦ ⟪deriv (deriv γ) s, γ s - γ t⟫ + 1 := by
      filter_upwards [hγ.eventually (by simp), hunit] with s hs hs_u
      have h0 := (hs.differentiableAt (by norm_num)).hasDerivAt
      have h1 := ((hs.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      refine ((h1.inner ℝ (h0.sub_const (γ t))).congr_deriv ?_).deriv
      rw [real_inner_self_eq_norm_sq, hs_u, one_pow]; ring
    have h0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
    have h2 := ((hd1_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    refine ((((h2.inner ℝ (h0.sub_const (γ t))).add_const 1).congr_of_eventuallyEq
      hev).congr_deriv ?_).deriv
    rw [sub_self, inner_zero_right, add_zero,
      inner_deriv_deriv_of_unitSpeed (hγ.of_le (by norm_num)) hunit]
  have hA_tendsto : Tendsto A (𝓝[≠] 0) (𝓝 A₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcoord : ContDiffAt ℝ 2 (fun s ↦ (deriv γ s).ofLp j) t :=
      (contDiffAt_euclidean.mp hd1_c2) j
    have hd1_coord := hasDerivAt_ofLp_coord (hd1_c2.differentiableAt (by norm_num)).hasDerivAt j
    have hd2_coord : deriv (deriv (fun s ↦ (deriv γ s).ofLp j)) t =
        (deriv (deriv (deriv γ)) t).ofLp j := by
      have hev : deriv (fun s ↦ (deriv γ s).ofLp j) =ᶠ[𝓝 t]
          fun s ↦ (deriv (deriv γ) s).ofLp j := by
        filter_upwards [hd1_c2.eventually (by simp)] with s hs
        exact (hasDerivAt_ofLp_coord (hs.differentiableAt (by norm_num)).hasDerivAt j).deriv
      have h2 := ((hd1_c2.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt
      exact ((hasDerivAt_ofLp_coord h2 j).congr_of_eventuallyEq hev).deriv
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_symm_first_diff hd1_coord
    · simpa [A, A₀, rowsMatrix, hd2_coord] using tendsto_symm_second_diff hcoord
  have hb_tendsto : Tendsto b (𝓝[≠] 0) (𝓝 b₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_symm_first_diff hg_d1
    · simpa [b, b₀, hg_d2] using tendsto_symm_second_diff hg_c2
  have hdet₀ : A₀.det ≠ 0 := by
    rw [det_rowsMatrix]
    have hτ_eq := frenetTorsion_eq_tripleProduct3_div_norm_sq_of_unitSpeed hγ hunit hκ
    intro h0; rw [h0, zero_div] at hτ_eq; exact hτ hτ_eq
  have hdet_ne : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (A ε).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto A₀).comp hA_tendsto).eventually (isOpen_ne.mem_nhds hdet₀)
  have hAinv_tendsto : Tendsto (fun ε ↦ (A ε)⁻¹) (𝓝[≠] 0) (𝓝 A₀⁻¹) := by
    have hinv_cont : ContinuousAt (Ring.inverse : ℝ → ℝ) A₀.det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet₀
    exact ((continuousAt_matrix_inv A₀ hinv_cont).tendsto).comp hA_tendsto
  have hsol_tendsto : Tendsto (fun ε ↦ γ t + toLp 2 ((A ε)⁻¹ *ᵥ b ε))
      (𝓝[≠] 0) (𝓝 (spaceEvolute γ t)) := by
    have hmul_tendsto : Tendsto (fun ε ↦ (A ε)⁻¹ *ᵥ b ε) (𝓝[≠] 0) (𝓝 (A₀⁻¹ *ᵥ b₀)) :=
      ((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.tendsto).comp
        (hAinv_tendsto.prodMk_nhds hb_tendsto)
    have hQ₀ : A₀ *ᵥ ofLp (spaceEvolute γ t - γ t) = b₀ := by
      have hre := (isOnRegressionEdge_normalPlaneFamily_iff_of_unitSpeed hγ hunit).mp
        ((isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute hγ hunit hκ hτ).mpr rfl)
      rw [mulVec_rowsMatrix, hre.1, hre.2.1, hre.2.2]
    have hinv_b₀ : A₀⁻¹ *ᵥ b₀ = ofLp (spaceEvolute γ t - γ t) := by
      rw [← hQ₀, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₀ (isUnit_iff_ne_zero.mpr hdet₀),
        Matrix.one_mulVec]
    rw [hinv_b₀] at hmul_tendsto
    have hlp : Tendsto (fun ε ↦ toLp 2 ((A ε)⁻¹ *ᵥ b ε) : ℝ → ℝ³) (𝓝[≠] 0)
        (𝓝 (spaceEvolute γ t - γ t)) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).tendsto _).comp hmul_tendsto
    simpa [add_sub_cancel] using hlp.const_add (γ t)
  have hreg_near : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      deriv γ (t - ε) ≠ 0 ∧ deriv γ t ≠ 0 ∧ deriv γ (t + ε) ≠ 0 := by
    have hp : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[≠] 0) (𝓝 t) := by
      simpa using ((continuous_const_add t).tendsto 0).mono_left nhdsWithin_le_nhds
    have hm : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[≠] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    filter_upwards [hm.eventually hunit, hp.eventually hunit] with ε hmu hpu
    exact ⟨norm_ne_zero_iff.mp (by rw [hmu]; exact one_ne_zero),
      norm_ne_zero_iff.mp (by rw [hunit.self_of_nhds]; exact one_ne_zero),
      norm_ne_zero_iff.mp (by rw [hpu]; exact one_ne_zero)⟩
  refine ⟨?_, fun P hP ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hdet_ne, hreg_near] with ε hε hdet ⟨hrm, hr0, hrp⟩
    refine ⟨γ t + toLp 2 ((A ε)⁻¹ *ᵥ b ε), ?_, fun Q hQ ↦ ?_⟩
    · dsimp only
      rw [← normalPlaneFamily_eq_zero_iff hrm, ← normalPlaneFamily_eq_zero_iff hr0,
        ← normalPlaneFamily_eq_zero_iff hrp]
      refine (normalPlane_three_iff_mulVec γ t ε hε _).mpr ?_
      change A ε *ᵥ ofLp (γ t + toLp 2 ((A ε)⁻¹ *ᵥ b ε) - γ t) = b ε
      simp only [add_sub_cancel_left, ofLp_toLp, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (A ε) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    · dsimp only at hQ
      rw [← normalPlaneFamily_eq_zero_iff hrm, ← normalPlaneFamily_eq_zero_iff hr0,
        ← normalPlaneFamily_eq_zero_iff hrp] at hQ
      have hQmul : A ε *ᵥ ofLp (Q - γ t) = b ε := (normalPlane_three_iff_mulVec γ t ε hε Q).mp hQ
      have hQ' : ofLp (Q - γ t) = (A ε)⁻¹ *ᵥ b ε := by
        rw [← hQmul, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      calc Q = γ t + (Q - γ t) := (add_sub_cancel _ _).symm
        _ = γ t + toLp 2 ((A ε)⁻¹ *ᵥ b ε) := by rw [← hQ', toLp_ofLp]
  · refine hsol_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hdet_ne, hP] with ε hε hdet hPε
    have hmul : A ε *ᵥ ofLp (P ε - γ t) = b ε :=
      (normalPlane_three_iff_mulVec γ t ε hε (P ε)).mp hPε
    have hP' : ofLp (P ε - γ t) = (A ε)⁻¹ *ᵥ b ε := by
      rw [← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    calc γ t + toLp 2 ((A ε)⁻¹ *ᵥ b ε) = γ t + (P ε - γ t) := by rw [← hP', toLp_ofLp]
      _ = P ε := add_sub_cancel _ _

end OsculatingSpheres

/-! ### Section 3: Singularities of the Evolute, Spherical Curves, and Conformal Torsion -/

section SingularitiesAndSphericalCurves

/-- The scalar **evolute speed factor**
$\sigma_\gamma(t) = r_\gamma(t) \tau_\gamma(t) + (r'_\gamma / \tau_\gamma)'(t)$, satisfying
$e'_\gamma(t) = \sigma_\gamma(t) B_\gamma(t)$ for unit-speed space curves. -/
noncomputable def evoluteSpeedFactor (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  curvatureRadius γ t * frenetTorsion γ t +
    deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t

lemma evoluteSpeedFactor_def (γ : ℝ → ℝ³) (t : ℝ) :
    evoluteSpeedFactor γ t =
      curvatureRadius γ t * frenetTorsion γ t +
        deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t := by rfl

/-- **Regularity of `evoluteSpeedFactor`**: if $\gamma$ is $C^{n+4}$ at $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then `evoluteSpeedFactor γ` is $C^n$ at $t$. -/
theorem contDiffAt_evoluteSpeedFactor {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 4) γ t) (hκ : 0 < frenetCurvature γ t)
    (hτ : frenetTorsion γ t ≠ 0) :
    ContDiffAt ℝ n (evoluteSpeedFactor γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ22 : ContDiffAt ℝ ((n + 2) + 2) γ t := by rwa [add_assoc]
  have hγ13 : ContDiffAt ℝ ((n + 1) + 3) γ t := by rwa [add_assoc]
  have hr2 := contDiffAt_curvatureRadius hγ22 hreg hacc
  have hdr1 : ContDiffAt ℝ (n + 1) (deriv (curvatureRadius γ)) t :=
    hr2.derivWithin (by rw [add_assoc]; exact le_refl _)
  have hτ1 := contDiffAt_frenetTorsion hγ13 hreg hacc
  have hquot : ContDiffAt ℝ (n + 1)
      (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t := hdr1.div hτ1 hτ
  rw [funext (evoluteSpeedFactor_def γ)]
  exact ((hr2.of_le le_self_add).mul (hτ1.of_le le_self_add)).add (hquot.derivWithin (le_refl _))

/-- **Derivative of the space evolute** (`HasDerivAt` form): for a $C^4$ curve with
$\|\gamma'(t)\| = 1$, $\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$,
$e'_\gamma(t) = \sigma_\gamma(t) B_\gamma(t)$. -/
theorem hasDerivAt_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (spaceEvolute γ) (evoluteSpeedFactor γ t • curveBinormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  have hd0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hr_c2 : ContDiffAt ℝ 2 (curvatureRadius γ) t := contDiffAt_curvatureRadius hγ hreg hacc
  have hr_has := (hr_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdr_c1 : ContDiffAt ℝ 1 (deriv (curvatureRadius γ)) t :=
    hr_c2.derivWithin (m := 1) (by norm_num)
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t := contDiffAt_frenetTorsion hγ hreg hacc
  have hq_has : HasDerivAt (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s)
      (deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t) t :=
    ((hdr_c1.div hτ_c1 hτ).differentiableAt one_ne_zero).hasDerivAt
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ3 hunit hκ
  have hB_has := hasDerivAt_curveBinormal_of_unitSpeed hγ3 hunit hκ
  rw [funext (spaceEvolute_def γ)]
  refine ((hd0.add (hr_has.smul hN_has)).add (hq_has.smul hB_has)).congr_deriv ?_
  rw [← curveTangent_of_unitSpeed hunit, evoluteSpeedFactor_def]
  have hkr := curvatureRadius_mul_frenetCurvature hκ.ne'
  have hdiv : deriv (curvatureRadius γ) t / frenetTorsion γ t * frenetTorsion γ t =
      deriv (curvatureRadius γ) t := div_mul_cancel₀ _ hτ
  simp only [smul_add, smul_neg, neg_smul, smul_smul, add_smul, hkr, hdiv]
  module

/-- **Derivative of the space evolute** (`deriv` form):
$e'_\gamma(t) = \sigma_\gamma(t) B_\gamma(t)$. -/
theorem deriv_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (spaceEvolute γ) t = evoluteSpeedFactor γ t • curveBinormal γ t :=
  (hasDerivAt_spaceEvolute hγ hunit hκ hτ).deriv

/-- Singularities of the evolute occur precisely where $\sigma_\gamma(t) = 0$. -/
theorem deriv_spaceEvolute_eq_zero_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (spaceEvolute γ) t = 0 ↔ evoluteSpeedFactor γ t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [deriv_spaceEvolute hγ hunit hκ hτ, smul_eq_zero]
  have hB : curveBinormal γ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  exact or_iff_left hB

private lemma mul_evoluteSpeedFactor_eq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    frenetCurvature γ t ^ 3 * frenetTorsion γ t ^ 2 * evoluteSpeedFactor γ t =
      frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 3 -
        frenetCurvature γ t * deriv (deriv (frenetCurvature γ)) t * frenetTorsion γ t +
        2 * deriv (frenetCurvature γ) t ^ 2 * frenetTorsion γ t +
        frenetCurvature γ t * deriv (frenetCurvature γ) t * deriv (frenetTorsion γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_c2 : ContDiffAt ℝ 2 (frenetCurvature γ) t := contDiffAt_frenetCurvature hγ hreg hacc
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t := contDiffAt_frenetTorsion hγ hreg hacc
  have hev : (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) =ᶠ[𝓝 t]
      fun s ↦ -deriv (frenetCurvature γ) s / (frenetCurvature γ s ^ 2 * frenetTorsion γ s) := by
    filter_upwards [hγ.eventually (by simp),
      hκ_c2.continuousAt.eventually (lt_mem_nhds hκ)] with s hs4 hs_κ
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp hs_κ
    rw [deriv_curvatureRadius (hs4.of_le (by norm_num)) hregs haccs, div_div]
  have hκ_has := (hκ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdκ_has := ((hκ_c2.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt
  have hτ_has := (hτ_c1.differentiableAt one_ne_zero).hasDerivAt
  have hden : frenetCurvature γ t ^ 2 * frenetTorsion γ t ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hκ.ne') hτ
  have hquot_has := (hdκ_has.fun_neg.div ((hκ_has.pow 2).mul hτ_has) hden).congr_of_eventuallyEq hev
  rw [evoluteSpeedFactor_def, hquot_has.deriv, curvatureRadius_def]
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hκ_ne : frenetCurvature γ t ≠ 0 := hκ.ne'
  field_simp [hκ_ne, hτ]; ring

/-- **Third parameter derivative of `normalPlaneFamily` at `spaceEvolute`**:
$\partial_t^3 F(e_\gamma(t), t) = -\kappa_\gamma(t) \tau_\gamma(t) \sigma_\gamma(t)$. -/
theorem deriv3_normalPlaneFamily_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (deriv (deriv (normalPlaneFamily γ (spaceEvolute γ t)))) t =
      -(frenetCurvature γ t * frenetTorsion γ t * evoluteSpeedFactor γ t) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [(hasDerivAt_deriv2_normalPlaneFamily_of_unitSpeed (spaceEvolute γ t) hγ hunit).deriv,
    deriv4_eq_of_unitSpeed hγ hunit hκ]
  have hT0 : ⟪curveTangent γ t, spaceEvolute γ t - γ t⟫ = 0 := by
    rw [real_inner_comm]; exact mem_normalPlane_iff.mp (spaceEvolute_mem_normalPlane γ t)
  have hN0 : ⟪principalNormal γ t, spaceEvolute γ t - γ t⟫ = curvatureRadius γ t := by
    rw [real_inner_comm]; exact inner_spaceEvolute_sub_principalNormal hκ
  have hB0 : ⟪curveBinormal γ t, spaceEvolute γ t - γ t⟫ =
      deriv (curvatureRadius γ) t / frenetTorsion γ t := by
    rw [real_inner_comm]; exact inner_spaceEvolute_sub_curveBinormal hκ
  have hr' := deriv_curvatureRadius (hγ.of_le (by norm_num)) hreg hacc
  have hσ := mul_evoluteSpeedFactor_eq hγ hκ hτ
  simp only [inner_add_left, real_inner_smul_left, hT0, hN0, hB0, hr', curvatureRadius_def]
  have hκ_ne : frenetCurvature γ t ≠ 0 := hκ.ne'
  field_simp [hκ_ne, hτ]; nlinarith

/-- Cuspidal points of the regression edge of the normal-plane family at $e_\gamma(t)$ occur
precisely when $\sigma_\gamma(t) = 0$. -/
theorem isEnvelopeCusp_normalPlaneFamily_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    IsEnvelopeCusp (normalPlaneFamily γ) (spaceEvolute γ t) t ↔ evoluteSpeedFactor γ t = 0 := by
  rw [isEnvelopeCusp_def]
  have hreg_edge : IsOnRegressionEdge (normalPlaneFamily γ) (spaceEvolute γ t) t :=
    (isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute
      (hγ.of_le (by norm_num)) hunit hκ hτ).mpr rfl
  rw [deriv3_normalPlaneFamily_spaceEvolute hγ hunit hκ hτ, neg_eq_zero]
  simp only [hreg_edge, true_and, mul_eq_zero, hκ.ne', hτ, false_or]

/-- **Derivative of the squared osculating sphere radius**:
$(R_\gamma^2)'(t) = 2 (r'_\gamma(t) / \tau_\gamma(t)) \sigma_\gamma(t)$. -/
theorem hasDerivAt_osculatingSphereRadius_sq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (fun s ↦ osculatingSphereRadius γ s ^ 2)
      (2 * (deriv (curvatureRadius γ) t / frenetTorsion γ t) * evoluteSpeedFactor γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hr_c2 : ContDiffAt ℝ 2 (curvatureRadius γ) t := contDiffAt_curvatureRadius hγ hreg hacc
  have hr_has := (hr_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdr_c1 : ContDiffAt ℝ 1 (deriv (curvatureRadius γ)) t :=
    hr_c2.derivWithin (m := 1) (by norm_num)
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t := contDiffAt_frenetTorsion hγ hreg hacc
  have hq_has : HasDerivAt (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s)
      (deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t) t :=
    ((hdr_c1.div hτ_c1 hτ).differentiableAt one_ne_zero).hasDerivAt
  rw [funext (osculatingSphereRadius_sq γ)]
  refine ((hr_has.pow 2).add (hq_has.pow 2)).congr_deriv ?_
  rw [evoluteSpeedFactor_def]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hτ]

/-- **Derivative of the squared osculating sphere radius** (`deriv` form). -/
theorem deriv_osculatingSphereRadius_sq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (fun s ↦ osculatingSphereRadius γ s ^ 2) t =
      2 * (deriv (curvatureRadius γ) t / frenetTorsion γ t) * evoluteSpeedFactor γ t :=
  (hasDerivAt_osculatingSphereRadius_sq hγ hκ hτ).deriv

/-- When $r'_\gamma(t) = 0$, the osculating sphere radius equals the radius of curvature
$R_\gamma(t) = r_\gamma(t)$ and the space evolute lies in the osculating plane. -/
theorem osculatingSphereRadius_eq_curvatureRadius_of_deriv_eq_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hr' : deriv (curvatureRadius γ) t = 0) :
    osculatingSphereRadius γ t = curvatureRadius γ t ∧
      spaceEvolute γ t ∈ osculatingPlane γ t := by
  constructor
  · rw [osculatingSphereRadius_def, hr', zero_div, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (curvatureRadius_nonneg γ t)]
  · rw [mem_osculatingPlane_iff, spaceEvolute_sub_eq, hr', zero_div, zero_smul, add_zero,
      real_inner_smul_left, inner_principalNormal_curveBinormal, mul_zero]

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

/-- If a $C^3$ unit-speed curve with $\kappa > 0$ and $\tau \neq 0$ lies on a sphere $S$ over an
open interval $(a, b)$, then $S$ coincides with the osculating sphere at every $t_0 \in (a, b)$. -/
theorem eq_osculatingSphere_of_mem_sphere_on_Ioo {γ : ℝ → ℝ³} {a b t₀ : ℝ}
    {S : EuclideanGeometry.Sphere ℝ³} (ht₀ : t₀ ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hS : ∀ t ∈ Ioo a b, γ t ∈ S) :
    S = osculatingSphere γ t₀ := by
  have hnhds : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  refine (isOsculatingSphere_iff_eq_osculatingSphere (hγ.contDiffAt hnhds)
    (eventually_of_mem hnhds hunit) (hκ t₀ ht₀) (hτ t₀ ht₀)).mp ?_
  have hf_const : (fun s ↦ ‖γ s - S.center‖ ^ 2) =ᶠ[𝓝 t₀] fun _ ↦ S.radius ^ 2 := by
    filter_upwards [hnhds] with s hs
    have hd := EuclideanGeometry.mem_sphere.mp (hS s hs)
    rw [dist_eq_norm] at hd; rw [hd]
  have hd1 : deriv (fun s ↦ ‖γ s - S.center‖ ^ 2) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
    simpa [deriv_const] using hf_const.deriv
  have hd2 : deriv (deriv (fun s ↦ ‖γ s - S.center‖ ^ 2)) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
    simpa [deriv_const] using hd1.deriv
  have hd3 : deriv (deriv (deriv (fun s ↦ ‖γ s - S.center‖ ^ 2))) t₀ = 0 := by
    simpa [deriv_const] using hd2.deriv.self_of_nhds
  rw [isOsculatingSphere_iff]
  refine ⟨S.radius_nonneg_of_mem (hS t₀ ht₀), hf_const.self_of_nhds, hd1.self_of_nhds,
    hd2.self_of_nhds, hd3⟩

/-- If $\sigma_\gamma \equiv 0$ on $(a, b)$, then $\gamma((a, b))$ lies on `osculatingSphere γ t₀`
for any $t_0 \in (a, b)$. -/
theorem mem_osculatingSphere_of_evoluteSpeedFactor_eq_zero {γ : ℝ → ℝ³} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hσ : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t = 0) :
    ∀ t ∈ Ioo a b, γ t ∈ osculatingSphere γ t₀ := by
  have he_has : ∀ s ∈ Ioo a b, HasDerivAt (spaceEvolute γ) 0 s := fun s hs ↦ by
    simpa [hσ s hs] using hasDerivAt_spaceEvolute
      (hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)) (hunit s hs) (hκ s hs) (hτ s hs)
  have hR_has : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ osculatingSphereRadius γ u ^ 2) 0 s :=
    fun s hs ↦ by
      simpa [hσ s hs] using hasDerivAt_osculatingSphereRadius_sq
        (hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)) (hκ s hs) (hτ s hs)
  intro t ht
  have he_eq := apply_eq_of_hasDerivAt_zero_Ioo he_has ht ht₀
  have hR_eq := (sq_eq_sq₀ (osculatingSphereRadius_nonneg γ t)
    (osculatingSphereRadius_nonneg γ t₀)).mp (apply_eq_of_hasDerivAt_zero_Ioo hR_has ht ht₀)
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm, osculatingSphere_center, osculatingSphere_radius,
    ← he_eq, ← hR_eq, norm_gamma_sub_spaceEvolute (hκ t ht)]

/-- **Spherical-curve characterization**: on a nonempty open interval $(a, b)$, a $C^4$ unit-speed
space curve with $\kappa > 0$ and $\tau \neq 0$ lies on a sphere if and only if
$\sigma_\gamma \equiv 0$ on $(a, b)$. -/
theorem evoluteSpeedFactor_eq_zero_on_Ioo_iff_on_sphere {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    (∀ t ∈ Ioo a b, evoluteSpeedFactor γ t = 0) ↔
      ∃ S : EuclideanGeometry.Sphere ℝ³, ∀ t ∈ Ioo a b, γ t ∈ S := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun hσ ↦ ⟨osculatingSphere γ t₀,
    mem_osculatingSphere_of_evoluteSpeedFactor_eq_zero ht₀ hγ hunit hκ hτ hσ⟩,
    fun ⟨S, hS⟩ t ht ↦ ?_⟩
  have hγ3 : ContDiffOn ℝ 3 γ (Ioo a b) := hγ.of_le (by norm_num)
  have he_const : spaceEvolute γ =ᶠ[𝓝 t] fun _ ↦ S.center := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simpa using (congrArg EuclideanGeometry.Sphere.center
      (eq_osculatingSphere_of_mem_sphere_on_Ioo hs hγ3 hunit hκ hτ hS)).symm
  have hd0 : deriv (spaceEvolute γ) t = 0 := by rw [he_const.deriv.self_of_nhds, deriv_const]
  exact (deriv_spaceEvolute_eq_zero_iff
    (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)) (hunit t ht) (hκ t ht) (hτ t ht)).mp hd0

/-- The **conformal torsion** of a space curve:
$\kappa_\gamma(t)^3 \tau_\gamma(t)^2 \sigma_\gamma(t) / R_\gamma(t)^{5/2}$. -/
noncomputable def conformalTorsion (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  frenetCurvature γ t ^ 3 * frenetTorsion γ t ^ 2 * evoluteSpeedFactor γ t /
    osculatingSphereRadius γ t ^ ((5 : ℝ) / 2)

lemma conformalTorsion_def (γ : ℝ → ℝ³) (t : ℝ) :
    conformalTorsion γ t =
      frenetCurvature γ t ^ 3 * frenetTorsion γ t ^ 2 * evoluteSpeedFactor γ t /
        osculatingSphereRadius γ t ^ ((5 : ℝ) / 2) := by rfl

/-- At a point with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, conformal torsion vanishes
if and only if $\sigma_\gamma(t) = 0$. -/
theorem conformalTorsion_eq_zero_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    conformalTorsion γ t = 0 ↔ evoluteSpeedFactor γ t = 0 := by
  rw [conformalTorsion_def, div_eq_zero_iff]
  have hden : osculatingSphereRadius γ t ^ ((5 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (osculatingSphereRadius_pos hκ) _).ne'
  simp only [hden, or_false, mul_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0),
    pow_eq_zero_iff two_ne_zero, hκ.ne', hτ, false_or]

end SingularitiesAndSphericalCurves

/-! ### Section 4: Interior and Exterior Points and the Circular Helix Witness -/

section InteriorAndExteriorPoints

/-- **Scalar triple product identity** for the tangent derivatives of a unit-speed space curve:
$[T_\gamma, T''_\gamma, T'''_\gamma] = \kappa_\gamma^3 \tau_\gamma^2 \sigma_\gamma +
\kappa_\gamma^4 \tau_\gamma$. -/
theorem tripleProduct3_tangent_deriv2_deriv3 {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    tripleProduct3 (curveTangent γ t) (deriv (deriv (curveTangent γ)) t)
        (deriv (deriv (deriv (curveTangent γ))) t) =
      frenetCurvature γ t ^ 3 * frenetTorsion γ t ^ 2 * evoluteSpeedFactor γ t +
        frenetCurvature γ t ^ 4 * frenetTorsion γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hTev : curveTangent γ =ᶠ[𝓝 t] deriv γ := by
    filter_upwards [hunit] with s hs; exact curveTangent_of_unitSpeed hs
  rw [hTev.deriv.deriv.self_of_nhds, hTev.deriv.deriv.deriv.self_of_nhds,
    deriv3_eq_of_unitSpeed (hγ.of_le (by norm_num)) hunit hκ,
    deriv4_eq_of_unitSpeed hγ hunit hκ, mul_evoluteSpeedFactor_eq hγ hκ hτ]
  have htnb := hf.tripleProduct3_eq_one
  have htbn : tripleProduct3 (curveTangent γ t) (curveBinormal γ t) (principalNormal γ t) = -1 := by
    rw [tripleProduct3_swap_right, htnb]
  simp only [tripleProduct3_add_mid, tripleProduct3_add_right, tripleProduct3_smul_mid,
    tripleProduct3_smul_right, tripleProduct3_self_left, tripleProduct3_self_outer,
    tripleProduct3_self_right, htnb, htbn]
  ring

private lemma tripleProduct3_tangent_div_eq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    tripleProduct3 (curveTangent γ t) (deriv (deriv (curveTangent γ)) t)
        (deriv (deriv (deriv (curveTangent γ))) t) /
        (frenetCurvature γ t ^ 2 * frenetTorsion γ t) =
      frenetCurvature γ t * (evoluteSpeedFactor γ t * frenetTorsion γ t) +
        frenetCurvature γ t ^ 2 := by
  rw [tripleProduct3_tangent_deriv2_deriv3 hγ hunit hκ hτ]
  have hκ_ne : frenetCurvature γ t ≠ 0 := hκ.ne'
  field_simp [hκ_ne, hτ]

/-- Algebraic equivalence between the tangent-jet inequality
$[T, T'', T'''] / (\kappa^2 \tau) > \kappa^2$ and $\sigma \tau > 0$. -/
theorem tripleProduct3_tangent_div_gt_sq_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    frenetCurvature γ t ^ 2 <
        tripleProduct3 (curveTangent γ t) (deriv (deriv (curveTangent γ)) t)
          (deriv (deriv (deriv (curveTangent γ))) t) /
          (frenetCurvature γ t ^ 2 * frenetTorsion γ t) ↔
      0 < evoluteSpeedFactor γ t * frenetTorsion γ t := by
  rw [tripleProduct3_tangent_div_eq hγ hunit hκ hτ, lt_add_iff_pos_left,
    mul_pos_iff_of_pos_left hκ]

/-- Algebraic equivalence between the tangent-jet inequality
$[T, T'', T'''] / (\kappa^2 \tau) < \kappa^2$ and $\sigma \tau < 0$. -/
theorem tripleProduct3_tangent_div_lt_sq_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    tripleProduct3 (curveTangent γ t) (deriv (deriv (curveTangent γ)) t)
          (deriv (deriv (deriv (curveTangent γ))) t) /
          (frenetCurvature γ t ^ 2 * frenetTorsion γ t) <
        frenetCurvature γ t ^ 2 ↔
      evoluteSpeedFactor γ t * frenetTorsion γ t < 0 := by
  rw [tripleProduct3_tangent_div_eq hγ hunit hκ hτ, add_lt_iff_neg_right, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right fun h' ↦ absurd h'.1 (not_lt.mpr hκ.le), fun h ↦ Or.inl ⟨hκ, h⟩⟩

private lemma pos_right_of_deriv_pos {g : ℝ → ℝ} {t δ : ℝ}
    (hcont : ContinuousOn g (Ioo (t - δ) (t + δ)))
    (hdiff : ∀ x ∈ Ioo t (t + δ), DifferentiableAt ℝ g x)
    (h0 : g t = 0) (hpos : ∀ x ∈ Ioo t (t + δ), 0 < deriv g x) :
    ∀ x ∈ Ioo t (t + δ), 0 < g x := by
  intro x hx
  have hsub : Icc t x ⊆ Ioo (t - δ) (t + δ) := fun y hy ↦
    ⟨by linarith [hy.1, hx.1, hx.2], by linarith [hy.2, hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hx.1 (hcont.mono hsub)
    (fun y hy ↦ (hdiff y ⟨hy.1, lt_trans hy.2 hx.2⟩).hasDerivAt)
  rw [h0, sub_zero] at hslope
  have hdx : 0 < x - t := sub_pos.mpr hx.1
  have hmul := mul_pos (hpos c ⟨hc.1, lt_trans hc.2 hx.2⟩) hdx
  rwa [hslope, div_mul_cancel₀ _ hdx.ne'] at hmul

private lemma neg_left_of_deriv_pos {g : ℝ → ℝ} {t δ : ℝ}
    (hcont : ContinuousOn g (Ioo (t - δ) (t + δ)))
    (hdiff : ∀ x ∈ Ioo (t - δ) t, DifferentiableAt ℝ g x)
    (h0 : g t = 0) (hpos : ∀ x ∈ Ioo (t - δ) t, 0 < deriv g x) :
    ∀ x ∈ Ioo (t - δ) t, g x < 0 := by
  intro x hx
  have hsub : Icc x t ⊆ Ioo (t - δ) (t + δ) := fun y hy ↦
    ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.1, hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hx.2 (hcont.mono hsub)
    (fun y hy ↦ (hdiff y ⟨lt_trans hx.1 hy.1, hy.2⟩).hasDerivAt)
  rw [h0, zero_sub] at hslope
  have hdx : 0 < t - x := sub_pos.mpr hx.2
  have hmul := mul_pos (hpos c ⟨lt_trans hx.1 hc.1, hc.2⟩) hdx
  rw [hslope, div_mul_cancel₀ _ hdx.ne'] at hmul; linarith

private lemma pos_left_of_deriv_neg {g : ℝ → ℝ} {t δ : ℝ}
    (hcont : ContinuousOn g (Ioo (t - δ) (t + δ)))
    (hdiff : ∀ x ∈ Ioo (t - δ) t, DifferentiableAt ℝ g x)
    (h0 : g t = 0) (hneg : ∀ x ∈ Ioo (t - δ) t, deriv g x < 0) :
    ∀ x ∈ Ioo (t - δ) t, 0 < g x := by
  have h := neg_left_of_deriv_pos (g := fun s ↦ -g s) hcont.neg (fun x hx ↦ (hdiff x hx).neg)
    (by simp [h0]) (fun x hx ↦ by rw [deriv.fun_neg]; linarith [hneg x hx])
  intro x hx; linarith [h x hx]

private lemma eventually_pos_of_deriv4_pos {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 4 f t) (h0 : f t = 0) (h1 : deriv f t = 0)
    (h2 : deriv (deriv f) t = 0) (h3 : deriv (deriv (deriv f)) t = 0)
    (h4 : 0 < deriv (deriv (deriv (deriv f))) t) :
    ∀ᶠ s in 𝓝[≠] t, 0 < f s := by
  have hd3_has : HasDerivAt (deriv (deriv (deriv f))) (deriv (deriv (deriv (deriv f))) t) t := by
    have h1c : ContDiffAt ℝ 3 (deriv f) t := hf.derivWithin (m := 3) (by norm_num)
    have h2c : ContDiffAt ℝ 2 (deriv (deriv f)) t := h1c.derivWithin (m := 2) (by norm_num)
    exact ((h2c.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hslope := eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd3_has).eventually (lt_mem_nhds h4))
  obtain ⟨δ₁, hδ₁, hball'⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  obtain ⟨δ₂, hδ₂, hslope'⟩ := Metric.eventually_nhds_iff.mp hslope
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hc4 : ∀ x ∈ Ioo (t - δ) (t + δ), ContDiffAt ℝ 4 f x := fun x hx ↦
    hball' (by
      rw [Real.dist_eq, abs_lt]; have := min_le_left δ₁ δ₂
      constructor <;> linarith [hx.1, hx.2])
  have hf_diff : ∀ x ∈ Ioo (t - δ) (t + δ), DifferentiableAt ℝ f x := fun x hx ↦
    (hc4 x hx).differentiableAt (by norm_num)
  have hf1_diff : ∀ x ∈ Ioo (t - δ) (t + δ), DifferentiableAt ℝ (deriv f) x := fun x hx ↦
    ((hc4 x hx).derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)
  have hf2_diff : ∀ x ∈ Ioo (t - δ) (t + δ), DifferentiableAt ℝ (deriv (deriv f)) x := fun x hx ↦
    (((hc4 x hx).derivWithin (m := 3) (by norm_num)).derivWithin (m := 2)
      (by norm_num)).differentiableAt (by norm_num)
  have h3_right : ∀ x ∈ Ioo t (t + δ), 0 < deriv (deriv (deriv f)) x := fun x hx ↦ by
    have hdist : dist x t < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      exact lt_of_lt_of_le (by linarith [hx.2]) (min_le_right _ _)
    have hs := hslope' hdist (ne_of_gt hx.1)
    rw [slope_def_field, h3, sub_zero] at hs
    have hdx : 0 < x - t := sub_pos.mpr hx.1
    have := mul_pos hs hdx; rwa [div_mul_cancel₀ _ hdx.ne'] at this
  have h3_left : ∀ x ∈ Ioo (t - δ) t, deriv (deriv (deriv f)) x < 0 := fun x hx ↦ by
    have hdist : dist x t < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      exact lt_of_lt_of_le (by linarith [hx.1]) (min_le_right _ _)
    have hs := hslope' hdist (ne_of_lt hx.2)
    rw [slope_def_field, h3, sub_zero] at hs
    have hdx : x - t < 0 := sub_neg.mpr hx.2
    have := mul_neg_of_pos_of_neg hs hdx; rwa [div_mul_cancel₀ _ hdx.ne] at this
  have h2_r := pos_right_of_deriv_pos (fun x hx ↦ (hf2_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf2_diff x ⟨by linarith [hx.1], hx.2⟩) h2 h3_right
  have h2_l := pos_left_of_deriv_neg (fun x hx ↦ (hf2_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf2_diff x ⟨hx.1, by linarith [hx.2]⟩) h2 h3_left
  have h1_r := pos_right_of_deriv_pos (fun x hx ↦ (hf1_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf1_diff x ⟨by linarith [hx.1], hx.2⟩) h1 h2_r
  have h1_l := neg_left_of_deriv_pos (fun x hx ↦ (hf1_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf1_diff x ⟨hx.1, by linarith [hx.2]⟩) h1 h2_l
  have h0_r := pos_right_of_deriv_pos (fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf_diff x ⟨by linarith [hx.1], hx.2⟩) h0 h1_r
  have h0_l := pos_left_of_deriv_neg (fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf_diff x ⟨hx.1, by linarith [hx.2]⟩) h0 h1_l
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact h0_l s ⟨by linarith, hlt⟩
  · exact h0_r s ⟨hgt, by linarith⟩

private lemma norm_sq_sub_deriv4_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    let f := fun s ↦ ‖γ s - spaceEvolute γ t‖ ^ 2
    deriv (deriv (deriv (deriv f))) t =
      2 * frenetCurvature γ t * frenetTorsion γ t * evoluteSpeedFactor γ t := by
  intro f
  have hev1 : deriv f =ᶠ[𝓝 t] fun s ↦ -2 * normalPlaneFamily γ (spaceEvolute γ t) s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact (hasDerivAt_norm_sq_sub (spaceEvolute γ t) (hs.differentiableAt (by norm_num))).deriv
  have hev2 : deriv (deriv f) =ᶠ[𝓝 t]
      fun s ↦ -2 * deriv (normalPlaneFamily γ (spaceEvolute γ t)) s := by
    filter_upwards [hev1.deriv] with s hs; rw [hs, deriv_const_mul_field]
  have hev3 : deriv (deriv (deriv f)) =ᶠ[𝓝 t]
      fun s ↦ -2 * deriv (deriv (normalPlaneFamily γ (spaceEvolute γ t))) s := by
    filter_upwards [hev2.deriv] with s hs; rw [hs, deriv_const_mul_field]
  rw [hev3.deriv.self_of_nhds, deriv_const_mul_field,
    deriv3_normalPlaneFamily_spaceEvolute hγ hunit hκ hτ]; ring

/-- **Local exterior point criterion**: for a $C^4$ space curve with unit speed near $t$,
$\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$, if $\sigma_\gamma(t) \tau_\gamma(t) > 0$
(equivalently $[T, T'', T'''] / (\kappa^2 \tau) > \kappa^2$), then $\gamma(s)$ lies strictly
outside the osculating sphere at $t$ for all $s \neq t$ sufficiently close to $t$. -/
theorem local_exterior_of_evoluteSpeedFactor_mul_torsion_pos {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hpos : 0 < evoluteSpeedFactor γ t * frenetTorsion γ t) :
    ∀ᶠ s in 𝓝[≠] t, osculatingSphereRadius γ t < ‖γ s - spaceEvolute γ t‖ := by
  let f : ℝ → ℝ := fun s ↦ ‖γ s - spaceEvolute γ t‖ ^ 2 - osculatingSphereRadius γ t ^ 2
  have hf_c4 : ContDiffAt ℝ 4 f t := ((hγ.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have hosc := (isOsculatingSphere_iff_eq_osculatingSphere
    (hγ.of_le (by norm_num)) hunit hκ hτ).mpr rfl
  rw [isOsculatingSphere_iff, osculatingSphere_center, osculatingSphere_radius] at hosc
  have hf1 : deriv f = deriv (fun s ↦ ‖γ s - spaceEvolute γ t‖ ^ 2) := deriv_sub_const_fun _
  have h4 : 0 < deriv (deriv (deriv (deriv f))) t := by
    rw [hf1, norm_sq_sub_deriv4_spaceEvolute hγ hunit hκ hτ]
    have : 2 * frenetCurvature γ t * frenetTorsion γ t * evoluteSpeedFactor γ t =
        2 * frenetCurvature γ t * (evoluteSpeedFactor γ t * frenetTorsion γ t) := by ring
    rw [this]; positivity
  filter_upwards [eventually_pos_of_deriv4_pos hf_c4 (sub_eq_zero.mpr hosc.2.1)
    (by rw [hf1]; exact hosc.2.2.1) (by rw [hf1]; exact hosc.2.2.2.1)
    (by rw [hf1]; exact hosc.2.2.2.2) h4] with s hs
  have hsq : osculatingSphereRadius γ t ^ 2 < ‖γ s - spaceEvolute γ t‖ ^ 2 := by
    dsimp [f] at hs; linarith
  have hR0 := osculatingSphereRadius_nonneg γ t
  have hn0 := norm_nonneg (γ s - spaceEvolute γ t)
  nlinarith

/-- **Local interior point criterion**: for a $C^4$ space curve with unit speed near $t$,
$\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$, if $\sigma_\gamma(t) \tau_\gamma(t) < 0$
(equivalently $[T, T'', T'''] / (\kappa^2 \tau) < \kappa^2$), then $\gamma(s)$ lies strictly
inside the osculating sphere at $t$ for all $s \neq t$ sufficiently close to $t$. -/
theorem local_interior_of_evoluteSpeedFactor_mul_torsion_neg {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hneg : evoluteSpeedFactor γ t * frenetTorsion γ t < 0) :
    ∀ᶠ s in 𝓝[≠] t, ‖γ s - spaceEvolute γ t‖ < osculatingSphereRadius γ t := by
  let f : ℝ → ℝ := fun s ↦ ‖γ s - spaceEvolute γ t‖ ^ 2 - osculatingSphereRadius γ t ^ 2
  let g : ℝ → ℝ := fun s ↦ -f s
  have hf_c4 : ContDiffAt ℝ 4 f t := ((hγ.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have hosc := (isOsculatingSphere_iff_eq_osculatingSphere
    (hγ.of_le (by norm_num)) hunit hκ hτ).mpr rfl
  rw [isOsculatingSphere_iff, osculatingSphere_center, osculatingSphere_radius] at hosc
  have hf1 : deriv f = deriv (fun s ↦ ‖γ s - spaceEvolute γ t‖ ^ 2) := deriv_sub_const_fun _
  have hg1 : deriv g = fun s ↦ -deriv f s := funext fun _ ↦ deriv.fun_neg
  have hg2 : deriv (deriv g) = fun s ↦ -deriv (deriv f) s := by
    rw [hg1]; exact funext fun _ ↦ deriv.fun_neg
  have hg3 : deriv (deriv (deriv g)) = fun s ↦ -deriv (deriv (deriv f)) s := by
    rw [hg2]; exact funext fun _ ↦ deriv.fun_neg
  have hg4 : deriv (deriv (deriv (deriv g))) t = -deriv (deriv (deriv (deriv f))) t := by
    rw [hg3]; exact deriv.fun_neg
  have h4g : 0 < deriv (deriv (deriv (deriv g))) t := by
    rw [hg4, hf1, norm_sq_sub_deriv4_spaceEvolute hγ hunit hκ hτ]
    have : -(2 * frenetCurvature γ t * frenetTorsion γ t * evoluteSpeedFactor γ t) =
        2 * frenetCurvature γ t * (-(evoluteSpeedFactor γ t * frenetTorsion γ t)) := by ring
    rw [this]; nlinarith
  have hneg_ev : ∀ᶠ s in 𝓝[≠] t, 0 < g s :=
    eventually_pos_of_deriv4_pos hf_c4.neg (by simp [g, f, hosc.2.1])
      (by rw [hg1, hf1]; exact neg_eq_zero.mpr hosc.2.2.1)
      (by rw [hg2, hf1]; exact neg_eq_zero.mpr hosc.2.2.2.1)
      (by rw [hg3, hf1]; exact neg_eq_zero.mpr hosc.2.2.2.2) h4g
  filter_upwards [hneg_ev] with s hs
  have hsq : ‖γ s - spaceEvolute γ t‖ ^ 2 < osculatingSphereRadius γ t ^ 2 := by
    dsimp [g, f] at hs; linarith
  have hR0 := osculatingSphereRadius_nonneg γ t
  have hn0 := norm_nonneg (γ s - spaceEvolute γ t)
  nlinarith

/-! #### Circular Helix Computations and Sign-Slip Counterexample -/

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma deriv_circularHelix (r h t : ℝ) :
    deriv (circularHelix r h) t = toLp 2 ![-r * Real.sin t, r * Real.cos t, h] := by
  rw [funext (circularHelix_def r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by ring))
    (((hasDerivAt_id' t).const_mul h).congr_deriv (by ring))).deriv

private lemma deriv2_circularHelix (r h t : ℝ) :
    deriv (deriv (circularHelix r h)) t = toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
  rw [funext (deriv_circularHelix r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-r)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (hasDerivAt_const t h)).deriv

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; ring

private lemma deriv_curvatureRadius_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    deriv (curvatureRadius (circularHelix r h)) t = 0 := by
  rw [show curvatureRadius (circularHelix r h) = fun _ ↦ (r ^ 2 + h ^ 2) / r from
    funext (curvatureRadius_circularHelix hr h)]
  exact deriv_const t _

private lemma principalNormal_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    principalNormal (circularHelix r h) t = toLp 2 ![-Real.cos t, -Real.sin t, 0] := by
  have horth : ⟪deriv (deriv (circularHelix r h)) t, deriv (circularHelix r h) t⟫ = 0 := by
    rw [deriv2_circularHelix, deriv_circularHelix, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]; ring
  have hacc : curveNormalAccel (circularHelix r h) t =
      toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
    rw [curveNormalAccel_def, horth, zero_smul, smul_zero, sub_zero, deriv2_circularHelix]
  have hnorm : ‖curveNormalAccel (circularHelix r h) t‖ = r := by
    refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
    rw [hacc, norm_sq_toLp_vec3]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  rw [principalNormal_def, hnorm, hacc]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp [hr.ne']
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp [hr.ne']
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val,
      mul_zero]

/-- For $r > 0$, the circular helix $\gamma_{r, h}$ has constant evolute speed factor $h / r$. -/
@[simp, grind =] theorem evoluteSpeedFactor_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    evoluteSpeedFactor (circularHelix r h) t = h / r := by
  rw [evoluteSpeedFactor_def, curvatureRadius_circularHelix hr, frenetTorsion_circularHelix hr]
  simp only [deriv_curvatureRadius_circularHelix hr, zero_div, deriv_const, add_zero]
  have hpos : 0 < r ^ 2 + h ^ 2 := by positivity
  field_simp [hr.ne', hpos.ne']

/-- For $r > 0$, the osculating sphere radius of `circularHelix r h` is $(r^2 + h^2) / r$. -/
@[simp, grind =] theorem osculatingSphereRadius_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    osculatingSphereRadius (circularHelix r h) t = (r ^ 2 + h ^ 2) / r := by
  rw [(osculatingSphereRadius_eq_curvatureRadius_of_deriv_eq_zero
    (deriv_curvatureRadius_circularHelix hr h t)).1, curvatureRadius_circularHelix hr]

/-- For $r > 0$, the space evolute of `circularHelix r h` is again a circular helix, namely
`circularHelix (-(h ^ 2 / r)) h`. -/
theorem spaceEvolute_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    spaceEvolute (circularHelix r h) t = circularHelix (-(h ^ 2 / r)) h t := by
  rw [spaceEvolute_def, deriv_curvatureRadius_circularHelix hr, zero_div, zero_smul, add_zero,
    curvatureRadius_circularHelix hr, principalNormal_circularHelix hr]
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, circularHelix_apply_zero, circularHelix_apply_one,
      circularHelix_apply_two, Matrix.cons_val]
    field_simp [hr.ne']; ring

/-- Witness that $r'_\gamma(t) = 0$ can occur with $\sigma_\gamma(t) \neq 0$: on any circular helix
with $r > 0$ and $h \neq 0$, $r' = 0$, $R = r$, and $e(t)$ lies in the osculating plane while the
evolute has no cusp ($\sigma = h / r \neq 0$). -/
theorem circularHelix_deriv_curvatureRadius_eq_zero_and_evoluteSpeedFactor_ne_zero {r h : ℝ}
    (hr : 0 < r) (hh : h ≠ 0) (t : ℝ) :
    deriv (curvatureRadius (circularHelix r h)) t = 0 ∧
      osculatingSphereRadius (circularHelix r h) t = curvatureRadius (circularHelix r h) t ∧
      spaceEvolute (circularHelix r h) t ∈ osculatingPlane (circularHelix r h) t ∧
      evoluteSpeedFactor (circularHelix r h) t ≠ 0 := by
  have hdr := deriv_curvatureRadius_circularHelix hr h t
  obtain ⟨hR, hosc⟩ := osculatingSphereRadius_eq_curvatureRadius_of_deriv_eq_zero hdr
  refine ⟨hdr, hR, hosc, ?_⟩
  rw [evoluteSpeedFactor_circularHelix hr]; exact div_ne_zero hh hr.ne'

/-- For any circular helix with $r > 0$ and $h \neq 0$, every other point of the helix lies
strictly outside the osculating sphere at $t$. -/
theorem circularHelix_exterior_of_ne {r h : ℝ} (hr : 0 < r) (hh : h ≠ 0) {s t : ℝ}
    (hst : s ≠ t) :
    osculatingSphereRadius (circularHelix r h) t <
      ‖circularHelix r h s - spaceEvolute (circularHelix r h) t‖ := by
  rw [osculatingSphereRadius_circularHelix hr, spaceEvolute_circularHelix hr]
  have hdiff : circularHelix r h s - circularHelix (-(h ^ 2 / r)) h t =
      toLp 2 ![r * Real.cos s + h ^ 2 / r * Real.cos t,
        r * Real.sin s + h ^ 2 / r * Real.sin t, h * (s - t)] := by
    ext i
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply,
        circularHelix_apply_zero, circularHelix_apply_one, circularHelix_apply_two,
        Matrix.cons_val]; ring
  have hR_nonneg : 0 ≤ (r ^ 2 + h ^ 2) / r := by positivity
  have hsq_lt : ((r ^ 2 + h ^ 2) / r) ^ 2 <
      ‖circularHelix r h s - circularHelix (-(h ^ 2 / r)) h t‖ ^ 2 := by
    rw [hdiff, norm_sq_toLp_vec3]
    set u : ℝ := s - t
    have hsin_lt := Real.abs_sin_lt_abs (div_ne_zero (sub_ne_zero.mpr hst) two_ne_zero)
    have hsin_sq : Real.sin (u / 2) ^ 2 < (u / 2) ^ 2 := by
      simpa only [← sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg _) hsin_lt
    have hcos_id : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h2
      linear_combination -h2 - 2 * Real.sin_sq_add_cos_sq (u / 2)
    have htrig : 0 < u ^ 2 - 2 * (1 - Real.cos u) := by linarith
    have halg : (r * Real.cos s + h ^ 2 / r * Real.cos t) ^ 2 +
        (r * Real.sin s + h ^ 2 / r * Real.sin t) ^ 2 + (h * u) ^ 2 -
        ((r ^ 2 + h ^ 2) / r) ^ 2 = h ^ 2 * (u ^ 2 - 2 * (1 - Real.cos u)) := by
      have hcs := Real.cos_sub s t
      have h1 := Real.sin_sq_add_cos_sq s
      have h2 := Real.sin_sq_add_cos_sq t
      field_simp [hr.ne']
      linear_combination r ^ 4 * h1 + h ^ 4 * h2 - 2 * r ^ 2 * h ^ 2 * hcs
    have hpos : 0 < h ^ 2 * (u ^ 2 - 2 * (1 - Real.cos u)) := mul_pos (sq_pos_of_ne_zero hh) htrig
    linarith
  have hn_nonneg := norm_nonneg (circularHelix r h s - circularHelix (-(h ^ 2 / r)) h t)
  nlinarith

/-- **Explicit counterexample to the source sign slip on interior/exterior points**: the unit-speed
circular helix $\gamma(s) = \mathrm{circularHelix}\,(3/5)\,(4/5)\,s$ has $\|\gamma'(s)\| = 1$,
$\kappa = 3/5 > 0$, $\tau = 4/5 > 0$, $\sigma = 4/3 > 0$, and $\sigma \tau = 16/15 > 0$, yet lies
strictly *outside* its osculating sphere at $t$ for every $s \neq t$. -/
theorem unitSpeed_circularHelix_three_fifths_four_fifths_exterior :
    let γ := circularHelix (3 / 5) (4 / 5)
    (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
    (∀ t : ℝ, frenetCurvature γ t = 3 / 5 ∧ frenetTorsion γ t = 4 / 5 ∧
      evoluteSpeedFactor γ t = 4 / 3 ∧ 0 < evoluteSpeedFactor γ t * frenetTorsion γ t) ∧
    (∀ t s : ℝ, s ≠ t → osculatingSphereRadius γ t < ‖γ s - spaceEvolute γ t‖) := by
  intro γ
  have hr : (0 : ℝ) < 3 / 5 := by norm_num
  have hh : (4 / 5 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun s ↦ ?_, fun t ↦ ?_, fun t s hst ↦ circularHelix_exterior_of_ne hr hh hst⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, deriv_circularHelix, norm_sq_toLp_vec3]
    linear_combination (3 / 5 : ℝ) ^ 2 * Real.sin_sq_add_cos_sq s
  · rw [frenetCurvature_circularHelix hr, frenetTorsion_circularHelix hr,
      evoluteSpeedFactor_circularHelix hr]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end InteriorAndExteriorPoints

end Papers.arxiv_2212_09716
