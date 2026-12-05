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

public import Papers.arxiv_2212_09716.Basic
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Involutes, Rolling Osculating Planes, Monodromy, and Osculating Circles

Formalization of the involute, rolling-plane monodromy, and osculating-circle results from
Section 3 of D. Fuchs, I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov,
*Differential geometry of space curves: forgotten chapters* (`arXiv:2212.09716v1`,
`evolutes8.tex`, lines 372–468):

1. **Planar development $e_H$**: `cumulativeCurvature`, `planarDevelopment`, unit speed, and
   signed curvature $\kappa_{e_H}(t) = \kappa_e(t)$.
2. **Rolling osculating plane and involutes**: `osculatingFrameMap` and `rollingPlaneMap` $R_t(p)$
   (isometry onto `osculatingPlane e t`, equidistance of involutes, purely binormal velocity,
   cusps on the tangent line of $e$, and evolute–involute duality).
3. **Monodromy of closed space curves**: `rollingMonodromy`, `rollingMonodromyInv`, return-map
   identity, contact-element uniqueness (Proposition, lines 392–394), rotation angle equal to total
   curvature (Corollary, lines 401–403), unique closed involute when total curvature $\notin
   2\pi\mathbb{Z}$, and the all-involutes-closed criterion when the angle vanishes.
4. **Osculating circles and Proposition `\label{link}`**: `osculatingCircleCenter`,
   `osculatingCircle`, `osculatingDisk`, rigorous $C^3$ proof of strict open half-space separation
   and disjointness from nearby osculating planes/disks (unlinking), plus the cubic-model and
   trace-envelope parabola calculation (lines 434–466).

## Main declarations

- `cumulativeCurvature`, `planarDevelopment`, `planarSignedCurvature_planarDevelopment`.
- `osculatingFrameMap`, `rollingPlaneMap`, `dist_rollingPlaneMap`, `hasDerivAt_rollingPlaneMap`,
  `deriv_rollingPlaneMap_eq_zero_iff_mem_tangentLine`,
  `isOnRegressionEdge_normalPlaneFamily_rollingPlaneMap_iff`.
- `rollingMonodromy`, `rollingMonodromyInv`, `rollingMonodromy_maps_initial_contact`,
  `rollingMonodromy_unique_of_orientationPreserving_isometry`,
  `rollingMonodromy_rotationAngle_eq_totalCurvature`, `existsUnique_closed_involute`,
  `rollingMonodromy_eq_id_of_angle_eq_zero_of_fixedPoint`,
  `all_involutes_periodic_of_angle_eq_zero_of_fixedPoint`.
- `osculatingCircleCenter`, `osculatingCircle`, `osculatingDisk`,
  `osculatingDisk_strict_halfSpace_eventually`,
  `osculatingCircle_disjoint_osculatingPlane_eventually`,
  `osculatingDisk_disjoint_osculatingDisk_eventually`.
- `cubicModelPlaneFamily`, `cubicModelCurve`, `cubicTraceLine`, `cubicTraceParabola`,
  `curvatureRadius_cubicModelCurve_lt_cubicTraceParabola`,
  `cubicModel_osculatingCircle_disjoint_traceLine`.

## Source correspondence

- `evolutes8.tex` `\paragraph{Involutes}` (lines 372–415): `cumulativeCurvature`,
  `planarDevelopment`, `osculatingFrameMap`, `rollingPlaneMap`, `rollingMonodromy`, Proposition
  (lines 392–394), Corollary (lines 401–403), and fixed-point criteria for closed involutes.
- `evolutes8.tex` `\paragraph{Osculating circles}`, Proposition `\label{link}` (lines 416–468):
  `osculatingCircle`, `osculatingDisk`, `osculatingCircle_disjoint_osculatingPlane_eventually`,
  `osculatingCircle_disjoint_osculatingDisk_eventually`,
  `osculatingCircle_strict_halfSpace_eventually`, and the cubic-model / parabola comparison.

## Formalization Notes

None in this section (the cubic-model radius formulas on lines 448 and 456 implicitly assume
$b c > 0$; in general the unsigned radius of curvature uses $|b c|$).
-/

public section

namespace Papers.arxiv_2212_09716

open EuclideanGeometry Filter InnerProductGeometry MeasureTheory Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Cumulative Curvature and Planar Development -/

section PlanarDevelopment

/-- Cumulative curvature $\theta(t) = \int_0^t \kappa_e(s)\,ds$ of a space curve $e$. -/
noncomputable def cumulativeCurvature (e : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, frenetCurvature e s
lemma cumulativeCurvature_def (e : ℝ → ℝ³) (t : ℝ) :
    cumulativeCurvature e t = ∫ s in (0 : ℝ)..t, frenetCurvature e s := by rfl
@[simp, grind =] lemma cumulativeCurvature_zero (e : ℝ → ℝ³) : cumulativeCurvature e 0 = 0 := by
  rw [cumulativeCurvature_def, intervalIntegral.integral_same]

theorem continuous_frenetCurvature_of_unitSpeed {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) : Continuous (frenetCurvature e) := by
  rw [show frenetCurvature e = fun s ↦ ‖deriv (deriv e) s‖ from
    funext fun s ↦ frenetCurvature_of_unitSpeed he.contDiffAt (Eventually.of_forall hunit)]
  exact (continuous_iff_continuousAt.mpr fun s ↦
    ((he.contDiffAt.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
      (by norm_num)).continuousAt).norm

theorem hasDerivAt_cumulativeCurvature {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    HasDerivAt (cumulativeCurvature e) (frenetCurvature e t) t := by
  have hcont := continuous_frenetCurvature_of_unitSpeed he hunit
  rw [funext (cumulativeCurvature_def e)]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

theorem deriv_cumulativeCurvature {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    deriv (cumulativeCurvature e) t = frenetCurvature e t :=
  (hasDerivAt_cumulativeCurvature he hunit t).deriv

theorem continuous_cumulativeCurvature {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) : Continuous (cumulativeCurvature e) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cumulativeCurvature he hunit t).continuousAt

/-- Planar development $e_H(t) = \int_0^t R_{\theta(s)} e_0\,ds$ of a space curve $e$. -/
noncomputable def planarDevelopment (e : ℝ → ℝ³) (t : ℝ) : ℝ² :=
  ∫ s in (0 : ℝ)..t, planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) 1)
lemma planarDevelopment_def (e : ℝ → ℝ³) (t : ℝ) :
    planarDevelopment e t =
      ∫ s in (0 : ℝ)..t,
        planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) 1) := by rfl
@[simp, grind =] lemma planarDevelopment_zero (e : ℝ → ℝ³) : planarDevelopment e 0 = 0 := by
  rw [planarDevelopment_def, intervalIntegral.integral_same]

private lemma continuous_planarRot_comp {θ : ℝ → ℝ} (hθ : Continuous θ) (v : ℝ²) :
    Continuous (fun s ↦ planarRot (θ s) v) := by
  rw [show (fun s ↦ planarRot (θ s) v) = fun s ↦ Real.cos (θ s) • v + Real.sin (θ s) • rot90 v
    from funext fun s ↦ planarRot_apply (θ s) v]
  exact ((Real.continuous_cos.comp hθ).smul continuous_const).add
    ((Real.continuous_sin.comp hθ).smul continuous_const)

private lemma norm_single_fin2 (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i

theorem hasDerivAt_planarDevelopment {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    HasDerivAt (planarDevelopment e)
      (planarRot (cumulativeCurvature e t) (EuclideanSpace.single (0 : Fin 2) 1)) t := by
  have hcont := continuous_planarRot_comp (continuous_cumulativeCurvature he hunit)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [funext (planarDevelopment_def e)]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

theorem deriv_planarDevelopment {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    deriv (planarDevelopment e) t =
      planarRot (cumulativeCurvature e t) (EuclideanSpace.single (0 : Fin 2) 1) :=
  (hasDerivAt_planarDevelopment he hunit t).deriv

/-- The planar development $e_H$ is parametrized by arclength ($\|e_H'(t)\| = 1$). -/
theorem norm_deriv_planarDevelopment {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    ‖deriv (planarDevelopment e) t‖ = 1 := by
  rw [deriv_planarDevelopment he hunit t, LinearIsometryEquiv.norm_map, norm_single_fin2 0]

/-- The planar development $e_H$ has signed curvature $\kappa_{e_H}(t) = \kappa_e(t)$. -/
theorem planarSignedCurvature_planarDevelopment {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    planarSignedCurvature (planarDevelopment e) t = frenetCurvature e t := by
  have hvel : deriv (planarDevelopment e) =ᶠ[𝓝 t] fun s ↦
      (1 : ℝ) • planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    Eventually.of_forall fun s ↦ by dsimp only; rw [one_smul, deriv_planarDevelopment he hunit s]
  have hu : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_single_fin2 0]; exact one_ne_zero)
  rw [planarSignedCurvature_eq_deriv_angle_div_norm hvel (differentiableAt_const (1 : ℝ))
    (hasDerivAt_cumulativeCurvature he hunit t).differentiableAt zero_lt_one hu,
    deriv_cumulativeCurvature he hunit t, norm_deriv_planarDevelopment he hunit t, div_one]

theorem planarCurvature_planarDevelopment {e : ℝ → ℝ³}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (t : ℝ) :
    planarCurvature (planarDevelopment e) t = frenetCurvature e t := by
  rw [planarCurvature_def, planarSignedCurvature_planarDevelopment he hunit t,
    abs_of_nonneg (frenetCurvature_nonneg e t)]

end PlanarDevelopment

/-! ### Section 2: Rolling Osculating Plane, Involutes, Cusps, and Evolute-Involute Duality -/

section RollingOsculatingPlane

/-- Canonical Frenet-frame affine embedding of $\mathbb{R}^2$ into `osculatingPlane e t`. -/
noncomputable def osculatingFrameMap (e : ℝ → ℝ³) (t : ℝ) (w : ℝ²) : ℝ³ :=
  e t + w 0 • curveTangent e t + w 1 • principalNormal e t
lemma osculatingFrameMap_def (e : ℝ → ℝ³) (t : ℝ) (w : ℝ²) :
    osculatingFrameMap e t w = e t + w 0 • curveTangent e t + w 1 • principalNormal e t := by rfl
@[simp, grind =] lemma osculatingFrameMap_zero (e : ℝ → ℝ³) (t : ℝ) :
    osculatingFrameMap e t 0 = e t := by simp [osculatingFrameMap_def]

theorem osculatingFrameMap_mem_osculatingPlane (e : ℝ → ℝ³) (t : ℝ) (w : ℝ²) :
    osculatingFrameMap e t w ∈ osculatingPlane e t := by
  rw [mem_osculatingPlane_iff, osculatingFrameMap_def,
    show e t + w 0 • curveTangent e t + w 1 • principalNormal e t - e t =
      w 0 • curveTangent e t + w 1 • principalNormal e t by abel,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_curveTangent_curveBinormal, inner_principalNormal_curveBinormal]; ring

theorem isometry_osculatingFrameMap {e : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature e t) :
    Isometry (osculatingFrameMap e t) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [isometry_iff_dist_eq]; intro w₁ w₂
  have hsub : osculatingFrameMap e t w₁ - osculatingFrameMap e t w₂ =
      (w₁ 0 - w₂ 0) • curveTangent e t + (w₁ 1 - w₂ 1) • principalNormal e t := by
    simp only [osculatingFrameMap_def, sub_smul]; abel
  have hsq : ‖osculatingFrameMap e t w₁ - osculatingFrameMap e t w₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; ring
  rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (w₁ - w₂)), hsq]

theorem range_osculatingFrameMap {e : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature e t) :
    Set.range (osculatingFrameMap e t) = (osculatingPlane e t : Set ℝ³) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  ext P; refine ⟨?_, fun hP ↦ ?_⟩
  · rintro ⟨w, rfl⟩; exact osculatingFrameMap_mem_osculatingPlane e t w
  · have hB : ⟪curveBinormal e t, P - e t⟫ = 0 := by
      rw [real_inner_comm]; exact mem_osculatingPlane_iff.mp hP
    refine ⟨toLp 2 ![⟪curveTangent e t, P - e t⟫, ⟪principalNormal e t, P - e t⟫], ?_⟩
    have hexp := hf.eq_inner_smul_add (P - e t)
    rw [hB, zero_smul, add_zero] at hexp; rw [osculatingFrameMap_def]
    change e t + ⟪curveTangent e t, P - e t⟫ • curveTangent e t +
      ⟪principalNormal e t, P - e t⟫ • principalNormal e t = P
    rw [add_assoc, ← hexp, add_sub_cancel]

/-- The **rolling osculating-plane map** $R_t : \mathbb{R}^2 \to \mathbb{R}^3$ rolling $H$ along
the tangent developable of $e$ without slipping or twisting. -/
noncomputable def rollingPlaneMap (e : ℝ → ℝ³) (t : ℝ) (p : ℝ²) : ℝ³ :=
  osculatingFrameMap e t (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t))
lemma rollingPlaneMap_def (e : ℝ → ℝ³) (t : ℝ) (p : ℝ²) :
    rollingPlaneMap e t p =
      osculatingFrameMap e t (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) :=
  by rfl
@[simp, grind =] lemma rollingPlaneMap_zero (e : ℝ → ℝ³) (p : ℝ²) :
    rollingPlaneMap e 0 p = osculatingFrameMap e 0 p := by simp [rollingPlaneMap_def]
theorem rollingPlaneMap_mem_osculatingPlane (e : ℝ → ℝ³) (t : ℝ) (p : ℝ²) :
    rollingPlaneMap e t p ∈ osculatingPlane e t := osculatingFrameMap_mem_osculatingPlane e t _
@[simp, grind =] theorem rollingPlaneMap_planarDevelopment (e : ℝ → ℝ³) (t : ℝ) :
    rollingPlaneMap e t (planarDevelopment e t) = e t := by simp [rollingPlaneMap_def]
theorem isometry_rollingPlaneMap {e : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature e t) :
    Isometry (rollingPlaneMap e t) :=
  (isometry_osculatingFrameMap hκ).comp
    ((planarRot (-cumulativeCurvature e t)).isometry.comp
      (Isometry.of_dist_eq fun _ _ ↦ by simp [dist_eq_norm]))
/-- **Involutes are equidistant**: the distance between two trajectories at any
parameter equals the Euclidean distance between their base points in $\mathbb{R}^2$. -/
theorem dist_rollingPlaneMap {e : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature e t) (p q : ℝ²) :
    dist (rollingPlaneMap e t p) (rollingPlaneMap e t q) = dist p q :=
  (isometry_rollingPlaneMap hκ).dist_eq p q

private lemma hasDerivAt_rollingCoords {e : ℝ → ℝ³} (t : ℝ) (p : ℝ²)
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) :
    HasDerivAt (fun s ↦ planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s))
      (-frenetCurvature e t •
          rot90 (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) -
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have hrot_clm := (hasDerivAt_planarRot_symm_clm (cumulativeCurvature e t)).scomp t
    (hasDerivAt_cumulativeCurvature he hunit t)
  have happ := hrot_clm.clm_apply ((hasDerivAt_planarDevelopment he hunit t).const_sub p)
  refine (happ.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [Function.comp_apply, planarRot_symm])).congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    map_neg, rot90CLM_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    smul_neg, ← neg_smul, sub_eq_add_neg]
  rw [planarRot_symm]

/-- **Rolling velocity without slipping or twisting**:
$\frac{d}{dt} R_t(p) = (w_1(t)\,\tau_e(t))\,B_e(t)$. -/
theorem hasDerivAt_rollingPlaneMap {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hκ : 0 < frenetCurvature e t) :
    HasDerivAt (fun s ↦ rollingPlaneMap e s p)
      (((planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 *
        frenetTorsion e t) • curveBinormal e t) t := by
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have hw := hasDerivAt_rollingCoords t p he2 hunit
  let pr0 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr1 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have he_d : HasDerivAt e (curveTangent e t) t := by
    rw [curveTangent_of_unitSpeed (hunit t)]
    exact (he.differentiable (by norm_num) t).hasDerivAt
  have hcomb := (he_d.add ((pr0.hasFDerivAt.comp_hasDerivAt t hw).smul
    (hasDerivAt_curveTangent_of_unitSpeed he2.contDiffAt (hunit t)))).add
    ((pr1.hasFDerivAt.comp_hasDerivAt t hw).smul
      (hasDerivAt_principalNormal_of_unitSpeed he.contDiffAt (hunit t) hκ))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  set w := planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)
  have h0 : pr0 (-frenetCurvature e t • rot90 w - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      frenetCurvature e t * w 1 - 1 := by
    simp [pr0, PiLp.proj_apply, rot90_apply_zero, EuclideanSpace.single]
  have h1 : pr1 (-frenetCurvature e t • rot90 w - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      -(frenetCurvature e t * w 0) := by
    simp [pr1, PiLp.proj_apply, rot90_apply_one, EuclideanSpace.single]
  change curveTangent e t + (w 0 • (frenetCurvature e t • principalNormal e t) +
      pr0 (-frenetCurvature e t • rot90 w - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) •
        curveTangent e t) +
    (w 1 • (-frenetCurvature e t • curveTangent e t + frenetTorsion e t • curveBinormal e t) +
      pr1 (-frenetCurvature e t • rot90 w - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) •
        principalNormal e t) = (w 1 * frenetTorsion e t) • curveBinormal e t
  rw [h0, h1]; simp only [smul_add, smul_smul, neg_smul, smul_neg]; module

theorem deriv_rollingPlaneMap {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hκ : 0 < frenetCurvature e t) :
    deriv (fun s ↦ rollingPlaneMap e s p) t =
      ((planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 *
        frenetTorsion e t) • curveBinormal e t :=
  (hasDerivAt_rollingPlaneMap p he hunit hκ).deriv

/-- Velocity of any involute $s \mapsto R_s(p)$ at $t$ is orthogonal to `osculatingPlane e t`. -/
theorem inner_deriv_rollingPlaneMap_eq_zero_of_mem_osculatingPlane {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hκ : 0 < frenetCurvature e t)
    {v : ℝ³} (hv : v ∈ (osculatingPlane e t).direction) :
    ⟪deriv (fun s ↦ rollingPlaneMap e s p) t, v⟫ = 0 := by
  rw [deriv_rollingPlaneMap p he hunit hκ, real_inner_smul_left]
  rw [osculatingPlane_def, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  rw [hv, mul_zero]

/-- **Cusp coordinate criterion**: when $\tau_e(t) \neq 0$, an involute has zero velocity at $t$
iff its rolling-frame normal coordinate vanishes. -/
theorem deriv_rollingPlaneMap_eq_zero_iff {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hκ : 0 < frenetCurvature e t) (hτ : frenetTorsion e t ≠ 0) :
    deriv (fun s ↦ rollingPlaneMap e s p) t = 0 ↔
      (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hBne : curveBinormal e t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  rw [deriv_rollingPlaneMap p he hunit hκ, smul_eq_zero, or_iff_left hBne,
    mul_eq_zero, or_iff_left hτ]

theorem rollingPlaneMap_mem_tangentLine_iff {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (hκ : 0 < frenetCurvature e t) :
    rollingPlaneMap e t p ∈ AffineSubspace.mk' (e t) (Submodule.span ℝ {curveTangent e t}) ↔
      (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  set w := planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    show rollingPlaneMap e t p - e t = w 0 • curveTangent e t + w 1 • principalNormal e t by
      simp only [rollingPlaneMap_def, osculatingFrameMap_def, w]; abel]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hw1 ↦ ⟨w 0, by rw [hw1, zero_smul, add_zero]⟩⟩
  have hdot := congrArg (fun v ↦ ⟪v, principalNormal e t⟫) hc
  simp only [real_inner_smul_left, inner_add_left, hf.inner_t_n, hf.inner_n_n,
    mul_zero, zero_add, mul_one] at hdot; exact hdot.symm

/-- **Cusps occur on the tangent developable**: the velocity of a rolling trajectory
vanishes if and only if the point lies on the tangent line of $e$ (or $\tau_e = 0$). -/
theorem deriv_rollingPlaneMap_eq_zero_iff_mem_tangentLine {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hκ : 0 < frenetCurvature e t) (hτ : frenetTorsion e t ≠ 0) :
    deriv (fun s ↦ rollingPlaneMap e s p) t = 0 ↔
      rollingPlaneMap e t p ∈ AffineSubspace.mk' (e t) (Submodule.span ℝ {curveTangent e t}) :=
  (deriv_rollingPlaneMap_eq_zero_iff p he hunit hκ hτ).trans
    (rollingPlaneMap_mem_tangentLine_iff p hκ).symm

/-- **Normal plane of an involute equals the osculating plane of $e$** whenever
$w_1(t)\tau_e(t) \neq 0$. -/
theorem normalPlane_rollingPlaneMap {e : ℝ → ℝ³} {t : ℝ} (p : ℝ²)
    (he : ContDiff ℝ 3 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hκ : 0 < frenetCurvature e t)
    (hspeed : (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 *
      frenetTorsion e t ≠ 0) :
    normalPlane (fun s ↦ rollingPlaneMap e s p) t = osculatingPlane e t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hBne : curveBinormal e t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  have hd := deriv_rollingPlaneMap p he hunit hκ
  have hreg_inv : deriv (fun s ↦ rollingPlaneMap e s p) t ≠ 0 := by
    rw [hd]; exact smul_ne_zero hspeed hBne
  have hmem : ⟪curveBinormal e t, rollingPlaneMap e t p - e t⟫ = 0 := by
    rw [real_inner_comm]
    exact mem_osculatingPlane_iff.mp (rollingPlaneMap_mem_osculatingPlane e t p)
  ext P
  rw [mem_normalPlane_iff_inner_deriv hreg_inv, mem_osculatingPlane_iff, hd, real_inner_smul_left,
    mul_eq_zero, or_iff_right hspeed, real_inner_comm (curveBinormal e t) (P - e t),
    show P - rollingPlaneMap e t p = (P - e t) - (rollingPlaneMap e t p - e t) by abel,
    inner_sub_right, hmem, sub_zero]

private lemma hasDerivAt_mul_of_eq_zero_local {f g : ℝ → ℝ} {g' t : ℝ}
    (hf : ContinuousAt f t) (hg : HasDerivAt g g' t) (hg0 : g t = 0) :
    HasDerivAt (fun s ↦ f s * g s) (f t * g') t := by
  rw [hasDerivAt_iff_tendsto_slope, show slope (fun s ↦ f s * g s) t = fun s ↦ f s * slope g t s
    from funext fun s ↦ by simp [slope_def_field, hg0, mul_div_assoc]]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp hg)

/-- **Evolute–involute duality**: $e$ is the evolute of each regular rolling-plane involute
$s \mapsto R_s(p)$. -/
theorem isOnRegressionEdge_normalPlaneFamily_rollingPlaneMap_iff {e : ℝ → ℝ³} {t : ℝ} {P : ℝ³}
    (p : ℝ²) (he : ContDiff ℝ 4 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hκ : 0 < frenetCurvature e t)
    (hspeed : (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) 1 *
      frenetTorsion e t ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily (fun s ↦ rollingPlaneMap e s p)) P t ↔ P = e t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have he3 : ContDiff ℝ 3 e := he.of_le (by norm_num)
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have hτ : frenetTorsion e t ≠ 0 := right_ne_zero_of_mul hspeed
  let w₁ : ℝ → ℝ := fun s ↦ (planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s)) 1
  let lam : ℝ → ℝ := fun s ↦ w₁ s * frenetTorsion e s
  let F : ℝ → ℝ := osculatingPlaneFamily e P
  let G : ℝ → ℝ := normalPlaneFamily (fun s ↦ rollingPlaneMap e s p) P
  have hκ_cont := continuous_frenetCurvature_of_unitSpeed he2 hunit
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion e) t :=
    contDiffAt_frenetTorsion (n := 1) he.contDiffAt hreg hacc
  have hw1_d : ∀ s, HasDerivAt w₁
      (-(frenetCurvature e s *
        (planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s)) 0)) s := fun s ↦ by
    let pr1 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (pr1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rollingCoords s p he2 hunit)).congr_deriv
      (by simp [pr1, PiLp.proj_apply, rot90_apply_one, EuclideanSpace.single])
  have hw1_cont : Continuous w₁ := continuous_iff_continuousAt.mpr fun s ↦ (hw1_d s).continuousAt
  have hdw1_cont : Continuous (deriv w₁) := by
    rw [show deriv w₁ = fun s ↦ -(frenetCurvature e s *
        (planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s)) 0) from
      funext fun s ↦ (hw1_d s).deriv]
    let pr0 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    exact (hκ_cont.mul (pr0.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_rollingCoords s p he2 hunit).continuousAt))).neg
  have hlam_cont : ContinuousAt lam t := hw1_cont.continuousAt.mul hτ_c1.continuousAt
  have hdlam_cont : ContinuousAt (deriv lam) t := by
    have hev : deriv lam =ᶠ[𝓝 t]
        fun s ↦ deriv w₁ s * frenetTorsion e s + w₁ s * deriv (frenetTorsion e) s :=
      (hτ_c1.eventually (by simp)).mono fun s hsτ ↦
        ((hw1_d s).differentiableAt.hasDerivAt.mul (hsτ.differentiableAt one_ne_zero).hasDerivAt
          |>.deriv)
    exact ((hdw1_cont.continuousAt.mul hτ_c1.continuousAt).add
      (hw1_cont.continuousAt.mul (hτ_c1.derivWithin (m := 0) (by norm_num)).continuousAt)).congr
      hev.symm
  have hG_eq : ∀ᶠ s in 𝓝 t, G s = lam s * F s :=
    (hκ_cont.continuousAt.eventually (lt_mem_nhds hκ)).mono fun s hsκ ↦ by
      have hmem : ⟪curveBinormal e s, rollingPlaneMap e s p - e s⟫ = 0 := by
        rw [real_inner_comm]
        exact mem_osculatingPlane_iff.mp (rollingPlaneMap_mem_osculatingPlane e s p)
      rw [show G s = ⟪deriv (fun u ↦ rollingPlaneMap e u p) s, P - rollingPlaneMap e s p⟫ from
          normalPlaneFamily_def _ _ _,
        show F s = ⟪curveBinormal e s, P - e s⟫ from osculatingPlaneFamily_def _ _ _,
        deriv_rollingPlaneMap p he3 hunit hsκ, real_inner_smul_left,
        show P - rollingPlaneMap e s p = (P - e s) - (rollingPlaneMap e s p - e s) by abel,
        inner_sub_right, hmem, sub_zero]
  have hF_has_ev : ∀ᶠ s in 𝓝 t, HasDerivAt F (-frenetTorsion e s * rectifyingPlaneFamily e P s) s :=
    (hκ_cont.continuousAt.eventually (lt_mem_nhds hκ)).mono fun s hsκ ↦ by
      rw [rectifyingPlaneFamily_def]
      exact hasDerivAt_osculatingPlaneFamily_of_unitSpeed P he3.contDiffAt (hunit s) hsκ
  have hG_deriv_ev : deriv G =ᶠ[𝓝 t] fun s ↦ deriv lam s * F s + lam s * deriv F s := by
    filter_upwards [hG_eq.eventually_nhds, hτ_c1.eventually (by simp), hF_has_ev] with s hsG hsτ hsF
    have hslam : DifferentiableAt ℝ lam s :=
      (hw1_d s).differentiableAt.mul (hsτ.differentiableAt one_ne_zero)
    rw [((hslam.hasDerivAt.mul hsF).congr_of_eventuallyEq hsG).deriv, hsF.deriv]
  have hF_deriv_ev : deriv F =ᶠ[𝓝 t] fun s ↦ -frenetTorsion e s * rectifyingPlaneFamily e P s :=
    hF_has_ev.mono fun _ hs ↦ hs.deriv
  have hG2_of : F t = 0 → deriv F t = 0 →
      deriv (deriv G) t = lam t * deriv (deriv F) t := fun hF0 hF1 ↦ by
    have hrect0 : rectifyingPlaneFamily e P t = 0 :=
      (mul_eq_zero.mp (hF_deriv_ev.self_of_nhds.symm.trans hF1)).resolve_left (neg_ne_zero.mpr hτ)
    have hF2 : HasDerivAt (deriv F) (deriv (deriv F) t) t := by
      have hd2 := (hasDerivAt_mul_of_eq_zero_local hτ_c1.continuousAt.neg
        (hasDerivAt_rectifyingPlaneFamily_of_unitSpeed P he3.contDiffAt (hunit t) hκ)
        hrect0).congr_of_eventuallyEq hF_deriv_ev
      exact hd2.deriv ▸ hd2
    have h1 := hasDerivAt_mul_of_eq_zero_local hdlam_cont hF_has_ev.self_of_nhds hF0
    have h2 := hasDerivAt_mul_of_eq_zero_local hlam_cont hF2 hF1
    rw [((h1.add h2).congr_of_eventuallyEq hG_deriv_ev).deriv,
      ← hF_has_ev.self_of_nhds.deriv, hF1, mul_zero, zero_add]
  have hreg_iff : IsOnRegressionEdge (normalPlaneFamily (fun s ↦ rollingPlaneMap e s p)) P t ↔
      IsOnRegressionEdge (osculatingPlaneFamily e) P t := by
    rw [isOnRegressionEdge_iff, isOnRegressionEdge_iff]
    change (G t = 0 ∧ deriv G t = 0 ∧ deriv (deriv G) t = 0) ↔
      (F t = 0 ∧ deriv F t = 0 ∧ deriv (deriv F) t = 0)
    have hGt : G t = lam t * F t := hG_eq.self_of_nhds
    have hG1t : deriv G t = deriv lam t * F t + lam t * deriv F t := hG_deriv_ev.self_of_nhds
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
    · have hF0 : F t = 0 := (mul_eq_zero.mp (hGt.symm.trans h0)).resolve_left hspeed
      have hF1 : deriv F t = 0 := by
        rw [hG1t, hF0, mul_zero, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_left hspeed
      exact ⟨hF0, hF1, (mul_eq_zero.mp (by rwa [hG2_of hF0 hF1] at h2)).resolve_left hspeed⟩
    · exact ⟨by rw [hGt, h0, mul_zero], by rw [hG1t, h0, h1, mul_zero, mul_zero, add_zero],
        by rw [hG2_of h0 h1, h2, mul_zero]⟩
  exact hreg_iff.trans (isOnRegressionEdge_osculatingPlaneFamily_iff he3.contDiffAt
    (Eventually.of_forall hunit) hκ hτ)

end RollingOsculatingPlane

/-! ### Section 3: Monodromy of Closed Space Curves -/

section Monodromy

/-- The **monodromy** of rolling $H$ once around a closed ($L$-periodic) space curve $e$:
$p \mapsto R_{\theta(L)} p + e_H(L)$. -/
noncomputable def rollingMonodromy (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) : ℝ² :=
  planarRot (cumulativeCurvature e L) p + planarDevelopment e L
lemma rollingMonodromy_def (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) :
    rollingMonodromy e L p = planarRot (cumulativeCurvature e L) p + planarDevelopment e L := by rfl
/-- Inverse of `rollingMonodromy e L`: $p \mapsto R_{-\theta(L)}(p - e_H(L))$. -/
noncomputable def rollingMonodromyInv (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) : ℝ² :=
  planarRot (-cumulativeCurvature e L) (p - planarDevelopment e L)
lemma rollingMonodromyInv_def (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) :
    rollingMonodromyInv e L p =
      planarRot (-cumulativeCurvature e L) (p - planarDevelopment e L) := by rfl
@[simp] theorem rollingMonodromy_rollingMonodromyInv (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) :
    rollingMonodromy e L (rollingMonodromyInv e L p) = p := by
  rw [rollingMonodromy_def, rollingMonodromyInv_def, ← planarRot_symm,
    LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
@[simp] theorem rollingMonodromyInv_rollingMonodromy (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) :
    rollingMonodromyInv e L (rollingMonodromy e L p) = p := by
  rw [rollingMonodromyInv_def, rollingMonodromy_def, add_sub_cancel_right, ← planarRot_symm,
    LinearIsometryEquiv.symm_apply_apply]
theorem isometry_rollingMonodromy (e : ℝ → ℝ³) (L : ℝ) : Isometry (rollingMonodromy e L) :=
  (isometry_add_right (planarDevelopment e L)).comp (planarRot (cumulativeCurvature e L)).isometry
theorem rollingMonodromyInv_eq_self_iff (e : ℝ → ℝ³) (L : ℝ) (p : ℝ²) :
    rollingMonodromyInv e L p = p ↔ rollingMonodromy e L p = p :=
  ⟨fun h ↦ by simpa [h] using rollingMonodromy_rollingMonodromyInv e L p,
    fun h ↦ by simpa [h] using rollingMonodromyInv_rollingMonodromy e L p⟩

private lemma deriv_add_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hper : ∀ t, f (t + L) = f t) (t : ℝ) : deriv f (t + L) = deriv f t := by
  rw [← deriv_comp_add_const f L t, show (fun u ↦ f (u + L)) = f from funext hper]
private lemma frenetCurvature_add_period {e : ℝ → ℝ³} {L : ℝ}
    (hper : ∀ t, e (t + L) = e t) (t : ℝ) : frenetCurvature e (t + L) = frenetCurvature e t := by
  have hd1 := deriv_add_period hper; have hd2 := deriv_add_period hd1
  simp only [frenetCurvature_def, curveNormalAccel_def, hd1 t, hd2 t]
private lemma osculatingFrameMap_add_period {e : ℝ → ℝ³} {L : ℝ}
    (hper : ∀ t, e (t + L) = e t) (t : ℝ) (w : ℝ²) :
    osculatingFrameMap e (t + L) w = osculatingFrameMap e t w := by
  have hd1 := deriv_add_period hper; have hd2 := deriv_add_period hd1
  simp only [osculatingFrameMap_def, curveTangent_def, principalNormal_def,
    curveNormalAccel_def, hper t, hd1 t, hd2 t]

theorem cumulativeCurvature_add_period {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (t : ℝ) :
    cumulativeCurvature e (t + L) = cumulativeCurvature e L + cumulativeCurvature e t := by
  have hcont := continuous_frenetCurvature_of_unitSpeed he hunit
  rw [cumulativeCurvature_def, cumulativeCurvature_def, cumulativeCurvature_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 L) (hcont.intervalIntegrable L (t + L))]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (f := frenetCurvature e) L
  rw [zero_add] at hshift; rw [← hshift]
  exact intervalIntegral.integral_congr fun s _ ↦ frenetCurvature_add_period hper s

theorem planarDevelopment_add_period {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (t : ℝ) :
    planarDevelopment e (t + L) = rollingMonodromy e L (planarDevelopment e t) := by
  have hcont := continuous_planarRot_comp (continuous_cumulativeCurvature he hunit)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [rollingMonodromy_def, planarDevelopment_def, planarDevelopment_def, planarDevelopment_def,
    add_comm (planarRot (cumulativeCurvature e L) _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 L) (hcont.intervalIntegrable L (t + L))]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (f := fun s ↦ planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) 1)) L
  rw [zero_add] at hshift; rw [← hshift]
  have hcongr : (∫ s in (0 : ℝ)..t,
      planarRot (cumulativeCurvature e (s + L)) (EuclideanSpace.single (0 : Fin 2) 1)) =
      ∫ s in (0 : ℝ)..t, (planarRot (cumulativeCurvature e L)).toLinearIsometry
        (planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) 1)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [cumulativeCurvature_add_period he hunit hper s, planarRot_add]; rfl
  rw [hcongr, LinearIsometry.intervalIntegral_comp_comm]; rfl

theorem rollingPlaneMap_add_period {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (t : ℝ) (p : ℝ²) :
    rollingPlaneMap e (t + L) p = rollingPlaneMap e t (rollingMonodromyInv e L p) := by
  rw [rollingPlaneMap_def, rollingPlaneMap_def, osculatingFrameMap_add_period hper t,
    cumulativeCurvature_add_period he hunit hper t, planarDevelopment_add_period he hunit hper t,
    rollingMonodromy_def, rollingMonodromyInv_def]
  congr 1; rw [neg_add, add_comm (-cumulativeCurvature e L), planarRot_add]; congr 1
  rw [show p - (planarRot (cumulativeCurvature e L) (planarDevelopment e t) +
      planarDevelopment e L) =
      (p - planarDevelopment e L) - planarRot (cumulativeCurvature e L) (planarDevelopment e t)
    by abel, map_sub, ← planarRot_symm, LinearIsometryEquiv.symm_apply_apply]

theorem rollingPlaneMap_period {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (p : ℝ²) :
    rollingPlaneMap e L p = osculatingFrameMap e 0 (rollingMonodromyInv e L p) := by
  simpa using rollingPlaneMap_add_period he hunit hper 0 p

/-- A point $p \in H$ returns to its starting position after one period iff $M_L(p) = p$. -/
theorem rollingPlaneMap_period_eq_iff_fixedPoint {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (hκ : 0 < frenetCurvature e 0) (p : ℝ²) :
    rollingPlaneMap e L p = rollingPlaneMap e 0 p ↔ rollingMonodromy e L p = p := by
  rw [rollingPlaneMap_period he hunit hper p, rollingPlaneMap_zero,
    (isometry_osculatingFrameMap hκ).injective.eq_iff, rollingMonodromyInv_eq_self_iff]

/-- Every fixed point of `rollingMonodromy e L` generates a closed ($L$-periodic) involute. -/
theorem rollingPlaneMap_periodic_of_fixedPoint {e : ℝ → ℝ³} {L : ℝ} {p : ℝ²}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (hfix : rollingMonodromy e L p = p) (t : ℝ) :
    rollingPlaneMap e (t + L) p = rollingPlaneMap e t p := by
  rw [rollingPlaneMap_add_period he hunit hper t p,
    (rollingMonodromyInv_eq_self_iff e L p).mpr hfix]

/-- `rollingMonodromy e L` sends $(e_H(0), e_H'(0))$ to $(e_H(L), e_H'(L))$. -/
theorem rollingMonodromy_maps_initial_contact {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) :
    rollingMonodromy e L (planarDevelopment e 0) = planarDevelopment e L ∧
      deriv (fun s ↦ rollingMonodromy e L (planarDevelopment e s)) 0 =
        deriv (planarDevelopment e) L := by
  refine ⟨by simp [rollingMonodromy_def], ?_⟩
  rw [show (fun s ↦ rollingMonodromy e L (planarDevelopment e s)) =
      fun s ↦ planarDevelopment e L +
        planarRot (cumulativeCurvature e L) (planarDevelopment e s) from
    funext fun _ ↦ add_comm _ _,
    deriv_const_add_planarRot, deriv_planarDevelopment he hunit 0,
    deriv_planarDevelopment he hunit L, cumulativeCurvature_zero, planarRot_zero]; rfl

private lemma planarRot_eq_iff_angle_eq {θ φ : ℝ} :
    planarRot θ = planarRot φ ↔ (θ : Real.Angle) = (φ : Real.Angle) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [planarRot_def, planarRot_def, h]⟩
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_single_fin2 0]; exact one_ne_zero)
  have happ : planarRot (θ - φ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [sub_eq_add_neg, planarRot_add, h, ← planarRot_symm, LinearIsometryEquiv.apply_symm_apply]
  rw [planarRot_def, stdPlanarOrientation.rotation_eq_self_iff_angle_eq_zero he0,
    Real.Angle.coe_sub, sub_eq_zero] at happ; exact happ

/-- **Contact-element characterization of monodromy (direct-isometry form)**:
`rollingMonodromy e L` is the
unique direct isometry $p \mapsto R_\theta p + c$ sending $(e_H(0), e_H'(0))$ to
$(e_H(L), e_H'(L))$. -/
theorem rollingMonodromy_unique_of_directIsometry {e : ℝ → ℝ³} {L θ : ℝ} {c : ℝ²}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hpos : planarRot θ (planarDevelopment e 0) + c = planarDevelopment e L)
    (htan : deriv (fun s ↦ planarRot θ (planarDevelopment e s) + c) 0 =
      deriv (planarDevelopment e) L) :
    (θ : Real.Angle) = (cumulativeCurvature e L : Real.Angle) ∧
      c = planarDevelopment e L ∧ (fun p ↦ planarRot θ p + c) = rollingMonodromy e L := by
  have hc : c = planarDevelopment e L := by simpa using hpos
  rw [show (fun s ↦ planarRot θ (planarDevelopment e s) + c) =
      fun s ↦ c + planarRot θ (planarDevelopment e s) from funext fun _ ↦ add_comm _ _,
    deriv_const_add_planarRot, deriv_planarDevelopment he hunit 0,
    deriv_planarDevelopment he hunit L, cumulativeCurvature_zero, planarRot_zero] at htan
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_single_fin2 0]; exact one_ne_zero)
  have hsub_app : planarRot (θ - cumulativeCurvature e L)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [sub_eq_add_neg, add_comm, planarRot_add, ← planarRot_symm,
      LinearIsometryEquiv.symm_apply_eq]; simpa using htan
  rw [planarRot_def, stdPlanarOrientation.rotation_eq_self_iff_angle_eq_zero he0,
    Real.Angle.coe_sub, sub_eq_zero] at hsub_app
  exact ⟨hsub_app, hc, funext fun p ↦ by
    rw [rollingMonodromy_def, hc, planarRot_eq_iff_angle_eq.mpr hsub_app]⟩

/-- **Contact-element characterization of monodromy (orientation-preserving isometry form)**.
`rollingMonodromy e L` is the unique orientation-preserving isometry of $\mathbb{R}^2$ mapping
the initial contact element $(e_H(0), e_H'(0))$ to the terminal contact element
$(e_H(L), e_H'(L))$. -/
theorem rollingMonodromy_unique_of_orientationPreserving_isometry {e : ℝ → ℝ³} {L : ℝ}
    {φ : ℝ² → ℝ²} (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hiso : Isometry φ)
    (hori : planarCross (φ (EuclideanSpace.single (0 : Fin 2) 1) - φ 0)
      (φ (EuclideanSpace.single (1 : Fin 2) 1) - φ 0) = 1)
    (hpos : φ (planarDevelopment e 0) = planarDevelopment e L)
    (htan : deriv (φ ∘ planarDevelopment e) 0 = deriv (planarDevelopment e) L) :
    φ = rollingMonodromy e L := by
  set e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
  set e₁ : ℝ² := EuclideanSpace.single (1 : Fin 2) 1
  set u : ℝ² := φ e₀ - φ 0; set v : ℝ² := φ e₁ - φ 0
  have he₀_n : ‖e₀‖ = 1 := norm_single_fin2 0; have he₁_n : ‖e₁‖ = 1 := norm_single_fin2 1
  have hu_n : ‖u‖ = 1 := by simpa [u, dist_eq_norm, he₀_n] using hiso.dist_eq e₀ 0
  have hv_n : ‖v‖ = 1 := by simpa [v, dist_eq_norm, he₁_n] using hiso.dist_eq e₁ 0
  have hinner_uv : ⟪u, v⟫ = 0 := by
    have hsq : ‖u - v‖ ^ 2 = ‖e₀ - e₁‖ ^ 2 := by
      have h := congrArg (· ^ 2) (hiso.dist_eq e₀ e₁)
      rwa [dist_eq_norm, dist_eq_norm, show φ e₀ - φ e₁ = u - v by simp [u, v]] at h
    have he01 : ⟪e₀, e₁⟫ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide)
    rw [norm_sub_sq_real u v, norm_sub_sq_real e₀ e₁, hu_n, hv_n, he₀_n, he₁_n, he01] at hsq
    linarith
  have hv_eq : v = rot90 u := by
    have hexp := eq_inner_smul_add_rot90_of_norm_eq_one hu_n v
    rwa [real_inner_comm u v, hinner_uv, zero_smul, zero_add, real_inner_comm (rot90 u) v,
      ← planarCross_eq_inner_rot90, hori, one_smul] at hexp
  have hφ_eq : ∀ p : ℝ², φ p = φ 0 + p 0 • u + p 1 • rot90 u := fun p ↦ by
    have hd0 : ‖φ p - φ 0‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [← dist_eq_norm, hiso.dist_eq p 0, dist_zero_right]
    have hde0 : ‖(φ p - φ 0) - u‖ ^ 2 = ‖p - e₀‖ ^ 2 := by
      have h := congrArg (· ^ 2) (hiso.dist_eq p e₀)
      rwa [dist_eq_norm, dist_eq_norm, show φ p - φ e₀ = (φ p - φ 0) - u by simp [u]] at h
    have hde1 : ‖(φ p - φ 0) - rot90 u‖ ^ 2 = ‖p - e₁‖ ^ 2 := by
      have h := congrArg (· ^ 2) (hiso.dist_eq p e₁)
      rwa [dist_eq_norm, dist_eq_norm, show φ p - φ e₁ = (φ p - φ 0) - v by simp [v], hv_eq] at h
    rw [norm_sub_sq_real (φ p - φ 0) u, norm_sub_sq_real p e₀, hd0, hu_n, he₀_n] at hde0
    rw [norm_sub_sq_real (φ p - φ 0) (rot90 u), norm_sub_sq_real p e₁, hd0, norm_rot90,
      hu_n, he₁_n] at hde1
    have hpe0 : ⟪p, e₀⟫ = p 0 := by simp [e₀, EuclideanSpace.inner_single_right]
    have hpe1 : ⟪p, e₁⟫ = p 1 := by simp [e₁, EuclideanSpace.inner_single_right]
    have hexp := eq_inner_smul_add_rot90_of_norm_eq_one hu_n (φ p - φ 0)
    rw [show ⟪φ p - φ 0, u⟫ = p 0 by linarith, show ⟪φ p - φ 0, rot90 u⟫ = p 1 by linarith] at hexp
    rw [add_assoc, ← hexp, add_sub_cancel]
  have hcomp_deriv : HasDerivAt (φ ∘ planarDevelopment e) u 0 := by
    rw [show (φ ∘ planarDevelopment e) =
        fun s ↦ φ 0 + (planarDevelopment e s 0) • u + (planarDevelopment e s 1) • rot90 u from
      funext fun s ↦ hφ_eq (planarDevelopment e s)]
    let pr0 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let pr1 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have heH := hasDerivAt_planarDevelopment he hunit 0
    refine (((pr0.hasFDerivAt.comp_hasDerivAt 0 heH).smul_const u).const_add (φ 0) |>.add
      ((pr1.hasFDerivAt.comp_hasDerivAt 0 heH).smul_const (rot90 u))).congr_deriv
      (by simp [pr0, pr1, PiLp.proj_apply, EuclideanSpace.single])
  have hu_eq : u = planarRot (cumulativeCurvature e L) e₀ := by
    rw [← hcomp_deriv.deriv, htan, deriv_planarDevelopment he hunit L]
  have hφ0 : φ 0 = planarDevelopment e L := by simpa using hpos
  ext p i; rw [hφ_eq p, hφ0, hu_eq, rollingMonodromy_def]
  have hrot_p : planarRot (cumulativeCurvature e L) p =
      p 0 • planarRot (cumulativeCurvature e L) e₀ +
        p 1 • rot90 (planarRot (cumulativeCurvature e L) e₀) := by
    have hp : p = p 0 • e₀ + p 1 • e₁ := by
      ext j; fin_cases j <;> simp [e₀, e₁, EuclideanSpace.single]
    have hrot90_e0 : rot90 e₀ = e₁ := by
      ext j; fin_cases j <;> simp [e₀, e₁, rot90_apply_zero, rot90_apply_one, EuclideanSpace.single]
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, ← planarRot_rot90, hrot90_e0]
  rw [hrot_p]; simp only [PiLp.add_apply]; ring

/-- **Rotation angle of the monodromy**: the rotation angle (in `Real.Angle`) of the monodromy
equals the total curvature $\int_0^L \kappa_e(s)\,ds$ of the evolute $e$. -/
theorem rollingMonodromy_rotationAngle_eq_totalCurvature {e : ℝ → ℝ³} {L θ : ℝ} {c : ℝ²}
    (h : ∀ p : ℝ², planarRot θ p + c = rollingMonodromy e L p) :
    (θ : Real.Angle) = (∫ s in (0 : ℝ)..L, frenetCurvature e s : ℝ) := by
  have hc : c = planarDevelopment e L := by simpa [rollingMonodromy_def] using h 0
  have hrot : planarRot θ = planarRot (cumulativeCurvature e L) := by
    apply LinearIsometryEquiv.ext; intro p
    have hp := h p; rw [rollingMonodromy_def, hc] at hp; exact add_right_cancel hp
  rw [← cumulativeCurvature_def, ← planarRot_eq_iff_angle_eq]; exact hrot

private lemma cos_eq_one_iff_angle_eq_zero (θ : ℝ) : Real.cos θ = 1 ↔ (θ : Real.Angle) = 0 := by
  rw [Real.cos_eq_one_iff, Real.Angle.coe_eq_zero_iff]; simp only [zsmul_eq_mul]

/-- **Unique fixed point of generic monodromy**: if total curvature is not in
$2\pi\mathbb{Z}$, `rollingMonodromy e L` has a unique fixed point. -/
theorem existsUnique_fixedPoint_rollingMonodromy {e : ℝ → ℝ³} {L : ℝ}
    (hangle : (cumulativeCurvature e L : Real.Angle) ≠ 0) :
    ∃! p : ℝ², rollingMonodromy e L p = p := by
  set θ := cumulativeCurvature e L; set c := planarDevelopment e L; set d := 2 * (1 - Real.cos θ)
  have h1c : 1 - Real.cos θ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hangle ((cos_eq_one_iff_angle_eq_zero θ).mp h.symm))
  have hd_ne : d ≠ 0 := mul_ne_zero two_ne_zero h1c
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  let x₀ := ((1 - Real.cos θ) * c 0 - Real.sin θ * c 1) / d
  let y₀ := (Real.sin θ * c 0 + (1 - Real.cos θ) * c 1) / d
  refine ⟨toLp 2 ![x₀, y₀], ?_, fun q hq ↦ ?_⟩
  · ext i; fin_cases i
    · simp only [rollingMonodromy_def, PiLp.add_apply, planarRot_apply_zero,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_left_cancel₀ hd_ne; simp only [x₀, y₀]
      field_simp [hd_ne]; simp only [d]; linear_combination -c 0 * hsc
    · simp only [rollingMonodromy_def, PiLp.add_apply, planarRot_apply_one,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_left_cancel₀ hd_ne; simp only [x₀, y₀]
      field_simp [hd_ne]; simp only [d]; linear_combination -c 1 * hsc
  · have hq0 : (1 - Real.cos θ) * q 0 + Real.sin θ * q 1 = c 0 := by
      have h0 := congrArg (fun v : ℝ² ↦ v 0) hq
      simp only [rollingMonodromy_def, PiLp.add_apply, planarRot_apply_zero] at h0; linarith
    have hq1 : -Real.sin θ * q 0 + (1 - Real.cos θ) * q 1 = c 1 := by
      have h1 := congrArg (fun v : ℝ² ↦ v 1) hq
      simp only [rollingMonodromy_def, PiLp.add_apply, planarRot_apply_one] at h1; linarith
    ext i; fin_cases i
    · change q 0 = x₀; rw [eq_div_iff hd_ne]
      simp only [d]; linear_combination (1 - Real.cos θ) * hq0 - Real.sin θ * hq1 - q 0 * hsc
    · change q 1 = y₀; rw [eq_div_iff hd_ne]
      simp only [d]; linear_combination Real.sin θ * hq0 + (1 - Real.cos θ) * hq1 - q 1 * hsc

/-- **Unique closed involute for generic closed space curves**: when the total curvature
is not in $2\pi\mathbb{Z}$, there exists a unique point $p \in \mathbb{R}^2$ whose
rolling-plane involute is $L$-periodic. -/
theorem existsUnique_closed_involute {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (hκ : 0 < frenetCurvature e 0)
    (hangle : (cumulativeCurvature e L : Real.Angle) ≠ 0) :
    ∃! p : ℝ², ∀ t : ℝ, rollingPlaneMap e (t + L) p = rollingPlaneMap e t p := by
  obtain ⟨p₀, hp₀, huniq⟩ := existsUnique_fixedPoint_rollingMonodromy (e := e) (L := L) hangle
  refine ⟨p₀, rollingPlaneMap_periodic_of_fixedPoint he hunit hper hp₀, fun q hq ↦ huniq q ?_⟩
  exact (rollingPlaneMap_period_eq_iff_fixedPoint he hunit hper hκ q).mp (by simpa using hq 0)

/-- **Trivial-monodromy criterion**: an orientation-preserving planar isometry with a fixed
point and vanishing rotation angle in `Real.Angle` is the identity. -/
theorem rollingMonodromy_eq_id_of_angle_eq_zero_of_fixedPoint {e : ℝ → ℝ³} {L : ℝ}
    (hangle : (cumulativeCurvature e L : Real.Angle) = 0)
    (hfix : ∃ p : ℝ², rollingMonodromy e L p = p) :
    ∀ q : ℝ², rollingMonodromy e L q = q := by
  have hrot : planarRot (cumulativeCurvature e L) = LinearIsometryEquiv.refl ℝ ℝ² := by
    rw [planarRot_def, hangle, Orientation.rotation_zero]
  obtain ⟨p, hp⟩ := hfix
  have hdev : planarDevelopment e L = 0 := by
    rw [rollingMonodromy_def, hrot] at hp; simpa using sub_eq_zero.mpr hp
  intro q; simp [rollingMonodromy_def, hrot, hdev]

/-- **All involutes are closed** when total curvature is in $2\pi\mathbb{Z}$ and one involute is
closed. -/
theorem all_involutes_periodic_of_angle_eq_zero_of_fixedPoint {e : ℝ → ℝ³} {L : ℝ}
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) (hper : ∀ s, e (s + L) = e s)
    (hangle : (cumulativeCurvature e L : Real.Angle) = 0)
    (hfix : ∃ p : ℝ², rollingMonodromy e L p = p) :
    ∀ q : ℝ², ∀ t : ℝ, rollingPlaneMap e (t + L) q = rollingPlaneMap e t q := fun q ↦
  rollingPlaneMap_periodic_of_fixedPoint he hunit hper
    (rollingMonodromy_eq_id_of_angle_eq_zero_of_fixedPoint hangle hfix q)

end Monodromy

/-! ### Section 4: Osculating Circles, Proposition `\label{link}`, and the Cubic-Parabola Model -/

section OsculatingCircles

/-- Center of the osculating circle $\gamma(t) + r_\gamma(t) N_\gamma(t)$. -/
noncomputable def osculatingCircleCenter (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t + curvatureRadius γ t • principalNormal γ t
lemma osculatingCircleCenter_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingCircleCenter γ t = γ t + curvatureRadius γ t • principalNormal γ t := by rfl

/-- The **osculating circle** of $\gamma$ at $t$ inside `osculatingPlane γ t`. -/
def osculatingCircle (γ : ℝ → ℝ³) (t : ℝ) : Set ℝ³ :=
  {P | P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ = curvatureRadius γ t}
lemma osculatingCircle_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingCircle γ t =
      {P | P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ = curvatureRadius γ t} :=
  by rfl
@[simp, grind =] lemma mem_osculatingCircle_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ osculatingCircle γ t ↔
      P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ = curvatureRadius γ t := by rfl

/-- The closed **osculating disk** spanning `osculatingCircle γ t` inside `osculatingPlane γ t`. -/
def osculatingDisk (γ : ℝ → ℝ³) (t : ℝ) : Set ℝ³ :=
  {P | P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ ≤ curvatureRadius γ t}
lemma osculatingDisk_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingDisk γ t =
      {P | P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ ≤ curvatureRadius γ t} :=
  by rfl
@[simp, grind =] lemma mem_osculatingDisk_iff {γ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ osculatingDisk γ t ↔
      P ∈ osculatingPlane γ t ∧ ‖P - osculatingCircleCenter γ t‖ ≤ curvatureRadius γ t := by rfl

theorem mem_osculatingCircle_self {γ : ℝ → ℝ³} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    γ t ∈ osculatingCircle γ t := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [mem_osculatingCircle_iff, mem_osculatingPlane_iff, sub_self, inner_zero_left]
  refine ⟨rfl, ?_⟩
  rw [osculatingCircleCenter_def, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (curvatureRadius_nonneg γ t), norm_principalNormal hacc, mul_one]

theorem osculatingCircle_subset_osculatingDisk (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingCircle γ t ⊆ osculatingDisk γ t := fun _ ⟨hpl, hnorm⟩ ↦ ⟨hpl, hnorm.le⟩
theorem osculatingCircle_subset_osculatingPlane (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingCircle γ t ⊆ (osculatingPlane γ t : Set ℝ³) := fun _ ⟨hpl, _⟩ ↦ hpl
theorem osculatingDisk_subset_osculatingPlane (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingDisk γ t ⊆ (osculatingPlane γ t : Set ℝ³) := fun _ ⟨hpl, _⟩ ↦ hpl
theorem osculatingCircle_eq_inter_sphere (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingCircle γ t = (osculatingPlane γ t : Set ℝ³) ∩
      Metric.sphere (osculatingCircleCenter γ t) (curvatureRadius γ t) := by ext P; simp
theorem osculatingDisk_eq_inter_closedBall (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingDisk γ t = (osculatingPlane γ t : Set ℝ³) ∩
      Metric.closedBall (osculatingCircleCenter γ t) (curvatureRadius γ t) := by
  ext P; simp [dist_eq_norm]

private lemma tendsto_div_pow_of_hasDerivAt_tendsto {f f' : ℝ → ℝ} {t₀ L : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hf0 : f t₀ = 0)
    (hfd : ∀ᶠ s in 𝓝 t₀, HasDerivAt f (f' s) s)
    (hlim : Tendsto (fun s ↦ f' s / ((n : ℝ) * (s - t₀) ^ (n - 1))) (𝓝[≠] t₀) (𝓝 L)) :
    Tendsto (fun s ↦ f s / (s - t₀) ^ n) (𝓝[≠] t₀) (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim_ev := Metric.tendsto_nhds.mp hlim ε hε
  rw [eventually_nhdsWithin_iff] at hlim_ev ⊢
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hfd.and hlim_ev)
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht htne
  let g : ℝ → ℝ := fun u ↦ (u - t₀) ^ n
  let g' : ℝ → ℝ := fun u ↦ (n : ℝ) * (u - t₀) ^ (n - 1)
  have hg_d : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - t₀) ^ n) ((n : ℝ) * (s - t₀) ^ (n - 1) * 1) s :=
      (hasDerivAt_pow n (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀)
    simpa [g, g', mul_one] using h1
  have hpow_ne : (t - t₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr htne)
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hstep : ∀ {a b : ℝ}, a < b → a ∈ Metric.ball t₀ δ → b ∈ Metric.ball t₀ δ →
      (a = t₀ ∨ b = t₀) → (a = t ∨ b = t) → dist (f t / (t - t₀) ^ n) L < ε := by
    intro a b hab ha hb ht0 ht_ab
    have hmem : ∀ s ∈ Icc a b, s ∈ Metric.ball t₀ δ := fun s hs ↦
      (convex_ball t₀ δ).ordConnected.out ha hb hs
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hab
      (fun s hs ↦ (hball s (hmem s hs)).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hball s (hmem s ⟨hs.1.le, hs.2.le⟩)).1)
      g g' (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_d s)
    have hξne : ξ ≠ t₀ := by rcases ht0 with rfl | rfl <;> [exact hξ.1.ne'; exact hξ.2.ne]
    have hg'_ne : g' ξ ≠ 0 := mul_ne_zero hn_cast (pow_ne_zero _ (sub_ne_zero.mpr hξne))
    have hEq : f t / (t - t₀) ^ n = f' ξ / g' ξ := by
      rw [div_eq_div_iff hpow_ne hg'_ne]
      rcases ht0 with rfl | rfl <;> rcases ht_ab with rfl | rfl
      · exact absurd rfl htne
      · simp only [g, hf0, sub_self, zero_pow hn, sub_zero] at hratio; linarith
      · simp only [g, hf0, sub_self, zero_pow hn, zero_sub] at hratio; linarith
      · exact absurd rfl htne
    rw [hEq]; exact (hball ξ (hmem ξ ⟨hξ.1.le, hξ.2.le⟩)).2 hξne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact hstep hlt ht (Metric.mem_ball_self hδ) (Or.inr rfl) (Or.inl rfl)
  · exact hstep hgt (Metric.mem_ball_self hδ) ht (Or.inl rfl) (Or.inr rfl)

private lemma tendsto_div_sub_of_hasDerivAt {f : ℝ → ℝ} {f' t₀ : ℝ}
    (hf0 : f t₀ = 0) (hf : HasDerivAt f f' t₀) :
    Tendsto (fun s ↦ f s / (s - t₀)) (𝓝[≠] t₀) (𝓝 f') :=
  (hasDerivAt_iff_tendsto_slope.mp hf).congr fun s ↦ by simp [slope_def_field, hf0]

/-- **Strict half-space separation for osculating disks**: for a $C^3$ locally unit-speed
curve with $\kappa(t_0) > 0$ and $\tau(t_0) \neq 0$, the closed osculating disk at $t_0$ lies
strictly on one side of the osculating plane at $t$ for all sufficiently close $t \neq t_0$. -/
theorem osculatingDisk_strict_halfSpace_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀,
      (∀ P ∈ osculatingDisk γ t₀, 0 < ⟪P - γ t, curveBinormal γ t⟫) ∨
        (∀ P ∈ osculatingDisk γ t₀, ⟪P - γ t, curveBinormal γ t⟫ < 0) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  set T₀ := curveTangent γ t₀; set N₀ := principalNormal γ t₀
  set k₀ := frenetCurvature γ t₀; set τ₀ := frenetTorsion γ t₀
  have hκ_cont : ContinuousAt (frenetCurvature γ) t₀ :=
    (contDiffAt_frenetCurvature (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hτ_cont : ContinuousAt (frenetTorsion γ) t₀ :=
    (contDiffAt_frenetTorsion (n := 0) hγ hreg hacc).continuousAt
  have hγ_ev : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ 3 γ s ∧ ‖deriv γ s‖ = 1 ∧ 0 < frenetCurvature γ s := by
    filter_upwards [hγ.eventually (by simp), hunit, hκ_cont.eventually (lt_mem_nhds hκ)] with
      s hs3 hsu hsκ
    exact ⟨hs3, hsu, hsκ⟩
  let f₁ : ℝ → ℝ := fun t ↦ ⟪curveBinormal γ t, T₀⟫
  let f₂ : ℝ → ℝ := fun t ↦ ⟪curveBinormal γ t, N₀⟫
  let f₃ : ℝ → ℝ := fun t ↦ ⟪curveBinormal γ t, γ t - γ t₀⟫
  let g : ℝ → ℝ := fun t ↦ ⟪principalNormal γ t, γ t - γ t₀⟫
  have hf2_d : HasDerivAt f₂ (-τ₀) t₀ := by
    refine ((hasDerivAt_curveBinormal_of_unitSpeed hγ hunit.self_of_nhds hκ).inner ℝ
      (hasDerivAt_const t₀ N₀)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, hf.inner_n_n, mul_one]
  have hlim2 : Tendsto (fun t ↦ -f₂ t / (τ₀ * (t - t₀))) (𝓝[≠] t₀) (𝓝 (1 : ℝ)) := by
    have h1 := (tendsto_div_sub_of_hasDerivAt (f := f₂) hf.inner_b_n hf2_d).const_mul (-(τ₀⁻¹))
    rw [show -(τ₀⁻¹) * (-τ₀) = 1 by field_simp [hτ]] at h1
    exact h1.congr fun t ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have hf1_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt f₁ (-frenetTorsion γ s * ⟪principalNormal γ s, T₀⟫) s :=
    hγ_ev.mono fun s ⟨hs3, hsu, hsκ⟩ ↦
      ((hasDerivAt_curveBinormal_of_unitSpeed hs3 hsu hsκ).inner ℝ
        (hasDerivAt_const s T₀)).congr_deriv
          (by rw [inner_zero_right, zero_add, real_inner_smul_left])
  have hNT_lim : Tendsto (fun s ↦ ⟪principalNormal γ s, T₀⟫ / (s - t₀)) (𝓝[≠] t₀) (𝓝 (-k₀)) := by
    have hNT : HasDerivAt (fun s ↦ ⟪principalNormal γ s, T₀⟫) (-k₀) t₀ := by
      refine ((hasDerivAt_principalNormal_of_unitSpeed hγ hunit.self_of_nhds hκ).inner ℝ
        (hasDerivAt_const t₀ T₀)).congr_deriv ?_
      rw [inner_zero_right, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hf.inner_t_t, hf.inner_b_t]; ring
    exact tendsto_div_sub_of_hasDerivAt (f := fun s ↦ ⟪principalNormal γ s, T₀⟫) hf.inner_n_t hNT
  have hf1_lim : Tendsto (fun t ↦ f₁ t / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 (k₀ * τ₀ / 2)) := by
    refine tendsto_div_pow_of_hasDerivAt_tendsto (f := f₁) (n := 2) two_ne_zero hf.inner_b_t
      hf1_ev ?_
    have hmul := ((hτ_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.div_const 2).mul hNT_lim
    rw [show -τ₀ / 2 * -k₀ = k₀ * τ₀ / 2 by ring] at hmul
    exact hmul.congr fun s ↦ by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_eq_mul_inv, mul_inv]; ring
  have hlim1 : Tendsto (fun t ↦ f₁ t / (τ₀ * (t - t₀) ^ 2)) (𝓝[≠] t₀) (𝓝 (k₀ / 2)) := by
    have h1 := hf1_lim.const_mul τ₀⁻¹
    rw [show τ₀⁻¹ * (k₀ * τ₀ / 2) = k₀ / 2 by field_simp [hτ]] at h1
    exact h1.congr fun t ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have hf3_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt f₃ (-frenetTorsion γ s * g s) s :=
    hγ_ev.mono fun s ⟨hs3, hsu, hsκ⟩ ↦ by
      have hγd : HasDerivAt γ (curveTangent γ s) s := by
        rw [curveTangent_of_unitSpeed hsu]; exact (hs3.differentiableAt (by norm_num)).hasDerivAt
      exact ((hasDerivAt_curveBinormal_of_unitSpeed hs3 hsu hsκ).inner ℝ
        (hγd.sub_const (γ t₀))).congr_deriv
          (by rw [inner_curveBinormal_curveTangent, zero_add, real_inner_smul_left])
  have hf3_zero : f₃ t₀ = 0 := by simp [f₃]
  have hf3_slope : Tendsto (fun s ↦ f₃ s / (s - t₀)) (𝓝[≠] t₀) (𝓝 (0 : ℝ)) :=
    tendsto_div_sub_of_hasDerivAt (f := f₃) hf3_zero (by simpa [g] using hf3_ev.self_of_nhds)
  have hg_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt g
      (-frenetCurvature γ s * ⟪curveTangent γ s, γ s - γ t₀⟫ + frenetTorsion γ s * f₃ s) s :=
    hγ_ev.mono fun s ⟨hs3, hsu, hsκ⟩ ↦ by
      have hγd : HasDerivAt γ (curveTangent γ s) s := by
        rw [curveTangent_of_unitSpeed hsu]; exact (hs3.differentiableAt (by norm_num)).hasDerivAt
      exact ((hasDerivAt_principalNormal_of_unitSpeed hs3 hsu hsκ).inner ℝ
        (hγd.sub_const (γ t₀))).congr_deriv (by
          rw [inner_principalNormal_curveTangent, zero_add, inner_add_left,
            real_inner_smul_left, real_inner_smul_left])
  have hTdiff_lim : Tendsto (fun s ↦ ⟪curveTangent γ s, γ s - γ t₀⟫ / (s - t₀))
      (𝓝[≠] t₀) (𝓝 (1 : ℝ)) := by
    have hγd : HasDerivAt γ (curveTangent γ t₀) t₀ := by
      rw [curveTangent_of_unitSpeed hunit.self_of_nhds]
      exact (hγ.differentiableAt (by norm_num)).hasDerivAt
    have hd : HasDerivAt (fun s ↦ ⟪curveTangent γ s, γ s - γ t₀⟫) 1 t₀ :=
      ((hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds).inner ℝ
        (hγd.sub_const (γ t₀))).congr_deriv (by rw [sub_self, inner_zero_right, add_zero,
          hf.inner_t_t])
    exact tendsto_div_sub_of_hasDerivAt (f := fun s ↦ ⟪curveTangent γ s, γ s - γ t₀⟫) (by simp) hd
  have hg_lim : Tendsto (fun t ↦ g t / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 (-k₀ / 2)) := by
    refine tendsto_div_pow_of_hasDerivAt_tendsto (f := g) (n := 2) two_ne_zero (by simp [g])
      hg_ev ?_
    have hsum := (((hκ_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.div_const 2).mul
      hTdiff_lim).add (((hτ_cont.tendsto.mono_left nhdsWithin_le_nhds).div_const 2).mul hf3_slope)
    rw [show -k₀ / 2 * 1 + τ₀ / 2 * 0 = -k₀ / 2 by ring] at hsum
    exact hsum.congr fun s ↦ by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_eq_mul_inv, mul_inv]; ring
  have hf3_lim : Tendsto (fun t ↦ f₃ t / (t - t₀) ^ 3) (𝓝[≠] t₀) (𝓝 (k₀ * τ₀ / 6)) := by
    refine tendsto_div_pow_of_hasDerivAt_tendsto (f := f₃) (n := 3) (by norm_num) hf3_zero
      hf3_ev ?_
    have hmul := ((hτ_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.div_const 3).mul hg_lim
    rw [show -τ₀ / 3 * (-k₀ / 2) = k₀ * τ₀ / 6 by ring] at hmul
    exact hmul.congr fun s ↦ by
      simp only [Nat.cast_ofNat, Nat.reduceSub, div_eq_mul_inv, mul_inv]; ring
  have hlim3 : Tendsto (fun t ↦ f₃ t / (τ₀ * (t - t₀) ^ 3)) (𝓝[≠] t₀) (𝓝 (k₀ / 6)) := by
    have h1 := hf3_lim.const_mul τ₀⁻¹
    rw [show τ₀⁻¹ * (k₀ * τ₀ / 6) = k₀ / 6 by field_simp [hτ]] at h1
    exact h1.congr fun t ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have hA_ev : ∀ᶠ t in 𝓝[≠] t₀, |-f₂ t / (τ₀ * (t - t₀)) - 1| < 1 / 24 :=
    (Metric.tendsto_nhds.mp hlim2 (1 / 24) (by norm_num)).mono fun _ ht ↦ by
      simpa [Real.dist_eq] using ht
  have hB_ev : ∀ᶠ t in 𝓝[≠] t₀, |f₁ t / (τ₀ * (t - t₀) ^ 2) - k₀ / 2| < k₀ / 100 :=
    (Metric.tendsto_nhds.mp hlim1 (k₀ / 100) (by positivity)).mono fun _ ht ↦ by
      simpa [Real.dist_eq] using ht
  have hC_ev : ∀ᶠ t in 𝓝[≠] t₀, |f₃ t / (τ₀ * (t - t₀) ^ 3) - k₀ / 6| < k₀ / 100 :=
    (Metric.tendsto_nhds.mp hlim3 (k₀ / 100) (by positivity)).mono fun _ ht ↦ by
      simpa [Real.dist_eq] using ht
  filter_upwards [self_mem_nhdsWithin, hA_ev, hB_ev, hC_ev] with t htne hA hB hC
  have hh : t - t₀ ≠ 0 := sub_ne_zero.mpr htne
  set h := t - t₀; set A := -f₂ t / (τ₀ * h)
  set B := f₁ t / (τ₀ * h ^ 2); set C := f₃ t / (τ₀ * h ^ 3)
  have hA_ge : 23 / 24 ≤ A := by linarith [(abs_lt.mp hA).1]
  have hB_abs : |B| ≤ 51 / 100 * k₀ :=
    abs_le.mpr ⟨by linarith [(abs_lt.mp hB).1], by linarith [(abs_lt.mp hB).2]⟩
  have hC_ge : 47 / 300 * k₀ ≤ C := by linarith [(abs_lt.mp hC).1]
  have hpos_all : ∀ P ∈ osculatingDisk γ t₀,
      0 < -(1 / (τ₀ * h)) * ⟪P - γ t, curveBinormal γ t⟫ := fun P hP ↦ by
    obtain ⟨hP_pl, hP_norm⟩ := mem_osculatingDisk_iff.mp hP
    set x := ⟪T₀, P - γ t₀⟫; set y := ⟪N₀, P - γ t₀⟫
    have hP_B0 : ⟪curveBinormal γ t₀, P - γ t₀⟫ = 0 := by
      rw [real_inner_comm]; exact mem_osculatingPlane_iff.mp hP_pl
    have hP_exp : P - γ t₀ = x • T₀ + y • N₀ := by
      have hexp := hf.eq_inner_smul_add (P - γ t₀); rwa [hP_B0, zero_smul, add_zero] at hexp
    have hP_ctr : P - osculatingCircleCenter γ t₀ = x • T₀ + (y - curvatureRadius γ t₀) • N₀ := by
      rw [osculatingCircleCenter_def, sub_add_eq_sub_sub, hP_exp, sub_smul]; abel
    have hxy_le : x ^ 2 + (y - curvatureRadius γ t₀) ^ 2 ≤ curvatureRadius γ t₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hP_norm 2
      rw [hP_ctr, ← real_inner_self_eq_norm_sq] at hsq
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n] at hsq; linarith
    have hy_ge : k₀ / 2 * x ^ 2 ≤ y := by
      have hkr := frenetCurvature_mul_curvatureRadius hκ.ne'
      have h2 : k₀ * (x ^ 2 + y ^ 2) ≤ 2 * y := calc
        k₀ * (x ^ 2 + y ^ 2) ≤ k₀ * (2 * curvatureRadius γ t₀ * y) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ.le
        _ = 2 * (k₀ * curvatureRadius γ t₀) * y := by ring
        _ = 2 * y := by rw [hkr, mul_one]
      nlinarith [sq_nonneg y]
    have hinner : ⟪P - γ t, curveBinormal γ t⟫ = x * f₁ t + y * f₂ t - f₃ t := by
      rw [real_inner_comm, show P - γ t = (P - γ t₀) - (γ t - γ t₀) by abel, hP_exp,
        inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [show -(1 / (τ₀ * h)) * ⟪P - γ t, curveBinormal γ t⟫ = A * y - B * (h * x) + C * h ^ 2 by
      rw [hinner]; simp only [A, B, C]; field_simp [hτ, hh]; ring]
    have hterm_y : 23 / 48 * k₀ * x ^ 2 ≤ A * y := by
      have h1 := mul_le_mul hA_ge hy_ge (by positivity) (by linarith); linarith
    have hterm_x : -(51 / 100 * k₀ * (|h| * |x|)) ≤ -(B * (h * x)) := by
      have h1 : B * (h * x) ≤ |B| * (|h| * |x|) := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_right hB_abs (by positivity : 0 ≤ |h| * |x|); linarith
    have hterm_h : 47 / 300 * k₀ * h ^ 2 ≤ C * h ^ 2 :=
      mul_le_mul_of_nonneg_right hC_ge (sq_nonneg h)
    have hquad : 0 < 23 / 48 * x ^ 2 - 51 / 100 * (|h| * |x|) + 47 / 300 * h ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hh, sq_nonneg (23 / 24 * |x| - 51 / 100 * |h|),
        sq_abs x, sq_abs h]
    exact lt_of_lt_of_le (mul_pos hκ hquad) (by linarith)
  rcases lt_or_gt_of_ne (mul_ne_zero hτ hh) with hneg | hpos
  · left; intro P hP
    have hcoef : 0 < -(1 / (τ₀ * h)) := by rw [neg_pos, one_div]; exact inv_lt_zero.mpr hneg
    nlinarith [hpos_all P hP]
  · right; intro P hP
    have hcoef : -(1 / (τ₀ * h)) < 0 := by rw [neg_lt_zero, one_div]; exact inv_pos.mpr hpos
    nlinarith [hpos_all P hP]

/-- **Strict half-space separation for osculating circles**: for $t \neq t_0$ near $t_0$,
the osculating circle at $t_0$ lies strictly in one open half-space of `osculatingPlane γ t`. -/
theorem osculatingCircle_strict_halfSpace_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀,
      (∀ P ∈ osculatingCircle γ t₀, 0 < ⟪P - γ t, curveBinormal γ t⟫) ∨
        (∀ P ∈ osculatingCircle γ t₀, ⟪P - γ t, curveBinormal γ t⟫ < 0) :=
  (osculatingDisk_strict_halfSpace_eventually hγ hunit hκ hτ).mono fun _ ht ↦
    ht.imp (fun h P hP ↦ h P (osculatingCircle_subset_osculatingDisk γ t₀ hP))
      (fun h P hP ↦ h P (osculatingCircle_subset_osculatingDisk γ t₀ hP))

theorem osculatingDisk_disjoint_osculatingPlane_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀, Disjoint (osculatingDisk γ t₀) (osculatingPlane γ t : Set ℝ³) :=
  (osculatingDisk_strict_halfSpace_eventually hγ hunit hκ hτ).mono fun t ht ↦
    Set.disjoint_left.mpr fun P hPd hPp ↦ by
      have h0 : ⟪P - γ t, curveBinormal γ t⟫ = 0 := mem_osculatingPlane_iff.mp hPp
      rcases ht with hpos | hneg <;> [exact (hpos P hPd).ne' h0; exact (hneg P hPd).ne h0]

/-- **Local disjointness of osculating circles and planes**: the osculating circle at $t_0$ is
disjoint from the osculating planes at all sufficiently close points $t \neq t_0$. -/
theorem osculatingCircle_disjoint_osculatingPlane_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀, Disjoint (osculatingCircle γ t₀) (osculatingPlane γ t : Set ℝ³) :=
  (osculatingDisk_disjoint_osculatingPlane_eventually hγ hunit hκ hτ).mono fun _ h ↦
    h.mono_left (osculatingCircle_subset_osculatingDisk γ t₀)

/-- **Nearby osculating circles are unlinked (spanning-disk disjointness)**. -/
theorem osculatingCircle_disjoint_osculatingDisk_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀, Disjoint (osculatingCircle γ t₀) (osculatingDisk γ t) :=
  (osculatingCircle_disjoint_osculatingPlane_eventually hγ hunit hκ hτ).mono fun t h ↦
    h.mono_right (osculatingDisk_subset_osculatingPlane γ t)

theorem osculatingDisk_disjoint_osculatingDisk_eventually {γ : ℝ → ℝ³} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hunit : ∀ᶠ s in 𝓝 t₀, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t₀) (hτ : frenetTorsion γ t₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀, Disjoint (osculatingDisk γ t₀) (osculatingDisk γ t) :=
  (osculatingDisk_disjoint_osculatingPlane_eventually hγ hunit hκ hτ).mono fun t h ↦
    h.mono_right (osculatingDisk_subset_osculatingPlane γ t)

/-! #### Cubic Model and Trace-Envelope Parabola (Lines 434–466, Figure `Parabola.pdf`) -/

/-- One-parameter cubic-model plane family $a t^2 x + b t y + c t^3 - z = 0$. -/
def cubicModelPlaneFamily (a b c : ℝ) (P : ℝ³) (t : ℝ) : ℝ :=
  a * t ^ 2 * P.ofLp 0 + b * t * P.ofLp 1 + c * t ^ 3 - P.ofLp 2
lemma cubicModelPlaneFamily_def (a b c : ℝ) (P : ℝ³) (t : ℝ) :
    cubicModelPlaneFamily a b c P t =
      a * t ^ 2 * P.ofLp 0 + b * t * P.ofLp 1 + c * t ^ 3 - P.ofLp 2 := by rfl
/-- Cubic-model regression edge $\xi(t) = (-3 c t / a,\; 3 c t^2 / b,\; c t^3)$. -/
noncomputable def cubicModelCurve (a b c t : ℝ) : ℝ³ :=
  toLp 2 ![-3 * c * t / a, 3 * c * t ^ 2 / b, c * t ^ 3]
lemma cubicModelCurve_def (a b c t : ℝ) :
    cubicModelCurve a b c t = toLp 2 ![-3 * c * t / a, 3 * c * t ^ 2 / b, c * t ^ 3] := by rfl
@[simp, grind =] lemma cubicModelCurve_apply_zero (a b c t : ℝ) :
    (cubicModelCurve a b c t).ofLp 0 = -3 * c * t / a := by rfl
@[simp, grind =] lemma cubicModelCurve_apply_one (a b c t : ℝ) :
    (cubicModelCurve a b c t).ofLp 1 = 3 * c * t ^ 2 / b := by rfl
@[simp, grind =] lemma cubicModelCurve_apply_two (a b c t : ℝ) :
    (cubicModelCurve a b c t).ofLp 2 = c * t ^ 3 := by rfl
/-- Reduced trace-line family $a t x + b y + c t^2 = 0$ in the plane $z = 0$. -/
def cubicTraceLine (a b c : ℝ) (P : ℝ³) (t : ℝ) : ℝ := a * t * P.ofLp 0 + b * P.ofLp 1 + c * t ^ 2
lemma cubicTraceLine_def (a b c : ℝ) (P : ℝ³) (t : ℝ) :
    cubicTraceLine a b c P t = a * t * P.ofLp 0 + b * P.ofLp 1 + c * t ^ 2 := by rfl
/-- Trace-envelope parabola $p(t) = (-2 c t / a,\; c t^2 / b,\; 0)$ in $z = 0$. -/
noncomputable def cubicTraceParabola (a b c t : ℝ) : ℝ³ :=
  toLp 2 ![-2 * c * t / a, c * t ^ 2 / b, 0]
lemma cubicTraceParabola_def (a b c t : ℝ) :
    cubicTraceParabola a b c t = toLp 2 ![-2 * c * t / a, c * t ^ 2 / b, 0] := by rfl
@[simp, grind =] lemma cubicTraceParabola_apply_zero (a b c t : ℝ) :
    (cubicTraceParabola a b c t).ofLp 0 = -2 * c * t / a := by rfl
@[simp, grind =] lemma cubicTraceParabola_apply_one (a b c t : ℝ) :
    (cubicTraceParabola a b c t).ofLp 1 = c * t ^ 2 / b := by rfl
@[simp, grind =] lemma cubicTraceParabola_apply_two (a b c t : ℝ) :
    (cubicTraceParabola a b c t).ofLp 2 = 0 := by rfl

private lemma hasDerivAt_cubicModelPlaneFamily (a b c : ℝ) (P : ℝ³) (t : ℝ) :
    HasDerivAt (cubicModelPlaneFamily a b c P)
      (2 * a * t * P.ofLp 0 + b * P.ofLp 1 + 3 * c * t ^ 2) t := by
  rw [funext (cubicModelPlaneFamily_def a b c P)]
  exact (((((((hasDerivAt_id t).pow 2).const_mul a).mul_const (P.ofLp 0)).add
    (((hasDerivAt_id t).const_mul b).mul_const (P.ofLp 1))).add
    (((hasDerivAt_id t).pow 3).const_mul c)).sub_const (P.ofLp 2)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

private lemma hasDerivAt_deriv_cubicModelPlaneFamily (a b c : ℝ) (P : ℝ³) (t : ℝ) :
    HasDerivAt (deriv (cubicModelPlaneFamily a b c P)) (2 * a * P.ofLp 0 + 6 * c * t) t := by
  rw [show deriv (cubicModelPlaneFamily a b c P) =
      fun s ↦ 2 * a * s * P.ofLp 0 + b * P.ofLp 1 + 3 * c * s ^ 2 from
    funext fun s ↦ (hasDerivAt_cubicModelPlaneFamily a b c P s).deriv]
  exact ((((((hasDerivAt_id t).const_mul (2 * a)).mul_const (P.ofLp 0)).add_const
    (b * P.ofLp 1)).add (((hasDerivAt_id t).pow 2).const_mul (3 * c)))).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

/-- The regression edge of `cubicModelPlaneFamily a b c` is `cubicModelCurve a b c`. -/
theorem isOnRegressionEdge_cubicModelPlaneFamily_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℝ) (P : ℝ³) (t : ℝ) :
    IsOnRegressionEdge (cubicModelPlaneFamily a b c) P t ↔ P = cubicModelCurve a b c t := by
  rw [isOnRegressionEdge_iff, cubicModelPlaneFamily_def,
    (hasDerivAt_cubicModelPlaneFamily a b c P t).deriv,
    (hasDerivAt_deriv_cubicModelPlaneFamily a b c P t).deriv]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hP ↦ ?_⟩
  · have hax : a * P.ofLp 0 = -3 * c * t := by linarith
    have hby : b * P.ofLp 1 = 3 * c * t ^ 2 := by linear_combination h1 - 2 * t * hax
    have hx : P.ofLp 0 = -3 * c * t / a := by rw [eq_div_iff ha]; linarith
    have hy : P.ofLp 1 = 3 * c * t ^ 2 / b := by rw [eq_div_iff hb]; linarith
    have hz : P.ofLp 2 = c * t ^ 3 := by linear_combination -h0 + t ^ 2 * hax + t * hby
    ext i; fin_cases i <;> [exact hx; exact hy; exact hz]
  · subst hP
    simp only [cubicModelCurve_apply_zero, cubicModelCurve_apply_one, cubicModelCurve_apply_two]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [ha, hb]; ring)

private lemma hasDerivAt_euclidean3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![d₀, d₁, d₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![d₀, d₁, d₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![d₀, d₁, d₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private lemma deriv_cubicModelCurve (a b c t : ℝ) :
    deriv (cubicModelCurve a b c) t = toLp 2 ![-3 * c / a, 6 * c * t / b, 3 * c * t ^ 2] :=
  (hasDerivAt_euclidean3
    (by simpa [mul_one] using ((hasDerivAt_id t).const_mul (-3 * c)).div_const a)
    (((((hasDerivAt_id t).pow 2).const_mul (3 * c)).div_const b).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring))
    ((((hasDerivAt_id t).pow 3).const_mul c).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one]; ring))).deriv

private lemma deriv2_cubicModelCurve (a b c t : ℝ) :
    deriv (deriv (cubicModelCurve a b c)) t = toLp 2 ![0, 6 * c / b, 6 * c * t] := by
  rw [show deriv (cubicModelCurve a b c) =
      fun s ↦ (toLp 2 ![-3 * c / a, 6 * c * s / b, 3 * c * s ^ 2] : ℝ³) from
    funext (deriv_cubicModelCurve a b c)]
  exact (hasDerivAt_euclidean3 (hasDerivAt_const t _)
    (by simpa [mul_one] using ((hasDerivAt_id t).const_mul (6 * c)).div_const b)
    ((((hasDerivAt_id t).pow 2).const_mul (3 * c)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring))).deriv

private lemma norm_toLp_axis {x y z : ℝ} :
    ‖(toLp 2 ![x, y, z] : ℝ³)‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, sq]

private lemma frenetCurvature_axis_zero {γ : ℝ → ℝ³} {u v : ℝ} (hu : u ≠ 0)
    (h1 : deriv γ 0 = toLp 2 ![u, 0, 0]) (h2 : deriv (deriv γ) 0 = toLp 2 ![0, v, 0]) :
    frenetCurvature γ 0 = |v| / u ^ 2 := by
  rw [frenetCurvature_eq_norm_cross3_div, h1, h2,
    show cross3 (toLp 2 ![u, 0, 0]) (toLp 2 ![0, v, 0]) = toLp 2 ![0, 0, u * v] by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two],
    norm_toLp_axis, norm_toLp_axis]
  simp only [zero_pow two_ne_zero, zero_add, add_zero, Real.sqrt_sq_eq_abs, abs_mul]
  have hua := abs_ne_zero.mpr hu
  rw [show |u| ^ 3 = |u| * |u| ^ 2 by ring, sq_abs]; field_simp [hua, hu]

/-- Curvature of `cubicModelCurve a b c` at $t = 0$ equals $2 a^2 / (3 |b c|)$. -/
theorem frenetCurvature_cubicModelCurve_zero {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    frenetCurvature (cubicModelCurve a b c) 0 = 2 * a ^ 2 / (3 * |b * c|) := by
  rw [frenetCurvature_axis_zero (u := -3 * c / a) (v := 6 * c / b)
    (div_ne_zero (mul_ne_zero (by norm_num) hc) ha)
    (by rw [deriv_cubicModelCurve]; ext i; fin_cases i <;> simp)
    (by rw [deriv2_cubicModelCurve]; ext i; fin_cases i <;> simp)]
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h1 : 6 * |c| / |b| / (-3 * c / a) ^ 2 = 6 * |c| * a ^ 2 / (9 * c ^ 2 * |b|) := by
    field_simp [ha, hb, hc, abs_ne_zero.mpr hb]; ring
  rw [h1, ← sq_abs c]; field_simp [ha, abs_ne_zero.mpr hb, abs_ne_zero.mpr hc]; ring

/-- Radius of curvature of `cubicModelCurve a b c` at $t = 0$ equals $3 |b c| / (2 a^2)$. -/
theorem curvatureRadius_cubicModelCurve_zero {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    curvatureRadius (cubicModelCurve a b c) 0 = 3 * |b * c| / (2 * a ^ 2) := by
  rw [curvatureRadius_def, frenetCurvature_cubicModelCurve_zero ha hb hc, inv_div]

/-- Envelope of the trace lines `cubicTraceLine a b c` in $z = 0$ is `cubicTraceParabola a b c`. -/
theorem isOnEnvelopeSurface_cubicTraceLine_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℝ) (P : ℝ³) (t : ℝ) :
    (P.ofLp 2 = 0 ∧ IsOnEnvelopeSurface (cubicTraceLine a b c) P t) ↔
      P = cubicTraceParabola a b c t := by
  have hd : HasDerivAt (cubicTraceLine a b c P) (a * P.ofLp 0 + 2 * c * t) t := by
    rw [funext (cubicTraceLine_def a b c P)]
    exact (((((hasDerivAt_id t).const_mul a).mul_const (P.ofLp 0)).add_const (b * P.ofLp 1)).add
      (((hasDerivAt_id t).pow 2).const_mul c)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  rw [isOnEnvelopeSurface_iff, cubicTraceLine_def, hd.deriv]
  refine ⟨fun ⟨hz, h0, h1⟩ ↦ ?_, fun hP ↦ ?_⟩
  · have hax : a * P.ofLp 0 = -2 * c * t := by linarith
    have hby : b * P.ofLp 1 = c * t ^ 2 := by linear_combination h0 - t * hax
    have hx : P.ofLp 0 = -2 * c * t / a := by rw [eq_div_iff ha]; linarith
    have hy : P.ofLp 1 = c * t ^ 2 / b := by rw [eq_div_iff hb]; linarith
    ext i; fin_cases i <;> [exact hx; exact hy; exact hz]
  · subst hP
    simp only [cubicTraceParabola_apply_zero, cubicTraceParabola_apply_one,
      cubicTraceParabola_apply_two, true_and]
    exact ⟨by field_simp [ha, hb]; ring, by field_simp [ha, hb]; ring⟩

private lemma deriv_cubicTraceParabola (a b c t : ℝ) :
    deriv (cubicTraceParabola a b c) t = toLp 2 ![-2 * c / a, 2 * c * t / b, 0] :=
  (hasDerivAt_euclidean3
    (by simpa [mul_one] using ((hasDerivAt_id t).const_mul (-2 * c)).div_const a)
    (((((hasDerivAt_id t).pow 2).const_mul c).div_const b).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring))
    (hasDerivAt_const t (0 : ℝ))).deriv

private lemma deriv2_cubicTraceParabola (a b c t : ℝ) :
    deriv (deriv (cubicTraceParabola a b c)) t = toLp 2 ![0, 2 * c / b, 0] := by
  rw [show deriv (cubicTraceParabola a b c) =
      fun s ↦ (toLp 2 ![-2 * c / a, 2 * c * s / b, 0] : ℝ³) from
    funext (deriv_cubicTraceParabola a b c)]
  exact (hasDerivAt_euclidean3 (hasDerivAt_const t _)
    (by simpa [mul_one] using ((hasDerivAt_id t).const_mul (2 * c)).div_const b)
    (hasDerivAt_const t (0 : ℝ))).deriv

/-- Curvature of the trace-envelope parabola at $t = 0$ equals $a^2 / (2 |b c|)$. -/
theorem frenetCurvature_cubicTraceParabola_zero {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    frenetCurvature (cubicTraceParabola a b c) 0 = a ^ 2 / (2 * |b * c|) := by
  rw [frenetCurvature_axis_zero (u := -2 * c / a) (v := 2 * c / b)
    (div_ne_zero (mul_ne_zero (by norm_num) hc) ha)
    (by rw [deriv_cubicTraceParabola]; ext i; fin_cases i <;> simp)
    (deriv2_cubicTraceParabola a b c 0)]
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 2 * |c| / |b| / (-2 * c / a) ^ 2 = 2 * |c| * a ^ 2 / (4 * c ^ 2 * |b|) := by
    field_simp [ha, hb, hc, abs_ne_zero.mpr hb]; norm_num
  rw [h1, ← sq_abs c]; field_simp [ha, abs_ne_zero.mpr hb, abs_ne_zero.mpr hc]; ring

/-- Radius of curvature of the trace-envelope parabola at $t = 0$ equals $2 |b c| / a^2$. -/
theorem curvatureRadius_cubicTraceParabola_zero {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    curvatureRadius (cubicTraceParabola a b c) 0 = 2 * |b * c| / a ^ 2 := by
  rw [curvatureRadius_def, frenetCurvature_cubicTraceParabola_zero ha hb hc, inv_div]

/-- **Curvature-radius comparison in the cubic model**:
$\frac{3 |b c|}{2 a^2} < \frac{2 |b c|}{a^2}$. -/
theorem curvatureRadius_cubicModelCurve_lt_cubicTraceParabola {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    curvatureRadius (cubicModelCurve a b c) 0 < curvatureRadius (cubicTraceParabola a b c) 0 := by
  rw [curvatureRadius_cubicModelCurve_zero ha hb hc,
    curvatureRadius_cubicTraceParabola_zero ha hb hc]
  have hpos : 0 < |b * c| / a ^ 2 :=
    div_pos (abs_pos.mpr (mul_ne_zero hb hc)) (sq_pos_of_ne_zero ha)
  rw [show 3 * |b * c| / (2 * a ^ 2) = (3 / 2 : ℝ) * (|b * c| / a ^ 2) by ring,
    show 2 * |b * c| / a ^ 2 = (2 : ℝ) * (|b * c| / a ^ 2) by ring]; linarith

/-- **Exact algebraic disjointness in the cubic model**: for every $t \neq 0$, the
osculating plane $z = a t^2 x + b t y + c t^3$ is disjoint from the osculating circle at $t = 0$. -/
theorem cubicModel_osculatingCircle_disjoint_traceLine {a b c t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    {P : ℝ³} (hP : P ∈ osculatingCircle (cubicModelCurve a b c) 0) :
    cubicModelPlaneFamily a b c P t ≠ 0 := by
  have hd1 : deriv (cubicModelCurve a b c) 0 = toLp 2 ![-3 * c / a, 0, 0] := by
    rw [deriv_cubicModelCurve]; ext i; fin_cases i <;> simp
  have hd2 : deriv (deriv (cubicModelCurve a b c)) 0 = toLp 2 ![0, 6 * c / b, 0] := by
    rw [deriv2_cubicModelCurve]; ext i; fin_cases i <;> simp
  have hacc_eq : curveNormalAccel (cubicModelCurve a b c) 0 = toLp 2 ![0, 6 * c / b, 0] := by
    rw [curveNormalAccel_def, hd1, hd2,
      show ⟪(toLp 2 ![0, 6 * c / b, 0] : ℝ³), toLp 2 ![-3 * c / a, 0, 0]⟫ = 0 by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three],
      zero_smul, smul_zero, sub_zero]
  have hN_eq : principalNormal (cubicModelCurve a b c) 0 =
      toLp 2 ![0, (6 * c / b) / |6 * c / b|, 0] := by
    rw [principalNormal_def, hacc_eq, norm_toLp_axis]
    simp only [zero_pow two_ne_zero, zero_add, add_zero, Real.sqrt_sq_eq_abs]
    ext i; fin_cases i <;> simp [div_eq_inv_mul]
  have hT_eq : curveTangent (cubicModelCurve a b c) 0 =
      toLp 2 ![(-3 * c / a) / |-3 * c / a|, 0, 0] := by
    rw [curveTangent_def, hd1, norm_toLp_axis]
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    ext i; fin_cases i <;> simp [div_eq_inv_mul]
  have hB_eq : curveBinormal (cubicModelCurve a b c) 0 =
      toLp 2 ![0, 0, ((-3 * c / a) / |-3 * c / a|) * ((6 * c / b) / |6 * c / b|)] := by
    rw [curveBinormal_eq_cross3, hT_eq, hN_eq]
    ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  obtain ⟨hP_pl, hP_norm⟩ := mem_osculatingCircle_iff.mp hP
  have h0_val : cubicModelCurve a b c 0 = 0 := by ext i; fin_cases i <;> simp
  have hPz : P.ofLp 2 = 0 := by
    rw [mem_osculatingPlane_iff, h0_val, sub_zero, hB_eq,
      EuclideanSpace.inner_eq_star_dotProduct] at hP_pl
    simp only [dotProduct, star_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zero_mul, zero_add] at hP_pl
    have h1 : -3 * c / a ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) ha
    have h2 : 6 * c / b ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) hb
    exact (mul_eq_zero.mp hP_pl).resolve_left
      (mul_ne_zero (div_ne_zero h1 (abs_ne_zero.mpr h1)) (div_ne_zero h2 (abs_ne_zero.mpr h2)))
  have hctr : osculatingCircleCenter (cubicModelCurve a b c) 0 =
      toLp 2 ![0, 3 * b * c / (2 * a ^ 2), 0] := by
    rw [osculatingCircleCenter_def, h0_val, zero_add,
      curvatureRadius_cubicModelCurve_zero ha hb hc, hN_eq]
    ext i; fin_cases i
    · simp
    · change (3 * |b * c| / (2 * a ^ 2)) * ((6 * c / b) / |6 * c / b|) = 3 * b * c / (2 * a ^ 2)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      field_simp [ha, hb, abs_ne_zero.mpr hb, abs_ne_zero.mpr hc]; rw [sq_abs]
    · simp
  have hcirc_sq : P.ofLp 0 ^ 2 + (P.ofLp 1 - 3 * b * c / (2 * a ^ 2)) ^ 2 =
      (3 * b * c / (2 * a ^ 2)) ^ 2 := by
    have hsq := congrArg (· ^ 2) hP_norm
    rw [hctr, curvatureRadius_cubicModelCurve_zero ha hb hc, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simp only [dotProduct, star_trivial, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      sub_zero, hPz, mul_zero, add_zero] at hsq
    have hrad_sq : (3 * |b * c| / (2 * a ^ 2)) ^ 2 = (3 * b * c / (2 * a ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith [hrad_sq]
  have h3bcy : 3 * b * c * P.ofLp 1 = a ^ 2 * (P.ofLp 0 ^ 2 + P.ofLp 1 ^ 2) := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hclear := congrArg (4 * a ^ 4 * ·) hcirc_sq
    field_simp [ha2] at hclear
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp (by linear_combination -hclear :
      4 * a ^ 2 * (3 * b * c * P.ofLp 1 - a ^ 2 * (P.ofLp 0 ^ 2 + P.ofLp 1 ^ 2)) = 0)).resolve_left
      (mul_ne_zero (by norm_num) ha2))
  rw [cubicModelPlaneFamily_def, hPz, sub_zero]; intro hF0
  have hinner0 : a * t * P.ofLp 0 + b * P.ofLp 1 + c * t ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : t * (a * t * P.ofLp 0 + b * P.ofLp 1 + c * t ^ 2) = 0)
      |>.resolve_left ht)
  have h0 : 3 * c * (a * t * P.ofLp 0 + b * P.ofLp 1 + c * t ^ 2) = 0 := by rw [hinner0, mul_zero]
  have hct : 0 < c ^ 2 * t ^ 2 := mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero ht)
  nlinarith [sq_nonneg (a * P.ofLp 0 + 3 / 2 * c * t), sq_nonneg (a * P.ofLp 1)]

end OsculatingCircles

end Papers.arxiv_2212_09716
