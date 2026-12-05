module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruibo Wang, Anna Talgat, Mustafa A. Kishk,
   Mohamed-Slim Alouini, "Conditional Contact Angle Distribution in LEO Satellite-Relayed
   Transmission", arXiv:2208.01757 (v1), https://arxiv.org/abs/2208.01757. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# System Model: Dome Angle, Reliable Spherical Caps, and Intersection Criterion

This module formalizes Section II of Ruibo Wang, Anna Talgat, Mustafa A. Kishk, and Mohamed-Slim
Alouini, *"Conditional Contact Angle Distribution in LEO Satellite-Relayed Transmission"*
(`arXiv:2208.01757v1`).

We model the Earth sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth`, the satellite
constellation sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat`, the dome angle
(Definition 1) via `InnerProductGeometry.angle`, the ground chordal-angle identity, the closed and
open reliable spherical caps via `Metric.closedSphericalCap` and `Metric.openSphericalCap` pulled
back along `Homeomorph.unitSphereRadial`, the maximum dome-angle diameter property of a cap, the
cap-intersection criterion (Eq. (1)) together with positivity under
`TauCeti.Probability.uniformSphereMeasure`, and a concrete SpaceX parameter witness.

## Verification

Stated on canonical carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2208_01757

open InnerProductGeometry Metric
open scoped RealInnerProductSpace

/-! ### Definition 1: Dome Angle -/

/-- The dome angle between two points in `ℝ³`, defined as the unoriented angle between their rays
from the Earth's center at the origin. -/
noncomputable def domeAngle (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle x y

/-- Definitional unfolding of `domeAngle` as `InnerProductGeometry.angle`. -/
theorem domeAngle_def (x y : EuclideanSpace ℝ (Fin 3)) :
    domeAngle x y = InnerProductGeometry.angle x y := by
  rw [domeAngle]

/-- Symmetry of the dome angle. -/
theorem domeAngle_comm (x y : EuclideanSpace ℝ (Fin 3)) :
    domeAngle x y = domeAngle y x :=
  InnerProductGeometry.angle_comm x y

/-- The dome angle between any two points is nonnegative. -/
theorem domeAngle_nonneg (x y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ domeAngle x y :=
  InnerProductGeometry.angle_nonneg x y

/-- The dome angle between any two points is at most `π`. -/
theorem domeAngle_le_pi (x y : EuclideanSpace ℝ (Fin 3)) :
    domeAngle x y ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi x y

/-- The dome angle between a nonzero point and itself is zero. -/
@[simp]
theorem domeAngle_self {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    domeAngle x x = 0 :=
  InnerProductGeometry.angle_self hx

/-- Scaling the first point by a positive radius leaves the dome angle unchanged. -/
@[simp]
theorem domeAngle_smul_left_of_pos (x y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    domeAngle (r • x) y = domeAngle x y :=
  InnerProductGeometry.angle_smul_left_of_pos x y hr

/-- Scaling the second point by a positive radius leaves the dome angle unchanged. -/
@[simp]
theorem domeAngle_smul_right_of_pos (x y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    domeAngle x (r • y) = domeAngle x y :=
  InnerProductGeometry.angle_smul_right_of_pos x y hr

/-- Triangle inequality for the dome angle. -/
theorem domeAngle_triangle (x y z : EuclideanSpace ℝ (Fin 3)) :
    domeAngle x z ≤ domeAngle x y + domeAngle y z :=
  InnerProductGeometry.angle_le_angle_add_angle x y z

/-- For two points on the unit sphere, the cosine of their dome angle equals their inner product. -/
theorem cos_domeAngle_unit (u v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.cos (domeAngle (u : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))) =
      ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ := by
  rw [domeAngle_def, InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere u,
    norm_eq_of_mem_sphere v, mul_one, div_one]

/-- The dome angle between two unit vectors equals the arccosine of their inner product. -/
theorem domeAngle_unit_eq_arccos (u v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    domeAngle (u : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) =
      Real.arccos ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ := by
  rw [← cos_domeAngle_unit u v,
    Real.arccos_cos (domeAngle_nonneg _ _) (domeAngle_le_pi _ _)]

/-- Rescaling a point on a positive-radius sphere to the unit sphere preserves its dome angle with
any ambient vector on the left. -/
theorem domeAngle_unitSphereRadial_symm_left {r : ℝ} (hr : 0 < r)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) r) (y : EuclideanSpace ℝ (Fin 3)) :
    domeAngle (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hr).symm x :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) y =
      domeAngle (x : EuclideanSpace ℝ (Fin 3)) y := by
  rw [Homeomorph.coe_unitSphereRadial_symm_apply]
  exact domeAngle_smul_left_of_pos _ _ (inv_pos.2 hr)

/-- Rescaling a point on a positive-radius sphere to the unit sphere preserves its dome angle with
any ambient vector on the right. -/
theorem domeAngle_unitSphereRadial_symm_right {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 3)) (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) r) :
    domeAngle x (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hr).symm y :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      domeAngle x (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [Homeomorph.coe_unitSphereRadial_symm_apply]
  exact domeAngle_smul_right_of_pos _ _ (inv_pos.2 hr)

/-- Rescaling two points on positive-radius spheres to the unit sphere preserves their dome
angle. -/
theorem domeAngle_unitSphereRadial_symm_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) r₁)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) r₂) :
    domeAngle (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hr₁).symm x :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))
      (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hr₂).symm y :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      domeAngle (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [domeAngle_unitSphereRadial_symm_left hr₁, domeAngle_unitSphereRadial_symm_right hr₂]

/-! ### Ground-Point Chordal Distance and Central Angle -/

/-- Chordal distance between two points on a sphere of radius `R_Earth > 0` in terms of their dome
angle. -/
theorem dist_ground_eq_two_mul_sin {R_Earth : ℝ} (hR : 0 < R_Earth)
    (p₁ p₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) :
    dist (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) =
      2 * R_Earth *
        Real.sin
          (domeAngle (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) / 2) := by
  set θ := domeAngle (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3))
  have hp₁ : ‖(p₁ : EuclideanSpace ℝ (Fin 3))‖ = R_Earth := mem_sphere_zero_iff_norm.1 p₁.2
  have hp₂ : ‖(p₂ : EuclideanSpace ℝ (Fin 3))‖ = R_Earth := mem_sphere_zero_iff_norm.1 p₂.2
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (domeAngle_nonneg _ _) zero_le_two)
      (by linarith [domeAngle_le_pi (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)),
        Real.pi_pos])
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq : dist (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) ^ 2 =
      (2 * R_Earth * Real.sin (θ / 2)) ^ 2 := by
    have hlaw := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3))
    rw [sq, dist_eq_norm, hlaw, hp₁, hp₂, ← domeAngle_def, hcos]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_nonneg zero_le_two hR.le) hsin_nn)).1 hsq

/-- Any two ground points on a sphere of radius `R_Earth > 0` lie at chordal distance at most
`2 * R_Earth`. -/
theorem dist_ground_le {R_Earth : ℝ} (hR : 0 < R_Earth)
    (p₁ p₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) :
    dist (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) ≤ 2 * R_Earth := by
  rw [dist_ground_eq_two_mul_sin hR p₁ p₂]
  have hsin : Real.sin (domeAngle (p₁ : EuclideanSpace ℝ (Fin 3))
      (p₂ : EuclideanSpace ℝ (Fin 3)) / 2) ≤ 1 := Real.sin_le_one _
  nlinarith

/-- Central dome angle between two ground points on a sphere of radius `R_Earth > 0` in terms of
their chordal distance. -/
theorem domeAngle_ground_eq {R_Earth : ℝ} (hR : 0 < R_Earth)
    (p₁ p₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) :
    domeAngle (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) =
      2 * Real.arcsin
        (dist (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) / (2 * R_Earth)) := by
  set θ := domeAngle (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3))
  have hdist : dist (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)) /
      (2 * R_Earth) = Real.sin (θ / 2) := by
    rw [dist_ground_eq_two_mul_sin hR p₁ p₂]
    change (2 * R_Earth * Real.sin (θ / 2)) / (2 * R_Earth) = Real.sin (θ / 2)
    field_simp [hR.ne']
  have hlo : -(Real.pi / 2) ≤ θ / 2 := by
    linarith [domeAngle_nonneg (p₁ : EuclideanSpace ℝ (Fin 3)) (p₂ : EuclideanSpace ℝ (Fin 3)),
      Real.pi_pos]
  have hhi : θ / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (domeAngle_le_pi _ _) zero_le_two
  rw [hdist, Real.arcsin_sin hlo hhi]
  ring

/-! ### Reliable Spherical Caps on the Satellite Sphere -/

/-- The closed spherical cap on the satellite sphere of radius `R_Sat > 0` centered at unit
direction `u` with maximum dome angle `θ_d` (so half-angle `θ_d / 2`). -/
noncomputable def closedRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :=
  (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm ⁻¹'
    closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) (Real.cos (θ_d / 2))

/-- The open spherical cap on the satellite sphere of radius `R_Sat > 0` centered at unit
direction `u` with maximum dome angle `θ_d` (so half-angle `θ_d / 2`). -/
noncomputable def openRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :=
  (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm ⁻¹'
    openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) (Real.cos (θ_d / 2))

/-- Definitional characterization of `closedRelCap`. -/
theorem closedRelCap_def (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    closedRelCap R_Sat hR u θ_d =
      (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm ⁻¹'
        closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) (Real.cos (θ_d / 2)) := by
  rw [closedRelCap]

/-- Definitional characterization of `openRelCap`. -/
theorem openRelCap_def (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    openRelCap R_Sat hR u θ_d =
      (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm ⁻¹'
        openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) (Real.cos (θ_d / 2)) := by
  rw [openRelCap]

/-- Membership in `closedRelCap` for `θ_d ∈ [0, 2π]` is equivalent to having dome angle at most
`θ_d / 2` from the center direction `u`. -/
theorem mem_closedRelCap_iff {R_Sat : ℝ} (hR : 0 < R_Sat)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {θ_d : ℝ} (hθ : θ_d ∈ Set.Icc 0 (2 * Real.pi))
    {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat} :
    s ∈ closedRelCap R_Sat hR u θ_d ↔
      domeAngle (s : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) ≤ θ_d / 2 := by
  set w := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm s
  have hw_Icc : domeAngle (w : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) ∈
      Set.Icc 0 Real.pi := ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
  have hθ_Icc : θ_d / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg hθ.1 zero_le_two, by linarith [hθ.2]⟩
  rw [closedRelCap_def, Set.mem_preimage, mem_closedSphericalCap, ← cos_domeAngle_unit w u,
    Real.strictAntiOn_cos.le_iff_ge hθ_Icc hw_Icc, domeAngle_unitSphereRadial_symm_left hR]

/-- Membership in `openRelCap` for `θ_d ∈ [0, 2π]` is equivalent to having dome angle strictly
less than `θ_d / 2` from the center direction `u`. -/
theorem mem_openRelCap_iff {R_Sat : ℝ} (hR : 0 < R_Sat)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {θ_d : ℝ} (hθ : θ_d ∈ Set.Icc 0 (2 * Real.pi))
    {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat} :
    s ∈ openRelCap R_Sat hR u θ_d ↔
      domeAngle (s : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) < θ_d / 2 := by
  set w := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm s
  have hw_Icc : domeAngle (w : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) ∈
      Set.Icc 0 Real.pi := ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
  have hθ_Icc : θ_d / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg hθ.1 zero_le_two, by linarith [hθ.2]⟩
  rw [openRelCap_def, Set.mem_preimage, mem_openSphericalCap, ← cos_domeAngle_unit w u,
    Real.strictAntiOn_cos.lt_iff_gt hθ_Icc hw_Icc, domeAngle_unitSphereRadial_symm_left hR]

/-- The open reliable spherical cap is contained in the closed reliable spherical cap. -/
theorem openRelCap_subset_closedRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    openRelCap R_Sat hR u θ_d ⊆ closedRelCap R_Sat hR u θ_d :=
  Set.preimage_mono (openSphericalCap_subset_closedSphericalCap _ _)

/-- Closed reliable spherical caps are monotone in the maximum dome angle on `[0, 2π]`. -/
theorem closedRelCap_mono (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Icc 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Icc 0 (2 * Real.pi)) (h₁₂ : θ₁ ≤ θ₂) :
    closedRelCap R_Sat hR u θ₁ ⊆ closedRelCap R_Sat hR u θ₂ := by
  intro s hs
  rw [mem_closedRelCap_iff hR h₂]
  exact ((mem_closedRelCap_iff hR h₁).1 hs).trans (div_le_div_of_nonneg_right h₁₂ zero_le_two)

/-- Open reliable spherical caps are monotone in the maximum dome angle on `[0, 2π]`. -/
theorem openRelCap_mono (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Icc 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Icc 0 (2 * Real.pi)) (h₁₂ : θ₁ ≤ θ₂) :
    openRelCap R_Sat hR u θ₁ ⊆ openRelCap R_Sat hR u θ₂ := by
  intro s hs
  rw [mem_openRelCap_iff hR h₂]
  exact ((mem_openRelCap_iff hR h₁).1 hs).trans_le (div_le_div_of_nonneg_right h₁₂ zero_le_two)

/-- Every closed reliable spherical cap is closed in the satellite sphere. -/
theorem isClosed_closedRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    IsClosed (closedRelCap R_Sat hR u θ_d) :=
  (isClosed_closedSphericalCap _ _).preimage
    (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm.continuous

/-- Every open reliable spherical cap is open in the satellite sphere. -/
theorem isOpen_openRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    IsOpen (openRelCap R_Sat hR u θ_d) :=
  (isOpen_openSphericalCap _ _).preimage
    (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR).symm.continuous

/-- Every closed reliable spherical cap is measurable in the satellite sphere. -/
theorem measurableSet_closedRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    MeasurableSet (closedRelCap R_Sat hR u θ_d) :=
  (isClosed_closedRelCap R_Sat hR u θ_d).measurableSet

/-- Every open reliable spherical cap is measurable in the satellite sphere. -/
theorem measurableSet_openRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ_d : ℝ) :
    MeasurableSet (openRelCap R_Sat hR u θ_d) :=
  (isOpen_openRelCap R_Sat hR u θ_d).measurableSet

private lemma exists_unit_orth (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
  have hu_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    have hn := norm_eq_of_mem_sphere u
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  set K := Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin 3))}
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hu_ne
  have hsum := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ Kᗮ := by omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : Kᗮ)
  have hw_coe : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simpa using hw
  have hnorm_pos : 0 < ‖(w : EuclideanSpace ℝ (Fin 3))‖ := norm_pos_iff.2 hw_coe
  refine ⟨⟨‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3)), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  · have huw : ⟪(u : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
    rw [real_inner_smul_right, huw, mul_zero]

private lemma exists_greatCircle_connecting
    (u₁ u₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (huv : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0),
      u₂ = TauCeti.greatCircle u₁ v huv
        (domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3))) := by
  by_cases heq : u₁ = u₂
  · subst heq
    obtain ⟨v, huv⟩ := exists_unit_orth u₁
    have hne : (u₁ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0
      have hn := norm_eq_of_mem_sphere u₁
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    refine ⟨v, huv, ?_⟩
    rw [domeAngle_self hne, TauCeti.greatCircle_zero]
  · by_cases hneg : u₁ = -u₂
    · obtain ⟨v, huv⟩ := exists_unit_orth u₁
      have hne : (u₁ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        intro h0
        have hn := norm_eq_of_mem_sphere u₁
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hu₂ : u₂ = -u₁ := by rw [hneg, neg_neg]
      refine ⟨v, huv, ?_⟩
      rw [hu₂, coe_neg_sphere, domeAngle_def,
        InnerProductGeometry.angle_self_neg_of_ne_zero hne]
      have hpi := TauCeti.greatCircle_add_pi u₁ v huv 0
      rw [zero_add, TauCeti.greatCircle_zero] at hpi
      exact hpi.symm
    · set c := domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3))
      set w₀ : EuclideanSpace ℝ (Fin 3) :=
        (u₂ : EuclideanSpace ℝ (Fin 3)) - Real.cos c • (u₁ : EuclideanSpace ℝ (Fin 3))
      have hcos_eq : Real.cos c =
          ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫ :=
        cos_domeAngle_unit u₁ u₂
      have hu₂₁ : ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₁ : EuclideanSpace ℝ (Fin 3))⟫ =
          Real.cos c := by
        rw [real_inner_comm, hcos_eq]
      have hw₀_orth : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), w₀⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u₁, one_pow, mul_one, hcos_eq, sub_self]
      have hw₀_ne : w₀ ≠ 0 := by
        intro hw₀
        have hsub : (u₂ : EuclideanSpace ℝ (Fin 3)) =
            Real.cos c • (u₁ : EuclideanSpace ℝ (Fin 3)) := sub_eq_zero.1 hw₀
        have hnorm : (1 : ℝ) = |Real.cos c| := by
          have := congrArg norm hsub
          rw [norm_eq_of_mem_sphere u₂, norm_smul, Real.norm_eq_abs,
            norm_eq_of_mem_sphere u₁, mul_one] at this
          exact this
        rcases eq_or_eq_neg_of_abs_eq hnorm.symm with hc1 | hcm1
        · apply heq
          apply Subtype.ext
          rw [hsub, hc1, one_smul]
        · apply hneg
          apply Subtype.ext
          rw [coe_neg_sphere, hsub, hcm1, neg_one_smul, neg_neg]
      have hw₀_norm_sq : ‖w₀‖ ^ 2 = Real.sin c ^ 2 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere u₂, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere u₁, mul_one, real_inner_smul_right, hu₂₁, sq_abs]
        linarith [Real.sin_sq_add_cos_sq c]
      have hsin_nn : 0 ≤ Real.sin c :=
        Real.sin_nonneg_of_nonneg_of_le_pi (domeAngle_nonneg _ _) (domeAngle_le_pi _ _)
      have hw₀_norm : ‖w₀‖ = Real.sin c :=
        (sq_eq_sq₀ (norm_nonneg w₀) hsin_nn).1 hw₀_norm_sq
      have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
      let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨‖w₀‖⁻¹ • w₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']⟩
      have huv : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
        change ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), ‖w₀‖⁻¹ • w₀⟫ = 0
        rw [real_inner_smul_right, hw₀_orth, mul_zero]
      refine ⟨v, huv, Subtype.ext ?_⟩
      rw [TauCeti.coe_greatCircle_apply, ← hw₀_norm]
      change (u₂ : EuclideanSpace ℝ (Fin 3)) =
        Real.cos c • (u₁ : EuclideanSpace ℝ (Fin 3)) + ‖w₀‖ • (‖w₀‖⁻¹ • w₀)
      rw [smul_inv_smul₀ hnorm_pos.ne']
      dsimp only [w₀]
      exact (add_sub_cancel _ _).symm

/-- The maximum dome angle between any two points in `closedRelCap R_Sat hR u θ_d` (for
`θ_d ∈ [0, π]`) is `θ_d`, and this maximum is attained. -/
theorem max_domeAngle_closedRelCap (R_Sat : ℝ) (hR : 0 < R_Sat)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θ_d : ℝ} (hθ : θ_d ∈ Set.Icc 0 Real.pi) :
    (∀ s₁ ∈ closedRelCap R_Sat hR u θ_d, ∀ s₂ ∈ closedRelCap R_Sat hR u θ_d,
        domeAngle (s₁ : EuclideanSpace ℝ (Fin 3)) (s₂ : EuclideanSpace ℝ (Fin 3)) ≤ θ_d) ∧
      ∃ s₁ ∈ closedRelCap R_Sat hR u θ_d, ∃ s₂ ∈ closedRelCap R_Sat hR u θ_d,
        domeAngle (s₁ : EuclideanSpace ℝ (Fin 3)) (s₂ : EuclideanSpace ℝ (Fin 3)) = θ_d := by
  have hθ_Icc2 : θ_d ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ ?_, ?_⟩
  · have h₁ := (mem_closedRelCap_iff hR hθ_Icc2).1 hs₁
    have h₂ := (mem_closedRelCap_iff hR hθ_Icc2).1 hs₂
    rw [domeAngle_comm] at h₂
    exact (domeAngle_triangle _ (u : EuclideanSpace ℝ (Fin 3)) _).trans (by linarith)
  · obtain ⟨v, huv⟩ := exists_unit_orth u
    set rad := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR
    set u₁ := TauCeti.greatCircle u v huv (θ_d / 2)
    set u₂ := TauCeti.greatCircle u v huv (-(θ_d / 2))
    refine ⟨rad u₁, ?_, rad u₂, ?_, ?_⟩
    · rw [closedRelCap_def, Set.mem_preimage, rad.symm_apply_apply, mem_closedSphericalCap,
        TauCeti.inner_greatCircle_left]
    · rw [closedRelCap_def, Set.mem_preimage, rad.symm_apply_apply, mem_closedSphericalCap,
        TauCeti.inner_greatCircle_left, Real.cos_neg]
    · have hinner : ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫ =
          Real.cos θ_d := by
        rw [TauCeti.inner_greatCircle]
        ring_nf
      rw [← domeAngle_unitSphereRadial_symm_eq hR hR, rad.symm_apply_apply, rad.symm_apply_apply,
        domeAngle_unit_eq_arccos, hinner, Real.arccos_cos hθ.1 hθ.2]

/-! ### Intersection Criterion and Positive Uniform Sphere Measure -/

/-- Exact intersection criterion for two open reliable spherical caps on the satellite sphere: the
overlap is nonempty if and only if `4 * arcsin (d / (2 * R_Earth)) < θm₁ + θm₂`. -/
theorem openRelCap_inter_nonempty_iff
    {R_Earth R_Sat : ℝ} (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    {θm₁ θm₂ : ℝ} (h₁ : θm₁ ∈ Set.Ioc 0 (2 * Real.pi)) (h₂ : θm₂ ∈ Set.Ioc 0 (2 * Real.pi)) :
    (openRelCap R_Sat hRS ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx)
          θm₁ ∩
        openRelCap R_Sat hRS
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx) θm₂).Nonempty ↔
      4 * Real.arcsin
          (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) /
            (2 * R_Earth)) < θm₁ + θm₂ := by
  set uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
  set uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
  set c := domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3))
  have hc_eq : c = 2 * Real.arcsin
      (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) / (2 * R_Earth)) := by
    change domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3)) = _
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx]
  have h₁_Icc : θm₁ ∈ Set.Icc 0 (2 * Real.pi) := ⟨h₁.1.le, h₁.2⟩
  have h₂_Icc : θm₂ ∈ Set.Icc 0 (2 * Real.pi) := ⟨h₂.1.le, h₂.2⟩
  constructor
  · rintro ⟨s, hs₁, hs₂⟩
    have hlt₁ := (mem_openRelCap_iff hRS h₁_Icc).1 hs₁
    have hlt₂ := (mem_openRelCap_iff hRS h₂_Icc).1 hs₂
    rw [domeAngle_comm] at hlt₁
    have htri : c < θm₁ / 2 + θm₂ / 2 :=
      (domeAngle_triangle (uTx : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3))
        (uRx : EuclideanSpace ℝ (Fin 3))).trans_lt (add_lt_add hlt₁ hlt₂)
    linarith [hc_eq]
  · intro hlt
    have hc_lt : c < θm₁ / 2 + θm₂ / 2 := by linarith [hc_eq]
    have hc_nn : 0 ≤ c := domeAngle_nonneg _ _
    have hc_pi : c ≤ Real.pi := domeAngle_le_pi _ _
    obtain ⟨v, huv, huRx⟩ := exists_greatCircle_connecting uTx uRx
    set a := max 0 (c - θm₂ / 2)
    set b := min c (θm₁ / 2)
    set φ := (a + b) / 2
    have hφ_bounds : φ ∈ Set.Icc 0 Real.pi ∧ φ < θm₁ / 2 ∧ |φ - c| < θm₂ / 2 := by
      rcases hc_nn.eq_or_lt with hc0 | hc_pos
      · have ha0 : a = 0 := max_eq_left (by linarith [h₂.1])
        have hb0 : b = 0 := by
          dsimp only [b]
          rw [← hc0]
          exact min_eq_left (by linarith [h₁.1])
        have hφ0 : φ = 0 := by
          dsimp only [φ]
          rw [ha0, hb0]
          norm_num
        rw [hφ0, ← hc0, sub_zero, abs_zero]
        exact ⟨⟨le_rfl, Real.pi_pos.le⟩, half_pos h₁.1, half_pos h₂.1⟩
      · have hab : a < b := by
          dsimp only [a, b]
          exact max_lt (lt_min hc_pos (half_pos h₁.1))
            (lt_min (by linarith [h₂.1]) (by linarith))
        have hφ_lt_b : φ < b := by
          dsimp only [φ]
          linarith
        have ha_lt_φ : a < φ := by
          dsimp only [φ]
          linarith
        have hφ_nn : 0 ≤ φ := (le_max_left 0 (c - θm₂ / 2)).trans ha_lt_φ.le
        have hφ_le_c : φ ≤ c := hφ_lt_b.le.trans (min_le_left c (θm₁ / 2))
        have hφ_pi : φ ≤ Real.pi := hφ_le_c.trans hc_pi
        have hφ_lt₁ : φ < θm₁ / 2 := hφ_lt_b.trans_le (min_le_right c (θm₁ / 2))
        have hφ_lt₂ : |φ - c| < θm₂ / 2 := by
          rw [abs_of_nonpos (sub_nonpos.2 hφ_le_c), neg_sub]
          have : c - θm₂ / 2 < φ := (le_max_right 0 (c - θm₂ / 2)).trans_lt ha_lt_φ
          linarith
        exact ⟨⟨hφ_nn, hφ_pi⟩, hφ_lt₁, hφ_lt₂⟩
    set w := TauCeti.greatCircle uTx v huv φ
    set s := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS w
    refine ⟨s, ?_, ?_⟩
    · rw [mem_openRelCap_iff hRS h₁_Icc, ← domeAngle_unitSphereRadial_symm_left hRS,
        Homeomorph.symm_apply_apply, domeAngle_unit_eq_arccos, TauCeti.inner_greatCircle_left,
        Real.arccos_cos hφ_bounds.1.1 hφ_bounds.1.2]
      exact hφ_bounds.2.1
    · rw [mem_openRelCap_iff hRS h₂_Icc, ← domeAngle_unitSphereRadial_symm_left hRS,
        Homeomorph.symm_apply_apply, domeAngle_unit_eq_arccos, huRx, TauCeti.inner_greatCircle]
      have habs_nn : 0 ≤ |φ - c| := abs_nonneg _
      have habs_pi : |φ - c| ≤ Real.pi := abs_sub_le_iff.2 ⟨by linarith [hφ_bounds.1.2],
        by linarith [hφ_bounds.1.1]⟩
      rw [← Real.cos_abs (φ - c), Real.arccos_cos habs_nn habs_pi]
      exact hφ_bounds.2.2

/-- Exact intersection criterion for two closed reliable spherical caps on the satellite sphere: the
overlap is nonempty if and only if `4 * arcsin (d / (2 * R_Earth)) ≤ θm₁ + θm₂`. -/
theorem closedRelCap_inter_nonempty_iff
    {R_Earth R_Sat : ℝ} (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    {θm₁ θm₂ : ℝ} (h₁ : θm₁ ∈ Set.Icc 0 (2 * Real.pi)) (h₂ : θm₂ ∈ Set.Icc 0 (2 * Real.pi)) :
    (closedRelCap R_Sat hRS ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx)
          θm₁ ∩
        closedRelCap R_Sat hRS
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx) θm₂).Nonempty ↔
      4 * Real.arcsin
          (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) /
            (2 * R_Earth)) ≤ θm₁ + θm₂ := by
  set uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
  set uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
  set c := domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3))
  have hc_eq : c = 2 * Real.arcsin
      (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) / (2 * R_Earth)) := by
    change domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3)) = _
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx]
  constructor
  · rintro ⟨s, hs₁, hs₂⟩
    have hle₁ := (mem_closedRelCap_iff hRS h₁).1 hs₁
    have hle₂ := (mem_closedRelCap_iff hRS h₂).1 hs₂
    rw [domeAngle_comm] at hle₁
    have htri : c ≤ θm₁ / 2 + θm₂ / 2 :=
      (domeAngle_triangle (uTx : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3))
        (uRx : EuclideanSpace ℝ (Fin 3))).trans (add_le_add hle₁ hle₂)
    linarith [hc_eq]
  · intro hle
    have hc_le : c ≤ θm₁ / 2 + θm₂ / 2 := by linarith [hc_eq]
    have hc_nn : 0 ≤ c := domeAngle_nonneg _ _
    have hc_pi : c ≤ Real.pi := domeAngle_le_pi _ _
    obtain ⟨v, huv, huRx⟩ := exists_greatCircle_connecting uTx uRx
    set φ := min c (θm₁ / 2)
    have hφ_nn : 0 ≤ φ := le_min hc_nn (div_nonneg h₁.1 zero_le_two)
    have hφ_le_c : φ ≤ c := min_le_left c (θm₁ / 2)
    have hφ_pi : φ ≤ Real.pi := hφ_le_c.trans hc_pi
    have hφ_le₁ : φ ≤ θm₁ / 2 := min_le_right c (θm₁ / 2)
    have hφ_le₂ : |φ - c| ≤ θm₂ / 2 := by
      rw [abs_of_nonpos (sub_nonpos.2 hφ_le_c), neg_sub]
      rcases le_total c (θm₁ / 2) with h | h
      · have : φ = c := min_eq_left h
        rw [this, sub_self]
        exact div_nonneg h₂.1 zero_le_two
      · have : φ = θm₁ / 2 := min_eq_right h
        rw [this]
        linarith
    set w := TauCeti.greatCircle uTx v huv φ
    set s := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS w
    refine ⟨s, ?_, ?_⟩
    · rw [mem_closedRelCap_iff hRS h₁, ← domeAngle_unitSphereRadial_symm_left hRS,
        Homeomorph.symm_apply_apply, domeAngle_unit_eq_arccos, TauCeti.inner_greatCircle_left,
        Real.arccos_cos hφ_nn hφ_pi]
      exact hφ_le₁
    · rw [mem_closedRelCap_iff hRS h₂, ← domeAngle_unitSphereRadial_symm_left hRS,
        Homeomorph.symm_apply_apply, domeAngle_unit_eq_arccos, huRx, TauCeti.inner_greatCircle]
      have habs_nn : 0 ≤ |φ - c| := abs_nonneg _
      have habs_pi : |φ - c| ≤ Real.pi :=
        abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      rw [← Real.cos_abs (φ - c), Real.arccos_cos habs_nn habs_pi]
      exact hφ_le₂

/-- Under the strict overlap criterion `4 * arcsin (d / (2 * R_Earth)) < θm₁ + θm₂`, the
intersection of the two open spherical caps on the unit sphere has strictly positive uniform sphere
measure. -/
theorem uniformSphereMeasure_capInter_pos
    {R_Earth : ℝ} (hRE : 0 < R_Earth)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    {θm₁ θm₂ : ℝ} (h₁ : θm₁ ∈ Set.Ioc 0 (2 * Real.pi)) (h₂ : θm₂ ∈ Set.Ioc 0 (2 * Real.pi))
    (hlt : 4 * Real.arcsin
      (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) /
        (2 * R_Earth)) < θm₁ + θm₂) :
    let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
    let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
    0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (openSphericalCap (uTx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₁ / 2)) ∩
        openSphericalCap (uRx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₂ / 2))) := by
  intro uTx uRx
  have hne : (openRelCap 1 zero_lt_one uTx θm₁ ∩ openRelCap 1 zero_lt_one uRx θm₂).Nonempty :=
    (openRelCap_inter_nonempty_iff hRE zero_lt_one pTx pRx h₁ h₂).2 hlt
  obtain ⟨s, hs₁, hs₂⟩ := hne
  set w := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) zero_lt_one).symm s
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    openSphericalCap (uTx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₁ / 2)) ∩
      openSphericalCap (uRx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₂ / 2))
  have hwU : w ∈ U := ⟨hs₁, hs₂⟩
  have hU_open : IsOpen U := (isOpen_openSphericalCap _ _).inter (isOpen_openSphericalCap _ _)
  have hw_supp : w ∈
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]
    exact Set.mem_univ w
  exact (MeasureTheory.Measure.mem_support_iff_forall w).1 hw_supp U (hU_open.mem_nhds hwU)

/-! ### Concrete SpaceX Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity witness using the SpaceX constellation parameters
`R_Earth = 6371`, `R_Sat = 6921`, `d = 3000`, and `θm₁ = θm₂ = π / 4`. -/
theorem spacex_systemModel_witness :
    ∃ (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 6371),
      dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) = 3000 ∧
      4 * Real.arcsin
        (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) /
          (2 * 6371)) < Real.pi / 4 + Real.pi / 4 ∧
      (openRelCap 6921 (by norm_num)
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (by norm_num)).symm pTx)
          (Real.pi / 4) ∩
        openRelCap 6921 (by norm_num)
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (by norm_num)).symm pRx)
          (Real.pi / 4)).Nonempty ∧
      0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (openSphericalCap
            (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (by norm_num)).symm pTx :
              sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))
            (Real.cos (Real.pi / 4 / 2)) ∩
          openSphericalCap
            (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) (by norm_num)).symm pRx :
              sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))
            (Real.cos (Real.pi / 4 / 2))) := by
  let x : ℝ := 6371 - 3000 ^ 2 / (2 * 6371)
  let y : ℝ := Real.sqrt (6371 ^ 2 - x ^ 2)
  have hxy_pos : 0 ≤ 6371 ^ 2 - x ^ 2 := by norm_num [x]
  have hy_sq : y ^ 2 = 6371 ^ 2 - x ^ 2 := Real.sq_sqrt hxy_pos
  let vTx : EuclideanSpace ℝ (Fin 3) := !₂[6371, 0, 0]
  let vRx : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]
  have hvTx : vTx ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 6371 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [vTx, Fin.sum_univ_three]
  have hvRx : vRx ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 6371 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖vRx i‖ ^ 2 = 6371 ^ 2 := by
      simp [vRx, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy_sq]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  let pTx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 6371 := ⟨vTx, hvTx⟩
  let pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 6371 := ⟨vRx, hvRx⟩
  have hdist : dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) = 3000 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖vTx i - vRx i‖ ^ 2 = 3000 ^ 2 := by
      rw [Fin.sum_univ_three]
      have h0 : vTx 0 - vRx 0 = 6371 - x := rfl
      have h1 : vTx 1 - vRx 1 = -y := by simp [vTx, vRx]
      have h2 : vTx 2 - vRx 2 = 0 := by simp [vTx, vRx]
      rw [h0, h1, h2]
      simp only [Real.norm_eq_abs, sq_abs, neg_sq]
      have hx : x = 6371 - 3000 ^ 2 / (2 * 6371) := rfl
      rw [hy_sq, hx]
      norm_num
    change √(∑ i : Fin 3, ‖vTx i - vRx i‖ ^ 2) = 3000
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have harcsin_lt : 4 * Real.arcsin (3000 / (2 * 6371)) < Real.pi / 4 + Real.pi / 4 := by
    have hcos_pi_8 : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      have h2 := Real.cos_two_mul' (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    have hsin_gt : (1 / 4 : ℝ) < Real.sin (Real.pi / 8) := by
      have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
        rw [Real.cos_pi_div_four] at hcos_pi_8
        linarith
      have hsqrt2 : Real.sqrt 2 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hsq_lt : (1 / 4 : ℝ) ^ 2 < Real.sin (Real.pi / 8) ^ 2 := by linarith
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 8) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith
    have hlt_sin : (3000 / (2 * 6371) : ℝ) < Real.sin (Real.pi / 8) := by linarith
    have harc_lt : Real.arcsin (3000 / (2 * 6371)) < Real.pi / 8 := by
      have hmono : Real.arcsin (3000 / (2 * 6371)) < Real.arcsin (Real.sin (Real.pi / 8)) :=
        Real.arcsin_lt_arcsin (by norm_num) hlt_sin (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hmono
    linarith
  have hRE : (0 : ℝ) < 6371 := by norm_num
  have hRS : (0 : ℝ) < 6921 := by norm_num
  have hθ : Real.pi / 4 ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hlt : 4 * Real.arcsin
      (dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3)) / (2 * 6371)) <
      Real.pi / 4 + Real.pi / 4 := by
    rwa [hdist]
  exact ⟨pTx, pRx, hdist, hlt,
    (openRelCap_inter_nonempty_iff hRE hRS pTx pRx hθ hθ).2 hlt,
    uniformSphereMeasure_capInter_pos hRE pTx pRx hθ hθ hlt⟩

end Papers.arxiv_2208_01757
