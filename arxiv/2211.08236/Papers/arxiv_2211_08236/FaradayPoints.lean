module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.GreenFunction

/-!
# Latitude Subspheres and Antipodal Faraday Points on an N-Sphere

Formalizes the latitude $S_{N-1}$ subsphere and its two antipodal Faraday points ("Far points")
on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R` (`0 < R`, `1 ≤ N`) from Curtright and
Alshal, *Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Section "The Shell Theorem",
lines 226–246).

## Main declarations

* `latitudeSubsphere`, `isGreatSubsphere_latitudeSubsphere_pi_div_two`: latitude $S_{N-1}$
  subsphere at polar angle $\vartheta \in (0, \pi)$ around a unit axis $u \in S_N(1)$,
  forming a great subsphere at the equator $\vartheta = \pi / 2$.
* `latitudePointOfOrthogonal`, `nonempty_latitudeSubsphere`: explicit parametrization and
  nonemptiness of `latitudeSubsphere R u ϑ` for `0 ≤ R` and `1 ≤ N`.
* `northFaradayPoint`, `southFaradayPoint`: the two antipodal Faraday points $\pm R u$ of the
  latitude subsphere, with constant intrinsic (`Metric.sphericalDist`) and extrinsic (`dist`)
  distances to every point on `latitudeSubsphere R u ϑ`.
* `equidistant_latitudeSubsphere_iff_dist`, `equidistant_latitudeSubsphere_iff_sphericalDist`:
  characterization of the antipodal Faraday points as the unique points on $S_N(R)$ equidistant
  from `latitudeSubsphere R u ϑ` (extrinsically and intrinsically).
* `exists_nearest_on_latitudeSubsphere`, `northFaradayPoint_maximizes_sphericalDist`,
  `southFaradayPoint_maximizes_sphericalDist`: nearest-point distance formula
  $R |\theta - \vartheta|$ and local/global distance maximization on the spherical caps.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Latitude subsphere & Faraday points (lines 226–246): `latitudeSubsphere`,
    `isGreatSubsphere_latitudeSubsphere_pi_div_two`, `northFaradayPoint`, `southFaradayPoint`,
    `equidistant_latitudeSubsphere_iff_sphericalDist`, `equidistant_latitudeSubsphere_iff_dist`,
    `northFaradayPoint_maximizes_sphericalDist`, `southFaradayPoint_maximizes_sphericalDist`.

## Formalization Notes

None for this section.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Latitude Subsphere and Antipodal Faraday Points -/

/-- The latitude `S_{N-1}` subsphere on `S_N(R)` at polar angle `ϑ` around axis `u ∈ S_N(1)`,
defined by `⟪p, u⟫ = R * cos ϑ`. -/
def latitudeSubsphere (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :=
  ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
    inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) =
      R * Real.cos ϑ} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R))

/-- Definitional unfolding of `latitudeSubsphere`. -/
theorem latitudeSubsphere_def (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    latitudeSubsphere R u ϑ =
      ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
        inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) =
          R * Real.cos ϑ} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)) := rfl

@[simp, grind =]
theorem mem_latitudeSubsphere {R ϑ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R} :
    p ∈ latitudeSubsphere R u ϑ ↔
      inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) =
        R * Real.cos ϑ := Iff.rfl

private lemma sphere_unit_ne_zero {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    (u : EuclideanSpace ℝ (Fin (N + 1))) ≠ 0 := by
  intro h0
  have h1 := mem_sphere_zero_iff_norm.mp u.2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- At the equator `ϑ = π / 2`, `latitudeSubsphere R u (π / 2)` is a great `(N - 1)`-subsphere
of `S_N(R)` for every `N ≥ 1`. -/
theorem isGreatSubsphere_latitudeSubsphere_pi_div_two (R : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    Metric.IsGreatSubsphere R (N - 1) (latitudeSubsphere R u (Real.pi / 2)) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) :=
    (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})ᗮ
  have hfin_span :
      Module.finrank ℝ (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))}) = 1 :=
    finrank_span_singleton (sphere_unit_ne_zero u)
  have hfin_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1 :=
    finrank_euclideanSpace_fin
  have hfin_add := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})
  have hW : Module.finrank ℝ W = (N - 1) + 1 := by
    change Module.finrank ℝ (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})ᗮ =
      (N - 1) + 1
    omega
  have hset : latitudeSubsphere R u (Real.pi / 2) =
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
        (p : EuclideanSpace ℝ (Fin (N + 1))) ∈ W} := by
    ext p
    simp only [mem_latitudeSubsphere, Real.cos_pi_div_two, mul_zero, W,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    rfl
  rw [hset]
  exact Metric.isGreatSubsphere_of_finrank_eq R hW

/-- For `1 ≤ N` and any unit vector `u ∈ S_N(1)`, there exists a unit vector `v` orthogonal
to `u`. -/
theorem exists_unit_orthogonal_of_one_le {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    ∃ v : EuclideanSpace ℝ (Fin (N + 1)),
      ‖v‖ = 1 ∧ inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) :=
    (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})ᗮ
  have hfin_span :
      Module.finrank ℝ (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))}) = 1 :=
    finrank_span_singleton (sphere_unit_ne_zero u)
  have hfin_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1 :=
    finrank_euclideanSpace_fin
  have hfin_add := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})
  have hW_pos : 0 < Module.finrank ℝ W := by
    change 0 < Module.finrank ℝ (Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))})ᗮ
    omega
  have hW_nontriv : Nontrivial W := Module.finrank_pos_iff.mp hW_pos
  obtain ⟨⟨w, hwW⟩, hw_ne⟩ := exists_ne (0 : W)
  have hw0 : w ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  have hwu : inner ℝ w (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hwW
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · rw [inner_smul_left, conj_trivial, hwu, mul_zero]

/-- Point `(R * cos ϑ) • u + (R * sin ϑ) • v` on `latitudeSubsphere R u ϑ` built from a unit
vector `v` orthogonal to `u`. -/
def latitudePointOfOrthogonal {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {v : EuclideanSpace ℝ (Fin (N + 1))} (hv : ‖v‖ = 1)
    (huv : inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0) (ϑ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
  ⟨Real.cos ϑ • (R • (u : EuclideanSpace ℝ (Fin (N + 1)))) +
    Real.sin ϑ • (R • v), by
    rw [mem_sphere_zero_iff_norm]
    refine Metric.norm_cos_smul_add_sin_smul_of_norm_eq hR ?_ ?_ ?_ ϑ
    · rw [norm_smul, Real.norm_of_nonneg hR, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    · rw [norm_smul, Real.norm_of_nonneg hR, hv, mul_one]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm, huv]
      ring⟩

/-- Ambient vector coordinates of `latitudePointOfOrthogonal`. -/
theorem latitudePointOfOrthogonal_coe {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {v : EuclideanSpace ℝ (Fin (N + 1))} (hv : ‖v‖ = 1)
    (huv : inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0) (ϑ : ℝ) :
    ((latitudePointOfOrthogonal hR u hv huv ϑ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
        EuclideanSpace ℝ (Fin (N + 1))) =
      (R * Real.cos ϑ) • (u : EuclideanSpace ℝ (Fin (N + 1))) + (R * Real.sin ϑ) • v := by
  change Real.cos ϑ • (R • (u : EuclideanSpace ℝ (Fin (N + 1)))) + Real.sin ϑ • (R • v) = _
  rw [smul_smul, smul_smul, mul_comm (Real.cos ϑ) R, mul_comm (Real.sin ϑ) R]

/-- Every point `latitudePointOfOrthogonal hR u hv huv ϑ` lies on `latitudeSubsphere R u ϑ`. -/
theorem latitudePointOfOrthogonal_mem_latitudeSubsphere {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {v : EuclideanSpace ℝ (Fin (N + 1))} (hv : ‖v‖ = 1)
    (huv : inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0) (ϑ : ℝ) :
    latitudePointOfOrthogonal hR u hv huv ϑ ∈ latitudeSubsphere R u ϑ := by
  rw [mem_latitudeSubsphere, latitudePointOfOrthogonal_coe, inner_add_left, inner_smul_left,
    inner_smul_left, conj_trivial, conj_trivial, huv, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]
  ring

/-- For `0 ≤ R` and `1 ≤ N`, `latitudeSubsphere R u ϑ` is nonempty for every `ϑ`. -/
theorem nonempty_latitudeSubsphere {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    (latitudeSubsphere R u ϑ).Nonempty := by
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal_of_one_le hN u
  exact ⟨latitudePointOfOrthogonal hR u hv huv ϑ,
    latitudePointOfOrthogonal_mem_latitudeSubsphere hR u hv huv ϑ⟩

/-- North Faraday point `R • u` on `S_N(R)` (`0 ≤ R`) associated with axis `u ∈ S_N(1)`. -/
def northFaradayPoint {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
  ⟨R • (u : EuclideanSpace ℝ (Fin (N + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]⟩

/-- South Faraday point `(-R) • u` on `S_N(R)` (`0 ≤ R`) associated with axis `u ∈ S_N(1)`. -/
def southFaradayPoint {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
  ⟨(-R) • (u : EuclideanSpace ℝ (Fin (N + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hR, mem_sphere_zero_iff_norm.mp u.2, mul_one]⟩

/-- Ambient coordinates of `northFaradayPoint`. -/
@[simp, grind =]
theorem northFaradayPoint_coe {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    ((northFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) = R • (u : EuclideanSpace ℝ (Fin (N + 1))) := rfl

/-- Ambient coordinates of `southFaradayPoint`. -/
@[simp, grind =]
theorem southFaradayPoint_coe {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    ((southFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) = (-R) • (u : EuclideanSpace ℝ (Fin (N + 1))) := rfl

/-- The south Faraday point is the antipode `-northFaradayPoint` in ambient space. -/
theorem southFaradayPoint_coe_eq_neg {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    ((southFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) =
      -((northFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
        EuclideanSpace ℝ (Fin (N + 1))) := by
  simp [neg_smul]

/-- For `0 < R`, the north and south Faraday points are distinct. -/
theorem northFaradayPoint_ne_southFaradayPoint {R : ℝ} (hR : 0 < R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    northFaradayPoint hR.le u ≠ southFaradayPoint hR.le u := by
  intro heq
  have hcoe := congrArg Subtype.val heq
  simp only [northFaradayPoint_coe, southFaradayPoint_coe] at hcoe
  have hR_eq : R = -R := smul_left_injective ℝ (sphere_unit_ne_zero u) hcoe
  linarith

/-- Intrinsic geodesic distance between the antipodal Faraday points on `S_N(R)` (`0 < R`) is
`R * π`. -/
theorem sphericalDist_northFaradayPoint_southFaradayPoint {R : ℝ} (hR : 0 < R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    Metric.sphericalDist R (northFaradayPoint hR.le u) (southFaradayPoint hR.le u) =
      R * Real.pi := by
  rw [Metric.sphericalDist_apply, northFaradayPoint_coe, southFaradayPoint_coe]
  have hang : InnerProductGeometry.angle
      (R • (u : EuclideanSpace ℝ (Fin (N + 1))))
      ((-R) • (u : EuclideanSpace ℝ (Fin (N + 1)))) = Real.pi := by
    rw [InnerProductGeometry.angle_eq_pi_iff]
    refine ⟨smul_ne_zero hR.ne' (sphere_unit_ne_zero u), -1, by norm_num, ?_⟩
    rw [neg_one_smul, ← neg_smul]
  rw [hang]

/-- Ambient Euclidean distance between the antipodal Faraday points is `2 * R`. -/
theorem dist_northFaradayPoint_southFaradayPoint {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    dist ((northFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1)))
      ((southFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) = 2 * R := by
  rw [dist_eq_norm, northFaradayPoint_coe, southFaradayPoint_coe, neg_smul, sub_neg_eq_add,
    ← two_smul ℝ, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg hR, mem_sphere_zero_iff_norm.mp u.2]
  ring

/-- Every point `p ∈ latitudeSubsphere R u ϑ` (`ϑ ∈ [0, π]`, `0 < R`) has constant intrinsic
spherical distance `R * ϑ` from `northFaradayPoint`. -/
theorem sphericalDist_northFaradayPoint_of_mem_latitudeSubsphere {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Icc 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ latitudeSubsphere R u ϑ) :
    Metric.sphericalDist R (northFaradayPoint hR.le u) p = R * ϑ := by
  rw [Metric.sphericalDist_apply]
  congr 1
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact hϑ
  · rw [InnerProductGeometry.cos_angle, northFaradayPoint_coe, inner_smul_left, conj_trivial,
      real_inner_comm, mem_latitudeSubsphere.mp hp, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, mem_sphere_zero_iff_norm.mp p.2]
    field_simp [hR.ne']

/-- Every point `p ∈ latitudeSubsphere R u ϑ` (`ϑ ∈ [0, π]`, `0 < R`) has constant intrinsic
spherical distance `R * (π - ϑ)` from `southFaradayPoint`. -/
theorem sphericalDist_southFaradayPoint_of_mem_latitudeSubsphere {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Icc 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ latitudeSubsphere R u ϑ) :
    Metric.sphericalDist R (southFaradayPoint hR.le u) p = R * (Real.pi - ϑ) := by
  rw [Metric.sphericalDist_apply]
  congr 1
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩
  · rw [InnerProductGeometry.cos_angle, southFaradayPoint_coe, inner_smul_left, conj_trivial,
      real_inner_comm, mem_latitudeSubsphere.mp hp, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2, mul_one,
      mem_sphere_zero_iff_norm.mp p.2, Real.cos_pi_sub]
    field_simp [hR.ne']

/-- Every point `p ∈ latitudeSubsphere R u ϑ` (`0 ≤ R`) has constant extrinsic ambient
Euclidean distance `R * √(2 * (1 - cos ϑ))` from `northFaradayPoint`. -/
theorem dist_northFaradayPoint_of_mem_latitudeSubsphere {R ϑ : ℝ} (hR : 0 ≤ R) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ latitudeSubsphere R u ϑ) :
    dist ((northFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1))) =
      R * Real.sqrt (2 * (1 - Real.cos ϑ)) := by
  rw [dist_eq_norm, northFaradayPoint_coe]
  have hsq :
      ‖R • (u : EuclideanSpace ℝ (Fin (N + 1))) - (p : EuclideanSpace ℝ (Fin (N + 1)))‖ ^ 2 =
      (R * Real.sqrt (2 * (1 - Real.cos ϑ))) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR, mem_sphere_zero_iff_norm.mp u.2,
      mul_one, mem_sphere_zero_iff_norm.mp p.2, inner_smul_left, conj_trivial,
      real_inner_comm, mem_latitudeSubsphere.mp hp, mul_pow,
      Real.sq_sqrt (by linarith [Real.cos_le_one ϑ])]
    ring
  have hnonneg1 : 0 ≤ ‖R • (u : EuclideanSpace ℝ (Fin (N + 1))) -
      (p : EuclideanSpace ℝ (Fin (N + 1)))‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ R * Real.sqrt (2 * (1 - Real.cos ϑ)) :=
    mul_nonneg hR (Real.sqrt_nonneg _)
  nlinarith

/-- Every point `p ∈ latitudeSubsphere R u ϑ` (`0 ≤ R`) has constant extrinsic ambient
Euclidean distance `R * √(2 * (1 + cos ϑ))` from `southFaradayPoint`. -/
theorem dist_southFaradayPoint_of_mem_latitudeSubsphere {R ϑ : ℝ} (hR : 0 ≤ R) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ latitudeSubsphere R u ϑ) :
    dist ((southFaradayPoint hR u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
      EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1))) =
      R * Real.sqrt (2 * (1 + Real.cos ϑ)) := by
  rw [dist_eq_norm, southFaradayPoint_coe]
  have hsq : ‖(-R) • (u : EuclideanSpace ℝ (Fin (N + 1))) -
      (p : EuclideanSpace ℝ (Fin (N + 1)))‖ ^ 2 =
      (R * Real.sqrt (2 * (1 + Real.cos ϑ))) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, mem_sphere_zero_iff_norm.mp p.2,
      inner_smul_left, conj_trivial, real_inner_comm, mem_latitudeSubsphere.mp hp, mul_pow,
      Real.sq_sqrt (by linarith [Real.neg_one_le_cos ϑ])]
    ring
  have hnonneg1 : 0 ≤ ‖(-R) • (u : EuclideanSpace ℝ (Fin (N + 1))) -
      (p : EuclideanSpace ℝ (Fin (N + 1)))‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ R * Real.sqrt (2 * (1 + Real.cos ϑ)) :=
    mul_nonneg hR (Real.sqrt_nonneg _)
  nlinarith

/-! ### Equidistance Characterization and Distance Maximization -/

private lemma inner_eq_radius_mul_cos_polarAngle {R : ℝ} (hR : 0 < R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) =
      R * Real.cos (Metric.sphericalDist R (northFaradayPoint hR.le u) q / R) := by
  have hc := InnerProductGeometry.cos_angle
    (R • (u : EuclideanSpace ℝ (Fin (N + 1)))) (q : EuclideanSpace ℝ (Fin (N + 1)))
  have hang : InnerProductGeometry.angle
      (R • (u : EuclideanSpace ℝ (Fin (N + 1)))) (q : EuclideanSpace ℝ (Fin (N + 1))) =
      Metric.sphericalDist R (northFaradayPoint hR.le u) q / R := by
    simp only [Metric.sphericalDist_apply, northFaradayPoint_coe]
    rw [mul_div_cancel_left₀ _ hR.ne']
  rw [hang, inner_smul_left, conj_trivial, real_inner_comm,
    norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2, mul_one,
    mem_sphere_zero_iff_norm.mp q.2] at hc
  field_simp [hR.ne'] at hc ⊢
  linarith

private lemma eq_faraday_of_inner_orthogonal_eq_zero {R : ℝ} (hR : 0 < R) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (horth : ∀ v : EuclideanSpace ℝ (Fin (N + 1)),
      inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 →
        inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) v = 0) :
    q = northFaradayPoint hR.le u ∨ q = southFaradayPoint hR.le u := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) :=
    Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin (N + 1)))}
  have hqUU : (q : EuclideanSpace ℝ (Fin (N + 1))) ∈ Uᗮᗮ := by
    intro v hvU
    have hvu : inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hvU
    rw [real_inner_comm]
    exact horth v hvu
  rw [Submodule.orthogonal_orthogonal] at hqUU
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqUU
  have hnorm : ‖c • (u : EuclideanSpace ℝ (Fin (N + 1)))‖ = R := by
    rw [hc]; exact mem_sphere_zero_iff_norm.mp q.2
  rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one] at hnorm
  rcases abs_eq hR.le |>.mp hnorm with rfl | rfl
  · left; exact Subtype.ext hc.symm
  · right; exact Subtype.ext hc.symm

/-- Extrinsic equidistance characterization of the antipodal Faraday points (lines 239–246):
for `0 < R` and `ϑ ∈ (0, π)`, a point `q ∈ S_N(R)` is extrinsically equidistant from all points
of `latitudeSubsphere R u ϑ` if and only if `q = northFaradayPoint` or `q = southFaradayPoint`. -/
theorem equidistant_latitudeSubsphere_iff_dist {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    (∃ d : ℝ, ∀ p ∈ latitudeSubsphere R u ϑ,
      dist (q : EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1))) = d) ↔
      q = northFaradayPoint hR.le u ∨ q = southFaradayPoint hR.le u := by
  constructor
  · rintro ⟨d, hd⟩
    refine eq_faraday_of_inner_orthogonal_eq_zero hR fun v hvu ↦ ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    · let v₁ : EuclideanSpace ℝ (Fin (N + 1)) := ‖v‖⁻¹ • v
      have hv₁ : ‖v₁‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      have hv₁u : inner ℝ v₁ (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
        rw [inner_smul_left, conj_trivial, hvu, mul_zero]
      have hnv₁u : inner ℝ (-v₁) (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
        rw [inner_neg_left, hv₁u, neg_zero]
      let p₁ := latitudePointOfOrthogonal hR.le u hv₁ hv₁u ϑ
      let p₂ := latitudePointOfOrthogonal hR.le u (by rw [norm_neg]; exact hv₁) hnv₁u ϑ
      have hd1 := hd p₁ (latitudePointOfOrthogonal_mem_latitudeSubsphere hR.le u hv₁ hv₁u ϑ)
      have hd2 := hd p₂
        (latitudePointOfOrthogonal_mem_latitudeSubsphere hR.le u
          (by rw [norm_neg]; exact hv₁) hnv₁u ϑ)
      have hsq :
          ‖(q : EuclideanSpace ℝ (Fin (N + 1))) - (p₁ : EuclideanSpace ℝ (Fin (N + 1)))‖ ^ 2 =
          ‖(q : EuclideanSpace ℝ (Fin (N + 1))) - (p₂ : EuclideanSpace ℝ (Fin (N + 1)))‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, hd1, hd2]
      rw [norm_sub_sq_real, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p₁.2,
        mem_sphere_zero_iff_norm.mp p₂.2, latitudePointOfOrthogonal_coe,
        latitudePointOfOrthogonal_coe, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_neg_right,
        inner_smul_right] at hsq
      have hsin_pos : 0 < Real.sin ϑ := Real.sin_pos_of_mem_Ioo hϑ
      have hqv₁ : inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) v₁ = 0 := by
        have hmul : (4 * R * Real.sin ϑ) *
            inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) v₁ = 0 := by
          rw [inner_smul_right]
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
      rw [inner_smul_right] at hqv₁
      exact (mul_eq_zero.mp hqv₁).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv0))
  · rintro (rfl | rfl)
    · exact ⟨R * Real.sqrt (2 * (1 - Real.cos ϑ)),
        fun p hp ↦ dist_northFaradayPoint_of_mem_latitudeSubsphere hR.le hp⟩
    · exact ⟨R * Real.sqrt (2 * (1 + Real.cos ϑ)),
        fun p hp ↦ dist_southFaradayPoint_of_mem_latitudeSubsphere hR.le hp⟩

/-- Intrinsic equidistance characterization of the antipodal Faraday points (lines 239–246):
for `0 < R` and `ϑ ∈ (0, π)`, a point `q ∈ S_N(R)` is intrinsically equidistant from all points
of `latitudeSubsphere R u ϑ` if and only if `q = northFaradayPoint` or `q = southFaradayPoint`. -/
theorem equidistant_latitudeSubsphere_iff_sphericalDist {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    (∃ d : ℝ, ∀ p ∈ latitudeSubsphere R u ϑ, Metric.sphericalDist R q p = d) ↔
      q = northFaradayPoint hR.le u ∨ q = southFaradayPoint hR.le u := by
  constructor
  · rintro ⟨d, hd⟩
    rw [← equidistant_latitudeSubsphere_iff_dist hR hϑ]
    refine ⟨R * Real.sqrt (2 * (1 - Real.cos (d / R))), fun p hp ↦ ?_⟩
    have hang : InnerProductGeometry.angle
        (q : EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1))) = d / R := by
      rw [← hd p hp, Metric.sphericalDist_apply, mul_div_cancel_left₀ _ hR.ne']
    have hcos :
        inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1))) =
        R ^ 2 * Real.cos (d / R) := by
      have hc := InnerProductGeometry.cos_angle
        (q : EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1)))
      rw [hang, mem_sphere_zero_iff_norm.mp q.2, mem_sphere_zero_iff_norm.mp p.2] at hc
      field_simp [hR.ne'] at hc ⊢
      linarith
    have hsq : ‖(q : EuclideanSpace ℝ (Fin (N + 1))) - (p : EuclideanSpace ℝ (Fin (N + 1)))‖ ^ 2 =
        (R * Real.sqrt (2 * (1 - Real.cos (d / R)))) ^ 2 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp q.2, mem_sphere_zero_iff_norm.mp p.2,
        hcos, mul_pow, Real.sq_sqrt (by linarith [Real.cos_le_one (d / R)])]
      ring
    rw [dist_eq_norm]
    have hn1 : 0 ≤ ‖(q : EuclideanSpace ℝ (Fin (N + 1))) -
        (p : EuclideanSpace ℝ (Fin (N + 1)))‖ := norm_nonneg _
    have hn2 : 0 ≤ R * Real.sqrt (2 * (1 - Real.cos (d / R))) :=
      mul_nonneg hR.le (Real.sqrt_nonneg _)
    nlinarith
  · rintro (rfl | rfl)
    · exact ⟨R * ϑ, fun p hp ↦
        sphericalDist_northFaradayPoint_of_mem_latitudeSubsphere hR ⟨hϑ.1.le, hϑ.2.le⟩ hp⟩
    · exact ⟨R * (Real.pi - ϑ), fun p hp ↦
        sphericalDist_southFaradayPoint_of_mem_latitudeSubsphere hR ⟨hϑ.1.le, hϑ.2.le⟩ hp⟩

private lemma polarAngle_mem_Icc_and_inner {R : ℝ} (hR : 0 < R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    Metric.sphericalDist R (northFaradayPoint hR.le u) q / R ∈ Icc 0 Real.pi ∧
      inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) =
        R * Real.cos (Metric.sphericalDist R (northFaradayPoint hR.le u) q / R) :=
  ⟨⟨div_nonneg (Metric.sphericalDist_nonneg hR.le _ _) hR.le,
    (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Metric.sphericalDist_le_mul_pi hR.le _ _)⟩,
   inner_eq_radius_mul_cos_polarAngle hR u q⟩

/-- Every point `q ∈ S_N(R)` (`0 < R`, `1 ≤ N`) with polar angle `θ ∈ [0, π]` from `u` has a
nearest point `p* ∈ latitudeSubsphere R u ϑ` (`ϑ ∈ [0, π]`) at intrinsic distance
`R * |θ - ϑ|`. -/
theorem exists_nearest_on_latitudeSubsphere {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Icc 0 Real.pi) {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    ∃ p₀ ∈ latitudeSubsphere R u ϑ,
      Metric.sphericalDist R q p₀ =
        R * |Metric.sphericalDist R (northFaradayPoint hR.le u) q / R - ϑ| ∧
      ∀ p ∈ latitudeSubsphere R u ϑ,
        Metric.sphericalDist R q p₀ ≤ Metric.sphericalDist R q p := by
  set θ := Metric.sphericalDist R (northFaradayPoint hR.le u) q / R
  obtain ⟨⟨hθ_nonneg, hθ_le_pi⟩, hqu⟩ := polarAngle_mem_Icc_and_inner hR u q
  let w₀ : EuclideanSpace ℝ (Fin (N + 1)) :=
    (q : EuclideanSpace ℝ (Fin (N + 1))) - (R * Real.cos θ) • (u : EuclideanSpace ℝ (Fin (N + 1)))
  have hw₀u : inner ℝ w₀ (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
    simp only [w₀, inner_sub_left, inner_smul_left, conj_trivial, hqu,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]
    ring
  have hw₀_norm : ‖w₀‖ = R * Real.sin θ := by
    have hsq : ‖w₀‖ ^ 2 = (R * Real.sin θ) ^ 2 := by
      simp only [w₀]
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp q.2, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2, mul_one,
        inner_smul_right, hqu]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_abs (Real.cos θ)]
    have hn1 : 0 ≤ ‖w₀‖ := norm_nonneg _
    have hn2 : 0 ≤ R * Real.sin θ :=
      mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le_pi)
    nlinarith
  have hv_ex : ∃ v : EuclideanSpace ℝ (Fin (N + 1)),
      ‖v‖ = 1 ∧ inner ℝ v (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 ∧
      w₀ = (R * Real.sin θ) • v := by
    by_cases hw0 : w₀ = 0
    · obtain ⟨v, hv, hvu⟩ := exists_unit_orthogonal_of_one_le hN u
      have hsin0 : R * Real.sin θ = 0 := by rw [← hw₀_norm, hw0, norm_zero]
      exact ⟨v, hv, hvu, by rw [hw0, hsin0, zero_smul]⟩
    · refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      · rw [inner_smul_left, conj_trivial, hw₀u, mul_zero]
      · rw [← hw₀_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
  obtain ⟨v, hv, hvu, hw₀_eq⟩ := hv_ex
  have huv : inner ℝ (u : EuclideanSpace ℝ (Fin (N + 1))) v = 0 := by
    rw [real_inner_comm]; exact hvu
  have hq_eq : (q : EuclideanSpace ℝ (Fin (N + 1))) =
      (R * Real.cos θ) • (u : EuclideanSpace ℝ (Fin (N + 1))) + (R * Real.sin θ) • v := by
    have : w₀ + (R * Real.cos θ) • (u : EuclideanSpace ℝ (Fin (N + 1))) =
        (q : EuclideanSpace ℝ (Fin (N + 1))) := sub_add_cancel _ _
    rw [← this, hw₀_eq]
    exact add_comm _ _
  let p₀ := latitudePointOfOrthogonal hR.le u hv hvu ϑ
  have hcos0 : inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1)))
      (p₀ : EuclideanSpace ℝ (Fin (N + 1))) = R ^ 2 * Real.cos (θ - ϑ) := by
    rw [hq_eq, latitudePointOfOrthogonal_coe, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, hv,
      hvu, huv, Real.cos_sub]
    ring
  refine ⟨p₀, latitudePointOfOrthogonal_mem_latitudeSubsphere hR.le u hv hvu ϑ, ?_, ?_⟩
  · rw [Metric.sphericalDist_apply]
    congr 1
    apply Real.injOn_cos
    · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    · refine ⟨abs_nonneg _, ?_⟩
      rw [abs_le]
      constructor <;> linarith [hϑ.1, hϑ.2]
    · rw [InnerProductGeometry.cos_angle, mem_sphere_zero_iff_norm.mp q.2,
        mem_sphere_zero_iff_norm.mp p₀.2, hcos0, Real.cos_abs]
      field_simp [hR.ne']
  · intro p hp
    let wp : EuclideanSpace ℝ (Fin (N + 1)) :=
      (p : EuclideanSpace ℝ (Fin (N + 1))) -
        (R * Real.cos ϑ) • (u : EuclideanSpace ℝ (Fin (N + 1)))
    have hwpu : inner ℝ wp (u : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
      simp only [wp, inner_sub_left, inner_smul_left, conj_trivial, mem_latitudeSubsphere.mp hp,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]
      ring
    have huwp : inner ℝ (u : EuclideanSpace ℝ (Fin (N + 1))) wp = 0 := by
      rw [real_inner_comm]; exact hwpu
    have hwp_norm : ‖wp‖ = R * Real.sin ϑ := by
      have hsq : ‖wp‖ ^ 2 = (R * Real.sin ϑ) ^ 2 := by
        simp only [wp]
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p.2, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2,
          mul_one, inner_smul_right, mem_latitudeSubsphere.mp hp]
        have hsc := Real.sin_sq_add_cos_sq ϑ
        nlinarith [sq_abs (Real.cos ϑ)]
      have hn1 : 0 ≤ ‖wp‖ := norm_nonneg _
      have hn2 : 0 ≤ R * Real.sin ϑ :=
        mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hϑ.1 hϑ.2)
      nlinarith
    have hqp_inner : inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1)))
        (p : EuclideanSpace ℝ (Fin (N + 1))) =
        R ^ 2 * Real.cos θ * Real.cos ϑ + inner ℝ w₀ wp := by
      have hq_decomp : (q : EuclideanSpace ℝ (Fin (N + 1))) =
          (R * Real.cos θ) • (u : EuclideanSpace ℝ (Fin (N + 1))) + w₀ := by simp [w₀]
      have hp_decomp : (p : EuclideanSpace ℝ (Fin (N + 1))) =
          (R * Real.cos ϑ) • (u : EuclideanSpace ℝ (Fin (N + 1))) + wp := by simp [wp]
      rw [hq_decomp, hp_decomp, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2,
        huwp, hw₀u]
      ring
    have hcs : inner ℝ w₀ wp ≤ R ^ 2 * Real.sin θ * Real.sin ϑ := by
      calc inner ℝ w₀ wp ≤ ‖w₀‖ * ‖wp‖ := real_inner_le_norm w₀ wp
        _ = (R * Real.sin θ) * (R * Real.sin ϑ) := by rw [hw₀_norm, hwp_norm]
        _ = R ^ 2 * Real.sin θ * Real.sin ϑ := by ring
    have hcos_le : Real.cos (InnerProductGeometry.angle
        (q : EuclideanSpace ℝ (Fin (N + 1))) (p : EuclideanSpace ℝ (Fin (N + 1)))) ≤
        Real.cos (InnerProductGeometry.angle
        (q : EuclideanSpace ℝ (Fin (N + 1))) (p₀ : EuclideanSpace ℝ (Fin (N + 1)))) := by
      rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        mem_sphere_zero_iff_norm.mp q.2, mem_sphere_zero_iff_norm.mp p.2,
        mem_sphere_zero_iff_norm.mp p₀.2, hqp_inner, hcos0, Real.cos_sub]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    rw [Metric.sphericalDist_apply, Metric.sphericalDist_apply]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    by_contra! hlt
    have hgt := Real.strictAntiOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hlt
    linarith

/-- Global and local intrinsic distance maximization at `northFaradayPoint` (lines 240–243):
among all points `q ∈ S_N(R)` in the closed northern cap `R * cos ϑ ≤ ⟪q, u⟫` (in particular,
for all `q` in the open neighborhood `northernSphericalCap R u ϑ`), `northFaradayPoint`
maximizes the distance to `latitudeSubsphere R u ϑ`, strictly so whenever
`q ≠ northFaradayPoint`. -/
theorem northFaradayPoint_maximizes_sphericalDist {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Icc 0 Real.pi) {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hq : R * Real.cos ϑ ≤
      inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1)))) :
    ∃ p ∈ latitudeSubsphere R u ϑ,
      Metric.sphericalDist R q p ≤ Metric.sphericalDist R (northFaradayPoint hR.le u) p ∧
      (q ≠ northFaradayPoint hR.le u →
        Metric.sphericalDist R q p < Metric.sphericalDist R (northFaradayPoint hR.le u) p) := by
  obtain ⟨p₀, hp₀, hd_eq, _⟩ := exists_nearest_on_latitudeSubsphere hR hϑ hN u q
  set θ := Metric.sphericalDist R (northFaradayPoint hR.le u) q / R
  obtain ⟨⟨hθ_nonneg, hθ_le_pi⟩, hqu⟩ := polarAngle_mem_Icc_and_inner hR u q
  have hθ_le_ϑ : θ ≤ ϑ := by
    by_contra! hlt
    have hcos_lt := Real.strictAntiOn_cos hϑ ⟨hθ_nonneg, hθ_le_pi⟩ hlt
    rw [hqu] at hq
    nlinarith
  have habs : |θ - ϑ| = ϑ - θ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hθ_le_ϑ)]; ring
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · rw [hd_eq, habs, sphericalDist_northFaradayPoint_of_mem_latitudeSubsphere hR hϑ hp₀]
    nlinarith
  · intro hne
    have hθ_pos : 0 < θ := by
      by_contra! hle
      have hθ0 : θ = 0 := le_antisymm hle hθ_nonneg
      have hd0 : Metric.sphericalDist R (northFaradayPoint hR.le u) q = 0 := by
        simpa [θ, hR.ne'] using hθ0
      exact hne ((Metric.sphericalDist_eq_zero_iff hR _ _).mp hd0).symm
    rw [hd_eq, habs, sphericalDist_northFaradayPoint_of_mem_latitudeSubsphere hR hϑ hp₀]
    nlinarith

/-- Global and local intrinsic distance maximization at `southFaradayPoint` (lines 240–243):
among all points `q ∈ S_N(R)` in the closed southern cap `⟪q, u⟫ ≤ R * cos ϑ`,
`southFaradayPoint` maximizes the distance to `latitudeSubsphere R u ϑ`, strictly so whenever
`q ≠ southFaradayPoint`. -/
theorem southFaradayPoint_maximizes_sphericalDist {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Icc 0 Real.pi) {N : ℕ} (hN : 1 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hq : inner ℝ (q : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) ≤
      R * Real.cos ϑ) :
    ∃ p ∈ latitudeSubsphere R u ϑ,
      Metric.sphericalDist R q p ≤ Metric.sphericalDist R (southFaradayPoint hR.le u) p ∧
      (q ≠ southFaradayPoint hR.le u →
        Metric.sphericalDist R q p < Metric.sphericalDist R (southFaradayPoint hR.le u) p) := by
  obtain ⟨p₀, hp₀, hd_eq, _⟩ := exists_nearest_on_latitudeSubsphere hR hϑ hN u q
  set θ := Metric.sphericalDist R (northFaradayPoint hR.le u) q / R
  obtain ⟨⟨hθ_nonneg, hθ_le_pi⟩, hqu⟩ := polarAngle_mem_Icc_and_inner hR u q
  have hϑ_le_θ : ϑ ≤ θ := by
    by_contra! hlt
    have hcos_lt := Real.strictAntiOn_cos ⟨hθ_nonneg, hθ_le_pi⟩ hϑ hlt
    rw [hqu] at hq
    nlinarith
  have habs : |θ - ϑ| = θ - ϑ := abs_of_nonneg (sub_nonneg.mpr hϑ_le_θ)
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · rw [hd_eq, habs, sphericalDist_southFaradayPoint_of_mem_latitudeSubsphere hR hϑ hp₀]
    nlinarith
  · intro hne
    have hθ_lt_pi : θ < Real.pi := by
      by_contra! hge
      have hθpi : θ = Real.pi := le_antisymm hθ_le_pi hge
      have hang_pi : InnerProductGeometry.angle
          (R • (u : EuclideanSpace ℝ (Fin (N + 1))))
          (q : EuclideanSpace ℝ (Fin (N + 1))) = Real.pi := by
        simpa [θ, Metric.sphericalDist_apply, northFaradayPoint_coe, hR.ne'] using hθpi
      rw [InnerProductGeometry.angle_eq_pi_iff] at hang_pi
      rcases hang_pi with ⟨_, c, hc_neg, hq_smul⟩
      have hnorm : ‖c • (R • (u : EuclideanSpace ℝ (Fin (N + 1))))‖ = R := by
        rw [← hq_smul]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2,
        mul_one, Real.norm_eq_abs, abs_of_neg hc_neg] at hnorm
      have hc_eq : c = -1 := by nlinarith
      apply hne
      apply Subtype.ext
      rw [hq_smul, hc_eq, southFaradayPoint_coe, neg_one_smul, ← neg_smul]
    rw [hd_eq, habs, sphericalDist_southFaradayPoint_of_mem_latitudeSubsphere hR hϑ hp₀]
    nlinarith

end Papers.arxiv_2211_08236
