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

public import Papers.arxiv_2211_08236.FaradayPoints

/-!
# The Shell Theorem on an N-Sphere

Formalizes the spherical-cap partition, piecewise Gauss-law radial shell potential and polar-angle
shell force, and Gauss's law uniqueness theorem from Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Section "The Shell Theorem",
lines 248–263). While `ShellTheorem.lean` establishes the piecewise Gauss-law shell force/potential
and uniqueness theorem, `ShellSuperposition.lean` proves the genuine Proposition
(`new_shell_theorem`) directly from the uniform surface-average Green-function superposition
integral over $S_{N-1}$.

## Main declarations

* `northernSphericalCap`, `southernSphericalCap`, `opposingFaradayPoint`: open cap partition of
  $S_N(R) \setminus S_{N-1}$ and selection of the Faraday point opposite the test particle.
* `pointChargePolarForce`, `nsphereShellPotential`, `nsphereShellForce`: polar-angle point-charge
  force, continuous radial shell potential across $\theta = \vartheta$, and piecewise Gauss-law
  radial shell force.
* `nsphereShellForce_eq_opposing_pointCharge`,
  `nsphereShellForce_northernSphericalCap_eq_repulsiveForce`,
  `nsphereShellForce_southernSphericalCap_eq_repulsiveForce`: equivalence between the piecewise
  Gauss-law shell force `nsphereShellForce` on $S_N(R) \setminus S_{N-1}$ and a point charge $Q$ at
  `opposingFaradayPoint`.
* `tendsto_sin_pow_mul_nsphereShellForce_zero`, `tendsto_sin_pow_mul_nsphereShellForce_pi`,
  `tendsto_sin_pow_mul_nsphereShellForce_jump`, `nsphereShellForce_unique_of_gauss_law`:
  pole flux limits, Gauss's law flux jump $Q / A_{N-1}$, and Poisson uniqueness of the shell force.

## Source correspondence

* `NewtonianGravityNSphere.tex`
  (`arXiv:2211.08236v1`, lines 248–263): `northernSphericalCap`, `southernSphericalCap`,
  `opposingFaradayPoint`, `nsphereShellPotential`, `nsphereShellForce`,
  `nsphereShellForce_eq_opposing_pointCharge`, `nsphereShellForce_unique_of_gauss_law`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Spherical Cap Partition and Opposing Faraday Point -/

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
    simp only [Metric.sphericalDist_apply, northFaradayPoint_coe, mul_div_cancel_left₀ _ hR.ne']
  rw [hang, inner_smul_left, conj_trivial, real_inner_comm, norm_smul,
    Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2, mul_one,
    mem_sphere_zero_iff_norm.mp q.2] at hc
  field_simp [hR.ne'] at hc ⊢; linarith

/-- Open northern spherical cap `{p ∈ S_N(R) | R * cos ϑ < ⟪p, u⟫}` bounded by
`latitudeSubsphere R u ϑ`. -/
def northernSphericalCap (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :=
  ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
    R * Real.cos ϑ <
      inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1)))} :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R))

/-- Definitional unfolding of `northernSphericalCap`. -/
theorem northernSphericalCap_def (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    northernSphericalCap R u ϑ = ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
      R * Real.cos ϑ <
        inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1)))} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)) := rfl

@[simp, grind =]
theorem mem_northernSphericalCap_iff {R ϑ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R} :
    p ∈ northernSphericalCap R u ϑ ↔
      R * Real.cos ϑ <
        inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) :=
  Iff.rfl

/-- Open southern spherical cap `{p ∈ S_N(R) | ⟪p, u⟫ < R * cos ϑ}` bounded by
`latitudeSubsphere R u ϑ`. -/
def southernSphericalCap (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :=
  ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
    inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) <
      R * Real.cos ϑ} :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R))

/-- Definitional unfolding of `southernSphericalCap`. -/
theorem southernSphericalCap_def (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    southernSphericalCap R u ϑ = ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R |
      inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) <
        R * Real.cos ϑ} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)) := rfl

@[simp, grind =]
theorem mem_southernSphericalCap_iff {R ϑ : ℝ} {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R} :
    p ∈ southernSphericalCap R u ϑ ↔
      inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) <
        R * Real.cos ϑ := Iff.rfl

/-- For `0 < R` and `ϑ ∈ (0, π)`, `northFaradayPoint` lies in `northernSphericalCap R u ϑ`. -/
theorem northFaradayPoint_mem_northernSphericalCap {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    northFaradayPoint hR.le u ∈ northernSphericalCap R u ϑ := by
  rw [mem_northernSphericalCap_iff, northFaradayPoint_coe, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one]
  have hcos : Real.cos ϑ < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hϑ.1.le, hϑ.2.le⟩ hϑ.1
  nlinarith

/-- For `0 < R` and `ϑ ∈ (0, π)`, `southFaradayPoint` lies in `southernSphericalCap R u ϑ`. -/
theorem southFaradayPoint_mem_southernSphericalCap {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    southFaradayPoint hR.le u ∈ southernSphericalCap R u ϑ := by
  rw [mem_southernSphericalCap_iff, southFaradayPoint_coe, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one]
  have hcos : -1 < Real.cos ϑ := by
    simpa using Real.strictAntiOn_cos ⟨hϑ.1.le, hϑ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hϑ.2
  nlinarith

/-- The northern and southern spherical caps are disjoint. -/
theorem northernSphericalCap_disjoint_southernSphericalCap (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    Disjoint (northernSphericalCap R u ϑ) (southernSphericalCap R u ϑ) := by
  rw [Set.disjoint_left]; intro p hpN hpS
  rw [mem_northernSphericalCap_iff] at hpN; rw [mem_southernSphericalCap_iff] at hpS
  linarith

/-- `latitudeSubsphere R u ϑ` partitions `S_N(R) \ latitudeSubsphere R u ϑ` into the union of
`northernSphericalCap R u ϑ` and `southernSphericalCap R u ϑ` (lines 258–260). -/
theorem northernSphericalCap_union_southernSphericalCap (R : ℝ) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ) :
    northernSphericalCap R u ϑ ∪ southernSphericalCap R u ϑ = (latitudeSubsphere R u ϑ)ᶜ := by
  ext p
  simp only [mem_union, mem_northernSphericalCap_iff, mem_southernSphericalCap_iff, mem_compl_iff,
    mem_latitudeSubsphere]
  exact ⟨fun h heq ↦ by rcases h with h1 | h2 <;> linarith, fun hne ↦ ne_iff_gt_or_lt.mp hne⟩

private lemma polarAngle_mem_Icc {R : ℝ} (hR : 0 < R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    Metric.sphericalDist R (northFaradayPoint hR.le u) p / R ∈ Icc 0 Real.pi :=
  ⟨div_nonneg (Metric.sphericalDist_nonneg hR.le _ _) hR.le,
   (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Metric.sphericalDist_le_mul_pi hR.le _ _)⟩

/-- On `northernSphericalCap R u ϑ` (`0 < R`, `ϑ ∈ (0, π)`), the polar angle
`sphericalDist R (northFaradayPoint) p / R` satisfies `θ < ϑ`. -/
theorem sphericalDist_northFaradayPoint_lt_of_mem_northernSphericalCap {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ northernSphericalCap R u ϑ) :
    Metric.sphericalDist R (northFaradayPoint hR.le u) p / R < ϑ := by
  have hgt := mem_northernSphericalCap_iff.mp hp
  rw [inner_eq_radius_mul_cos_polarAngle hR u p] at hgt
  by_contra! hle
  have hcos_le :=
    Real.strictAntiOn_cos.antitoneOn ⟨hϑ.1.le, hϑ.2.le⟩ (polarAngle_mem_Icc hR u p) hle
  nlinarith

/-- On `southernSphericalCap R u ϑ` (`0 < R`, `ϑ ∈ (0, π)`), the polar angle
`sphericalDist R (northFaradayPoint) p / R` satisfies `ϑ < θ`. -/
theorem sphericalDist_northFaradayPoint_gt_of_mem_southernSphericalCap {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ southernSphericalCap R u ϑ) :
    ϑ < Metric.sphericalDist R (northFaradayPoint hR.le u) p / R := by
  have hlt := mem_southernSphericalCap_iff.mp hp
  rw [inner_eq_radius_mul_cos_polarAngle hR u p] at hlt
  by_contra! hle
  have hcos_le :=
    Real.strictAntiOn_cos.antitoneOn (polarAngle_mem_Icc hR u p) ⟨hϑ.1.le, hϑ.2.le⟩ hle
  nlinarith

/-- The opposing Faraday point on `S_N(R)` (`0 ≤ R`) for a test particle `p`: selects
`southFaradayPoint` when `p` lies in the northern cap and `northFaradayPoint` otherwise
(lines 255–263). -/
def opposingFaradayPoint {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
  if R * Real.cos ϑ <
      inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) then
    southFaradayPoint hR u
  else northFaradayPoint hR u

/-- Definitional unfolding of `opposingFaradayPoint`. -/
theorem opposingFaradayPoint_def {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (ϑ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    opposingFaradayPoint hR u ϑ p = if R * Real.cos ϑ <
        inner ℝ (p : EuclideanSpace ℝ (Fin (N + 1))) (u : EuclideanSpace ℝ (Fin (N + 1))) then
      southFaradayPoint hR u else northFaradayPoint hR u := rfl

/-- When `p ∈ northernSphericalCap R u ϑ`, `opposingFaradayPoint` is `southFaradayPoint`. -/
theorem opposingFaradayPoint_of_mem_northernSphericalCap {R ϑ : ℝ} (hR : 0 ≤ R) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ northernSphericalCap R u ϑ) :
    opposingFaradayPoint hR u ϑ p = southFaradayPoint hR u := by
  rw [opposingFaradayPoint_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd (mem_northernSphericalCap_iff.mp hp) hn

/-- When `p ∈ southernSphericalCap R u ϑ`, `opposingFaradayPoint` is `northFaradayPoint`. -/
theorem opposingFaradayPoint_of_mem_southernSphericalCap {R ϑ : ℝ} (hR : 0 ≤ R) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ southernSphericalCap R u ϑ) :
    opposingFaradayPoint hR u ϑ p = northFaradayPoint hR u := by
  rw [opposingFaradayPoint_def]
  exact ite_eq_right_iff.mpr fun hlt ↦
    absurd (mem_southernSphericalCap_iff.mp hp) (not_lt.mpr hlt.le)

/-- For `p ∈ northernSphericalCap R u ϑ` (`0 < R`, `ϑ ∈ (0, π)`), `opposingFaradayPoint` lies
in the opposite region `southernSphericalCap R u ϑ`. -/
theorem opposingFaradayPoint_mem_southernSphericalCap_of_mem_northern {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ northernSphericalCap R u ϑ) :
    opposingFaradayPoint hR.le u ϑ p ∈ southernSphericalCap R u ϑ := by
  rw [opposingFaradayPoint_of_mem_northernSphericalCap hR.le hp]
  exact southFaradayPoint_mem_southernSphericalCap hR hϑ u

/-- For `p ∈ southernSphericalCap R u ϑ` (`0 < R`, `ϑ ∈ (0, π)`), `opposingFaradayPoint` lies
in the opposite region `northernSphericalCap R u ϑ`. -/
theorem opposingFaradayPoint_mem_northernSphericalCap_of_mem_southern {R ϑ : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ southernSphericalCap R u ϑ) :
    opposingFaradayPoint hR.le u ϑ p ∈ northernSphericalCap R u ϑ := by
  rw [opposingFaradayPoint_of_mem_southernSphericalCap hR.le hp]
  exact northFaradayPoint_mem_northernSphericalCap hR hϑ u

/-! ### Shell Potential, New Shell Theorem, and Gauss's Law Uniqueness -/

/-- Polar-angle repulsive force exerted at polar angle `θ` by a point charge `Q` located at
polar angle `θ₀ ∈ {0, π}` on `S_N`: `+Q * F(θ, N)` when `θ₀ = 0`, and `-Q * F(π - θ, N)`
when `θ₀ = π`. -/
def pointChargePolarForce (θ θ₀ Q : ℝ) (N : ℕ) : ℝ :=
  if θ₀ = 0 then Q * nsphereRepulsiveForce θ N
  else if θ₀ = Real.pi then -Q * nsphereRepulsiveForce (Real.pi - θ) N
  else 0

/-- Definitional unfolding of `pointChargePolarForce`. -/
theorem pointChargePolarForce_def (θ θ₀ Q : ℝ) (N : ℕ) :
    pointChargePolarForce θ θ₀ Q N = if θ₀ = 0 then Q * nsphereRepulsiveForce θ N
      else if θ₀ = Real.pi then -Q * nsphereRepulsiveForce (Real.pi - θ) N else 0 := rfl

@[simp, grind =]
theorem pointChargePolarForce_zero (θ Q : ℝ) (N : ℕ) :
    pointChargePolarForce θ 0 Q N = Q * nsphereRepulsiveForce θ N := by
  simp [pointChargePolarForce_def]

@[simp, grind =]
theorem pointChargePolarForce_pi (θ Q : ℝ) (N : ℕ) :
    pointChargePolarForce θ Real.pi Q N = -Q * nsphereRepulsiveForce (Real.pi - θ) N := by
  rw [pointChargePolarForce_def, ite_eq_right_iff.mpr (fun h ↦ absurd h Real.pi_ne_zero),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Continuous radial potential `G_shell(θ, ϑ, Q, N)` of a uniformly charged `S_{N-1}`
subsphere at latitude `ϑ` with total charge `Q`. -/
def nsphereShellPotential (θ ϑ Q : ℝ) (N : ℕ) : ℝ :=
  if θ < ϑ then
    Q * (nsphereGreenRadial (Real.pi - θ) N - nsphereGreenRadial (Real.pi - ϑ) N +
      nsphereGreenRadial ϑ N)
  else Q * nsphereGreenRadial θ N

/-- Definitional unfolding of `nsphereShellPotential`. -/
theorem nsphereShellPotential_def (θ ϑ Q : ℝ) (N : ℕ) :
    nsphereShellPotential θ ϑ Q N = if θ < ϑ then
        Q * (nsphereGreenRadial (Real.pi - θ) N - nsphereGreenRadial (Real.pi - ϑ) N +
          nsphereGreenRadial ϑ N)
      else Q * nsphereGreenRadial θ N := rfl

/-- Evaluation of `nsphereShellPotential` in the northern cap `θ < ϑ`. -/
theorem nsphereShellPotential_of_lt {θ ϑ : ℝ} (h : θ < ϑ) (Q : ℝ) (N : ℕ) :
    nsphereShellPotential θ ϑ Q N =
      Q * (nsphereGreenRadial (Real.pi - θ) N - nsphereGreenRadial (Real.pi - ϑ) N +
        nsphereGreenRadial ϑ N) := by
  rw [nsphereShellPotential_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Evaluation of `nsphereShellPotential` on and south of the shell `ϑ ≤ θ`. -/
theorem nsphereShellPotential_of_ge {θ ϑ : ℝ} (h : ϑ ≤ θ) (Q : ℝ) (N : ℕ) :
    nsphereShellPotential θ ϑ Q N = Q * nsphereGreenRadial θ N := by
  rw [nsphereShellPotential_def]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd h (not_le.mpr hlt)

/-- The shell `θ = ϑ` is an equipotential surface with potential `Q * G_radial(ϑ, N)`. -/
@[simp, grind =]
theorem nsphereShellPotential_self (ϑ Q : ℝ) (N : ℕ) :
    nsphereShellPotential ϑ ϑ Q N = Q * nsphereGreenRadial ϑ N :=
  nsphereShellPotential_of_ge le_rfl Q N

private lemma continuousOn_nsphereGreenRadial (N : ℕ) :
    ContinuousOn (fun t ↦ nsphereGreenRadial t N) (Ioo 0 Real.pi) :=
  fun _ ht ↦ (hasDerivAt_nsphereGreenRadial ht N).continuousAt.continuousWithinAt

/-- `nsphereShellPotential · ϑ Q N` is continuous across the charged shell on `(0, π)`. -/
theorem continuousOn_nsphereShellPotential {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ) (N : ℕ) :
    ContinuousOn (fun θ ↦ nsphereShellPotential θ ϑ Q N) (Ioo 0 Real.pi) := by
  let f₁ : ℝ → ℝ := fun θ ↦
    Q * (nsphereGreenRadial (Real.pi - θ) N - nsphereGreenRadial (Real.pi - ϑ) N +
      nsphereGreenRadial ϑ N)
  let f₂ : ℝ → ℝ := fun θ ↦ Q * nsphereGreenRadial θ N
  have hf₁ : ContinuousOn f₁ (Ioo 0 Real.pi) :=
    continuousOn_const.mul ((ContinuousOn.sub ((continuousOn_nsphereGreenRadial N).comp
      (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by dsimp; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩) continuousOn_const).add
      continuousOn_const)
  have hf₂ : ContinuousOn f₂ (Ioo 0 Real.pi) :=
    continuousOn_const.mul (continuousOn_nsphereGreenRadial N)
  intro θ hθ
  have hc₁ : ContinuousAt f₁ θ := hf₁.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
  have hc₂ : ContinuousAt f₂ θ := hf₂.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
  rcases lt_trichotomy θ ϑ with hlt | rfl | hgt
  · have hev : (fun t ↦ nsphereShellPotential t ϑ Q N) =ᶠ[𝓝 θ] f₁ := by
      filter_upwards [Iio_mem_nhds hlt] with t ht using nsphereShellPotential_of_lt ht Q N
    exact (hc₁.congr hev.symm).continuousWithinAt
  · have hval : nsphereShellPotential θ θ Q N = f₂ θ := nsphereShellPotential_self θ Q N
    have h1 : ContinuousWithinAt (fun t ↦ nsphereShellPotential t θ Q N) (Iic θ) θ := by
      change Tendsto (fun t ↦ nsphereShellPotential t θ Q N) (𝓝[≤] θ)
        (𝓝 (nsphereShellPotential θ θ Q N))
      rw [hval]
      have h_eq : f₁ θ = f₂ θ := by simp [f₁, f₂]
      have hf₁_lim : Tendsto f₁ (𝓝[≤] θ) (𝓝 (f₂ θ)) := by
        simpa [h_eq] using hc₁.tendsto.mono_left nhdsWithin_le_nhds
      exact (Tendsto.if' hf₁_lim (hc₂.tendsto.mono_left nhdsWithin_le_nhds)).congr'
        (Filter.Eventually.of_forall fun t ↦ (nsphereShellPotential_def t θ Q N).symm)
    have h2 : ContinuousWithinAt (fun t ↦ nsphereShellPotential t θ Q N) (Ici θ) θ := by
      change Tendsto (fun t ↦ nsphereShellPotential t θ Q N) (𝓝[≥] θ)
        (𝓝 (nsphereShellPotential θ θ Q N))
      rw [hval]
      have hev : (fun t ↦ nsphereShellPotential t θ Q N) =ᶠ[𝓝[≥] θ] f₂ := by
        filter_upwards [self_mem_nhdsWithin] with t ht using nsphereShellPotential_of_ge ht Q N
      exact (hc₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have hunion : ContinuousWithinAt (fun t ↦ nsphereShellPotential t θ Q N) univ θ :=
      Iic_union_Ici (a := θ) ▸ h1.union h2
    exact ContinuousAt.continuousWithinAt <| by
      change Tendsto _ (𝓝 θ) _; rw [← nhdsWithin_univ θ]; exact hunion
  · have hev : (fun t ↦ nsphereShellPotential t ϑ Q N) =ᶠ[𝓝 θ] f₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht using nsphereShellPotential_of_ge ht.le Q N
    exact (hc₂.congr hev.symm).continuousWithinAt

/-- Radial polar force `F_shell(θ, ϑ, Q, N)` exerted by a uniformly charged `S_{N-1}`
subsphere at latitude `ϑ` with total charge `Q`: equals `pointChargePolarForce θ π Q N` for
`θ < ϑ` and `pointChargePolarForce θ 0 Q N` for `θ > ϑ`. -/
def nsphereShellForce (θ ϑ Q : ℝ) (N : ℕ) : ℝ :=
  if θ < ϑ then pointChargePolarForce θ Real.pi Q N
  else if ϑ < θ then pointChargePolarForce θ 0 Q N
  else 0

/-- Definitional unfolding of `nsphereShellForce`. -/
theorem nsphereShellForce_def (θ ϑ Q : ℝ) (N : ℕ) :
    nsphereShellForce θ ϑ Q N = if θ < ϑ then pointChargePolarForce θ Real.pi Q N
      else if ϑ < θ then pointChargePolarForce θ 0 Q N else 0 := rfl

/-- In the northern cap `θ < ϑ`, `nsphereShellForce` equals `pointChargePolarForce θ π Q N`. -/
theorem nsphereShellForce_of_lt {θ ϑ : ℝ} (h : θ < ϑ) (Q : ℝ) (N : ℕ) :
    nsphereShellForce θ ϑ Q N = pointChargePolarForce θ Real.pi Q N :=
  by rw [nsphereShellForce_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- In the southern cap `ϑ < θ`, `nsphereShellForce` equals `pointChargePolarForce θ 0 Q N`. -/
theorem nsphereShellForce_of_gt {θ ϑ : ℝ} (h : ϑ < θ) (Q : ℝ) (N : ℕ) :
    nsphereShellForce θ ϑ Q N = pointChargePolarForce θ 0 Q N := by
  rw [nsphereShellForce_def, ite_eq_right_iff.mpr (fun hlt ↦ absurd h (not_lt.mpr hlt.le)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
/-- On the shell itself (`θ = ϑ`), `nsphereShellForce` is zero (lines 236–237). -/
@[simp, grind =]
theorem nsphereShellForce_self (ϑ Q : ℝ) (N : ℕ) : nsphereShellForce ϑ ϑ Q N = 0 :=
  by simp [nsphereShellForce_def]

/-- In `(0, ϑ)` (`ϑ ≤ π`), `nsphereShellForce` is the derivative of `nsphereShellPotential`. -/
theorem hasDerivAt_nsphereShellPotential_of_lt {θ ϑ : ℝ} (hθ : θ ∈ Ioo 0 ϑ)
    (hϑ : ϑ ≤ Real.pi) (Q : ℝ) (N : ℕ) :
    HasDerivAt (fun t ↦ nsphereShellPotential t ϑ Q N) (nsphereShellForce θ ϑ Q N) θ := by
  have hG : HasDerivAt (fun t ↦ nsphereGreenRadial (Real.pi - t) N)
      (nsphereRepulsiveForce (Real.pi - θ) N * (-1)) θ :=
    (hasDerivAt_nsphereGreenRadial ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ N).comp θ
      ((hasDerivAt_id θ).const_sub Real.pi)
  have hpot : HasDerivAt
      (fun t ↦ Q * (nsphereGreenRadial (Real.pi - t) N - nsphereGreenRadial (Real.pi - ϑ) N +
        nsphereGreenRadial ϑ N)) (nsphereShellForce θ ϑ Q N) θ := by
    convert ((hG.sub_const (nsphereGreenRadial (Real.pi - ϑ) N)).add_const
      (nsphereGreenRadial ϑ N)).const_mul Q using 1
    rw [nsphereShellForce_of_lt hθ.2, pointChargePolarForce_pi]; ring
  refine hpot.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hθ.2] with t ht using nsphereShellPotential_of_lt ht Q N

/-- In `(ϑ, π)` (`0 ≤ ϑ`), `nsphereShellForce` is the derivative of `nsphereShellPotential`. -/
theorem hasDerivAt_nsphereShellPotential_of_gt {θ ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hθ : θ ∈ Ioo ϑ Real.pi) (Q : ℝ) (N : ℕ) :
    HasDerivAt (fun t ↦ nsphereShellPotential t ϑ Q N) (nsphereShellForce θ ϑ Q N) θ := by
  have hpot : HasDerivAt (fun t ↦ Q * nsphereGreenRadial t N) (nsphereShellForce θ ϑ Q N) θ := by
    convert (hasDerivAt_nsphereGreenRadial ⟨by linarith [hθ.1], hθ.2⟩ N).const_mul Q using 1
    rw [nsphereShellForce_of_gt hθ.1, pointChargePolarForce_zero]
  refine hpot.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hθ.1] with t ht using nsphereShellPotential_of_ge ht.le Q N

private lemma integral_sin_pow_zero_pi {N : ℕ} (hN : 1 ≤ N) :
    (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      Metric.unitSphereArea (N + 1) / Metric.unitSphereArea N := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsym : (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) =
      ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) Real.pi (a := 0) (b := Real.pi / 2)
    simpa [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] using h
  rw [hsplit, hsym, ← two_mul, ← sinPowIntegral_def, sinPowIntegral_pi_eq hN]
  field_simp [(Metric.unitSphereArea_pos hN).ne']

/-- Integral representation of `nsphereRepulsiveForce` for `θ ∈ (0, π)` and `1 ≤ N`:
`F(θ, N) = (1 / (A_N sin^{N-1} θ)) ∫_θ^π sin^{N-1} φ dφ`. -/
theorem nsphereRepulsiveForce_eq_integral {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 1 ≤ N) :
    nsphereRepulsiveForce θ N =
      ((Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))⁻¹) *
        ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) := by
  have hflux := nsphereFlux_eq_sub_integral hθ 1 hN
  simp only [nsphereFlux_def, one_pow, mul_one, one_mul] at hflux
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 θ) (hcont.intervalIntegrable θ Real.pi)).symm
  have hAn_ne : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  have hAN_ne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have h1 : (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
      (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) = 1 := by
    rw [integral_sin_pow_zero_pi hN]; field_simp [hAn_ne, hAN_ne]
  rw [hsplit, mul_add] at h1
  field_simp [pow_ne_zero (N - 1) (Real.sin_pos_of_mem_Ioo hθ).ne', hAn_ne, hAN_ne] at hflux h1 ⊢
  ring_nf at hflux h1 ⊢
  exact mul_left_cancel₀ hAn_ne (by linarith :
    Metric.unitSphereArea N * (nsphereRepulsiveForce θ N * (Real.sin θ) ^ (N - 1) *
      Metric.unitSphereArea (1 + N)) =
    Metric.unitSphereArea N * ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1))

/-- Integral formula for `nsphereShellForce` in the northern cap `θ < ϑ`:
`F_shell(θ, ϑ, Q, N) = -(Q / (A_N sin^{N-1} θ)) ∫_0^θ sin^{N-1} φ dφ`. -/
theorem nsphereShellForce_eq_integral_of_lt {θ ϑ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hlt : θ < ϑ) (Q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    nsphereShellForce θ ϑ Q N =
      -(Q / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
        ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1) := by
  have hpiθ : Real.pi - θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [nsphereShellForce_of_lt hlt, pointChargePolarForce_pi,
    nsphereRepulsiveForce_eq_integral hpiθ hN, Real.sin_pi_sub]
  have hrefl := intervalIntegral.integral_comp_sub_left
    (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) Real.pi (a := 0) (b := θ)
  simp only [sub_zero, Real.sin_pi_sub] at hrefl
  rw [hrefl]; ring

/-- Integral formula for `nsphereShellForce` in the southern cap `ϑ < θ`:
`F_shell(θ, ϑ, Q, N) = (Q / (A_N sin^{N-1} θ)) ∫_θ^π sin^{N-1} φ dφ`. -/
theorem nsphereShellForce_eq_integral_of_gt {θ ϑ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hgt : ϑ < θ) (Q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    nsphereShellForce θ ϑ Q N =
      (Q / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
        ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) := by
  rw [nsphereShellForce_of_gt hgt, pointChargePolarForce_zero,
    nsphereRepulsiveForce_eq_integral hθ hN]
  ring

/-- Equivalence between the piecewise Gauss-law shell force `nsphereShellForce` on
`p ∈ S_N(R) \ latitudeSubsphere R u ϑ` and the radial force exerted by a point charge `Q`
relocated to `opposingFaradayPoint R u ϑ p` (see `ShellSuperposition.new_shell_theorem` for
the Proposition derived directly from the uniform surface-average Green-function superposition
integral over `S_{N-1}`). -/
theorem nsphereShellForce_eq_opposing_pointCharge {R ϑ Q : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∉ latitudeSubsphere R u ϑ) :
    nsphereShellForce (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R) ϑ Q N =
      pointChargePolarForce
        (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R)
        (Metric.sphericalDist R (northFaradayPoint hR.le u)
          (opposingFaradayPoint hR.le u ϑ p) / R) Q N := by
  have hp_mem : p ∈ northernSphericalCap R u ϑ ∪ southernSphericalCap R u ϑ := by
    rw [northernSphericalCap_union_southernSphericalCap]; exact hp
  rcases hp_mem with hpN | hpS
  · have hlt := sphericalDist_northFaradayPoint_lt_of_mem_northernSphericalCap hR hϑ hpN
    rw [nsphereShellForce_of_lt hlt, opposingFaradayPoint_of_mem_northernSphericalCap hR.le hpN,
      sphericalDist_northFaradayPoint_southFaradayPoint hR u, mul_div_cancel_left₀ _ hR.ne']
  · have hgt := sphericalDist_northFaradayPoint_gt_of_mem_southernSphericalCap hR hϑ hpS
    rw [nsphereShellForce_of_gt hgt, opposingFaradayPoint_of_mem_southernSphericalCap hR.le hpS,
      Metric.sphericalDist_self hR.le, zero_div]

/-- In `northernSphericalCap R u ϑ`, the shell force equals `-Q * F(dist_{S_N}(p, p_opp)/R, N)`
where `p_opp = opposingFaradayPoint R u ϑ p` is the south Faraday point. -/
theorem nsphereShellForce_northernSphericalCap_eq_repulsiveForce {R ϑ Q : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ northernSphericalCap R u ϑ) :
    nsphereShellForce (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R) ϑ Q N =
      -Q * nsphereRepulsiveForce
        (Metric.sphericalDist R p (opposingFaradayPoint hR.le u ϑ p) / R) N := by
  have hlt := sphericalDist_northFaradayPoint_lt_of_mem_northernSphericalCap hR hϑ hp
  rw [nsphereShellForce_of_lt hlt, pointChargePolarForce_pi,
    opposingFaradayPoint_of_mem_northernSphericalCap hR.le hp]
  congr 2
  have hsum : Metric.sphericalDist R (northFaradayPoint hR.le u) p +
      Metric.sphericalDist R p (southFaradayPoint hR.le u) = R * Real.pi := by
    let x := (u : EuclideanSpace ℝ (Fin (N + 1)))
    let y := (p : EuclideanSpace ℝ (Fin (N + 1)))
    have hcos_eq : Real.cos (InnerProductGeometry.angle ((-R) • x) y) =
        Real.cos (Real.pi - InnerProductGeometry.angle (R • x) y) := by
      rw [InnerProductGeometry.cos_angle, Real.cos_pi_sub, InnerProductGeometry.cos_angle,
        neg_smul, norm_neg, inner_neg_left, neg_div]
    have hang2 := Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by linarith [InnerProductGeometry.angle_le_pi (R • x) y],
       by linarith [InnerProductGeometry.angle_nonneg (R • x) y]⟩ hcos_eq
    rw [Metric.sphericalDist_apply, Metric.sphericalDist_comm R p _, Metric.sphericalDist_apply,
      northFaradayPoint_coe, southFaradayPoint_coe]
    change R * InnerProductGeometry.angle (R • x) y +
      R * InnerProductGeometry.angle ((-R) • x) y = R * Real.pi
    nlinarith
  field_simp [hR.ne']; linarith

/-- In `southernSphericalCap R u ϑ`, the shell force equals `Q * F(dist_{S_N}(p, p_opp)/R, N)`
where `p_opp = opposingFaradayPoint R u ϑ p` is the north Faraday point. -/
theorem nsphereShellForce_southernSphericalCap_eq_repulsiveForce {R ϑ Q : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∈ southernSphericalCap R u ϑ) :
    nsphereShellForce (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R) ϑ Q N =
      Q * nsphereRepulsiveForce
        (Metric.sphericalDist R p (opposingFaradayPoint hR.le u ϑ p) / R) N := by
  have hgt := sphericalDist_northFaradayPoint_gt_of_mem_southernSphericalCap hR hϑ hp
  rw [nsphereShellForce_of_gt hgt, pointChargePolarForce_zero,
    opposingFaradayPoint_of_mem_southernSphericalCap hR.le hp, Metric.sphericalDist_comm]

private def shellWeightedForceNorth (Q : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  -(Q / Metric.unitSphereArea (N + 1)) * ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)

private def shellWeightedForceSouth (Q : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  (Q / Metric.unitSphereArea (N + 1)) * ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1)

private lemma continuous_shellWeightedForceNorth (Q : ℝ) (N : ℕ) :
    Continuous (shellWeightedForceNorth Q N) :=
  continuous_const.mul <| continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_sin.pow (N - 1)).intervalIntegrable 0 t)
      (Real.continuous_sin.pow (N - 1)).aestronglyMeasurable.stronglyMeasurableAtFilter
      (Real.continuous_sin.pow (N - 1)).continuousAt).continuousAt

private lemma continuous_shellWeightedForceSouth (Q : ℝ) (N : ℕ) :
    Continuous (shellWeightedForceSouth Q N) :=
  continuous_const.mul <| continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_left
      ((Real.continuous_sin.pow (N - 1)).intervalIntegrable t Real.pi)
      (Real.continuous_sin.pow (N - 1)).aestronglyMeasurable.stronglyMeasurableAtFilter
      (Real.continuous_sin.pow (N - 1)).continuousAt).continuousAt

private lemma weighted_eq_north {θ ϑ Q : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hlt : θ < ϑ) {N : ℕ}
    (hN : 1 ≤ N) :
    (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N = shellWeightedForceNorth Q N θ := by
  rw [nsphereShellForce_eq_integral_of_lt hθ hlt Q hN, shellWeightedForceNorth]
  field_simp [pow_ne_zero (N - 1) (Real.sin_pos_of_mem_Ioo hθ).ne']

private lemma weighted_eq_south {θ ϑ Q : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hgt : ϑ < θ) {N : ℕ}
    (hN : 1 ≤ N) :
    (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N = shellWeightedForceSouth Q N θ := by
  rw [nsphereShellForce_eq_integral_of_gt hθ hgt Q hN, shellWeightedForceSouth]
  field_simp [pow_ne_zero (N - 1) (Real.sin_pos_of_mem_Ioo hθ).ne']

private lemma tendsto_sin_pow_mul_nsphereShellForce_nhdsLT {θ₀ ϑ : ℝ} (hθ₀ : θ₀ ∈ Ioc 0 Real.pi)
    (hθ₀_le : θ₀ ≤ ϑ) (hϑ_lt : ϑ < Real.pi) (Q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N) (𝓝[<] θ₀)
      (𝓝 (shellWeightedForceNorth Q N θ₀)) := by
  refine (((continuous_shellWeightedForceNorth Q N).tendsto θ₀).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hθ₀.1] with θ hθ
  exact (weighted_eq_north ⟨hθ.1, lt_trans (lt_of_lt_of_le hθ.2 hθ₀_le) hϑ_lt⟩
    (lt_of_lt_of_le hθ.2 hθ₀_le) hN).symm

private lemma tendsto_sin_pow_mul_nsphereShellForce_nhdsGT {θ₀ ϑ : ℝ} (hθ₀ : θ₀ ∈ Ico 0 Real.pi)
    (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ θ₀) (Q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N) (𝓝[>] θ₀)
      (𝓝 (shellWeightedForceSouth Q N θ₀)) := by
  refine (((continuous_shellWeightedForceSouth Q N).tendsto θ₀).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hθ₀.2] with θ hθ
  exact (weighted_eq_south ⟨lt_trans hϑ_pos (lt_of_le_of_lt hϑ_le hθ.1), hθ.2⟩
    (lt_of_le_of_lt hϑ_le hθ.1) hN).symm

/-- Vanishing of the weighted force `(sin θ)^{N-1} F_shell(θ, ϑ, Q, N)` as `θ → 0⁺`. -/
theorem tendsto_sin_pow_mul_nsphereShellForce_zero {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (shellWeightedForceNorth Q N) (𝓝[>] 0)
      (𝓝 (shellWeightedForceNorth Q N 0)) :=
    ((continuous_shellWeightedForceNorth Q N).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (by simpa [shellWeightedForceNorth] using ht : Tendsto (shellWeightedForceNorth Q N)
    (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hϑ.1] with θ hθ
  exact (weighted_eq_north ⟨hθ.1, lt_trans hθ.2 hϑ.2⟩ hθ.2 hN).symm

/-- Vanishing of the weighted force `(sin θ)^{N-1} F_shell(θ, ϑ, Q, N)` as `θ → π⁻`. -/
theorem tendsto_sin_pow_mul_nsphereShellForce_pi {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N)
      (𝓝[<] Real.pi) (𝓝 0) := by
  have ht : Tendsto (shellWeightedForceSouth Q N) (𝓝[<] Real.pi)
      (𝓝 (shellWeightedForceSouth Q N Real.pi)) :=
    ((continuous_shellWeightedForceSouth Q N).tendsto Real.pi).mono_left nhdsWithin_le_nhds
  refine (by simpa [shellWeightedForceSouth] using ht : Tendsto (shellWeightedForceSouth Q N)
    (𝓝[<] Real.pi) (𝓝 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hϑ.2] with θ hθ
  exact (weighted_eq_south ⟨lt_trans hϑ.1 hθ.1, hθ.2⟩ hθ.1 hN).symm

/-- Gauss's law flux jump across the charged shell `θ = ϑ`:
`lim_{θ → ϑ⁺} sin^{N-1} θ F_shell(θ) - lim_{θ → ϑ⁻} sin^{N-1} θ F_shell(θ) = Q / A_{N-1}`. -/
theorem tendsto_sin_pow_mul_nsphereShellForce_jump {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ L_plus L_minus : ℝ,
      Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N)
        (𝓝[>] ϑ) (𝓝 L_plus) ∧
      Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * nsphereShellForce θ ϑ Q N)
        (𝓝[<] ϑ) (𝓝 L_minus) ∧
      L_plus - L_minus = Q / Metric.unitSphereArea N := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  refine ⟨shellWeightedForceSouth Q N ϑ, shellWeightedForceNorth Q N ϑ,
    tendsto_sin_pow_mul_nsphereShellForce_nhdsGT ⟨hϑ.1.le, hϑ.2⟩ hϑ.1 le_rfl Q hN,
    tendsto_sin_pow_mul_nsphereShellForce_nhdsLT ⟨hϑ.1, hϑ.2.le⟩ le_rfl hϑ.2 Q hN, ?_⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 ϑ) (hcont.intervalIntegrable ϑ Real.pi)).symm
  have hAN_ne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hAn_ne : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  have hcalc : shellWeightedForceSouth Q N ϑ - shellWeightedForceNorth Q N ϑ =
      (Q / Metric.unitSphereArea (N + 1)) * ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1) := by
    simp only [shellWeightedForceSouth, shellWeightedForceNorth]; rw [hsplit]; ring
  rw [hcalc, integral_sin_pow_zero_pi hN]; field_simp [hAN_ne, hAn_ne]

private lemma eq_zero_of_hasDerivAt_zero_Ioo {a b θ : ℝ} (hθ : θ ∈ Ioo a b) {g : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t)
    {l : Filter ℝ} [NeBot l] (hl : ∀ᶠ t in l, t ∈ Ioo a b) (hlim : Tendsto g l (𝓝 0)) :
    g θ = 0 :=
  tendsto_nhds_unique (f := fun _ : ℝ ↦ g θ) tendsto_const_nhds <|
    hlim.congr' <| hl.mono fun _ ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
        (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hderiv s hs).deriv) ht hθ

/-- **Gauss's Law / Poisson Uniqueness Theorem**: any radial force field `f : ℝ → ℝ`
differentiable on `(0, ϑ) ∪ (ϑ, π)` that satisfies the background Poisson equation
`∂_θ (sin^{N-1} θ * f θ) = -(Q / A_N) * sin^{N-1} θ` on `(0, ϑ)` and `(ϑ, π)` together with
vanishing polar flux at both poles (`θ → 0⁺` and `θ → π⁻`) must equal `nsphereShellForce θ ϑ Q N`
everywhere on `(0, ϑ) ∪ (ϑ, π)`. -/
theorem nsphereShellForce_unique_of_gauss_law {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_lt : ∀ θ ∈ Ioo 0 ϑ, DifferentiableAt ℝ f θ)
    (hf_gt : ∀ θ ∈ Ioo ϑ Real.pi, DifferentiableAt ℝ f θ)
    (hode_lt : ∀ θ ∈ Ioo 0 ϑ,
      deriv (fun t ↦ (Real.sin t) ^ (N - 1) * f t) θ =
        -(Q / Metric.unitSphereArea (N + 1)) * (Real.sin θ) ^ (N - 1))
    (hode_gt : ∀ θ ∈ Ioo ϑ Real.pi,
      deriv (fun t ↦ (Real.sin t) ^ (N - 1) * f t) θ =
        -(Q / Metric.unitSphereArea (N + 1)) * (Real.sin θ) ^ (N - 1))
    (hzero : Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * f θ) (𝓝[>] 0) (𝓝 0))
    (hpi : Tendsto (fun θ ↦ (Real.sin θ) ^ (N - 1) * f θ) (𝓝[<] Real.pi) (𝓝 0)) :
    ∀ θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi, f θ = nsphereShellForce θ ϑ Q N := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  intro θ hθ
  rcases hθ with hlt | hgt
  · let g : ℝ → ℝ := fun t ↦ (Real.sin t) ^ (N - 1) * f t - shellWeightedForceNorth Q N t
    have hg_deriv : ∀ t ∈ Ioo 0 ϑ, HasDerivAt g 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ (Real.sin s) ^ (N - 1) * f s)
          (-(Q / Metric.unitSphereArea (N + 1)) * (Real.sin t) ^ (N - 1)) t := by
        rw [← hode_lt t ht]
        exact (((Real.hasDerivAt_sin t).fun_pow (N - 1)).differentiableAt.mul
          (hf_lt t ht)).hasDerivAt
      have h2 : HasDerivAt (shellWeightedForceNorth Q N)
          (-(Q / Metric.unitSphereArea (N + 1)) * (Real.sin t) ^ (N - 1)) t :=
        (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
          hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul _
      convert h1.sub h2 using 1; ring
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (shellWeightedForceNorth Q N) (𝓝[>] 0)
          (𝓝 (shellWeightedForceNorth Q N 0)) :=
        ((continuous_shellWeightedForceNorth Q N).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [g, shellWeightedForceNorth] using hzero.sub ht
    have hg0 := eq_zero_of_hasDerivAt_zero_Ioo hlt hg_deriv (Ioo_mem_nhdsGT hϑ.1) hg_lim
    have hmul : (Real.sin θ) ^ (N - 1) * f θ =
        -(Q / Metric.unitSphereArea (N + 1)) * ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1) := by
      dsimp only [g, shellWeightedForceNorth] at hg0; linarith
    rw [nsphereShellForce_eq_integral_of_lt ⟨hlt.1, lt_trans hlt.2 hϑ.2⟩ hlt.2 Q hN]
    have hsin : (Real.sin θ) ^ (N - 1) ≠ 0 :=
      pow_ne_zero _ (Real.sin_pos_of_mem_Ioo ⟨hlt.1, lt_trans hlt.2 hϑ.2⟩).ne'
    field_simp [hsin] at hmul ⊢; linarith
  · let g : ℝ → ℝ := fun t ↦ (Real.sin t) ^ (N - 1) * f t - shellWeightedForceSouth Q N t
    have hg_deriv : ∀ t ∈ Ioo ϑ Real.pi, HasDerivAt g 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ (Real.sin s) ^ (N - 1) * f s)
          (-(Q / Metric.unitSphereArea (N + 1)) * (Real.sin t) ^ (N - 1)) t := by
        rw [← hode_gt t ht]
        exact (((Real.hasDerivAt_sin t).fun_pow (N - 1)).differentiableAt.mul
          (hf_gt t ht)).hasDerivAt
      have h2 : HasDerivAt (shellWeightedForceSouth Q N)
          (-(Q / Metric.unitSphereArea (N + 1)) * (Real.sin t) ^ (N - 1)) t := by
        change HasDerivAt (fun s ↦ (Q / Metric.unitSphereArea (N + 1)) *
          ∫ φ in s..Real.pi, (Real.sin φ) ^ (N - 1)) _ t
        convert (intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable t Real.pi)
          hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul
          (Q / Metric.unitSphereArea (N + 1)) using 1; ring
      convert h1.sub h2 using 1; ring
    have hg_lim : Tendsto g (𝓝[<] Real.pi) (𝓝 0) := by
      have ht : Tendsto (shellWeightedForceSouth Q N) (𝓝[<] Real.pi)
          (𝓝 (shellWeightedForceSouth Q N Real.pi)) :=
        ((continuous_shellWeightedForceSouth Q N).tendsto Real.pi).mono_left nhdsWithin_le_nhds
      simpa [g, shellWeightedForceSouth] using hpi.sub ht
    have hg0 := eq_zero_of_hasDerivAt_zero_Ioo hgt hg_deriv (Ioo_mem_nhdsLT hϑ.2) hg_lim
    have hmul : (Real.sin θ) ^ (N - 1) * f θ =
        (Q / Metric.unitSphereArea (N + 1)) * ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) := by
      dsimp only [g, shellWeightedForceSouth] at hg0; linarith
    rw [nsphereShellForce_eq_integral_of_gt ⟨lt_trans hϑ.1 hgt.1, hgt.2⟩ hgt.1 Q hN]
    have hsin : (Real.sin θ) ^ (N - 1) ≠ 0 :=
      pow_ne_zero _ (Real.sin_pos_of_mem_Ioo ⟨lt_trans hϑ.1 hgt.1, hgt.2⟩).ne'
    field_simp [hsin] at hmul ⊢; linarith
end Papers.arxiv_2211_08236
