module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanni Kouskoulas, T. J. Machado, Daniel
   Genin, Aurora Schmidt, Ivan Papusha, Joshua Brulé, "Envelopes and Waves: Safe Multivehicle
   Collision Avoidance for Horizontal Non-deterministic Turns", arXiv:2205.04833 (v1),
   https://arxiv.org/abs/2205.04833, DOI: https://doi.org/10.1007/s10009-022-00654-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tangent Angle and Radius Relations for Turn-to-Bearing Kinematics

Formalization under standard Lean axioms of the trigonometric tangent-angle analysis,
dependent radius theorem, dependent approach angle theorem, straight segment identity, and
path-length formulation from `horiz-proof.tex` and
`horiz-analysis_of_horizontal_motion.tex`.

## Main declarations

* `thetaM`, `radiusM`: maximal approach angle $\theta_m(x, y)$ and minimal radius $r_m(x, y)$.
* `kappa2`, `kappa3`, `kappa4`, `kappaDerivDenom`, `kappaDeriv`: branch-cut variants of the
  tangent-angle function $\kappa(\theta)$ and its common derivative formula.
* `unitDir_kappa2`, `unitDir_kappa3_eq_kappa2`, `unitDir_kappa4_eq_kappa2`,
  `kappaDerivDenom_pos`, `hasDerivAt_kappa2`, `hasDerivAt_kappa3`, `hasDerivAt_kappa4`,
  `kappa_eq_thetaM_div_two_implies`, `tangent_angle_thetaM_between`: direction agreement,
  derivative, and intermediate-value crossing properties.
* `depRadius`, `ReachableByAnglePaper`, `ReachableByAngle`, `depRadius_spec`,
  `tangentRayPoint_depRadius`, `depRadius_unique`: dependent radius characterization and
  uniqueness.
* `phaseCorrPaperZero`, `phaseCorrPaperPos`, `phaseCorrPaperNeg`, `phaseCorrPaper`,
  `phaseCorr`, `depAngle`, `ReachableByRadius`, `depAngle_spec`, `depAngle_unique`:
  repaired phase correction and dependent approach angle characterization and uniqueness.
* `pathLength`, `pathLengthRight`, `tangentRayPoint`, `straight_segment_sq_eq`,
  `pathLength_depAngle_eq`, `depAngle_radiusM_eq_thetaM`, `depRadius_thetaM_eq_radiusM`,
  `pathLengthRight_eq`: straight-segment identity, path-length evaluation, and boundary limits.
* `reachableByAnglePaper_erratum_witness`, `phaseCorrPaper_erratum_witness`: Lean witnesses
  for localized statement discrepancies in `arXiv:2205.04833v1`.

## Source correspondence

* `horiz-proof.tex`:
  - Trigonometric properties (lines 179-341): `thetaM`, `radiusM`, `kappa2`, `kappa3`, `kappa4`,
    `kappaDerivDenom`, `kappaDeriv`, `unitDir_kappa2`, `unitDir_kappa3_eq_kappa2`,
    `unitDir_kappa4_eq_kappa2`, `hasDerivAt_kappa2`, `hasDerivAt_kappa3`, `hasDerivAt_kappa4`,
    `kappa_eq_thetaM_div_two_implies`, `tangent_angle_thetaM_between`.
  - Turn-to-bearing dependent radius (lines 386-403): `ReachableByAngle`, `depRadius`,
    `depRadius_spec`, `tangentRayPoint_depRadius`, `depRadius_unique`.
  - Turn-to-bearing dependent approach angle (lines 412-440): `ReachableByRadius`, `phaseCorr`,
    `depAngle`, `depAngle_spec`, `depAngle_unique`.
  - Straight path segment expression (lines 476-485): `straight_segment_sq_eq`.
* `horiz-analysis_of_horizontal_motion.tex`:
  - Path length definitions (lines 148-151, 270-272): `pathLength`, `pathLengthRight`,
    `pathLengthRight_eq`, `pathLength_depAngle_eq`.

## Formalization Notes

* Dependent radius range (`horiz-proof.tex`, lines 391-395): `ReachableByAnglePaper (-1) 0 (2 * π)`
  holds because `thetaM (-1) 0 = 2 * π`, whereas `1 - Real.cos (2 * π) = 0` and no turn with
  `0 < r * (2 * π) < 2 * π * |r|` can reach `(-1, 0)` at angle `2 * π`; repaired in
  `ReachableByAngle` by requiring `|θ| < 2 * π`. See `reachableByAnglePaper_erratum_witness`.
* Phase correction branches (`horiz-proof.tex`, lines 432-438): in the `r < 0` clause of the
  `P = 0` branch, the source writes `(x < 0 ∧ y < 0) ∨ y < 2 * r`, omitting `(0 < x ∧ y < 0)` and
  `x ≤ 0` on `y < 2 * r`, leaving `(1, -1, -1)` uncovered and overlapping with `-2 * π` at
  `(-1, -1, -1)` with wrong sign; repaired in `phaseCorr`. See `phaseCorrPaper_erratum_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04833

open scoped EuclideanGeometry Real

/-! ### Core Definitions -/

/-- Limiting approach angle $\theta_m(x, y) = 2\,\mathrm{arctan2}(y, x)$ for a circular arc from
the origin with initial horizontal tangent reaching $(x, y)$. -/
noncomputable def thetaM (x y : ℝ) : ℝ :=
  2 * Real.arctan2 y x

/-- Limiting turn radius $r_m(x, y) = (x^2 + y^2) / (2 y)$ of the circular arc from the origin
with initial horizontal tangent passing through $(x, y)$. -/
noncomputable def radiusM (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / (2 * y)

/-- Primary tangent-angle function $\kappa_2(r, x, y, \theta)$ measuring the bearing from
$(r \sin \theta, r (1 - \cos \theta))$ to $(x, y)$ with branch cut along the negative horizontal
ray. -/
noncomputable def kappa2 (r x y θ : ℝ) : ℝ :=
  Real.arctan2 (y - r * (1 - Real.cos θ)) (x - r * Real.sin θ)

/-- Shifted tangent-angle variant $\kappa_3(r, x, y, \theta)$ whose branch cut lies along the
positive horizontal ray. -/
noncomputable def kappa3 (r x y θ : ℝ) : ℝ :=
  Real.arctan2 (-(y - r * (1 - Real.cos θ))) (-(x - r * Real.sin θ)) + Real.pi

/-- Quarter-rotated tangent-angle variant $\kappa_4(r, x, y, \theta)$ whose branch cut lies along
the negative vertical ray. -/
noncomputable def kappa4 (r x y θ : ℝ) : ℝ :=
  Real.arctan2 (-(x - r * Real.sin θ)) (y - r * (1 - Real.cos θ)) + Real.pi / 2

/-- Denominator $D(\theta)$ appearing in the derivative formula for $\kappa$. -/
noncomputable def kappaDerivDenom (r x y θ : ℝ) : ℝ :=
  (2 * (1 - Real.cos θ) / Real.sin θ ^ 2) *
    ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)

/-- Common derivative formula $\kappa'(\theta)$ shared by $\kappa_2, \kappa_3, \kappa_4$ away from
their respective branch cuts and $\sin \theta = 0$. -/
noncomputable def kappaDeriv (r x y θ : ℝ) : ℝ :=
  r * ((2 * r - y) * Real.tan (θ / 2) ^ 2 - 2 * x * Real.tan (θ / 2) + y) /
    kappaDerivDenom r x y θ

/-- Dependent turn radius $R(x, y, \theta) = (x \sin \theta - y \cos \theta) / (1 - \cos \theta)$
required for a circular turn of angle $\theta$ from the origin to exit tangent toward $(x, y)$. -/
noncomputable def depRadius (x y θ : ℝ) : ℝ :=
  (x * Real.sin θ - y * Real.cos θ) / (1 - Real.cos θ)

/-- Paper `P = 0` branch predicate for the phase correction $P(x, y, r)$. -/
def phaseCorrPaperZero (x y r : ℝ) : Prop :=
  (0 < r ∧ ((0 < x ∧ 0 < y) ∨ (x ≤ 0 ∧ 2 * r < y))) ∨
    (r < 0 ∧ ((x < 0 ∧ y < 0) ∨ y < 2 * r))

/-- Paper `P = 2\pi` branch predicate for the phase correction $P(x, y, r)$. -/
def phaseCorrPaperPos (x y r : ℝ) : Prop :=
  0 < r ∧ ((0 ≤ x ∧ y < 0) ∨ (x < 0 ∧ y < 2 * r))

/-- Paper `P = -2\pi` branch predicate for the phase correction $P(x, y, r)$. -/
def phaseCorrPaperNeg (x y r : ℝ) : Prop :=
  r < 0 ∧ ((0 ≤ x ∧ 0 < y) ∨ (x < 0 ∧ 2 * r < y))

/-- Partial paper phase correction $P(x, y, r)$ from the source piecewise cases (`none` when
uncovered). -/
noncomputable def phaseCorrPaper (x y r : ℝ) : Option ℝ := by
  classical
  exact if phaseCorrPaperZero x y r then some 0
    else if phaseCorrPaperPos x y r then some (2 * Real.pi)
    else if phaseCorrPaperNeg x y r then some (-2 * Real.pi)
    else none

/-- Repaired phase correction $P(x, y, r) \in \{0, 2\pi, -2\pi\}$ for the dependent approach
angle. -/
noncomputable def phaseCorr (x y r : ℝ) : ℝ :=
  if (0 < r ∧ ((0 < x ∧ 0 < y) ∨ (x ≤ 0 ∧ 2 * r < y))) ∨
      (r < 0 ∧ ((0 < x ∧ y < 0) ∨ (x ≤ 0 ∧ y < 2 * r))) then 0
  else if 0 < r ∧ ((0 ≤ x ∧ y < 0) ∨ (x < 0 ∧ y < 2 * r)) then 2 * Real.pi
  else if r < 0 ∧ ((0 ≤ x ∧ 0 < y) ∨ (x < 0 ∧ 2 * r < y)) then -2 * Real.pi
  else 0

/-- Dependent approach angle $\Theta(x, y, r)$ at which a turn of radius $r$ from the origin
exits tangent toward $(x, y)$. -/
noncomputable def depAngle (x y r : ℝ) : ℝ :=
  if 2 * r - y ≠ 0 then
    2 * Real.arctan ((x - Real.sqrt (x ^ 2 - (2 * r - y) * y)) / (2 * r - y)) + phaseCorr x y r
  else if 0 < x then
    2 * Real.arctan (y / (2 * x))
  else if 0 < r then Real.pi
  else if r < 0 then -Real.pi
  else 0

/-- Total path length $L(x, y, \theta, r)$ of a turn of radius $r$ and angle $\theta$ followed by
the straight segment from the turn exit point to $(x, y)$. -/
noncomputable def pathLength (x y θ r : ℝ) : ℝ :=
  r * θ + Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2)

/-- Right-turn path length $L^{\mathrm{right}}(x, y, \theta, r) = L(x, -y, -\theta, -r)$. -/
noncomputable def pathLengthRight (x y θ r : ℝ) : ℝ :=
  pathLength x (-y) (-θ) (-r)

/-- Point at straight-line distance $s$ along the ray tangent to a circular turn of radius $r$ and
angle $\theta$ starting at the origin with initial horizontal heading. -/
noncomputable def tangentRayPoint (r θ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint
    (r * Real.sin θ + s * Real.cos θ)
    (r * (1 - Real.cos θ) + s * Real.sin θ)

/-- Source reachability condition in terms of the approach angle $\theta$ and $\theta_m(x, y)$
(without the $| \theta | < 2\pi$ bound). -/
def ReachableByAnglePaper (x y θ : ℝ) : Prop :=
  (0 < thetaM x y ∧
      ((thetaM x y / 2 < θ ∧ θ ≤ thetaM x y) ∨
        (-2 * Real.pi < θ ∧ θ < thetaM x y / 2 - 2 * Real.pi))) ∨
    (thetaM x y < 0 ∧
      ((thetaM x y ≤ θ ∧ θ < thetaM x y / 2) ∨
        (thetaM x y / 2 + 2 * Real.pi < θ ∧ θ < 2 * Real.pi)))

/-- Repaired reachability condition in terms of the approach angle $\theta$, enforcing
$| \theta | < 2\pi$ together with the source angular intervals. -/
def ReachableByAngle (x y θ : ℝ) : Prop :=
  |θ| < 2 * Real.pi ∧ ReachableByAnglePaper x y θ

/-- Reachability condition in terms of the nonzero turn radius $r$ and $r_m(x, y)$. -/
def ReachableByRadius (x y r : ℝ) : Prop :=
  r ≠ 0 ∧ ((0 < y ∧ r ≤ radiusM x y) ∨ (y = 0 ∧ x < 0) ∨ (y < 0 ∧ radiusM x y ≤ r))

/-! ### Basic Identities, Symmetries, and Interval Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Coordinate projection `0` of `tangentRayPoint r θ s`. -/
@[simp, grind =]
theorem tangentRayPoint_apply_zero (r θ s : ℝ) :
    tangentRayPoint r θ s 0 = r * Real.sin θ + s * Real.cos θ :=
  EuclideanGeometry.planarPoint_apply_zero _ _

/-- Coordinate projection `1` of `tangentRayPoint r θ s`. -/
@[simp, grind =]
theorem tangentRayPoint_apply_one (r θ s : ℝ) :
    tangentRayPoint r θ s 1 = r * (1 - Real.cos θ) + s * Real.sin θ :=
  EuclideanGeometry.planarPoint_apply_one _ _

/-- Definitional unfolding of `thetaM`. -/
theorem thetaM_def (x y : ℝ) : thetaM x y = 2 * Real.arctan2 y x := rfl

/-- Definitional unfolding of `radiusM`. -/
theorem radiusM_def (x y : ℝ) : radiusM x y = (x ^ 2 + y ^ 2) / (2 * y) := rfl

/-- Definitional unfolding of `depRadius`. -/
theorem depRadius_def (x y θ : ℝ) :
    depRadius x y θ = (x * Real.sin θ - y * Real.cos θ) / (1 - Real.cos θ) := rfl

/-- Definitional unfolding of `pathLength`. -/
theorem pathLength_def (x y θ r : ℝ) :
    pathLength x y θ r =
      r * θ + Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2) := rfl

/-- Definitional unfolding of `pathLengthRight`. -/
theorem pathLengthRight_def (x y θ r : ℝ) :
    pathLengthRight x y θ r = pathLength x (-y) (-θ) (-r) := rfl

/-- Right-turn path length equals the signed-parameter path length `pathLength x y θ r`. -/
theorem pathLengthRight_eq (x y θ r : ℝ) :
    pathLengthRight x y θ r = pathLength x y θ r := by
  simp only [pathLengthRight_def, pathLength_def, Real.sin_neg, Real.cos_neg]
  congr 1
  · ring
  · congr 1; ring

/-- Upper-half-plane bound `thetaM x y ∈ (0, 2π)` when `0 < y`. -/
theorem thetaM_mem_Ioo_of_pos {x y : ℝ} (hy : 0 < y) :
    thetaM x y ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hnn : 0 ≤ Real.arctan2 y x := Real.arctan2_nonneg_iff.mpr hy.le
  have hne0 : Real.arctan2 y x ≠ 0 := by
    rw [ne_eq, Real.arctan2_eq_zero_iff]; exact fun h ↦ hy.ne' h.2
  have hnepi : Real.arctan2 y x ≠ Real.pi := by
    rw [ne_eq, Real.arctan2_eq_pi_iff]; exact fun h ↦ hy.ne' h.2
  have hltpi : Real.arctan2 y x < Real.pi := lt_of_le_of_ne (Real.arctan2_le_pi y x) hnepi
  rw [thetaM_def]
  exact ⟨mul_pos zero_lt_two (lt_of_le_of_ne hnn hne0.symm), by linarith⟩

/-- Lower-half-plane bound `thetaM x y ∈ (-2π, 0)` when `y < 0`. -/
theorem thetaM_mem_Ioo_of_neg {x y : ℝ} (hy : y < 0) :
    thetaM x y ∈ Set.Ioo (-2 * Real.pi) 0 := by
  have hlt0 : Real.arctan2 y x < 0 := by
    by_contra h; push Not at h; exact hy.not_ge (Real.arctan2_nonneg_iff.mp h)
  rw [thetaM_def]
  exact ⟨by linarith [Real.neg_pi_lt_arctan2 y x], mul_neg_of_pos_of_neg zero_lt_two hlt0⟩

/-- Reflection symmetry `thetaM x (-y) = -thetaM x y` away from `y = 0`. -/
theorem thetaM_neg_of_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    thetaM x (-y) = -thetaM x y := by
  have hconj : (x : ℂ) + (-y : ℂ) * Complex.I =
      starRingEnd ℂ ((x : ℂ) + (y : ℂ) * Complex.I) := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hne : Real.arctan2 y x ≠ Real.pi := by
    rw [ne_eq, Real.arctan2_eq_pi_iff]; exact fun h ↦ hy h.2
  have harg : Real.arctan2 (-y) x = -Real.arctan2 y x := by
    rw [Real.arctan2_def, Real.arctan2_def]; push_cast
    rw [hconj, Complex.arg_conj]; rw [Real.arctan2_def] at hne; simp [hne]
  rw [thetaM_def, thetaM_def, harg]; ring

/-- Reflection symmetry `radiusM x (-y) = -radiusM x y`. -/
theorem radiusM_neg (x y : ℝ) : radiusM x (-y) = -radiusM x y := by
  rw [radiusM_def, radiusM_def]; ring

/-- Reflection symmetry `depRadius x (-y) (-θ) = -depRadius x y θ`. -/
theorem depRadius_neg_neg (x y θ : ℝ) : depRadius x (-y) (-θ) = -depRadius x y θ := by
  simp only [depRadius_def, Real.sin_neg, Real.cos_neg]; ring

private lemma reachableByAngle_neg_neg_aux {a θ : ℝ}
    (h : (0 < -a ∧ ((-a / 2 < -θ ∧ -θ ≤ -a) ∨ (-2 * Real.pi < -θ ∧ -θ < -a / 2 - 2 * Real.pi))) ∨
      (-a < 0 ∧ ((-a ≤ -θ ∧ -θ < -a / 2) ∨ (-a / 2 + 2 * Real.pi < -θ ∧ -θ < 2 * Real.pi)))) :
    (0 < a ∧ ((a / 2 < θ ∧ θ ≤ a) ∨ (-2 * Real.pi < θ ∧ θ < a / 2 - 2 * Real.pi))) ∨
      (a < 0 ∧ ((a ≤ θ ∧ θ < a / 2) ∨ (a / 2 + 2 * Real.pi < θ ∧ θ < 2 * Real.pi))) := by
  rcases h with ⟨ha, h | h⟩ | ⟨ha, h | h⟩
  · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · exact Or.inl ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact Or.inl ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Reflection invariance of `ReachableByAngle`. -/
theorem reachableByAngle_neg_neg (x y θ : ℝ) :
    ReachableByAngle x (-y) (-θ) ↔ ReachableByAngle x y θ := by
  by_cases hy : y = 0
  · subst hy
    simp only [neg_zero, ReachableByAngle, abs_neg, ReachableByAnglePaper]
    by_cases hx : x < 0
    · have hpi : thetaM x 0 = 2 * Real.pi := by
        rw [thetaM_def, Real.arctan2_eq_pi_iff.mpr ⟨hx, rfl⟩]
      simp only [hpi]
      constructor <;> rintro ⟨habs, (⟨_, h⟩ | ⟨hlt, _⟩)⟩
      · refine ⟨habs, Or.inl ⟨by positivity, ?_⟩⟩
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> [right; left] <;> constructor <;>
          linarith [abs_lt.mp habs]
      · linarith [Real.pi_pos]
      · refine ⟨habs, Or.inl ⟨by positivity, ?_⟩⟩
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> [right; left] <;> constructor <;>
          linarith [abs_lt.mp habs]
      · linarith [Real.pi_pos]
    · have hz : thetaM x 0 = 0 := by
        rw [thetaM_def, Real.arctan2_eq_zero_iff.mpr ⟨not_lt.mp hx, rfl⟩]; ring
      simp [hz]
  · simp only [ReachableByAngle, abs_neg, ReachableByAnglePaper, thetaM_neg_of_ne_zero hy]
    constructor <;> rintro ⟨habs, hcase⟩
    · exact ⟨habs, reachableByAngle_neg_neg_aux hcase⟩
    · refine ⟨habs, ?_⟩
      simpa using reachableByAngle_neg_neg_aux (a := -thetaM x y) (θ := -θ) (by simpa using hcase)

/-- Reflection invariance of `ReachableByRadius`. -/
theorem reachableByRadius_neg_neg (x y r : ℝ) :
    ReachableByRadius x (-y) (-r) ↔ ReachableByRadius x y r := by
  simp only [ReachableByRadius, neg_ne_zero, radiusM_neg]
  constructor <;> rintro ⟨hr, h | h | h⟩ <;> refine ⟨hr, ?_⟩ <;>
    first | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩) |
      exact Or.inr (Or.inl ⟨by linarith, h.2⟩) | exact Or.inl ⟨by linarith, by linarith⟩

/-- Reflection antisymmetry of the repaired phase correction `phaseCorr`. -/
theorem phaseCorr_neg_neg (x y r : ℝ) : phaseCorr x (-y) (-r) = -phaseCorr x y r := by
  unfold phaseCorr
  have h0 :
      ((0 < -r ∧ ((0 < x ∧ 0 < -y) ∨ (x ≤ 0 ∧ 2 * -r < -y))) ∨
        (-r < 0 ∧ ((0 < x ∧ -y < 0) ∨ (x ≤ 0 ∧ -y < 2 * -r)))) ↔
      ((0 < r ∧ ((0 < x ∧ 0 < y) ∨ (x ≤ 0 ∧ 2 * r < y))) ∨
        (r < 0 ∧ ((0 < x ∧ y < 0) ∨ (x ≤ 0 ∧ y < 2 * r)))) := by
    constructor <;> rintro (⟨hr, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨hr, ⟨a, b⟩ | ⟨a, b⟩⟩) <;>
      first | exact Or.inr ⟨by linarith, Or.inl ⟨a, by linarith⟩⟩ |
        exact Or.inr ⟨by linarith, Or.inr ⟨a, by linarith⟩⟩ |
        exact Or.inl ⟨by linarith, Or.inl ⟨a, by linarith⟩⟩ |
        exact Or.inl ⟨by linarith, Or.inr ⟨a, by linarith⟩⟩
  have hpos :
      (0 < -r ∧ ((0 ≤ x ∧ -y < 0) ∨ (x < 0 ∧ -y < 2 * -r))) ↔
      (r < 0 ∧ ((0 ≤ x ∧ 0 < y) ∨ (x < 0 ∧ 2 * r < y))) := by
    constructor <;> rintro ⟨hr, ⟨a, b⟩ | ⟨a, b⟩⟩ <;> refine ⟨by linarith, ?_⟩ <;>
      first | exact Or.inl ⟨a, by linarith⟩ | exact Or.inr ⟨a, by linarith⟩
  have hneg :
      (-r < 0 ∧ ((0 ≤ x ∧ 0 < -y) ∨ (x < 0 ∧ 2 * -r < -y))) ↔
      (0 < r ∧ ((0 ≤ x ∧ y < 0) ∨ (x < 0 ∧ y < 2 * r))) := by
    constructor <;> rintro ⟨hr, ⟨a, b⟩ | ⟨a, b⟩⟩ <;> refine ⟨by linarith, ?_⟩ <;>
      first | exact Or.inl ⟨a, by linarith⟩ | exact Or.inr ⟨a, by linarith⟩
  simp only [h0, hpos, hneg]
  split_ifs with c0 cneg cpos <;> first | (exfalso; linarith [cneg.1, cpos.1]) | ring

/-- Reflection antisymmetry of the dependent approach angle `depAngle`. -/
theorem depAngle_neg_neg (x y r : ℝ) : depAngle x (-y) (-r) = -depAngle x y r := by
  unfold depAngle
  have hlin : 2 * (-r) - -y = -(2 * r - y) := by ring
  have hrad : -(2 * r - y) * -y = (2 * r - y) * y := by ring
  simp only [hlin, hrad, neg_ne_zero, phaseCorr_neg_neg]
  split_ifs <;> first
    | (rw [div_neg, Real.arctan_neg]; ring)
    | (rw [neg_div, Real.arctan_neg]; ring)
    | (exfalso; linarith)
    | ring

private lemma planarPoint_ne_iff_sq_pos {x₁ y₁ x₂ y₂ : ℝ} :
    EuclideanGeometry.planarPoint x₁ y₁ ≠ EuclideanGeometry.planarPoint x₂ y₂ ↔
      0 < (y₁ - y₂) ^ 2 + (x₁ - x₂) ^ 2 := by
  rw [ne_eq, EuclideanGeometry.planarPoint_inj]
  refine ⟨fun h ↦ lt_of_not_ge fun hle ↦ h ⟨?_, ?_⟩, fun h ⟨rfl, rfl⟩ ↦ by linarith⟩ <;>
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]

private lemma planarPoint_ne_zero_iff_sq_pos {x y : ℝ} :
    EuclideanGeometry.planarPoint x y ≠ 0 ↔ 0 < x ^ 2 + y ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanGeometry.planarPoint 0 0 :=
    planar_ext (by simp) (by simp)
  simpa [h0, add_comm] using planarPoint_ne_iff_sq_pos (x₁ := x) (y₁ := y) (x₂ := 0) (y₂ := 0)

private lemma cos_ne_one_of_mem_Ioo_zero_two_pi {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos θ ≠ 1 := by
  intro hcos
  rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
  · nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt, Real.sin_sq_add_cos_sq θ]
  · rw [Real.cos_pi] at hcos; norm_num at hcos
  · have hs : Real.sin θ < 0 := by
      rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - Real.pi)
        (by linarith [hθ.2] : θ - Real.pi < Real.pi)]
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma cos_ne_one_of_mem_Ioo_neg_two_pi_zero {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) : Real.cos θ ≠ 1 := by
  rw [← Real.cos_neg]
  exact cos_ne_one_of_mem_Ioo_zero_two_pi ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private lemma one_sub_cos_pos_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi) ∨ θ ∈ Set.Ioo (-2 * Real.pi) 0) :
    0 < 1 - Real.cos θ := by
  rcases hθ with h | h
  · exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one θ) (cos_ne_one_of_mem_Ioo_zero_two_pi h))
  · exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one θ) (cos_ne_one_of_mem_Ioo_neg_two_pi_zero h))

private lemma eq_of_cos_eq_of_sin_eq_of_mem_Ioo_zero_two_pi {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ioo 0 (2 * Real.pi))
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) : θ₁ = θ₂ := by
  have hm₁ : θ₁ - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have hm₂ : θ₂ - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have h1 := Real.arctan2_sin_cos hm₁
  have h2 := Real.arctan2_sin_cos hm₂
  rw [Real.sin_sub_pi, Real.cos_sub_pi, hs, hc, ← Real.sin_sub_pi, ← Real.cos_sub_pi, h2] at h1
  linarith

private lemma eq_of_cos_eq_of_sin_eq_of_mem_Ioo_neg_two_pi_zero {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo (-2 * Real.pi) 0) (h₂ : θ₂ ∈ Set.Ioo (-2 * Real.pi) 0)
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) : θ₁ = θ₂ := by
  have heq := eq_of_cos_eq_of_sin_eq_of_mem_Ioo_zero_two_pi (θ₁ := -θ₁) (θ₂ := -θ₂)
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
    (by simpa [Real.cos_neg] using hc) (by simpa [Real.sin_neg] using congrArg Neg.neg hs)
  linarith

private lemma eq_of_cos_sub_eq_one_of_mem_Ioo_zero_two_pi {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi))
    (hcos : Real.cos (θ - φ) = 1) : θ = φ := by
  have hsin : Real.sin (θ - φ) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (θ - φ)]
  have hc : Real.cos θ = Real.cos φ := by
    rw [show θ = φ + (θ - φ) by ring, Real.cos_add, hcos, hsin]; ring
  have hs : Real.sin θ = Real.sin φ := by
    rw [show θ = φ + (θ - φ) by ring, Real.sin_add, hcos, hsin]; ring
  exact eq_of_cos_eq_of_sin_eq_of_mem_Ioo_zero_two_pi hθ hφ hc hs

private lemma eq_of_cos_sub_eq_one_of_mem_Ioo_neg_two_pi_zero {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) (hφ : φ ∈ Set.Ioo (-2 * Real.pi) 0)
    (hcos : Real.cos (θ - φ) = 1) : θ = φ := by
  have hneg : Real.cos (-θ - -φ) = 1 := by
    rw [show -θ - -φ = -(θ - φ) by ring, Real.cos_neg]; exact hcos
  have heq := eq_of_cos_sub_eq_one_of_mem_Ioo_zero_two_pi ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ hneg
  linarith

/-! ### Tangent-Angle Functions $\kappa_2, \kappa_3, \kappa_4$, Derivatives, and IVT Crossing -/

private lemma unitDir_eq_of_norm_mul {L dx dy α β : ℝ} (hL : 0 < L)
    (hc1 : L * Real.cos α = dx) (hs1 : L * Real.sin α = dy)
    (hc2 : L * Real.cos β = dx) (hs2 : L * Real.sin β = dy) :
    EuclideanGeometry.unitDir α = EuclideanGeometry.unitDir β := by
  apply planar_ext
  · simp [mul_left_cancel₀ hL.ne' (hc1.trans hc2.symm)]
  · simp [mul_left_cancel₀ hL.ne' (hs1.trans hs2.symm)]

/-- The unit vector at angle `kappa2 r x y θ` equals the normalized vector from
`(r * sin θ, r * (1 - cos θ))` to `(x, y)`. -/
theorem unitDir_kappa2 {r x y θ : ℝ}
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))) :
    EuclideanGeometry.unitDir (kappa2 r x y θ) =
      (Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2))⁻¹ •
        EuclideanGeometry.planarPoint (x - r * Real.sin θ) (y - r * (1 - Real.cos θ)) := by
  set dx := x - r * Real.sin θ; set dy := y - r * (1 - Real.cos θ)
  set L := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith [planarPoint_ne_iff_sq_pos.mp hxy])
  have hcos : L * Real.cos (kappa2 r x y θ) = dx := by
    simpa [kappa2, L, dx, dy] using Real.norm_mul_cos_arctan2 dy dx
  have hsin : L * Real.sin (kappa2 r x y θ) = dy := by
    simpa [kappa2, L, dx, dy] using Real.norm_mul_sin_arctan2 dy dx
  apply planar_ext
  · simp [← hcos, inv_mul_cancel_left₀ hLpos.ne']
  · simp [← hsin, inv_mul_cancel_left₀ hLpos.ne']

/-- Away from `(r * sin θ, r * (1 - cos θ))`, `kappa3` and `kappa2` define the same unit
direction vector (they agree modulo `2π`). -/
theorem unitDir_kappa3_eq_kappa2 {r x y θ : ℝ}
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))) :
    EuclideanGeometry.unitDir (kappa3 r x y θ) = EuclideanGeometry.unitDir (kappa2 r x y θ) := by
  set dx := x - r * Real.sin θ; set dy := y - r * (1 - Real.cos θ)
  set L := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith [planarPoint_ne_iff_sq_pos.mp hxy])
  have hLsq : Real.sqrt ((-dx) ^ 2 + (-dy) ^ 2) = L := by congr 1; ring
  refine unitDir_eq_of_norm_mul hLpos ?_ ?_
    (by simpa [kappa2, L, dx, dy] using Real.norm_mul_cos_arctan2 dy dx)
    (by simpa [kappa2, L, dx, dy] using Real.norm_mul_sin_arctan2 dy dx)
  · have h := Real.norm_mul_cos_arctan2 (-dy) (-dx)
    rw [hLsq] at h; rw [kappa3, Real.cos_add_pi, mul_neg, h]; ring
  · have h := Real.norm_mul_sin_arctan2 (-dy) (-dx)
    rw [hLsq] at h; rw [kappa3, Real.sin_add_pi, mul_neg, h]; ring

/-- Away from `(r * sin θ, r * (1 - cos θ))`, `kappa4` and `kappa2` define the same unit
direction vector (they agree modulo `2π`). -/
theorem unitDir_kappa4_eq_kappa2 {r x y θ : ℝ}
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))) :
    EuclideanGeometry.unitDir (kappa4 r x y θ) = EuclideanGeometry.unitDir (kappa2 r x y θ) := by
  set dx := x - r * Real.sin θ; set dy := y - r * (1 - Real.cos θ)
  set L := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith [planarPoint_ne_iff_sq_pos.mp hxy])
  have hLsq : Real.sqrt (dy ^ 2 + (-dx) ^ 2) = L := by congr 1; ring
  refine unitDir_eq_of_norm_mul hLpos ?_ ?_
    (by simpa [kappa2, L, dx, dy] using Real.norm_mul_cos_arctan2 dy dx)
    (by simpa [kappa2, L, dx, dy] using Real.norm_mul_sin_arctan2 dy dx)
  · have h := Real.norm_mul_sin_arctan2 (-dx) dy
    rw [hLsq] at h; rw [kappa4, Real.cos_add_pi_div_two, mul_neg, h]; ring
  · have h := Real.norm_mul_cos_arctan2 (-dx) dy
    rw [hLsq] at h; rw [kappa4, Real.sin_add_pi_div_two, h]

/-- Positivity of the denominator `kappaDerivDenom r x y θ` whenever `sin θ ≠ 0` and
`(x, y) ≠ (r * sin θ, r * (1 - cos θ))`. -/
theorem kappaDerivDenom_pos {r x y θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))) :
    0 < kappaDerivDenom r x y θ := by
  have hcos_ne : Real.cos θ ≠ 1 := fun hcos ↦ hsin (by nlinarith [Real.sin_sq_add_cos_sq θ])
  have h1mc : 0 < 1 - Real.cos θ := sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne)
  have hsin2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  have hdist := planarPoint_ne_iff_sq_pos.mp hxy
  unfold kappaDerivDenom; positivity

private lemma kappaDeriv_eq_of_sin_ne_zero {r x y θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))) :
    r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2) =
      kappaDeriv r x y θ := by
  set s := Real.sin (θ / 2); set c := Real.cos (θ / 2)
  have hsin2 : Real.sin θ = 2 * s * c := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcos2 : Real.cos θ = c ^ 2 - s ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  have hs_ne : s ≠ 0 := fun hs ↦ hsin (by rw [hsin2, hs]; ring)
  have hc_ne : c ≠ 0 := fun hc ↦ hsin (by rw [hsin2, hc]; ring)
  have h1mc : 1 - Real.cos θ = 2 * s ^ 2 := by
    rw [hcos2]; linear_combination -Real.sin_sq_add_cos_sq (θ / 2)
  have hfac : 2 * (1 - Real.cos θ) / Real.sin θ ^ 2 = 1 / c ^ 2 := by
    rw [h1mc, hsin2]; field_simp [hs_ne, hc_ne]
  have hquad : (2 * r - y) * Real.tan (θ / 2) ^ 2 - 2 * x * Real.tan (θ / 2) + y =
      (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) / c ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    change (2 * r - y) * (s / c) ^ 2 - 2 * x * (s / c) + y =
      (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) / c ^ 2
    rw [h1mc, hsin2, hcos2]; field_simp [hc_ne]; ring
  have hdist := (planarPoint_ne_iff_sq_pos.mp hxy).ne'
  rw [kappaDeriv, kappaDerivDenom, hfac, hquad]; field_simp [hdist, hc_ne]

private lemma hasDerivAt_arctan_div_kappa (r x y θ : ℝ) (hdx : x - r * Real.sin θ ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan ((y - r * (1 - Real.cos t)) / (x - r * Real.sin t)))
      (r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)) θ := by
  have hdy : HasDerivAt (fun t ↦ y - r * (1 - Real.cos t)) (-r * Real.sin θ) θ := by
    convert ((hasDerivAt_const θ y).fun_sub
      ((hasDerivAt_const θ r).fun_mul ((hasDerivAt_const θ 1).fun_sub (Real.hasDerivAt_cos θ))))
      using 1; ring
  have hdx' : HasDerivAt (fun t ↦ x - r * Real.sin t) (-r * Real.cos θ) θ := by
    convert ((hasDerivAt_const θ x).fun_sub
      ((hasDerivAt_const θ r).fun_mul (Real.hasDerivAt_sin θ))) using 1; ring
  have hdist : 0 < (y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2 := by
    have := sq_pos_of_ne_zero hdx; positivity
  have hnum : -r * Real.sin θ * (x - r * Real.sin θ) - (y - r * (1 - Real.cos θ)) *
      (-r * Real.cos θ) = r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  convert (hdy.fun_div hdx' hdx).arctan using 1
  rw [hnum]; field_simp [hdx, hdist.ne']; ring

private lemma hasDerivAt_arctan_neg_div_kappa (r x y θ : ℝ)
    (hdy : y - r * (1 - Real.cos θ) ≠ 0) :
    HasDerivAt
      (fun t ↦ Real.arctan (-(x - r * Real.sin t) / (y - r * (1 - Real.cos t))) + Real.pi / 2)
      (r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)) θ := by
  have hdy' : HasDerivAt (fun t ↦ y - r * (1 - Real.cos t)) (-r * Real.sin θ) θ := by
    convert ((hasDerivAt_const θ y).fun_sub
      ((hasDerivAt_const θ r).fun_mul ((hasDerivAt_const θ 1).fun_sub (Real.hasDerivAt_cos θ))))
      using 1; ring
  have hndx : HasDerivAt (fun t ↦ -(x - r * Real.sin t)) (r * Real.cos θ) θ := by
    convert ((hasDerivAt_const θ x).fun_sub
      ((hasDerivAt_const θ r).fun_mul (Real.hasDerivAt_sin θ))).fun_neg using 1; ring
  have hdist : 0 < (y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2 := by
    have := sq_pos_of_ne_zero hdy; positivity
  have hnum : r * Real.cos θ * (y - r * (1 - Real.cos θ)) - -(x - r * Real.sin θ) *
      (-r * Real.sin θ) = r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  convert ((hndx.fun_div hdy' hdy).arctan).add_const (Real.pi / 2) using 1
  rw [hnum]; field_simp [hdy, hdist.ne']

private lemma hasDerivAt_kappa2_raw {r x y θ : ℝ} (hdx : 0 < x - r * Real.sin θ) :
    HasDerivAt (kappa2 r x y)
      (r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)) θ := by
  have hcont : ContinuousAt (fun t ↦ x - r * Real.sin t) θ :=
    (continuous_const.sub (continuous_const.mul Real.continuous_sin)).continuousAt
  have hev : kappa2 r x y =ᶠ[nhds θ]
      fun t ↦ Real.arctan ((y - r * (1 - Real.cos t)) / (x - r * Real.sin t)) := by
    filter_upwards [hcont.eventually (lt_mem_nhds hdx)] with t ht; exact Real.arctan2_of_pos ht
  exact (hasDerivAt_arctan_div_kappa r x y θ hdx.ne').congr_of_eventuallyEq hev

private lemma hasDerivAt_kappa3_raw {r x y θ : ℝ} (hdx : x - r * Real.sin θ < 0) :
    HasDerivAt (kappa3 r x y)
      (r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)) θ := by
  have hcont : ContinuousAt (fun t ↦ -(x - r * Real.sin t)) θ :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).neg).continuousAt
  have hev : kappa3 r x y =ᶠ[nhds θ]
      fun t ↦ Real.arctan ((y - r * (1 - Real.cos t)) / (x - r * Real.sin t)) + Real.pi := by
    filter_upwards [hcont.eventually (lt_mem_nhds (neg_pos.mpr hdx))] with t ht
    rw [kappa3, Real.arctan2_of_pos ht, neg_div_neg_eq]
  exact ((hasDerivAt_arctan_div_kappa r x y θ hdx.ne).add_const Real.pi).congr_of_eventuallyEq hev

private lemma hasDerivAt_kappa4_raw {r x y θ : ℝ} (hdy : 0 < y - r * (1 - Real.cos θ)) :
    HasDerivAt (kappa4 r x y)
      (r * (r * (1 - Real.cos θ) + y * Real.cos θ - x * Real.sin θ) /
        ((y - r * (1 - Real.cos θ)) ^ 2 + (x - r * Real.sin θ) ^ 2)) θ := by
  have hcont : ContinuousAt (fun t ↦ y - r * (1 - Real.cos t)) θ :=
    (continuous_const.sub
      (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousAt
  have hev : kappa4 r x y =ᶠ[nhds θ]
      fun t ↦ Real.arctan (-(x - r * Real.sin t) / (y - r * (1 - Real.cos t))) + Real.pi / 2 := by
    filter_upwards [hcont.eventually (lt_mem_nhds hdy)] with t ht
    rw [kappa4, Real.arctan2_of_pos ht]
  exact (hasDerivAt_arctan_neg_div_kappa r x y θ hdy.ne').congr_of_eventuallyEq hev

/-- Derivative of `kappa2 r x y` on the open half-plane `0 < x - r * sin θ` when `sin θ ≠ 0`. -/
theorem hasDerivAt_kappa2 {r x y θ : ℝ} (hdx : 0 < x - r * Real.sin θ) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (kappa2 r x y) (kappaDeriv r x y θ) θ := by
  have hne : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) :=
    planarPoint_ne_iff_sq_pos.mpr
      (by have : 0 < (x - r * Real.sin θ) ^ 2 := sq_pos_of_pos hdx; positivity)
  rw [← kappaDeriv_eq_of_sin_ne_zero hsin hne]; exact hasDerivAt_kappa2_raw hdx

/-- Derivative of `kappa3 r x y` on the open half-plane `x - r * sin θ < 0` when `sin θ ≠ 0`. -/
theorem hasDerivAt_kappa3 {r x y θ : ℝ} (hdx : x - r * Real.sin θ < 0) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (kappa3 r x y) (kappaDeriv r x y θ) θ := by
  have hne : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) :=
    planarPoint_ne_iff_sq_pos.mpr
      (by have : 0 < (x - r * Real.sin θ) ^ 2 := sq_pos_of_neg hdx; positivity)
  rw [← kappaDeriv_eq_of_sin_ne_zero hsin hne]; exact hasDerivAt_kappa3_raw hdx

/-- Derivative of `kappa4 r x y` on the open half-plane `0 < y - r * (1 - cos θ)` when
`sin θ ≠ 0`. -/
theorem hasDerivAt_kappa4 {r x y θ : ℝ} (hdy : 0 < y - r * (1 - Real.cos θ))
    (hsin : Real.sin θ ≠ 0) : HasDerivAt (kappa4 r x y) (kappaDeriv r x y θ) θ := by
  have hne : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) :=
    planarPoint_ne_iff_sq_pos.mpr
      (by have : 0 < (y - r * (1 - Real.cos θ)) ^ 2 := sq_pos_of_pos hdy; positivity)
  rw [← kappaDeriv_eq_of_sin_ne_zero hsin hne]; exact hasDerivAt_kappa4_raw hdy

/-- Continuity of `kappa2 r x y` on `{θ | 0 < x - r * sin θ}`. -/
theorem continuousOn_kappa2 (r x y : ℝ) :
    ContinuousOn (kappa2 r x y) {θ | 0 < x - r * Real.sin θ} :=
  fun _ hθ ↦ (hasDerivAt_kappa2_raw hθ).continuousAt.continuousWithinAt

/-- Continuity of `kappa3 r x y` on `{θ | x - r * sin θ < 0}`. -/
theorem continuousOn_kappa3 (r x y : ℝ) :
    ContinuousOn (kappa3 r x y) {θ | x - r * Real.sin θ < 0} :=
  fun _ hθ ↦ (hasDerivAt_kappa3_raw hθ).continuousAt.continuousWithinAt

/-- Continuity of `kappa4 r x y` on `{θ | 0 < y - r * (1 - cos θ)}`. -/
theorem continuousOn_kappa4 (r x y : ℝ) :
    ContinuousOn (kappa4 r x y) {θ | 0 < y - r * (1 - Real.cos θ)} :=
  fun _ hθ ↦ (hasDerivAt_kappa4_raw hθ).continuousAt.continuousWithinAt

/-- When the tangent direction at `θ` agrees with `thetaM x y / 2`, either `cos θ = 1` (i.e.
`θ ≡ 0 (mod 2π)`) or `cos (θ - thetaM x y) = 1` (i.e. `θ ≡ thetaM x y (mod 2π)`). -/
theorem kappa_eq_thetaM_div_two_implies {r x y θ : ℝ}
    (hxy0 : EuclideanGeometry.planarPoint x y ≠ 0) (hr : r ≠ 0)
    (hxy : EuclideanGeometry.planarPoint x y ≠
      EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)))
    (heq : EuclideanGeometry.unitDir (kappa2 r x y θ) =
      EuclideanGeometry.unitDir (thetaM x y / 2)) :
    Real.cos θ = 1 ∨ Real.cos (θ - thetaM x y) = 1 := by
  set α := Real.arctan2 y x; set R := Real.sqrt (x ^ 2 + y ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (planarPoint_ne_zero_iff_sq_pos.mp hxy0)
  have hxR : R * Real.cos α = x := Real.norm_mul_cos_arctan2 y x
  have hyR : R * Real.sin α = y := Real.norm_mul_sin_arctan2 y x
  have htm : thetaM x y / 2 = α := by rw [thetaM_def]; ring
  rw [htm, unitDir_kappa2 hxy] at heq
  set L := Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith [planarPoint_ne_iff_sq_pos.mp hxy])
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one, EuclideanGeometry.unitDir_apply_zero,
    EuclideanGeometry.unitDir_apply_one] at h0 h1
  have hdx : x - r * Real.sin θ = L * Real.cos α := by
    rw [← mul_inv_cancel_left₀ hLpos.ne' (x - r * Real.sin θ), h0]
  have hdy : y - r * (1 - Real.cos θ) = L * Real.sin α := by
    rw [← mul_inv_cancel_left₀ hLpos.ne' (y - r * (1 - Real.cos θ)), h1]
  have hcross : r * (x * (1 - Real.cos θ) - y * Real.sin θ) = 0 := by
    calc r * (x * (1 - Real.cos θ) - y * Real.sin θ)
        = (x - r * Real.sin θ) * y - (y - r * (1 - Real.cos θ)) * x := by ring
      _ = (L * Real.cos α) * (R * Real.sin α) - (L * Real.sin α) * (R * Real.cos α) := by
          rw [hdx, hdy, hxR, hyR]
      _ = 0 := by ring
  have hdet : x * (1 - Real.cos θ) - y * Real.sin θ = 0 := (mul_eq_zero.mp hcross).resolve_left hr
  have hcos_sub : Real.cos (θ - α) = Real.cos α := by
    have hR : R * (Real.cos α - Real.cos (θ - α)) = 0 := by
      calc R * (Real.cos α - Real.cos (θ - α))
          = (R * Real.cos α) * (1 - Real.cos θ) - (R * Real.sin α) * Real.sin θ := by
            rw [Real.cos_sub]; ring
        _ = 0 := by rw [hxR, hyR]; exact hdet
    linarith [(mul_eq_zero.mp hR).resolve_left hRpos.ne']
  have hprod : (1 - Real.cos θ) * (1 - Real.cos (θ - thetaM x y)) = 0 := by
    rw [show thetaM x y = 2 * α from rfl]
    have h1' : Real.cos θ = Real.cos (θ - α) * Real.cos α - Real.sin (θ - α) * Real.sin α := by
      conv_lhs => rw [show θ = (θ - α) + α by ring, Real.cos_add]
    have h2' : Real.cos (θ - 2 * α) =
        Real.cos (θ - α) * Real.cos α + Real.sin (θ - α) * Real.sin α := by
      conv_lhs => rw [show θ - 2 * α = (θ - α) - α by ring, Real.cos_sub]
    have hs1 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq α
    have hs2 : Real.sin (θ - α) ^ 2 = 1 - Real.cos (θ - α) ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq (θ - α)
    calc (1 - Real.cos θ) * (1 - Real.cos (θ - 2 * α))
        = (1 - Real.cos (θ - α) * Real.cos α) ^ 2 - Real.sin (θ - α) ^ 2 * Real.sin α ^ 2 := by
          rw [h1', h2']; ring
      _ = (Real.cos (θ - α) - Real.cos α) ^ 2 := by rw [hs1, hs2]; ring
      _ = 0 := by rw [hcos_sub, sub_self, zero_pow two_ne_zero]
  rcases mul_eq_zero.mp hprod with h | h <;> [left; right] <;> linarith

/-- Intermediate-value crossing lemma: if a continuous branch `k` of the tangent angle crosses
`thetaM x y / 2` on `[a, b] ⊆ (0, 2π)` or `(-2π, 0)`, there exists `θ ∈ [a, b]` with
`Real.cos (θ - thetaM x y) = 1`. -/
theorem tangent_angle_thetaM_between {x y r a b : ℝ} {k : ℝ → ℝ}
    (hxy0 : EuclideanGeometry.planarPoint x y ≠ 0) (hr : r ≠ 0) (hab : a ≤ b)
    (hdom : Set.Icc a b ⊆ Set.Ioo 0 (2 * Real.pi) ∨
      Set.Icc a b ⊆ Set.Ioo (-2 * Real.pi) 0)
    (hcont : ContinuousOn k (Set.Icc a b))
    (hnondeg : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.planarPoint x y ≠
        EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)))
    (hdir : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.unitDir (k θ) = EuclideanGeometry.unitDir (kappa2 r x y θ))
    (hcross : (k a ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k b) ∨
      (k b ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k a)) :
    ∃ θ ∈ Set.Icc a b, Real.cos (θ - thetaM x y) = 1 := by
  have hex : ∃ θ ∈ Set.Icc a b, k θ = thetaM x y / 2 := by
    rcases hcross with h | h
    · exact intermediate_value_Icc hab hcont h
    · exact intermediate_value_Icc' hab hcont h
  rcases hex with ⟨θ, hθmem, hθeq⟩
  refine ⟨θ, hθmem, ?_⟩
  have hunit : EuclideanGeometry.unitDir (kappa2 r x y θ) =
      EuclideanGeometry.unitDir (thetaM x y / 2) := by
    rw [← hdir θ hθmem, hθeq]
  rcases kappa_eq_thetaM_div_two_implies hxy0 hr (hnondeg θ hθmem) hunit with hcos | hcos
  · exfalso
    rcases hdom with h | h
    · exact cos_ne_one_of_mem_Ioo_zero_two_pi (h hθmem) hcos
    · exact cos_ne_one_of_mem_Ioo_neg_two_pi_zero (h hθmem) hcos
  · exact hcos

/-- Upper-half-plane specialization of `tangent_angle_thetaM_between`: on `[a, b] ⊆ (0, 2π)`
when `0 < y`, an IVT crossing of `thetaM x y / 2` forces `thetaM x y ∈ Set.Icc a b`. -/
theorem thetaM_mem_Icc_of_tangent_angle_between_pos {x y r a b : ℝ} {k : ℝ → ℝ}
    (hy : 0 < y) (hr : r ≠ 0) (hab : a ≤ b) (hdom : Set.Icc a b ⊆ Set.Ioo 0 (2 * Real.pi))
    (hcont : ContinuousOn k (Set.Icc a b))
    (hnondeg : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.planarPoint x y ≠
        EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)))
    (hdir : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.unitDir (k θ) = EuclideanGeometry.unitDir (kappa2 r x y θ))
    (hcross : (k a ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k b) ∨
      (k b ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k a)) :
    thetaM x y ∈ Set.Icc a b := by
  have hxy0 : EuclideanGeometry.planarPoint x y ≠ 0 :=
    planarPoint_ne_zero_iff_sq_pos.mpr (by positivity)
  rcases tangent_angle_thetaM_between hxy0 hr hab (Or.inl hdom) hcont hnondeg hdir hcross with
    ⟨θ, hθmem, hcos⟩
  have heq : θ = thetaM x y :=
    eq_of_cos_sub_eq_one_of_mem_Ioo_zero_two_pi (hdom hθmem) (thetaM_mem_Ioo_of_pos hy) hcos
  rwa [← heq]

/-- Lower-half-plane specialization of `tangent_angle_thetaM_between`: on `[a, b] ⊆ (-2π, 0)`
when `y < 0`, an IVT crossing of `thetaM x y / 2` forces `thetaM x y ∈ Set.Icc a b`. -/
theorem thetaM_mem_Icc_of_tangent_angle_between_neg {x y r a b : ℝ} {k : ℝ → ℝ}
    (hy : y < 0) (hr : r ≠ 0) (hab : a ≤ b) (hdom : Set.Icc a b ⊆ Set.Ioo (-2 * Real.pi) 0)
    (hcont : ContinuousOn k (Set.Icc a b))
    (hnondeg : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.planarPoint x y ≠
        EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)))
    (hdir : ∀ θ ∈ Set.Icc a b,
      EuclideanGeometry.unitDir (k θ) = EuclideanGeometry.unitDir (kappa2 r x y θ))
    (hcross : (k a ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k b) ∨
      (k b ≤ thetaM x y / 2 ∧ thetaM x y / 2 ≤ k a)) :
    thetaM x y ∈ Set.Icc a b := by
  have hxy0 : EuclideanGeometry.planarPoint x y ≠ 0 := by
    rw [planarPoint_ne_zero_iff_sq_pos]
    have : 0 < y ^ 2 := sq_pos_of_neg hy
    positivity
  rcases tangent_angle_thetaM_between hxy0 hr hab (Or.inr hdom) hcont hnondeg hdir hcross with
    ⟨θ, hθmem, hcos⟩
  have heq : θ = thetaM x y :=
    eq_of_cos_sub_eq_one_of_mem_Ioo_neg_two_pi_zero (hdom hθmem) (thetaM_mem_Ioo_of_neg hy) hcos
  rwa [← heq]

/-! ### Dependent Radius Theorem -/

private lemma tangentRayPoint_neg_neg {x y r θ s : ℝ} :
    tangentRayPoint (-r) (-θ) s = EuclideanGeometry.planarPoint x (-y) ↔
      tangentRayPoint r θ s = EuclideanGeometry.planarPoint x y := by
  have half : ∀ {r' θ' y' : ℝ},
      tangentRayPoint (-r') (-θ') s = EuclideanGeometry.planarPoint x (-y') →
        tangentRayPoint r' θ' s = EuclideanGeometry.planarPoint x y' := by
    intro r' θ' y' h
    apply planar_ext
    · simpa [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero,
        Real.sin_neg, Real.cos_neg] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    · have p1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      simp only [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one,
        Real.sin_neg, Real.cos_neg] at p1 ⊢
      linarith
  exact ⟨half, fun h ↦ half (by simpa using h)⟩

private lemma d_st_neg_neg (x y r θ : ℝ) :
    (x - -r * Real.sin (-θ)) * Real.cos (-θ) +
        (-y - -r * (1 - Real.cos (-θ))) * Real.sin (-θ) =
      (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ := by
  simp only [Real.sin_neg, Real.cos_neg]; ring

private lemma tangentRayPoint_of_depRadius {x y θ : ℝ} (hcos : 1 - Real.cos θ ≠ 0) :
    let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y := by
  intro r d_st
  have hr : r * (1 - Real.cos θ) = x * Real.sin θ - y * Real.cos θ := by
    rw [show r = depRadius x y θ by rfl, depRadius_def]; exact div_mul_cancel₀ _ hcos
  apply planar_ext
  · rw [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero]
    dsimp only [d_st]
    linear_combination Real.sin θ * hr + x * Real.sin_sq_add_cos_sq θ
  · rw [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one]
    dsimp only [d_st]
    linear_combination -Real.cos θ * hr + (y - r) * Real.sin_sq_add_cos_sq θ

private lemma depRadius_polar_eq (x y : ℝ) {θ : ℝ} (hcos : 1 - Real.cos θ ≠ 0) :
    let α := Real.arctan2 y x
    let R := Real.sqrt (x ^ 2 + y ^ 2)
    let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    Real.sin (θ / 2) ≠ 0 ∧ r = R * Real.sin (θ - α) / (1 - Real.cos θ) ∧
      d_st = R * Real.sin (α - θ / 2) / Real.sin (θ / 2) := by
  intro α R r d_st
  have hxR : R * Real.cos α = x := Real.norm_mul_cos_arctan2 y x
  have hyR : R * Real.sin α = y := Real.norm_mul_sin_arctan2 y x
  have h1mc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hs_ne : Real.sin (θ / 2) ≠ 0 := by intro hs; apply hcos; rw [h1mc, hs]; ring
  have hr_eq : r = R * Real.sin (θ - α) / (1 - Real.cos θ) := by
    rw [show r = depRadius x y θ by rfl, depRadius_def]
    congr 1; rw [Real.sin_sub, ← hxR, ← hyR]; ring
  have hr_mul : r * (1 - Real.cos θ) = x * Real.sin θ - y * Real.cos θ := by
    rw [show r = depRadius x y θ by rfl, depRadius_def]; exact div_mul_cancel₀ _ hcos
  have hsin_th : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sin_two_mul (θ / 2)
  have hdst : d_st = R * Real.sin (α - θ / 2) / Real.sin (θ / 2) := by
    have h1 : d_st * (1 - Real.cos θ) = -x * (1 - Real.cos θ) + y * Real.sin θ := by
      dsimp only [d_st]
      linear_combination -Real.sin θ * hr_mul - x * Real.sin_sq_add_cos_sq θ
    have h2 : (-x * (1 - Real.cos θ) + y * Real.sin θ) * Real.sin (θ / 2) =
        R * Real.sin (α - θ / 2) * (1 - Real.cos θ) := by
      rw [h1mc, hsin_th, Real.sin_sub, ← hxR, ← hyR]; ring
    rw [← h1] at h2
    exact (eq_div_iff hs_ne).mpr (mul_right_cancel₀ hcos (by rwa [mul_right_comm] at h2))
  exact ⟨hs_ne, hr_eq, hdst⟩

private lemma sin_neg_of_Ioo_neg_pi_zero {u : ℝ} (hu1 : -Real.pi < u) (hu2 : u < 0) :
    Real.sin u < 0 := by
  rw [← neg_neg u, Real.sin_neg]
  exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma R_pos_of_arctan2_ne_zero {x y : ℝ} (h : Real.arctan2 y x ≠ 0) :
    0 < Real.sqrt (x ^ 2 + y ^ 2) := by
  refine Real.sqrt_pos.mpr (planarPoint_ne_zero_iff_sq_pos.mp fun h0 ↦ h ?_)
  have hx0 : x = 0 := by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
  have hy0 : y = 0 := by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0
  subst hx0; subst hy0; exact Real.arctan2_zero_zero

private lemma depRadius_spec_pos_thetaM {x y θ : ℝ} (h : ReachableByAngle x y θ)
    (htm : 0 < thetaM x y) :
    let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    0 < r * θ ∧ r * θ < 2 * Real.pi * |r| ∧ 0 ≤ d_st ∧
      tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y := by
  intro r d_st
  set α := Real.arctan2 y x; set R := Real.sqrt (x ^ 2 + y ^ 2)
  have hαpos : 0 < α := by rw [thetaM_def] at htm; linarith
  have hαle : α ≤ Real.pi := Real.arctan2_le_pi y x
  have hRpos : 0 < R := R_pos_of_arctan2_ne_zero hαpos.ne'
  have htm_eq : thetaM x y = 2 * α := rfl
  rcases h with ⟨habs, ⟨_, hcases⟩ | ⟨htm_neg, _⟩⟩
  · have hθ_lt : θ < 2 * Real.pi := (abs_lt.mp habs).2
    have hθ_gt : -2 * Real.pi < θ := by linarith [(abs_lt.mp habs).1]
    rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hθIoo : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith [htm_eq], hθ_lt⟩
      have h1mc : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_mem_Ioo (Or.inl hθIoo)
      rcases depRadius_polar_eq x y h1mc.ne' with ⟨_, hr_eq, hdst_eq⟩
      have hs_diff : 0 < Real.sin (θ - α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [htm_eq]) (by linarith [htm_eq, hθ_lt])
      have hrpos : 0 < r := by rw [show r = depRadius x y θ by rfl, hr_eq]; positivity
      have hs_half : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθIoo.1]) (by linarith [hθIoo.2])
      have hs_rem : 0 ≤ Real.sin (α - θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htm_eq]) (by linarith [htm_eq, hαle])
      have hdst_nn : 0 ≤ d_st := by dsimp only [d_st, r]; rw [hdst_eq]; positivity
      refine ⟨mul_pos hrpos hθIoo.1, ?_, hdst_nn, tangentRayPoint_of_depRadius h1mc.ne'⟩
      rw [abs_of_pos hrpos]; nlinarith
    · have hθIoo : θ ∈ Set.Ioo (-2 * Real.pi) 0 := ⟨hlo, by linarith [htm_eq, hαle]⟩
      have h1mc : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_mem_Ioo (Or.inr hθIoo)
      rcases depRadius_polar_eq x y h1mc.ne' with ⟨_, hr_eq, hdst_eq⟩
      have hs_diff : Real.sin (θ - α) < 0 := by
        rw [← Real.sin_add_two_pi (θ - α)]
        exact sin_neg_of_Ioo_neg_pi_zero (by linarith) (by linarith [htm_eq])
      have hrneg : r < 0 := by
        rw [show r = depRadius x y θ by rfl, hr_eq]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hRpos hs_diff) h1mc
      have hs_half : Real.sin (θ / 2) < 0 :=
        sin_neg_of_Ioo_neg_pi_zero (by linarith [hθIoo.1]) (by linarith [hθIoo.2])
      have hs_rem : Real.sin (α - θ / 2) < 0 := by
        have hshift : Real.sin (α - θ / 2) = -Real.sin (α - θ / 2 - Real.pi) := by
          conv_lhs => rw [show α - θ / 2 = (α - θ / 2 - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        rw [hshift]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [htm_eq])
          (by linarith [hαle, hθ_gt]))
      have hdst_nn : 0 ≤ d_st := by
        dsimp only [d_st, r]; rw [hdst_eq]
        exact (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hRpos hs_rem) hs_half).le
      refine ⟨mul_pos_of_neg_of_neg hrneg hθIoo.2, ?_, hdst_nn,
        tangentRayPoint_of_depRadius h1mc.ne'⟩
      rw [abs_of_neg hrneg]; nlinarith
  · exact False.elim (by linarith)

/-- Dependent radius specification: under `ReachableByAngle x y θ`, setting `r = depRadius x y θ`
yields a valid turn-to-bearing trajectory `(r, θ)` reaching `(x, y)` along its exit tangent ray
with nonnegative straight distance `d_st ≥ 0`. -/
theorem depRadius_spec {x y θ : ℝ} (h : ReachableByAngle x y θ) :
    let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    0 < r * θ ∧ r * θ < 2 * Real.pi * |r| ∧ 0 ≤ d_st ∧
      tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y := by
  rcases h with ⟨habs, ⟨htm_pos, hcases⟩ | ⟨htm_neg, hcases⟩⟩
  · exact depRadius_spec_pos_thetaM ⟨habs, Or.inl ⟨htm_pos, hcases⟩⟩ htm_pos
  · have hsym := (reachableByAngle_neg_neg x y θ).mpr ⟨habs, Or.inr ⟨htm_neg, hcases⟩⟩
    have hy0 : y ≠ 0 := by
      intro hy; subst hy
      have hnn : 0 ≤ Real.arctan2 0 x := Real.arctan2_nonneg_iff.mpr le_rfl
      rw [thetaM_def] at htm_neg; linarith
    have htm' : 0 < thetaM x (-y) := by rw [thetaM_neg_of_ne_zero hy0]; linarith
    rcases depRadius_spec_pos_thetaM hsym htm' with ⟨h1, h2, h3, h4⟩
    rw [depRadius_neg_neg] at h1 h2 h3 h4
    rw [d_st_neg_neg] at h4
    refine ⟨by linarith, by simpa [abs_neg] using h2,
      by linarith [d_st_neg_neg x y (depRadius x y θ) θ], tangentRayPoint_neg_neg.mp h4⟩

/-- Convenient coordinate equation for `tangentRayPoint` at `r = depRadius x y θ`. -/
theorem tangentRayPoint_depRadius {x y θ : ℝ} (h : ReachableByAngle x y θ) :
    let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y :=
  (depRadius_spec h).2.2.2

private lemma rtp_bounds_dichotomy {r θ : ℝ} (h1 : 0 < r * θ) (h2 : r * θ < 2 * Real.pi * |r|) :
    (0 < r ∧ θ ∈ Set.Ioo 0 (2 * Real.pi)) ∨ (r < 0 ∧ θ ∈ Set.Ioo (-2 * Real.pi) 0) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · right; rw [abs_of_neg hr] at h2; exact ⟨hr, by nlinarith, by nlinarith⟩
  · exfalso; simp at h1
  · left; rw [abs_of_pos hr] at h2; exact ⟨hr, by nlinarith, by nlinarith⟩

private lemma tangentRayPoint_solve_r_dst {x y r θ d_st : ℝ} (hcos : 1 - Real.cos θ ≠ 0)
    (hpt : tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y) :
    r = depRadius x y θ ∧
      d_st = (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ := by
  have hx : r * Real.sin θ + d_st * Real.cos θ = x := by
    simpa [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
  have hy : r * (1 - Real.cos θ) + d_st * Real.sin θ = y := by
    simpa [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
  refine ⟨?_, ?_⟩
  · rw [depRadius_def, eq_div_iff hcos, ← hx, ← hy]
    linear_combination -r * Real.sin_sq_add_cos_sq θ
  · rw [← hx, ← hy]
    linear_combination -d_st * Real.sin_sq_add_cos_sq θ

private lemma depRadius_unique_pos_alpha {x y r θ d_st : ℝ} (h1 : 0 < r * θ)
    (h2 : r * θ < 2 * Real.pi * |r|) (hd : 0 ≤ d_st)
    (hpt : tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y)
    (hαpos : 0 < Real.arctan2 y x) :
    r = depRadius x y θ ∧ ReachableByAngle x y θ := by
  have hdic := rtp_bounds_dichotomy h1 h2
  have h1mc : 0 < 1 - Real.cos θ :=
    one_sub_cos_pos_of_mem_Ioo (by rcases hdic with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto)
  rcases tangentRayPoint_solve_r_dst h1mc.ne' hpt with ⟨hr_eq, hd_eq⟩
  refine ⟨hr_eq, ?_⟩
  set α := Real.arctan2 y x; set R := Real.sqrt (x ^ 2 + y ^ 2)
  have hαle : α ≤ Real.pi := Real.arctan2_le_pi y x
  have hRpos : 0 < R := R_pos_of_arctan2_ne_zero hαpos.ne'
  rcases depRadius_polar_eq x y h1mc.ne' with ⟨_, hr_pol, hdst_pol⟩
  rw [← hr_eq] at hr_pol hdst_pol; rw [← hd_eq] at hdst_pol
  have habs : |θ| < 2 * Real.pi := by
    rcases hdic with ⟨_, hθ⟩ | ⟨_, hθ⟩ <;> exact abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨habs, Or.inl ⟨by rw [thetaM_def]; linarith, ?_⟩⟩
  rw [show thetaM x y = 2 * α from rfl]
  have hmul_pol : r * (1 - Real.cos θ) = R * Real.sin (θ - α) := by
    rw [hr_pol, div_mul_cancel₀ _ h1mc.ne']
  rcases hdic with ⟨hrpos, hθ⟩ | ⟨hrneg, hθ⟩
  · left
    have hmul_pos : 0 < R * Real.sin (θ - α) := by nlinarith [hmul_pol]
    have hsin_pos : 0 < Real.sin (θ - α) := pos_of_mul_pos_right hmul_pos hRpos.le
    have hdiff_pos : 0 < θ - α := by
      by_contra hle; push Not at hle
      have : Real.sin (θ - α) ≤ 0 := by
        rw [← neg_neg (θ - α), Real.sin_neg]
        exact neg_nonpos.mpr
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1, hαle]))
      linarith
    have hs_half : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have hs_rem : 0 ≤ Real.sin (α - θ / 2) := by
      have hmul : d_st * Real.sin (θ / 2) = R * Real.sin (α - θ / 2) := by
        rw [hdst_pol, div_mul_cancel₀ _ (ne_of_gt hs_half)]
      have hmul_nn : 0 ≤ R * Real.sin (α - θ / 2) := by nlinarith [hmul]
      exact nonneg_of_mul_nonneg_right hmul_nn hRpos
    have hle2α : θ ≤ 2 * α := by
      by_contra hgt; push Not at hgt
      linarith [sin_neg_of_Ioo_neg_pi_zero (by linarith [hθ.2]) (by linarith : α - θ / 2 < 0)]
    exact ⟨by linarith, hle2α⟩
  · right
    have hmul_neg : R * Real.sin (θ - α) < 0 := by nlinarith [hmul_pol]
    have hsin_neg : Real.sin (θ - α) < 0 := neg_of_mul_neg_right hmul_neg hRpos.le
    have hs_half : Real.sin (θ / 2) < 0 :=
      sin_neg_of_Ioo_neg_pi_zero (by linarith [hθ.1]) (by linarith [hθ.2])
    have hs_rem : Real.sin (α - θ / 2) ≤ 0 := by
      have hmul : d_st * Real.sin (θ / 2) = R * Real.sin (α - θ / 2) := by
        rw [hdst_pol, div_mul_cancel₀ _ (ne_of_lt hs_half)]
      have hmul_np : R * Real.sin (α - θ / 2) ≤ 0 := by nlinarith [hmul]
      exact nonpos_of_mul_nonpos_right hmul_np hRpos
    have hge_pi : Real.pi ≤ α - θ / 2 := by
      by_contra hlt; push Not at hlt
      linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) hlt]
    have hlt_a : θ < α - 2 * Real.pi := by
      by_contra hge; push Not at hge
      by_cases hgt : -Real.pi < θ - α
      · linarith [hge_pi, hαle]
      · push Not at hgt
        have : 0 ≤ Real.sin (θ - α) := by
          rw [← Real.sin_add_two_pi (θ - α)]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
    exact ⟨hθ.1, by linarith⟩

/-- Converse uniqueness for `depRadius`: any turn-to-bearing trajectory `(r, θ)` with
`0 < r * θ < 2π * |r|` reaching `(x, y)` at straight distance `d_st ≥ 0` satisfies
`r = depRadius x y θ` and `ReachableByAngle x y θ`. -/
theorem depRadius_unique {x y r θ d_st : ℝ} (h1 : 0 < r * θ)
    (h2 : r * θ < 2 * Real.pi * |r|) (hd : 0 ≤ d_st)
    (hpt : tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y) :
    r = depRadius x y θ ∧ ReachableByAngle x y θ := by
  have hdic := rtp_bounds_dichotomy h1 h2
  have h1mc : 0 < 1 - Real.cos θ :=
    one_sub_cos_pos_of_mem_Ioo (by rcases hdic with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto)
  rcases tangentRayPoint_solve_r_dst h1mc.ne' hpt with ⟨hr_eq, hd_eq⟩
  have hr_ne : r ≠ 0 := by rintro rfl; simp at h1
  have hxy_ne0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
    exact hr_ne (hr_eq.trans (by simp [depRadius_def]))
  have hα_ne0 : Real.arctan2 y x ≠ 0 := by
    intro hα
    rcases Real.arctan2_eq_zero_iff.mp hα with ⟨hx_nn, rfl⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (fun h0 ↦ by subst h0; simp at hxy_ne0)
    rcases depRadius_polar_eq x 0 h1mc.ne' with ⟨hs, _, hdst_pol⟩
    have hR : Real.sqrt (x ^ 2 + 0 ^ 2) = x := by simp [Real.sqrt_sq hx_pos.le]
    rw [← hr_eq, ← hd_eq, hα, hR, zero_sub, Real.sin_neg] at hdst_pol
    have : d_st = -x := by rw [hdst_pol]; field_simp [hs]
    linarith
  rcases lt_or_gt_of_ne hα_ne0 with hα_neg | hα_pos
  · have hy_neg : y < 0 := by
      by_contra h; push Not at h
      have hnn : 0 ≤ Real.arctan2 y x := Real.arctan2_nonneg_iff.mpr h
      linarith
    have hα' : 0 < Real.arctan2 (-y) x := by
      have := thetaM_neg_of_ne_zero (x := x) hy_neg.ne
      rw [thetaM_def, thetaM_def] at this; linarith
    rcases depRadius_unique_pos_alpha (by linarith : 0 < (-r) * (-θ))
        (by simpa [abs_neg] using h2) hd (tangentRayPoint_neg_neg.mpr hpt) hα' with ⟨hr', hrch'⟩
    rw [depRadius_neg_neg] at hr'
    exact ⟨by linarith, (reachableByAngle_neg_neg x y θ).mp hrch'⟩
  · exact depRadius_unique_pos_alpha h1 h2 hd hpt hα_pos

/-- Source erratum witness for `ReachableByAnglePaper`: at `(x, y, θ) = (-1, 0, 2π)`, the
source reachability predicate holds (`thetaM (-1) 0 = 2π`), yet `1 - cos (2π) = 0` and no
turn-to-bearing trajectory `(r, 2π)` with `0 < r * (2π) < 2π * |r|` can reach `(-1, 0)` at
straight distance `s ≥ 0`. -/
theorem reachableByAnglePaper_erratum_witness :
    ReachableByAnglePaper (-1) 0 (2 * Real.pi) ∧
      1 - Real.cos (2 * Real.pi) = 0 ∧
      ¬ ∃ r s : ℝ, 0 < r * (2 * Real.pi) ∧ r * (2 * Real.pi) < 2 * Real.pi * |r| ∧ 0 ≤ s ∧
        tangentRayPoint r (2 * Real.pi) s = EuclideanGeometry.planarPoint (-1) 0 := by
  have htm : thetaM (-1) 0 = 2 * Real.pi := by
    rw [thetaM_def, Real.arctan2_eq_pi_iff.mpr ⟨by norm_num, rfl⟩]
  refine ⟨Or.inl ⟨by rw [htm]; positivity, Or.inl ⟨by rw [htm]; linarith [Real.pi_pos],
    by rw [htm]⟩⟩, by simp, ?_⟩
  rintro ⟨r, _, h1, h2, _, _⟩
  have hrpos : 0 < r := by nlinarith [Real.pi_pos]
  rw [abs_of_pos hrpos] at h2; linarith

/-! ### Dependent Approach Angle Theorem -/

private lemma depAngle_tangent_alg {x y r t s : ℝ}
    (hquad : (2 * r - y) * t ^ 2 - 2 * x * t + y = 0) (hs : x - (2 * r - y) * t = s)
    {θ : ℝ} (hsin : Real.sin θ = 2 * t / (1 + t ^ 2))
    (hcos : Real.cos θ = (1 - t ^ 2) / (1 + t ^ 2)) :
    x - r * Real.sin θ = s * Real.cos θ ∧ y - r * (1 - Real.cos θ) = s * Real.sin θ := by
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  rw [hsin, hcos, ← hs]
  constructor <;> [field_simp [h1t]; field_simp [h1t]] <;>
    first | linear_combination -t * hquad | linear_combination hquad

private lemma sin_cos_two_mul_arctan_add_two_pi {t : ℝ} {k : ℤ} :
    Real.sin (2 * Real.arctan t + k * (2 * Real.pi)) = 2 * t / (1 + t ^ 2) ∧
      Real.cos (2 * Real.arctan t + k * (2 * Real.pi)) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · rw [Real.sin_add_int_mul_two_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp [hne]; rw [hsq]
  · rw [Real.cos_add_int_mul_two_pi, Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan]
    field_simp [hne]; rw [hsq]

private lemma reachableByRadius_disc_nonneg {x y r : ℝ} (h : ReachableByRadius x y r) :
    0 ≤ x ^ 2 - (2 * r - y) * y := by
  rcases h with ⟨_, ⟨hy, hr⟩ | ⟨rfl, _⟩ | ⟨hy, hr⟩⟩
  · rw [radiusM_def] at hr; have := (le_div_iff₀ (by positivity : 0 < 2 * y)).mp hr; linarith
  · simp [sq_nonneg]
  · rw [radiusM_def] at hr; have := (div_le_iff_of_neg (by linarith)).mp hr; linarith

private lemma tangentRayPoint_eq_trig_inj {x y r θ₁ θ₂ d₁ d₂ : ℝ}
    (h1a : 0 < r * θ₁) (h2a : r * θ₁ < 2 * Real.pi * |r|) (hd₁ : 0 ≤ d₁)
    (hp₁ : tangentRayPoint r θ₁ d₁ = EuclideanGeometry.planarPoint x y)
    (h1b : 0 < r * θ₂) (h2b : r * θ₂ < 2 * Real.pi * |r|) (hd₂ : 0 ≤ d₂)
    (hp₂ : tangentRayPoint r θ₂ d₂ = EuclideanGeometry.planarPoint x y) : θ₁ = θ₂ := by
  have coords : ∀ {θ d : ℝ}, tangentRayPoint r θ d = EuclideanGeometry.planarPoint x y →
      r * Real.sin θ + d * Real.cos θ = x ∧ r * (1 - Real.cos θ) + d * Real.sin θ = y := by
    intro θ d hp
    refine ⟨?_, ?_⟩
    · simpa [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hp
    · simpa [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hp
  rcases coords hp₁ with ⟨hxa, hya⟩; rcases coords hp₂ with ⟨hxb, hyb⟩
  have hr_ne : r ≠ 0 := by rintro rfl; simp at h1a
  have hsq1 : x ^ 2 + y ^ 2 - 2 * r * y = d₁ ^ 2 := by
    rw [← hxa, ← hya]; linear_combination (d₁ ^ 2 + r ^ 2) * Real.sin_sq_add_cos_sq θ₁
  have hsq2 : x ^ 2 + y ^ 2 - 2 * r * y = d₂ ^ 2 := by
    rw [← hxb, ← hyb]; linear_combination (d₂ ^ 2 + r ^ 2) * Real.sin_sq_add_cos_sq θ₂
  have hd_eq : d₁ = d₂ := by nlinarith
  subst hd_eq
  have hdet : 0 < d₁ ^ 2 + r ^ 2 := by positivity
  have hcs : ∀ {θ : ℝ}, r * Real.sin θ + d₁ * Real.cos θ = x →
      r * (1 - Real.cos θ) + d₁ * Real.sin θ = y →
      (d₁ ^ 2 + r ^ 2) * Real.cos θ = d₁ * x - r * (y - r) ∧
        (d₁ ^ 2 + r ^ 2) * Real.sin θ = r * x + d₁ * (y - r) := fun hx hy ↦
    ⟨by rw [← hx, ← hy]; ring, by rw [← hx, ← hy]; ring⟩
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by
      linarith [(hcs hxa hya).1, (hcs hxb hyb).1])).resolve_left hdet.ne')
  have hsin_eq : Real.sin θ₁ = Real.sin θ₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by
      linarith [(hcs hxa hya).2, (hcs hxb hyb).2])).resolve_left hdet.ne')
  rcases rtp_bounds_dichotomy h1a h2a with ⟨_, hθ1⟩ | ⟨_, hθ1⟩ <;>
    rcases rtp_bounds_dichotomy h1b h2b with ⟨_, hθ2⟩ | ⟨_, hθ2⟩
  · exact eq_of_cos_eq_of_sin_eq_of_mem_Ioo_zero_two_pi hθ1 hθ2 hcos_eq hsin_eq
  · exfalso; linarith
  · exfalso; linarith
  · exact eq_of_cos_eq_of_sin_eq_of_mem_Ioo_neg_two_pi_zero hθ1 hθ2 hcos_eq hsin_eq

private lemma phaseCorr_pos_cases {x y r s : ℝ} (h : ReachableByRadius x y r) (hrpos : 0 < r)
    (h2ry : 2 * r - y ≠ 0) (hs_nn : 0 ≤ s) (hs_sq : s ^ 2 = x ^ 2 - (2 * r - y) * y) :
    let t := (x - s) / (2 * r - y)
    (phaseCorr x y r = 0 ∧ 0 < t) ∨ (phaseCorr x y r = 2 * Real.pi ∧ t < 0) := by
  intro t
  have hpc0 :
      ((0 < r ∧ ((0 < x ∧ 0 < y) ∨ (x ≤ 0 ∧ 2 * r < y))) ∨
          (r < 0 ∧ ((0 < x ∧ y < 0) ∨ (x ≤ 0 ∧ y < 2 * r)))) ∨
        (0 < r ∧ ((0 ≤ x ∧ y < 0) ∨ (x < 0 ∧ y < 2 * r))) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_or_gt_of_ne h2ry with hlt | hgt
      · exact Or.inl (Or.inl ⟨hrpos, Or.inr ⟨hx.le, by linarith⟩⟩)
      · exact Or.inr ⟨hrpos, Or.inr ⟨hx, by linarith⟩⟩
    · rcases h.2 with ⟨hy, hr⟩ | ⟨hy, hx'⟩ | ⟨hy, _⟩
      · rw [radiusM_def] at hr
        have hle := (le_div_iff₀ (by positivity : 0 < 2 * y)).mp hr
        exact Or.inl (Or.inl ⟨hrpos, Or.inr ⟨le_rfl,
          lt_of_le_of_ne (by nlinarith) (fun e ↦ h2ry (by linarith))⟩⟩)
      · linarith
      · exact Or.inr ⟨hrpos, Or.inl ⟨le_rfl, hy⟩⟩
    · rcases h.2 with ⟨hy, _⟩ | ⟨hy, hx'⟩ | ⟨hy, _⟩
      · exact Or.inl (Or.inl ⟨hrpos, Or.inl ⟨hx, hy⟩⟩)
      · linarith
      · exact Or.inr ⟨hrpos, Or.inl ⟨hx.le, hy⟩⟩
  rcases hpc0 with h0 | hpos
  · refine Or.inl ⟨by unfold phaseCorr; simp [h0], ?_⟩
    rcases h0 with ⟨_, ⟨hx, hy⟩ | ⟨hx, h2ry'⟩⟩ | ⟨hr', _⟩
    · rcases lt_or_gt_of_ne h2ry with hlt | hgt
      · have : x ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
        exact div_pos_of_neg_of_neg (by nlinarith [hs_nn, hx]) hlt
      · have : s ^ 2 < x ^ 2 := by rw [hs_sq]; nlinarith
        exact div_pos (by nlinarith [hs_nn, hx]) hgt
    · have : x ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      exact div_pos_of_neg_of_neg (by nlinarith [hs_nn, sq_nonneg x]) (by linarith)
    · linarith
  · have hnot0 : ¬ ((0 < r ∧ ((0 < x ∧ 0 < y) ∨ (x ≤ 0 ∧ 2 * r < y))) ∨
        (r < 0 ∧ ((0 < x ∧ y < 0) ∨ (x ≤ 0 ∧ y < 2 * r)))) := by
      rintro (⟨_, ⟨hx, hy⟩ | ⟨hx, h2ry'⟩⟩ | ⟨hr', _⟩) <;>
        rcases hpos.2 with ⟨_, hy'⟩ | ⟨hx', h2ry'⟩ <;> linarith
    have hpcv : phaseCorr x y r = 2 * Real.pi := by
      unfold phaseCorr; split_ifs with c0
      · exact False.elim (hnot0 c0)
      · rfl
    refine Or.inr ⟨hpcv, ?_⟩
    rcases hpos.2 with ⟨hx, hy⟩ | ⟨hx, h2ry'⟩
    · have : x ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      exact div_neg_of_neg_of_pos (by nlinarith [hs_nn, hx]) (by linarith)
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)

private lemma depAngle_spec_of_pos {x y r : ℝ} (h : ReachableByRadius x y r) (hrpos : 0 < r) :
    let θ := depAngle x y r
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    0 < r * θ ∧ r * θ < 2 * Real.pi * |r| ∧ ReachableByAngle x y θ ∧ depRadius x y θ = r ∧
      0 ≤ d_st ∧ tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y ∧
      (x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2 = x ^ 2 - (2 * r - y) * y := by
  intro θ d_st
  have hdisc : 0 ≤ x ^ 2 - (2 * r - y) * y := reachableByRadius_disc_nonneg h
  set s := Real.sqrt (x ^ 2 - (2 * r - y) * y)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = x ^ 2 - (2 * r - y) * y := Real.sq_sqrt hdisc
  have hgeom : θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      x - r * Real.sin θ = s * Real.cos θ ∧ y - r * (1 - Real.cos θ) = s * Real.sin θ := by
    by_cases h2ry : 2 * r - y = 0
    · have hy_eq : y = 2 * r := by linarith
      by_cases hxpos : 0 < x
      · have hθ_eq : θ = 2 * Real.arctan (y / (2 * x)) := by simp [θ, depAngle, h2ry, hxpos]
        have htpos : 0 < y / (2 * x) := div_pos (by linarith) (by linarith)
        have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) := by
          rw [hθ_eq]; exact ⟨by linarith [Real.arctan_pos.mpr htpos],
            by linarith [Real.arctan_lt_pi_div_two (y / (2 * x)), Real.pi_pos]⟩
        have hsc := sin_cos_two_mul_arctan_add_two_pi (t := y / (2 * x)) (k := 0)
        rw [Int.cast_zero, zero_mul, add_zero, ← hθ_eq] at hsc
        have hs_eq : s = x := by
          rw [show s = Real.sqrt (x ^ 2) by simp [s, h2ry], Real.sqrt_sq hxpos.le]
        exact ⟨hθ_mem, depAngle_tangent_alg (by rw [h2ry]; field_simp [hxpos.ne']; ring)
          (by rw [h2ry, hs_eq]; ring) hsc.1 hsc.2⟩
      · have hxle : x ≤ 0 := not_lt.mp hxpos
        have hθ_eq : θ = Real.pi := by simp [θ, depAngle, h2ry, hxpos, hrpos]
        have hs_eq : s = -x := by
          rw [show s = Real.sqrt (x ^ 2) by simp [s, h2ry], Real.sqrt_sq_eq_abs,
            abs_of_nonpos hxle]
        rw [hθ_eq]; refine ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
          by rw [Real.sin_pi, Real.cos_pi, hs_eq]; ring,
          by rw [Real.cos_pi, Real.sin_pi, hy_eq]; ring⟩
    · set t := (x - s) / (2 * r - y)
      have hq : (2 * r - y) * t ^ 2 - 2 * x * t + y = 0 := by
        dsimp only [t]; field_simp [h2ry]; linear_combination hs_sq
      have hlin : x - (2 * r - y) * t = s := by dsimp only [t]; field_simp [h2ry]; ring
      have hθ_eq : θ = 2 * Real.arctan t + phaseCorr x y r := by
        dsimp only [θ, t, s]; simp [depAngle, h2ry]
      rcases phaseCorr_pos_cases h hrpos h2ry hs_nn hs_sq with ⟨hpcv, htpos⟩ | ⟨hpcv, htneg⟩
      · have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) := by
          rw [hθ_eq, hpcv, add_zero]; exact ⟨by linarith [Real.arctan_pos.mpr htpos],
            by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩
        have hsc := sin_cos_two_mul_arctan_add_two_pi (t := t) (k := 0)
        rw [Int.cast_zero, zero_mul, add_zero, show 2 * Real.arctan t = θ by linarith] at hsc
        exact ⟨hθ_mem, depAngle_tangent_alg hq hlin hsc.1 hsc.2⟩
      · have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) := by
          rw [hθ_eq, hpcv]; exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
            by linarith [Real.arctan_lt_zero.mpr htneg]⟩
        have hsc := sin_cos_two_mul_arctan_add_two_pi (t := t) (k := 1)
        rw [Int.cast_one, one_mul, ← hpcv, ← hθ_eq] at hsc
        exact ⟨hθ_mem, depAngle_tangent_alg hq hlin hsc.1 hsc.2⟩
  rcases hgeom with ⟨hθ_mem, hx_eq, hy_eq⟩
  have hdst_eq : d_st = s := by
    dsimp only [d_st]; rw [hx_eq, hy_eq]; linear_combination s * Real.sin_sq_add_cos_sq θ
  have hpt : tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y :=
    planar_ext
      (by rw [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero, hdst_eq]
          linarith [hx_eq])
      (by rw [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one, hdst_eq]
          linarith [hy_eq])
  have h1 : 0 < r * θ := mul_pos hrpos hθ_mem.1
  have h2 : r * θ < 2 * Real.pi * |r| := by rw [abs_of_pos hrpos]; nlinarith [hθ_mem.2]
  have huniq := depRadius_unique h1 h2 (by linarith) hpt
  have hseg : (x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2 =
      x ^ 2 - (2 * r - y) * y := by
    rw [hx_eq, hy_eq]; linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ + hs_sq
  exact ⟨h1, h2, huniq.2, huniq.1.symm, by linarith, hpt, hseg⟩

/-- Dependent approach angle specification: under `ReachableByRadius x y r`, setting
`θ = depAngle x y r` produces a valid turn-to-bearing trajectory `(r, θ)` satisfying
`0 < r * θ < 2π * |r|`, `ReachableByAngle x y θ`, `depRadius x y θ = r`, and reaching `(x, y)`
along the tangent ray with `d_st ≥ 0`. -/
theorem depAngle_spec {x y r : ℝ} (h : ReachableByRadius x y r) :
    let θ := depAngle x y r
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    0 < r * θ ∧ r * θ < 2 * Real.pi * |r| ∧ ReachableByAngle x y θ ∧ depRadius x y θ = r ∧
      0 ≤ d_st ∧ tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y := by
  rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
  · have hpos := depAngle_spec_of_pos ((reachableByRadius_neg_neg x y r).mpr h) (neg_pos.mpr hrneg)
    dsimp only at hpos; rw [depAngle_neg_neg] at hpos
    rcases hpos with ⟨h1, h2, hreach, hrad, hdst_nn, hpt, _⟩
    rw [depRadius_neg_neg] at hrad; rw [d_st_neg_neg] at hpt
    refine ⟨by linarith, by simpa [abs_neg] using h2,
      (reachableByAngle_neg_neg x y _).mp hreach, by linarith,
      by linarith [d_st_neg_neg x y r (depAngle x y r)], tangentRayPoint_neg_neg.mp hpt⟩
  · exact False.elim (h.1 rfl)
  · have hpos := depAngle_spec_of_pos h hrpos
    exact ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2.1⟩

/-- Converse uniqueness for `depAngle`: any turn-to-bearing trajectory `(r, θ)` with
`0 < r * θ < 2π * |r|` reaching `(x, y)` at straight distance `d_st ≥ 0` satisfies
`ReachableByRadius x y r` and `θ = depAngle x y r`. -/
theorem depAngle_unique {x y r θ d_st : ℝ} (h1 : 0 < r * θ)
    (h2 : r * θ < 2 * Real.pi * |r|) (hd : 0 ≤ d_st)
    (hpt : tangentRayPoint r θ d_st = EuclideanGeometry.planarPoint x y) :
    ReachableByRadius x y r ∧ θ = depAngle x y r := by
  have hx : r * Real.sin θ + d_st * Real.cos θ = x := by
    simpa [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
  have hy : r * (1 - Real.cos θ) + d_st * Real.sin θ = y := by
    simpa [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
  have hr_ne : r ≠ 0 := by rintro rfl; simp at h1
  have hsq_id : x ^ 2 + y ^ 2 - 2 * r * y = d_st ^ 2 := by
    rw [← hx, ← hy]; linear_combination (d_st ^ 2 + r ^ 2) * Real.sin_sq_add_cos_sq θ
  have hreach_r : ReachableByRadius x y r := by
    refine ⟨hr_ne, ?_⟩
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · right; right; refine ⟨hy_neg, ?_⟩
      rw [radiusM_def, div_le_iff_of_neg (by linarith)]; nlinarith [sq_nonneg d_st]
    · right; left; refine ⟨rfl, ?_⟩
      have htm_pos : 0 < thetaM x 0 := by
        rcases (depRadius_unique h1 h2 hd hpt).2.2 with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · exact hpos
        · exfalso
          have hnn : 0 ≤ Real.arctan2 0 x := Real.arctan2_nonneg_iff.mpr le_rfl
          rw [thetaM_def] at hneg; linarith
      by_contra hx_nn; push Not at hx_nn
      rw [thetaM_def, Real.arctan2_eq_zero_iff.mpr ⟨hx_nn, rfl⟩] at htm_pos; linarith
    · left; refine ⟨hy_pos, ?_⟩
      rw [radiusM_def, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg d_st]
  have hspec := depAngle_spec hreach_r
  dsimp only at hspec
  exact ⟨hreach_r, tangentRayPoint_eq_trig_inj h1 h2 hd hpt hspec.1 hspec.2.1 hspec.2.2.2.2.1
    hspec.2.2.2.2.2⟩

/-- Source erratum witness for the partial phase-correction cases: `(1, -1, -1)` is reachable yet
satisfies none of the three source branch predicates (`phaseCorrPaper 1 (-1) (-1) = none`), while
`(-1, -1, -1)` is reachable and satisfies both the `0` and `-2π` source branches, with the `0`
branch producing a negative product `r * θ < 0`. -/
theorem phaseCorrPaper_erratum_witness :
    (ReachableByRadius 1 (-1) (-1) ∧ ¬ phaseCorrPaperZero 1 (-1) (-1) ∧
      ¬ phaseCorrPaperPos 1 (-1) (-1) ∧ ¬ phaseCorrPaperNeg 1 (-1) (-1) ∧
      phaseCorrPaper 1 (-1) (-1) = none) ∧
    (ReachableByRadius (-1) (-1) (-1) ∧ phaseCorrPaperZero (-1) (-1) (-1) ∧
      phaseCorrPaperNeg (-1) (-1) (-1) ∧ phaseCorrPaper (-1) (-1) (-1) = some 0 ∧
      (-1 : ℝ) * (2 * Real.arctan
        (((-1 : ℝ) - Real.sqrt ((-1 : ℝ) ^ 2 - (2 * (-1 : ℝ) - (-1 : ℝ)) * (-1 : ℝ))) /
          (2 * (-1 : ℝ) - (-1 : ℝ))) + 0) < 0) := by
  have hr1 : ReachableByRadius 1 (-1) (-1) :=
    ⟨by norm_num, Or.inr (Or.inr ⟨by norm_num, by rw [radiusM_def]; norm_num⟩)⟩
  have hr2 : ReachableByRadius (-1) (-1) (-1) :=
    ⟨by norm_num, Or.inr (Or.inr ⟨by norm_num, by rw [radiusM_def]; norm_num⟩)⟩
  have hp0_1 : ¬ phaseCorrPaperZero 1 (-1) (-1) := by rw [phaseCorrPaperZero]; norm_num
  have hpp_1 : ¬ phaseCorrPaperPos 1 (-1) (-1) := by rw [phaseCorrPaperPos]; norm_num
  have hpn_1 : ¬ phaseCorrPaperNeg 1 (-1) (-1) := by rw [phaseCorrPaperNeg]; norm_num
  have hp0_2 : phaseCorrPaperZero (-1) (-1) (-1) := by rw [phaseCorrPaperZero]; norm_num
  exact ⟨⟨hr1, hp0_1, hpp_1, hpn_1, by unfold phaseCorrPaper; simp [hp0_1, hpp_1, hpn_1]⟩,
    ⟨hr2, hp0_2, by rw [phaseCorrPaperNeg]; norm_num, by unfold phaseCorrPaper; simp [hp0_2],
     by norm_num [Real.pi_pos]⟩⟩

/-! ### Straight Segment Identity, Path Length, and Boundary Limits -/

/-- Squared straight-segment identity for the dependent approach angle: under
`ReachableByRadius x y r`, the squared straight distance from `(r sin θ, r (1 - cos θ))` at
`θ = depAngle x y r` to `(x, y)` equals `x ^ 2 - (2 * r - y) * y`. -/
theorem straight_segment_sq_eq {x y r : ℝ} (h : ReachableByRadius x y r) :
    (x - r * Real.sin (depAngle x y r)) ^ 2 +
        (y - r * (1 - Real.cos (depAngle x y r))) ^ 2 =
      x ^ 2 - (2 * r - y) * y := by
  rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
  · have hpos := (depAngle_spec_of_pos ((reachableByRadius_neg_neg x y r).mpr h)
      (neg_pos.mpr hrneg)).2.2.2.2.2.2
    rw [depAngle_neg_neg, Real.sin_neg, Real.cos_neg] at hpos; linarith [hpos]
  · exact False.elim (h.1 rfl)
  · exact (depAngle_spec_of_pos h hrpos).2.2.2.2.2.2

/-- Straight-segment distance formula under `ReachableByRadius x y r`. -/
theorem straight_segment_eq_sqrt {x y r : ℝ} (h : ReachableByRadius x y r) :
    Real.sqrt ((x - r * Real.sin (depAngle x y r)) ^ 2 +
        (y - r * (1 - Real.cos (depAngle x y r))) ^ 2) =
      Real.sqrt (x ^ 2 - (2 * r - y) * y) := by
  rw [straight_segment_sq_eq h]

/-- Total path-length evaluation along `θ = depAngle x y r` under `ReachableByRadius x y r`. -/
theorem pathLength_depAngle_eq {x y r : ℝ} (h : ReachableByRadius x y r) :
    pathLength x y (depAngle x y r) r =
      r * depAngle x y r + Real.sqrt (x ^ 2 - (2 * r - y) * y) := by
  rw [pathLength_def, straight_segment_eq_sqrt h]

/-- Boundary evaluation of `depRadius`: at `θ = thetaM x y` for `y ≠ 0`,
`depRadius x y (thetaM x y) = radiusM x y`. -/
theorem depRadius_thetaM_eq_radiusM {x y : ℝ} (hy : y ≠ 0) :
    depRadius x y (thetaM x y) = radiusM x y := by
  set α := Real.arctan2 y x; set R := Real.sqrt (x ^ 2 + y ^ 2)
  have hxR : x = R * Real.cos α := (Real.norm_mul_cos_arctan2 y x).symm
  have hyR : y = R * Real.sin α := (Real.norm_mul_sin_arctan2 y x).symm
  have hsq : x ^ 2 + y ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hsin_ne : Real.sin α ≠ 0 := fun h0 ↦ hy (by rw [hyR, h0, mul_zero])
  have h1mc : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination -2 * Real.sin_sq_add_cos_sq α
  have hnum : x * Real.sin (2 * α) - y * Real.cos (2 * α) = R * Real.sin α := by
    nth_rw 1 [hxR]; nth_rw 1 [hyR]
    rw [Real.sin_two_mul, Real.cos_two_mul']
    linear_combination R * Real.sin α * Real.sin_sq_add_cos_sq α
  have hrad : (x ^ 2 + y ^ 2) / (2 * y) = R / (2 * Real.sin α) := by
    rw [hsq]; nth_rw 1 [hyR]; field_simp [hsin_ne]
  rw [thetaM_def, depRadius_def, radiusM_def]
  change (x * Real.sin (2 * α) - y * Real.cos (2 * α)) / (1 - Real.cos (2 * α)) =
    (x ^ 2 + y ^ 2) / (2 * y)
  rw [hnum, h1mc, hrad]; field_simp [hsin_ne]

/-- Boundary evaluation of `depAngle`: at the limiting radius `r = radiusM x y` for `y ≠ 0`,
`depAngle x y (radiusM x y) = thetaM x y`. -/
theorem depAngle_radiusM_eq_thetaM {x y : ℝ} (hy : y ≠ 0) :
    depAngle x y (radiusM x y) = thetaM x y := by
  suffices hpos : ∀ y' : ℝ, 0 < y' → depAngle x y' (radiusM x y') = thetaM x y' by
    rcases lt_or_gt_of_ne hy with hyneg | hypos
    · have h := hpos (-y) (neg_pos.mpr hyneg)
      rw [radiusM_neg, depAngle_neg_neg, thetaM_neg_of_ne_zero hy] at h; linarith
    · exact hpos y hypos
  intro y' hy'
  set r := radiusM x y'; set θ := thetaM x y'
  have hrpos : 0 < r := by rw [show r = radiusM x y' by rfl, radiusM_def]; positivity
  have hθmem : θ ∈ Set.Ioo 0 (2 * Real.pi) := thetaM_mem_Ioo_of_pos hy'
  have h1 : 0 < r * θ := mul_pos hrpos hθmem.1
  have h2 : r * θ < 2 * Real.pi * |r| := by rw [abs_of_pos hrpos]; nlinarith [hθmem.2]
  have hpt : tangentRayPoint r θ 0 = EuclideanGeometry.planarPoint x y' := by
    set α := Real.arctan2 y' x; set R := Real.sqrt (x ^ 2 + y' ^ 2)
    have hxR : x = R * Real.cos α := (Real.norm_mul_cos_arctan2 y' x).symm
    have hyR : y' = R * Real.sin α := (Real.norm_mul_sin_arctan2 y' x).symm
    have hsq : x ^ 2 + y' ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hsin_ne : Real.sin α ≠ 0 := fun h0 ↦ hy'.ne' (by rw [hyR, h0, mul_zero])
    have h1mc : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul]; linear_combination -2 * Real.sin_sq_add_cos_sq α
    have hrad : r = R / (2 * Real.sin α) := by
      rw [show r = (x ^ 2 + y' ^ 2) / (2 * y') from rfl, hsq]
      nth_rw 1 [hyR]; field_simp [hsin_ne]
    apply planar_ext
    · rw [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero, zero_mul, add_zero,
        hrad, show θ = 2 * α from rfl, Real.sin_two_mul]
      field_simp [hsin_ne]; exact hxR.symm
    · rw [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one, zero_mul, add_zero,
        hrad, show θ = 2 * α from rfl, h1mc]
      field_simp [hsin_ne]; exact hyR.symm
  exact (depAngle_unique h1 h2 le_rfl hpt).2.symm

end Papers.arxiv_2205_04833
