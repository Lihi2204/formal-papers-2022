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

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Papers.arxiv_2205_04833.Kinematics
public import Papers.arxiv_2205_04833.TangentAngle

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sound Path-Length Wavefront Approximations

Formalization under standard Lean axioms of the fixed-radius, fixed-bearing, and circular-arc
path-length wavefront approximations and their convex domain guarantees from Section "Sound
Approximation of Collision Timing Equations" of Kouskoulas et al. (`arXiv:2205.04833v1`,
`happrox-approx.tex`, lines 8--231).

## Main declarations

* **Fixed-radius approximation and wedge equivalence**: `fixedRadius_lower_bound`,
  `fixedRadius_upper_bound`, `depAngle_le_thetaM_of_le_radiusM`,
  `fixedRadius_upper_bound_of_half_wedge`, `pathSegment_depAngle`, `fixedRadiusWedge`,
  `fixedRadiusHalfSpace`, `fixedRadiusWedge_eq_halfSpace`,
  `isConvexPolyhedron_fixedRadiusHalfSpace`, `fixedRadius_upper_bound_erratum_witness`, and
  `fixedRadiusWedge_erratum_witness`.
* **Fixed-bearing linear wavefront**: `linearWaveCoeffX`, `linearWaveCoeffY`, `linearWavefront`,
  `linearWaveCoeffX_eq_cot`, `linearWaveCoeffY_eq_cot`, `pathLength_depRadius_eq_linearWavefront`,
  and `pathLength_depRadius_eq_linearWavefront_of_neg`.
* **Circular turning approximation and polygonal pixel overapproximation**:
  `pathLength_thetaM_radiusM_eq`, `turningArcLength_eq_div_sinc`, `turningArcLength_bounds`,
  `circPixelSet`, `circPixelPoly`, `circPixelPolyMatrix`, `circPixelPolyRhs`,
  `circPixelPoly_eq_matrixPolyhedron`, `isConvexPolyhedron_circPixelPoly`,
  `convex_circPixelPoly`, `isClosed_circPixelPoly`, `circPixelSet_subset_circPixelPoly`,
  `zero_notMem_circPixelPoly`, `pos_y_of_mem_circPixelPoly`,
  `thetaM_mem_Icc_of_mem_circPixelPoly`, `turningArcLength_bounds_of_mem_circPixelPoly`, and
  `circPixelPoly_nonempty_witness`.

## Source correspondence

* `happrox-approx.tex` (`arXiv:2205.04833v1`):
  - Fixed-radius turn-to-bearing bounds and wedge equivalence (lines 34--78):
    `fixedRadius_lower_bound`, `fixedRadius_upper_bound`, `fixedRadius_upper_bound_of_half_wedge`,
    `fixedRadiusWedge`, `fixedRadiusHalfSpace`, `fixedRadiusWedge_eq_halfSpace`.
  - Fixed-bearing linear wavefront equation (lines 113--128): `linearWaveCoeffX`,
    `linearWaveCoeffY`, `linearWavefront`, `linearWaveCoeffX_eq_cot`,
    `pathLength_depRadius_eq_linearWavefront`.
  - Circular-arc `sinc` identity, monotonic `sinc` bounds, curved turning pixel `S`, and convex
    polygonal overapproximation `G^C` (lines 152--225): `turningArcLength_eq_div_sinc`,
    `turningArcLength_bounds`, `circPixelSet`, `circPixelPoly`,
    `circPixelPoly_eq_matrixPolyhedron`, `circPixelSet_subset_circPixelPoly`,
    `thetaM_mem_Icc_of_mem_circPixelPoly`, `turningArcLength_bounds_of_mem_circPixelPoly`.

## Formalization Notes

* Fixed-radius upper bound domain (`happrox-approx.tex`, lines 35--43 and 66--75): the stated
  upper bound omits the half-wedge hypothesis `\mathrm{arctan2}(y, x) \le \phi_2 / 2` shown in
  `figs/proving-overapprox2.pdf`; at `(x, y, r, \phi_2) = (0, 2, 1, \pi / 2)`, the point lies in
  both `fixedRadiusWedge (\pi / 2)` and `fixedRadiusHalfSpace (\pi / 2)` with `ReachableByRadius`,
  yet `\pi / 2 + \sqrt{2} < \pi`. See `fixedRadius_upper_bound_erratum_witness` and
  `fixedRadius_upper_bound_of_half_wedge`.
* Wedge-to-half-space equivalence (`happrox-approx.tex`, lines 66--75): `fixedRadiusWedge \phi_2`
  and `fixedRadiusHalfSpace \phi_2` agree for `0 < \phi_2 \le \pi` but diverge for `\phi_2 > \pi`,
  where `(1, 0) \in fixedRadiusWedge (5\pi / 4)` while `(1, 0) \notin fixedRadiusHalfSpace
  (5\pi / 4)`. See `fixedRadiusWedge_eq_halfSpace` and `fixedRadiusWedge_erratum_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04833

open Set
open scoped EuclideanGeometry Real Matrix

/-! ### Private Euclidean and Trigonometric Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_planarPoint (a b : ℝ) :
    ‖EuclideanGeometry.planarPoint a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]

private lemma planarPoint_sub (a₁ b₁ a₂ b₂ : ℝ) :
    EuclideanGeometry.planarPoint a₁ b₁ - EuclideanGeometry.planarPoint a₂ b₂ =
      EuclideanGeometry.planarPoint (a₁ - a₂) (b₁ - b₂) := by
  apply planar_ext <;> simp

private lemma sin_nonneg_iff_nonneg_of_abs_lt_pi {u : ℝ} (hu : |u| < Real.pi) :
    0 ≤ Real.sin u ↔ 0 ≤ u := by
  rcases abs_lt.mp hu with ⟨hlo, hhi⟩
  constructor
  · intro hsin
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Real.sin (-u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  · intro hu0
    exact Real.sin_nonneg_of_nonneg_of_le_pi hu0 hhi.le

private lemma arctan2_mem_Ioo_of_pos_y {x y : ℝ} (hy : 0 < y) :
    Real.arctan2 y x ∈ Set.Ioo 0 Real.pi := by
  have htm := thetaM_mem_Ioo_of_pos (x := x) hy
  rw [thetaM_def] at htm
  exact ⟨by linarith [htm.1], by linarith [htm.2]⟩

private lemma one_sub_cos_eq_two_mul_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
  linarith

private lemma sin_eq_two_mul_sin_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
  exact Real.sin_two_mul (θ / 2)

/-! ### Fixed-Radius Turn-to-Bearing Approximation -/

section FixedRadius

private lemma norm_arcPoint_le {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) :
    ‖EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))‖ ≤ r * θ := by
  have hsq : ‖EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))‖ ^ 2 ≤
      (r * θ) ^ 2 := by
    rw [norm_sq_fin_two, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one]
    have hid : (r * Real.sin θ) ^ 2 + (r * (1 - Real.cos θ)) ^ 2 =
        4 * r ^ 2 * Real.sin (θ / 2) ^ 2 := by
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := one_sub_cos_eq_two_mul_sin_sq θ
        linarith
      have hsc := Real.sin_sq_add_cos_sq θ
      calc
        (r * Real.sin θ) ^ 2 + (r * (1 - Real.cos θ)) ^ 2
            = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1 - 2 * Real.cos θ) := by ring
        _ = r ^ 2 * (2 - 2 * Real.cos θ) := by rw [hsc]; ring
        _ = 4 * r ^ 2 * Real.sin (θ / 2) ^ 2 := by rw [hc]; ring
    rw [hid]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
    nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))),
    mul_nonneg hr hθ]

private lemma norm_arcPoint_sub_le {r θ φ₂ : ℝ} (hr : 0 ≤ r) (hθ : θ ≤ φ₂) :
    ‖EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) -
        EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))‖ ≤
      r * (φ₂ - θ) := by
  have hsq : ‖EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) -
        EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))‖ ^ 2 ≤
      (r * (φ₂ - θ)) ^ 2 := by
    rw [planarPoint_sub, norm_sq_fin_two, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one]
    have hcos_diff : Real.cos (φ₂ - θ) = Real.cos φ₂ * Real.cos θ + Real.sin φ₂ * Real.sin θ :=
      Real.cos_sub φ₂ θ
    have hc : Real.cos (φ₂ - θ) = 1 - 2 * Real.sin ((φ₂ - θ) / 2) ^ 2 := by
      have := one_sub_cos_eq_two_mul_sin_sq (φ₂ - θ)
      linarith
    have hid : (r * Real.sin θ - r * Real.sin φ₂) ^ 2 +
        (r * (1 - Real.cos θ) - r * (1 - Real.cos φ₂)) ^ 2 =
        4 * r ^ 2 * Real.sin ((φ₂ - θ) / 2) ^ 2 := by
      have hs1 := Real.sin_sq_add_cos_sq θ
      have hs2 := Real.sin_sq_add_cos_sq φ₂
      calc
        (r * Real.sin θ - r * Real.sin φ₂) ^ 2 +
            (r * (1 - Real.cos θ) - r * (1 - Real.cos φ₂)) ^ 2
            = r ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) + (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) -
                2 * (Real.cos φ₂ * Real.cos θ + Real.sin φ₂ * Real.sin θ)) := by ring
        _ = r ^ 2 * (2 - 2 * Real.cos (φ₂ - θ)) := by rw [hs1, hs2, ← hcos_diff]; ring
        _ = 4 * r ^ 2 * Real.sin ((φ₂ - θ) / 2) ^ 2 := by rw [hc]; ring
    rw [hid]
    have hsin : Real.sin ((φ₂ - θ) / 2) ^ 2 ≤ ((φ₂ - θ) / 2) ^ 2 := Real.sin_sq_le_sq
    nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) -
      EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))),
    mul_nonneg hr (sub_nonneg.mpr hθ)]

/-- General Euclidean triangle-inequality lower bound for any nonnegative turn parameters `r ≥ 0`
and `θ ≥ 0`: straight-line distance from the origin is at most `pathLength x y θ r`. -/
theorem fixedRadius_lower_bound_of_nonneg {x y θ r : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ pathLength x y θ r := by
  let p := EuclideanGeometry.planarPoint x y
  let T := EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))
  have hp : Real.sqrt (x ^ 2 + y ^ 2) = ‖p‖ := (norm_planarPoint x y).symm
  have hseg : Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2) =
      ‖p - T‖ := by
    rw [← norm_planarPoint, ← planarPoint_sub]
  have htri : ‖p‖ ≤ ‖T‖ + ‖p - T‖ := by
    calc
      ‖p‖ = ‖T + (p - T)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T‖ + ‖p - T‖ := norm_add_le T (p - T)
  have hT : ‖T‖ ≤ r * θ := norm_arcPoint_le hr hθ
  rw [pathLength_def, hp, hseg]
  linarith

/-- Fixed-radius path-length lower bound: for any left-turn radius `r > 0` reaching `(x, y)`, the
Euclidean distance `√(x ^ 2 + y ^ 2)` from the origin never exceeds the turn-to-bearing path
length `pathLength x y (depAngle x y r) r`. -/
theorem fixedRadius_lower_bound {x y r : ℝ} (hr : 0 < r) (hreach : ReachableByRadius x y r) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ pathLength x y (depAngle x y r) r := by
  have hθ : 0 < depAngle x y r := pos_of_mul_pos_right (depAngle_spec hreach).1 hr.le
  exact fixedRadius_lower_bound_of_nonneg hr.le hθ.le

/-- General triangle-inequality upper bound on `pathLength x y θ r` whenever `0 ≤ r` and
`θ ≤ φ₂`: extending the circular arc from `θ` to `φ₂` and taking the straight chord from
`(r * sin φ₂, r * (1 - cos φ₂))` to `(x, y)` overapproximates `pathLength x y θ r`. -/
theorem fixedRadius_upper_bound_of_le {x y θ r φ₂ : ℝ} (hr : 0 ≤ r) (hθ : θ ≤ φ₂) :
    pathLength x y θ r ≤
      r * φ₂ + Real.sqrt ((x - r * Real.sin φ₂) ^ 2 + (y - r * (1 - Real.cos φ₂)) ^ 2) := by
  let p := EuclideanGeometry.planarPoint x y
  let T := EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))
  let U := EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))
  have hpT : Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2) =
      ‖p - T‖ := by
    rw [← norm_planarPoint, ← planarPoint_sub]
  have hpU : Real.sqrt ((x - r * Real.sin φ₂) ^ 2 + (y - r * (1 - Real.cos φ₂)) ^ 2) =
      ‖p - U‖ := by
    rw [← norm_planarPoint, ← planarPoint_sub]
  have htri : ‖p - T‖ ≤ ‖T - U‖ + ‖p - U‖ := by
    calc
      ‖p - T‖ = ‖(U - T) + (p - U)‖ := by congr 1; abel
      _ ≤ ‖U - T‖ + ‖p - U‖ := norm_add_le (U - T) (p - U)
      _ = ‖T - U‖ + ‖p - U‖ := by rw [norm_sub_rev]
  have hTU : ‖T - U‖ ≤ r * (φ₂ - θ) := norm_arcPoint_sub_le hr hθ
  rw [pathLength_def, hpT, hpU]
  linarith

/-- Fixed-radius path-length upper bound under the approach-angle bound `depAngle x y r ≤ φ₂`:
for `0 < r` and `depAngle x y r ≤ φ₂`, the turn-to-bearing path length is bounded above by
`r * φ₂ + √((x - r * sin φ₂) ^ 2 + (y - r * (1 - cos φ₂)) ^ 2)`. -/
theorem fixedRadius_upper_bound {x y r φ₂ : ℝ} (hr : 0 < r) (hle : depAngle x y r ≤ φ₂) :
    pathLength x y (depAngle x y r) r ≤
      r * φ₂ + Real.sqrt ((x - r * Real.sin φ₂) ^ 2 + (y - r * (1 - Real.cos φ₂)) ^ 2) :=
  fixedRadius_upper_bound_of_le hr.le hle

/-- In the upper half-plane `0 < y`, every positive radius `r ≤ radiusM x y` has dependent approach
angle `depAngle x y r ≤ thetaM x y` (and in fact strictly exceeds `thetaM x y / 2`). -/
theorem depAngle_le_thetaM_of_le_radiusM {x y r : ℝ} (hr : 0 < r) (hy : 0 < y)
    (hrm : r ≤ radiusM x y) : depAngle x y r ≤ thetaM x y := by
  have hreach : ReachableByRadius x y r := ⟨hr.ne', Or.inl ⟨hy, hrm⟩⟩
  have hspec := depAngle_spec hreach
  have hθ_pos : 0 < depAngle x y r := pos_of_mul_pos_right hspec.1 hr.le
  have htm : thetaM x y ∈ Set.Ioo 0 (2 * Real.pi) := thetaM_mem_Ioo_of_pos hy
  rcases hspec.2.2.1 with ⟨_, ⟨_, hleft | hright⟩ | ⟨htm_neg, _⟩⟩
  · exact hleft.2
  · exfalso
    linarith [htm.2, hright.2]
  · exfalso
    linarith [htm.1]

/-- Half-wedge fixed-radius upper bound matching the geometry of the circular-extension
overapproximation: when `0 < r ≤ radiusM x y`, `0 < y`, and `Real.arctan2 y x ≤ φ₂ / 2`, we have
`depAngle x y r ≤ thetaM x y ≤ φ₂` and the circular extension upper bound holds. -/
theorem fixedRadius_upper_bound_of_half_wedge {x y r φ₂ : ℝ} (hr : 0 < r) (hy : 0 < y)
    (hrm : r ≤ radiusM x y) (hat : Real.arctan2 y x ≤ φ₂ / 2) :
    pathLength x y (depAngle x y r) r ≤
      r * φ₂ + Real.sqrt ((x - r * Real.sin φ₂) ^ 2 + (y - r * (1 - Real.cos φ₂)) ^ 2) := by
  have hle_tm : depAngle x y r ≤ thetaM x y := depAngle_le_thetaM_of_le_radiusM hr hy hrm
  have htm_le : thetaM x y ≤ φ₂ := by
    rw [thetaM_def]
    linarith
  exact fixedRadius_upper_bound hr (hle_tm.trans htm_le)

/-- Bridge between `pathLength` at `depAngle` and the unit-speed `PathSegment` / `turnPath`
interface from `Kinematics`: for any `ReachableByRadius x y r` with `0 < r`, `turnPath r 0 0
(depAngle x y r)` is a valid arc-length-parameterized `PathSegment` of total length
`pathLength x y (depAngle x y r) r` connecting `0` to `(x, y)`. -/
theorem pathSegment_depAngle {x y r : ℝ} (hr : 0 < r) (hreach : ReachableByRadius x y r) :
    PathSegment (pathLength x y (depAngle x y r) r)
      (turnPath r 0 0 (depAngle x y r)) 0 (EuclideanGeometry.planarPoint x y) := by
  set θ := depAngle x y r
  set d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
  obtain ⟨h1, _, _, _, hdst_nn, hpt⟩ := depAngle_spec hreach
  have hx : x - r * Real.sin θ = d_st * Real.cos θ := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
    simp only [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] at h0
    linarith
  have hy : y - r * (1 - Real.cos θ) = d_st * Real.sin θ := by
    have h1' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
    simp only [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] at h1'
    linarith
  have hsqrt : Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2) = d_st := by
    have hsq : (x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2 = d_st ^ 2 := by
      rw [hx, hy]
      linear_combination d_st ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hsq, Real.sqrt_sq hdst_nn]
  have hD : pathLength x y θ r = r * θ + d_st := by
    rw [pathLength_def, hsqrt]
  have hD_nn : 0 ≤ pathLength x y θ r := by
    rw [hD]
    linarith
  refine pathSegment_turnPath hr.ne' h1.le 0 0 (EuclideanGeometry.planarPoint x y)
    (pathLength x y θ r) hD_nn ?_
  rw [turnPath_zero_of_straightPhase (by rw [straightPhase_def, hD]; linarith), hD,
    add_sub_cancel_left, ← hpt]
  apply planar_ext <;> simp [d_st, θ]

/-- Wedge domain `S(φ₂) = {(x, y) | 0 ≤ y ∧ arctan2(y, x) ≤ φ₂}` in `EuclideanSpace ℝ (Fin 2)`. -/
def fixedRadiusWedge (φ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1 ∧ Real.arctan2 (p 1) (p 0) ≤ φ₂}

/-- Definitional unfolding of `fixedRadiusWedge`. -/
theorem fixedRadiusWedge_def (φ₂ : ℝ) :
    fixedRadiusWedge φ₂ = {p | 0 ≤ p 1 ∧ Real.arctan2 (p 1) (p 0) ≤ φ₂} :=
  rfl

/-- Membership characterization for `fixedRadiusWedge`. -/
@[simp, grind =]
theorem mem_fixedRadiusWedge_iff {φ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fixedRadiusWedge φ₂ ↔ 0 ≤ p 1 ∧ Real.arctan2 (p 1) (p 0) ≤ φ₂ :=
  Iff.rfl

/-- Linear half-space domain `G^R_v(φ₂) = {(x, y) | 0 ≤ y ∧ cos φ₂ * y ≤ sin φ₂ * x}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def fixedRadiusHalfSpace (φ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1 ∧ Real.cos φ₂ * p 1 ≤ Real.sin φ₂ * p 0}

/-- Definitional unfolding of `fixedRadiusHalfSpace`. -/
theorem fixedRadiusHalfSpace_def (φ₂ : ℝ) :
    fixedRadiusHalfSpace φ₂ = {p | 0 ≤ p 1 ∧ Real.cos φ₂ * p 1 ≤ Real.sin φ₂ * p 0} :=
  rfl

/-- Membership characterization for `fixedRadiusHalfSpace`. -/
@[simp, grind =]
theorem mem_fixedRadiusHalfSpace_iff {φ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fixedRadiusHalfSpace φ₂ ↔ 0 ≤ p 1 ∧ Real.cos φ₂ * p 1 ≤ Real.sin φ₂ * p 0 :=
  Iff.rfl

/-- Exact equivalence between the polar wedge `fixedRadiusWedge φ₂` and the linear half-space
intersection `fixedRadiusHalfSpace φ₂` when `0 < φ₂ ≤ π`. -/
theorem fixedRadiusWedge_eq_halfSpace {φ₂ : ℝ} (hφ₀ : 0 < φ₂) (hφπ : φ₂ ≤ Real.pi) :
    fixedRadiusWedge φ₂ = fixedRadiusHalfSpace φ₂ := by
  ext p
  simp only [mem_fixedRadiusWedge_iff, mem_fixedRadiusHalfSpace_iff]
  refine and_congr_right fun hy ↦ ?_
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · rw [← hy0, mul_zero]
    rcases lt_or_eq_of_le hφπ with hφlt | rfl
    · have hsin : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi hφ₀ hφlt
      rcases le_or_gt 0 (p 0) with hx | hx
      · have hat : Real.arctan2 0 (p 0) = 0 := Real.arctan2_eq_zero_iff.mpr ⟨hx, rfl⟩
        rw [hat]
        exact ⟨fun _ ↦ mul_nonneg hsin.le hx, fun _ ↦ hφ₀.le⟩
      · have hat : Real.arctan2 0 (p 0) = Real.pi := Real.arctan2_eq_pi_iff.mpr ⟨hx, rfl⟩
        rw [hat]
        exact ⟨fun h ↦ False.elim (by linarith),
          fun h ↦ False.elim (by nlinarith [mul_neg_of_pos_of_neg hsin hx])⟩
    · rw [Real.sin_pi, zero_mul]
      refine ⟨fun _ ↦ le_rfl, fun _ ↦ Real.arctan2_le_pi 0 (p 0)⟩
  · set x := p 0
    set y := p 1
    set R := Real.sqrt (x ^ 2 + y ^ 2)
    set α := Real.arctan2 y x
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by have : 0 < y ^ 2 := sq_pos_of_pos hypos; positivity)
    have hαmem : α ∈ Set.Ioo 0 Real.pi := arctan2_mem_Ioo_of_pos_y hypos
    have hxR : R * Real.cos α = x := Real.norm_mul_cos_arctan2 y x
    have hyR : R * Real.sin α = y := Real.norm_mul_sin_arctan2 y x
    have hdiff : Real.sin φ₂ * x - Real.cos φ₂ * y = R * Real.sin (φ₂ - α) := by
      rw [← hxR, ← hyR, Real.sin_sub]
      ring
    have habs : |φ₂ - α| < Real.pi :=
      abs_lt.mpr ⟨by linarith [hφ₀, hαmem.2], by linarith [hφπ, hαmem.1]⟩
    calc
      α ≤ φ₂ ↔ 0 ≤ φ₂ - α := sub_nonneg.symm
      _ ↔ 0 ≤ Real.sin (φ₂ - α) := (sin_nonneg_iff_nonneg_of_abs_lt_pi habs).symm
      _ ↔ 0 ≤ R * Real.sin (φ₂ - α) := (mul_nonneg_iff_of_pos_left hRpos).symm
      _ ↔ Real.cos φ₂ * y ≤ Real.sin φ₂ * x := by rw [← hdiff, sub_nonneg]

/-- Every `fixedRadiusHalfSpace φ₂` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_fixedRadiusHalfSpace (φ₂ : ℝ) :
    TauCeti.IsConvexPolyhedron (fixedRadiusHalfSpace φ₂) := by
  let g0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).toContinuousAffineMap
  let g1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (Real.cos φ₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
      Real.sin φ₂ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousAffineMap
  have hg0 (p : EuclideanSpace ℝ (Fin 2)) : g0 p = -p 1 := by simp [g0]
  have hg1 (p : EuclideanSpace ℝ (Fin 2)) : g1 p = Real.cos φ₂ * p 1 - Real.sin φ₂ * p 0 := by
    simp [g1]
  have heq : fixedRadiusHalfSpace φ₂ = {p | ∀ i : Fin 2, ![g0, g1] i p ≤ 0} := by
    ext p
    simp only [mem_fixedRadiusHalfSpace_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hg0, hg1]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall ![g0, g1]

/-- Every `fixedRadiusHalfSpace φ₂` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_fixedRadiusHalfSpace (φ₂ : ℝ) : Convex ℝ (fixedRadiusHalfSpace φ₂) :=
  (isConvexPolyhedron_fixedRadiusHalfSpace φ₂).convex

/-- Every `fixedRadiusHalfSpace φ₂` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_fixedRadiusHalfSpace (φ₂ : ℝ) : IsClosed (fixedRadiusHalfSpace φ₂) :=
  (isConvexPolyhedron_fixedRadiusHalfSpace φ₂).isClosed

/-- Source erratum witness for the fixed-radius upper bound: at `(x, y, r, φ₂) = (0, 2, 1, π / 2)`,
all hypotheses `0 < r`, `0 < φ₂ < 2 * π`, `ReachableByRadius 0 2 1`, and membership in both
`fixedRadiusWedge (π / 2)` and `fixedRadiusHalfSpace (π / 2)` hold, yet the circular-extension
upper bound is strictly smaller than `pathLength 0 2 (depAngle 0 2 1) 1`. -/
theorem fixedRadius_upper_bound_erratum_witness :
    0 < (1 : ℝ) ∧ 0 < Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi ∧
      ReachableByRadius 0 2 1 ∧
      EuclideanGeometry.planarPoint 0 2 ∈ fixedRadiusWedge (Real.pi / 2) ∧
      EuclideanGeometry.planarPoint 0 2 ∈ fixedRadiusHalfSpace (Real.pi / 2) ∧
      1 * (Real.pi / 2) +
          Real.sqrt ((0 - 1 * Real.sin (Real.pi / 2)) ^ 2 +
            (2 - 1 * (1 - Real.cos (Real.pi / 2))) ^ 2) <
        pathLength 0 2 (depAngle 0 2 1) 1 := by
  have hreach : ReachableByRadius 0 2 1 :=
    ⟨one_ne_zero, Or.inl ⟨by norm_num, by rw [radiusM_def]; norm_num⟩⟩
  have hat : Real.arctan2 2 0 = Real.pi / 2 := by
    have hmul := Real.arctan2_mul_sin_cos (r := 2) (θ := Real.pi / 2) (by norm_num)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two] using hmul
  have hrm : radiusM 0 2 = 1 := by
    rw [radiusM_def]
    norm_num
  have hdep : depAngle 0 2 1 = Real.pi := by
    rw [← hrm, depAngle_radiusM_eq_thetaM (by norm_num), thetaM_def, hat]
    ring
  have hpath : pathLength 0 2 (depAngle 0 2 1) 1 = Real.pi := by
    rw [hdep, pathLength_def]
    simp only [Real.sin_pi, Real.cos_pi]
    norm_num
  have hupper : 1 * (Real.pi / 2) +
      Real.sqrt ((0 - 1 * Real.sin (Real.pi / 2)) ^ 2 +
        (2 - 1 * (1 - Real.cos (Real.pi / 2))) ^ 2) =
      Real.pi / 2 + Real.sqrt 2 := by
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hlt : Real.pi / 2 + Real.sqrt 2 < Real.pi := by
    have hsq : (Real.sqrt 2) ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hrt : Real.sqrt 2 < Real.pi / 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]
    linarith
  refine ⟨one_pos, by positivity, by linarith [Real.pi_pos], hreach, ?_, ?_, ?_⟩
  · simp [mem_fixedRadiusWedge_iff, hat]
  · simp [mem_fixedRadiusHalfSpace_iff, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [hpath, hupper]
    exact hlt

/-- Source erratum witness for the wedge-to-half-space equivalence when `π < φ₂ < 2 * π`: at
`φ₂ = 5 * π / 4`, `(1, 0)` belongs to `fixedRadiusWedge (5 * π / 4)` but not to
`fixedRadiusHalfSpace (5 * π / 4)`. -/
theorem fixedRadiusWedge_erratum_witness :
    EuclideanGeometry.planarPoint 1 0 ∈ fixedRadiusWedge (5 * Real.pi / 4) ∧
      EuclideanGeometry.planarPoint 1 0 ∉ fixedRadiusHalfSpace (5 * Real.pi / 4) := by
  have hsin : Real.sin (5 * Real.pi / 4) < 0 := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi]
    have hpos : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  refine ⟨?_, ?_⟩
  · simp only [mem_fixedRadiusWedge_iff, EuclideanGeometry.planarPoint_apply_one, le_rfl,
      EuclideanGeometry.planarPoint_apply_zero,
      Real.arctan2_eq_zero_iff.mpr ⟨zero_le_one, rfl⟩, true_and]
    positivity
  · simp only [mem_fixedRadiusHalfSpace_iff, EuclideanGeometry.planarPoint_apply_one, le_rfl,
      mul_zero, EuclideanGeometry.planarPoint_apply_zero, mul_one, true_and, not_le]
    exact hsin

/-- Existential separation witness showing `fixedRadiusWedge φ₂ ≠ fixedRadiusHalfSpace φ₂` can
occur inside `(0, 2 * π)` when `π < φ₂`. -/
theorem fixedRadiusWedge_ne_halfSpace_witness :
    ∃ φ₂ ∈ Set.Ioo 0 (2 * Real.pi), fixedRadiusWedge φ₂ ≠ fixedRadiusHalfSpace φ₂ := by
  refine ⟨5 * Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  intro heq
  have hw := fixedRadiusWedge_erratum_witness
  rw [heq] at hw
  exact hw.2 hw.1

end FixedRadius

/-! ### Fixed-Bearing Linear Wavefront -/

section LinearWavefront

/-- Horizontal coefficient `cot (θ / 2) * θ - 1` in the fixed-bearing linear wavefront
path-length formula. -/
noncomputable def linearWaveCoeffX (θ : ℝ) : ℝ :=
  (Real.cos (θ / 2) / Real.sin (θ / 2)) * θ - 1

/-- Definitional unfolding of `linearWaveCoeffX`. -/
theorem linearWaveCoeffX_def (θ : ℝ) :
    linearWaveCoeffX θ = (Real.cos (θ / 2) / Real.sin (θ / 2)) * θ - 1 :=
  rfl

/-- Vertical coefficient `cot (θ / 2) - (cos θ / (1 - cos θ)) * θ` in the fixed-bearing
linear wavefront path-length formula. -/
noncomputable def linearWaveCoeffY (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) / Real.sin (θ / 2) - (Real.cos θ / (1 - Real.cos θ)) * θ

/-- Definitional unfolding of `linearWaveCoeffY`. -/
theorem linearWaveCoeffY_def (θ : ℝ) :
    linearWaveCoeffY θ =
      Real.cos (θ / 2) / Real.sin (θ / 2) - (Real.cos θ / (1 - Real.cos θ)) * θ :=
  rfl

/-- Linear wavefront path-length function
`x * linearWaveCoeffX θ + y * linearWaveCoeffY θ` for fixed final bearing `θ`. -/
noncomputable def linearWavefront (θ x y : ℝ) : ℝ :=
  x * linearWaveCoeffX θ + y * linearWaveCoeffY θ

/-- Definitional unfolding of `linearWavefront`. -/
theorem linearWavefront_def (θ x y : ℝ) :
    linearWavefront θ x y = x * linearWaveCoeffX θ + y * linearWaveCoeffY θ :=
  rfl

/-- Equivalence between `linearWaveCoeffX θ` and the cotangent expression `θ / tan (θ / 2) - 1`. -/
theorem linearWaveCoeffX_eq_cot (θ : ℝ) :
    linearWaveCoeffX θ = θ / Real.tan (θ / 2) - 1 := by
  rw [linearWaveCoeffX_def, Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_comm θ,
    div_mul_eq_mul_div]

/-- Equivalence between `linearWaveCoeffY θ` and the inverse-tangent form
`(tan (θ / 2))⁻¹ - (cos θ / (1 - cos θ)) * θ`. -/
theorem linearWaveCoeffY_eq_cot (θ : ℝ) :
    linearWaveCoeffY θ = (Real.tan (θ / 2))⁻¹ - (Real.cos θ / (1 - Real.cos θ)) * θ := by
  rw [linearWaveCoeffY_def, Real.tan_eq_sin_div_cos, inv_div]

/-- Fixed-bearing linear wavefront identity: for `0 < θ < 2 * π` and `ReachableByAngle x y θ`,
the path length `pathLength x y θ (depRadius x y θ)` is linear in `(x, y)` and equals
`linearWavefront θ x y`. -/
theorem pathLength_depRadius_eq_linearWavefront {x y θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₂ : θ < 2 * Real.pi) (hreach : ReachableByAngle x y θ) :
    pathLength x y θ (depRadius x y θ) = linearWavefront θ x y := by
  set r := depRadius x y θ
  set d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
  obtain ⟨_, _, hdst_nn, hpt⟩ := depRadius_spec hreach
  have hx : x - r * Real.sin θ = d_st * Real.cos θ := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
    simp only [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] at h0
    linarith
  have hy : y - r * (1 - Real.cos θ) = d_st * Real.sin θ := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
    simp only [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] at h1
    linarith
  have hsqrt : Real.sqrt ((x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2) = d_st := by
    have hsq : (x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2 = d_st ^ 2 := by
      rw [hx, hy]
      linear_combination d_st ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hsq, Real.sqrt_sq hdst_nn]
  have hs_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_ne : Real.sin (θ / 2) ≠ 0 := hs_pos.ne'
  have h1mc_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 :=
    one_sub_cos_eq_two_mul_sin_sq θ
  have h1mc_ne : 1 - Real.cos θ ≠ 0 := by
    rw [h1mc_eq]
    positivity
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) :=
    sin_eq_two_mul_sin_cos_half θ
  have hr_eq : r = x * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
      y * (Real.cos θ / (1 - Real.cos θ)) := by
    rw [show r = depRadius x y θ by rfl, depRadius_def, h1mc_eq, hsin_eq]
    field_simp [hs_ne]
  have hr_mul : r * (1 - Real.cos θ) = x * Real.sin θ - y * Real.cos θ := by
    rw [show r = depRadius x y θ by rfl, depRadius_def]
    exact div_mul_cancel₀ _ h1mc_ne
  have hdst_mul : d_st * (1 - Real.cos θ) = -x * (1 - Real.cos θ) + y * Real.sin θ := by
    dsimp only [d_st]
    linear_combination -Real.sin θ * hr_mul - x * Real.sin_sq_add_cos_sq θ
  have hdst_eq : d_st = y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x := by
    rw [h1mc_eq, hsin_eq] at hdst_mul
    apply mul_right_cancel₀ (show 2 * Real.sin (θ / 2) ^ 2 ≠ 0 by positivity)
    calc
      d_st * (2 * Real.sin (θ / 2) ^ 2) =
          -x * (2 * Real.sin (θ / 2) ^ 2) +
            y * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := hdst_mul
      _ = (y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x) * (2 * Real.sin (θ / 2) ^ 2) := by
        field_simp [hs_ne]
        ring
  rw [pathLength_def, hsqrt, hr_eq, hdst_eq, linearWavefront_def, linearWaveCoeffX_def,
    linearWaveCoeffY_def]
  ring

/-- Right-turn symmetry corollary of `pathLength_depRadius_eq_linearWavefront`: for
`-2 * π < θ < 0` and `ReachableByAngle x y θ`, the path length equals
`linearWavefront (-θ) x (-y)`. -/
theorem pathLength_depRadius_eq_linearWavefront_of_neg {x y θ : ℝ} (hθ₂ : -2 * Real.pi < θ)
    (hθ₀ : θ < 0) (hreach : ReachableByAngle x y θ) :
    pathLength x y θ (depRadius x y θ) = linearWavefront (-θ) x (-y) := by
  have hsym := (reachableByAngle_neg_neg x y θ).mpr hreach
  have h := pathLength_depRadius_eq_linearWavefront (by linarith) (by linarith) hsym
  rw [depRadius_neg_neg, ← pathLengthRight_def, pathLengthRight_eq] at h
  exact h

/-- Concrete evaluation at `θ = π`: for `x ≤ 0 < y`, `ReachableByAngle x y π` holds and
`pathLength x y π (depRadius x y π) = y * (π / 2) - x`. -/
theorem pathLength_depRadius_pi_eq {x y : ℝ} (hx : x ≤ 0) (hy : 0 < y) :
    pathLength x y Real.pi (depRadius x y Real.pi) = y * (Real.pi / 2) - x := by
  have hat_ge : Real.pi / 2 ≤ Real.arctan2 y x := by
    by_contra hlt
    push Not at hlt
    have hα := arctan2_mem_Ioo_of_pos_y (x := x) hy
    have hcos_pos : 0 < Real.cos (Real.arctan2 y x) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩
    have hxR := Real.norm_mul_cos_arctan2 y x
    have hRpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (by have : 0 < y ^ 2 := sq_pos_of_pos hy; positivity)
    nlinarith [mul_pos hRpos hcos_pos]
  have htm := thetaM_mem_Ioo_of_pos (x := x) hy
  have hreach : ReachableByAngle x y Real.pi := by
    refine ⟨abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      Or.inl ⟨htm.1, Or.inl ⟨by linarith [htm.2], ?_⟩⟩⟩
    rw [thetaM_def]
    linarith
  rw [pathLength_depRadius_eq_linearWavefront Real.pi_pos (by linarith [Real.pi_pos]) hreach,
    linearWavefront_def, linearWaveCoeffX_def, linearWaveCoeffY_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_pi]
  ring

end LinearWavefront

/-! ### Circular Turning Approximation and Polygonal Overapproximation -/

section CircularApprox

/-- At the limiting parameters `(thetaM x y, radiusM x y)` for `y ≠ 0`, the straight segment
vanishes and `pathLength x y (thetaM x y) (radiusM x y) = radiusM x y * thetaM x y`. -/
theorem pathLength_thetaM_radiusM_eq {x y : ℝ} (hy : y ≠ 0) :
    pathLength x y (thetaM x y) (radiusM x y) = radiusM x y * thetaM x y := by
  suffices hpos : ∀ y' : ℝ, 0 < y' →
      pathLength x y' (thetaM x y') (radiusM x y') = radiusM x y' * thetaM x y' by
    rcases lt_or_gt_of_ne hy with hyneg | hypos
    · have h := hpos (-y) (neg_pos.mpr hyneg)
      rw [radiusM_neg, thetaM_neg_of_ne_zero hy] at h
      have hpr := pathLengthRight_eq x y (thetaM x y) (radiusM x y)
      rw [pathLengthRight_def] at hpr
      rw [← hpr, h]
      ring
    · exact hpos y hypos
  intro y' hy'
  have hreach : ReachableByRadius x y' (radiusM x y') :=
    ⟨by rw [radiusM_def]; positivity, Or.inl ⟨hy', le_rfl⟩⟩
  rw [← depAngle_radiusM_eq_thetaM hy'.ne', pathLength_depAngle_eq hreach]
  have hzero : x ^ 2 - (2 * radiusM x y' - y') * y' = 0 := by
    rw [radiusM_def]
    field_simp [hy'.ne']
    ring
  rw [hzero, Real.sqrt_zero, add_zero]

/-- Exact circular turning arc-length identity in the upper half-plane `0 < y`:
`radiusM x y * thetaM x y = √(x ^ 2 + y ^ 2) / Real.sinc (thetaM x y / 2)`. -/
theorem turningArcLength_eq_div_sinc {x y : ℝ} (hy : 0 < y) :
    radiusM x y * thetaM x y = Real.sqrt (x ^ 2 + y ^ 2) / Real.sinc (thetaM x y / 2) := by
  set α := Real.arctan2 y x
  set R := Real.sqrt (x ^ 2 + y ^ 2)
  have hα : α ∈ Set.Ioo 0 Real.pi := arctan2_mem_Ioo_of_pos_y hy
  have hyR : y = R * Real.sin α := (Real.norm_mul_sin_arctan2 y x).symm
  have hsq : x ^ 2 + y ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have htm_half : thetaM x y / 2 = α := by rw [thetaM_def]; ring
  have hsinc : Real.sinc (thetaM x y / 2) = Real.sin α / α := by
    rw [htm_half, Real.sinc_of_ne_zero hα.1.ne']
  rw [hsinc, radiusM_def, thetaM_def, hsq]
  change (R ^ 2 / (2 * y)) * (2 * α) = R / (Real.sin α / α)
  rw [hyR]
  field_simp [hα.1.ne', hsin_pos.ne']

/-- Equivalent form of `turningArcLength_eq_div_sinc` for `pathLength` at `(thetaM, radiusM)`. -/
theorem pathLength_thetaM_radiusM_eq_div_sinc {x y : ℝ} (hy : 0 < y) :
    pathLength x y (thetaM x y) (radiusM x y) =
      Real.sqrt (x ^ 2 + y ^ 2) / Real.sinc (thetaM x y / 2) := by
  rw [pathLength_thetaM_radiusM_eq hy.ne', turningArcLength_eq_div_sinc hy]

/-- Circular wavefront distance bounds: for `0 < y` and `0 < θ₁ ≤ thetaM x y ≤ θ₂ < 2 * π`,
`pathLength x y (thetaM x y) (radiusM x y)` is sandwiched between `√(x ^ 2 + y ^ 2) / sinc (θ₁ / 2)`
and `√(x ^ 2 + y ^ 2) / sinc (θ₂ / 2)` by monotonicity of `Real.sinc` on `[0, π]`. -/
theorem turningArcLength_bounds {x y θ₁ θ₂ : ℝ} (hy : 0 < y) (hθ₁ : 0 < θ₁)
    (hle₁ : θ₁ ≤ thetaM x y) (hle₂ : thetaM x y ≤ θ₂) (hθ₂ : θ₂ < 2 * Real.pi) :
    Real.sqrt (x ^ 2 + y ^ 2) / Real.sinc (θ₁ / 2) ≤
        pathLength x y (thetaM x y) (radiusM x y) ∧
      pathLength x y (thetaM x y) (radiusM x y) ≤
        Real.sqrt (x ^ 2 + y ^ 2) / Real.sinc (θ₂ / 2) := by
  rw [pathLength_thetaM_radiusM_eq_div_sinc hy]
  have h1_mem : θ₁ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hm_mem : thetaM x y / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2_mem : θ₂ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsinc_m_pos : 0 < Real.sinc (thetaM x y / 2) :=
    Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsinc_2_pos : 0 < Real.sinc (θ₂ / 2) :=
    Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsinc_le₁ : Real.sinc (thetaM x y / 2) ≤ Real.sinc (θ₁ / 2) :=
    Real.antitoneOn_sinc_Icc h1_mem hm_mem (by linarith)
  have hsinc_le₂ : Real.sinc (θ₂ / 2) ≤ Real.sinc (thetaM x y / 2) :=
    Real.antitoneOn_sinc_Icc hm_mem h2_mem (by linarith)
  have hR_nn : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  exact ⟨div_le_div_of_nonneg_left hR_nn hsinc_m_pos hsinc_le₁,
    div_le_div_of_nonneg_left hR_nn hsinc_2_pos hsinc_le₂⟩

/-- Curved circular turning pixel `S(r₁, r₂, θ₁, θ₂)`: points reached along circular turning
arcs `(r * sin θ, r * (1 - cos θ))` with `r ∈ [r₁, r₂]` and `θ ∈ [θ₁, θ₂]`. -/
def circPixelSet (r₁ r₂ θ₁ θ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r ∈ Set.Icc r₁ r₂, ∃ θ ∈ Set.Icc θ₁ θ₂,
    p = EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))}

/-- Definitional unfolding of `circPixelSet`. -/
theorem circPixelSet_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    circPixelSet r₁ r₂ θ₁ θ₂ =
      {p | ∃ r ∈ Set.Icc r₁ r₂, ∃ θ ∈ Set.Icc θ₁ θ₂,
        p = EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ))} :=
  rfl

/-- Membership characterization for `circPixelSet`. -/
@[simp, grind =]
theorem mem_circPixelSet_iff {r₁ r₂ θ₁ θ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ circPixelSet r₁ r₂ θ₁ θ₂ ↔
      ∃ r ∈ Set.Icc r₁ r₂, ∃ θ ∈ Set.Icc θ₁ θ₂,
        p = EuclideanGeometry.planarPoint (r * Real.sin θ) (r * (1 - Real.cos θ)) :=
  Iff.rfl

/-- Five-half-plane convex polygonal overapproximation `G^C(r₁, r₂, θ₁, θ₂)` of `circPixelSet`,
defined by the two bounding rays at `θ₁ / 2` and `θ₂ / 2`, the inner chord through `(r₁, θ₁)` and
`(r₁, θ₂)`, and the two outer tangents at `(r₂, θ₁)` and `(r₂, θ₂)`. -/
def circPixelPoly (r₁ r₂ θ₁ θ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p |
    let νx := r₁ * Real.sin θ₁
    let νy := r₁ * (1 - Real.cos θ₁)
    let ιx := r₁ * Real.sin θ₂
    let ιy := r₁ * (1 - Real.cos θ₂)
    let υx := r₂ * Real.sin θ₁
    let υy := r₂ * (1 - Real.cos θ₁)
    let ωx := r₂ * Real.sin θ₂
    let ωy := r₂ * (1 - Real.cos θ₂)
    Real.sin (θ₁ / 2) * (p 0 - νx) ≤ Real.cos (θ₁ / 2) * (p 1 - νy) ∧
    Real.cos (θ₂ / 2) * (p 1 - ιy) ≤ Real.sin (θ₂ / 2) * (p 0 - ιx) ∧
    (ιx - νx) * (p 1 - νy) ≤ (ιy - νy) * (p 0 - νx) ∧
    Real.sin θ₁ * (p 0 - υx) ≤ Real.cos θ₁ * (p 1 - υy) ∧
    Real.sin θ₂ * (p 0 - ωx) ≤ Real.cos θ₂ * (p 1 - ωy)}

/-- Definitional unfolding of `circPixelPoly`. -/
theorem circPixelPoly_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    circPixelPoly r₁ r₂ θ₁ θ₂ =
      {p |
        let νx := r₁ * Real.sin θ₁
        let νy := r₁ * (1 - Real.cos θ₁)
        let ιx := r₁ * Real.sin θ₂
        let ιy := r₁ * (1 - Real.cos θ₂)
        let υx := r₂ * Real.sin θ₁
        let υy := r₂ * (1 - Real.cos θ₁)
        let ωx := r₂ * Real.sin θ₂
        let ωy := r₂ * (1 - Real.cos θ₂)
        Real.sin (θ₁ / 2) * (p 0 - νx) ≤ Real.cos (θ₁ / 2) * (p 1 - νy) ∧
        Real.cos (θ₂ / 2) * (p 1 - ιy) ≤ Real.sin (θ₂ / 2) * (p 0 - ιx) ∧
        (ιx - νx) * (p 1 - νy) ≤ (ιy - νy) * (p 0 - νx) ∧
        Real.sin θ₁ * (p 0 - υx) ≤ Real.cos θ₁ * (p 1 - υy) ∧
        Real.sin θ₂ * (p 0 - ωx) ≤ Real.cos θ₂ * (p 1 - ωy)} :=
  rfl

/-- Membership characterization for `circPixelPoly`. -/
@[simp, grind =]
theorem mem_circPixelPoly_iff {r₁ r₂ θ₁ θ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ circPixelPoly r₁ r₂ θ₁ θ₂ ↔
      let νx := r₁ * Real.sin θ₁
      let νy := r₁ * (1 - Real.cos θ₁)
      let ιx := r₁ * Real.sin θ₂
      let ιy := r₁ * (1 - Real.cos θ₂)
      let υx := r₂ * Real.sin θ₁
      let υy := r₂ * (1 - Real.cos θ₁)
      let ωx := r₂ * Real.sin θ₂
      let ωy := r₂ * (1 - Real.cos θ₂)
      Real.sin (θ₁ / 2) * (p 0 - νx) ≤ Real.cos (θ₁ / 2) * (p 1 - νy) ∧
      Real.cos (θ₂ / 2) * (p 1 - ιy) ≤ Real.sin (θ₂ / 2) * (p 0 - ιx) ∧
      (ιx - νx) * (p 1 - νy) ≤ (ιy - νy) * (p 0 - νx) ∧
      Real.sin θ₁ * (p 0 - υx) ≤ Real.cos θ₁ * (p 1 - υy) ∧
      Real.sin θ₂ * (p 0 - ωx) ≤ Real.cos θ₂ * (p 1 - ωy) :=
  Iff.rfl

/-- Constraint matrix `G ∈ ℝ^{5 × 2}` in the matrix-polyhedron representation `G *ᵥ p ≤ g` of
`circPixelPoly`. -/
noncomputable def circPixelPolyMatrix (r₁ θ₁ θ₂ : ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  ![![Real.sin (θ₁ / 2), -Real.cos (θ₁ / 2)],
    ![-Real.sin (θ₂ / 2), Real.cos (θ₂ / 2)],
    ![-(r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)),
      r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁],
    ![Real.sin θ₁, -Real.cos θ₁],
    ![Real.sin θ₂, -Real.cos θ₂]]

/-- Right-hand-side vector `g ∈ ℝ⁵` in the matrix-polyhedron representation `G *ᵥ p ≤ g` of
`circPixelPoly`. -/
noncomputable def circPixelPolyRhs (r₁ r₂ θ₁ θ₂ : ℝ) : Fin 5 → ℝ :=
  ![0, 0,
    r₁ ^ 2 * (Real.sin θ₂ * (1 - Real.cos θ₁) - Real.sin θ₁ * (1 - Real.cos θ₂)),
    r₂ * (1 - Real.cos θ₁),
    r₂ * (1 - Real.cos θ₂)]

private lemma ray_anchor_cancel (r φ : ℝ) :
    Real.sin (φ / 2) * (r * Real.sin φ) - Real.cos (φ / 2) * (r * (1 - Real.cos φ)) = 0 := by
  rw [sin_eq_two_mul_sin_cos_half φ, one_sub_cos_eq_two_mul_sin_sq φ]
  ring

private lemma tangent_anchor_eq (r φ : ℝ) :
    Real.sin φ * (r * Real.sin φ) - Real.cos φ * (r * (1 - Real.cos φ)) =
      r * (1 - Real.cos φ) := by
  linear_combination r * Real.sin_sq_add_cos_sq φ

/-- Exact identification of `circPixelPoly r₁ r₂ θ₁ θ₂` as the Euclidean preimage of the
five-inequality `Matrix.matrixPolyhedron` `{s | G *ᵥ s ≤ g}`. -/
theorem circPixelPoly_eq_matrixPolyhedron (r₁ r₂ θ₁ θ₂ : ℝ) :
    circPixelPoly r₁ r₂ θ₁ θ₂ =
      WithLp.ofLp ⁻¹'
        Matrix.matrixPolyhedron (circPixelPolyMatrix r₁ θ₁ θ₂) (circPixelPolyRhs r₁ r₂ θ₁ θ₂) := by
  ext p
  simp only [mem_circPixelPoly_iff, Set.mem_preimage, Matrix.mem_matrixPolyhedron_iff,
    Pi.le_def]
  have hm0 : (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 0 =
      Real.sin (θ₁ / 2) * p 0 + -Real.cos (θ₁ / 2) * p 1 := by
    simp [circPixelPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 1 =
      -Real.sin (θ₂ / 2) * p 0 + Real.cos (θ₂ / 2) * p 1 := by
    simp [circPixelPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm2 : (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 2 =
      -(r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * p 0 +
        (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) * p 1 := by
    simp [circPixelPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm3 : (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 3 =
      Real.sin θ₁ * p 0 + -Real.cos θ₁ * p 1 := by
    simp [circPixelPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm4 : (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 4 =
      Real.sin θ₂ * p 0 + -Real.cos θ₂ * p 1 := by
    simp [circPixelPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : Real.sin (θ₁ / 2) * (p 0 - r₁ * Real.sin θ₁) ≤
      Real.cos (θ₁ / 2) * (p 1 - r₁ * (1 - Real.cos θ₁)) ↔
      (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 0 ≤ circPixelPolyRhs r₁ r₂ θ₁ θ₂ 0 := by
    have ha := ray_anchor_cancel r₁ θ₁
    rw [hm0]
    change Real.sin (θ₁ / 2) * (p 0 - r₁ * Real.sin θ₁) ≤
        Real.cos (θ₁ / 2) * (p 1 - r₁ * (1 - Real.cos θ₁)) ↔
      Real.sin (θ₁ / 2) * p 0 + -Real.cos (θ₁ / 2) * p 1 ≤ 0
    constructor <;> intro h <;> linarith
  have h2 : Real.cos (θ₂ / 2) * (p 1 - r₁ * (1 - Real.cos θ₂)) ≤
      Real.sin (θ₂ / 2) * (p 0 - r₁ * Real.sin θ₂) ↔
      (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 1 ≤ circPixelPolyRhs r₁ r₂ θ₁ θ₂ 1 := by
    have ha := ray_anchor_cancel r₁ θ₂
    rw [hm1]
    change Real.cos (θ₂ / 2) * (p 1 - r₁ * (1 - Real.cos θ₂)) ≤
        Real.sin (θ₂ / 2) * (p 0 - r₁ * Real.sin θ₂) ↔
      -Real.sin (θ₂ / 2) * p 0 + Real.cos (θ₂ / 2) * p 1 ≤ 0
    constructor <;> intro h <;> linarith
  have h3 : (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) * (p 1 - r₁ * (1 - Real.cos θ₁)) ≤
      (r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * (p 0 - r₁ * Real.sin θ₁) ↔
      (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 2 ≤ circPixelPolyRhs r₁ r₂ θ₁ θ₂ 2 := by
    rw [hm2]
    change (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) * (p 1 - r₁ * (1 - Real.cos θ₁)) ≤
        (r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * (p 0 - r₁ * Real.sin θ₁) ↔
      -(r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * p 0 +
          (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) * p 1 ≤
        r₁ ^ 2 * (Real.sin θ₂ * (1 - Real.cos θ₁) - Real.sin θ₁ * (1 - Real.cos θ₂))
    constructor <;> intro h <;> linarith
  have h4 : Real.sin θ₁ * (p 0 - r₂ * Real.sin θ₁) ≤
      Real.cos θ₁ * (p 1 - r₂ * (1 - Real.cos θ₁)) ↔
      (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 3 ≤ circPixelPolyRhs r₁ r₂ θ₁ θ₂ 3 := by
    have ht := tangent_anchor_eq r₂ θ₁
    rw [hm3]
    change Real.sin θ₁ * (p 0 - r₂ * Real.sin θ₁) ≤
        Real.cos θ₁ * (p 1 - r₂ * (1 - Real.cos θ₁)) ↔
      Real.sin θ₁ * p 0 + -Real.cos θ₁ * p 1 ≤ r₂ * (1 - Real.cos θ₁)
    constructor <;> intro h <;> linarith
  have h5 : Real.sin θ₂ * (p 0 - r₂ * Real.sin θ₂) ≤
      Real.cos θ₂ * (p 1 - r₂ * (1 - Real.cos θ₂)) ↔
      (circPixelPolyMatrix r₁ θ₁ θ₂ *ᵥ p.ofLp) 4 ≤ circPixelPolyRhs r₁ r₂ θ₁ θ₂ 4 := by
    have ht := tangent_anchor_eq r₂ θ₂
    rw [hm4]
    change Real.sin θ₂ * (p 0 - r₂ * Real.sin θ₂) ≤
        Real.cos θ₂ * (p 1 - r₂ * (1 - Real.cos θ₂)) ↔
      Real.sin θ₂ * p 0 + -Real.cos θ₂ * p 1 ≤ r₂ * (1 - Real.cos θ₂)
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨c0, c1, c2, c3, c4⟩ i
    fin_cases i
    · exact h1.mp c0
    · exact h2.mp c1
    · exact h3.mp c2
    · exact h4.mp c3
    · exact h5.mp c4
  · intro hall
    exact ⟨h1.mpr (hall 0), h2.mpr (hall 1), h3.mpr (hall 2), h4.mpr (hall 3), h5.mpr (hall 4)⟩

/-- `circPixelPoly r₁ r₂ θ₁ θ₂` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_circPixelPoly (r₁ r₂ θ₁ θ₂ : ℝ) :
    TauCeti.IsConvexPolyhedron (circPixelPoly r₁ r₂ θ₁ θ₂) := by
  let G := circPixelPolyMatrix r₁ θ₁ θ₂
  let g := circPixelPolyRhs r₁ r₂ θ₁ θ₂
  let f : Fin 5 → EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := fun i ↦
    (G i 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      G i 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (g i)
  have hf (i : Fin 5) (p : EuclideanSpace ℝ (Fin 2)) :
      f i p = G i 0 * p 0 + G i 1 * p 1 - g i := by
    simp [f]
  have heq : circPixelPoly r₁ r₂ θ₁ θ₂ = {p | ∀ i : Fin 5, f i p ≤ 0} := by
    rw [circPixelPoly_eq_matrixPolyhedron]
    ext p
    simp only [Set.mem_preimage, Matrix.mem_matrixPolyhedron_iff, Pi.le_def,
      Set.mem_ofPred_eq, hf, sub_nonpos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall f

/-- `circPixelPoly r₁ r₂ θ₁ θ₂` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_circPixelPoly (r₁ r₂ θ₁ θ₂ : ℝ) :
    Convex ℝ (circPixelPoly r₁ r₂ θ₁ θ₂) :=
  (isConvexPolyhedron_circPixelPoly r₁ r₂ θ₁ θ₂).convex

/-- `circPixelPoly r₁ r₂ θ₁ θ₂` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_circPixelPoly (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsClosed (circPixelPoly r₁ r₂ θ₁ θ₂) :=
  (isConvexPolyhedron_circPixelPoly r₁ r₂ θ₁ θ₂).isClosed

private lemma sin_chord_diff_nonpos {θ₁ θ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hlo : θ₁ ≤ θ)
    (hhi : θ ≤ θ₂) (hθ₂ : θ₂ ≤ 2 * Real.pi) :
    Real.sin (θ₂ - θ₁) - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁) ≤ 0 ∧
      Real.sin θ₂ - Real.sin θ₁ - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁) ≤ 0 := by
  set m := (θ₁ + θ₂) / 2 with hm
  set δ := (θ₂ - θ₁) / 2 with hδ
  set u := θ - m with hu
  have hδ₀ : 0 ≤ δ := by linarith [hδ]
  have hδπ : δ ≤ Real.pi := by linarith [hδ]
  have hsinδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ₀ hδπ
  have hu_le : |u| ≤ δ := abs_le.mpr ⟨by linarith [hm, hδ, hu], by linarith [hm, hδ, hu]⟩
  have hcos_δu : Real.cos δ ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, hu_le.trans hδπ⟩ ⟨hδ₀, hδπ⟩ hu_le
  have hm_abs : |m - Real.pi| ≤ Real.pi - δ :=
    abs_le.mpr ⟨by linarith [hm, hδ], by linarith [hm, hδ]⟩
  have hcos_mδ : Real.cos m ≤ Real.cos δ := by
    have hcos_pi : Real.cos (Real.pi - δ) ≤ Real.cos (m - Real.pi) := by
      rw [← Real.cos_abs (m - Real.pi)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hm_abs.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hm_abs
    rw [Real.cos_pi_sub, Real.cos_sub_pi] at hcos_pi
    linarith
  have hid1 : Real.sin (θ₂ - θ₁) - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁) =
      2 * Real.sin δ * (Real.cos δ - Real.cos u) := by
    rw [show θ₂ - θ₁ = 2 * δ by linarith [hδ], show θ₂ - θ = δ - u by linarith [hm, hδ, hu],
      show θ - θ₁ = δ + u by linarith [hm, hδ, hu], Real.sin_two_mul, Real.sin_sub, Real.sin_add]
    ring
  have hid2 : Real.sin θ₂ - Real.sin θ₁ - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁) =
      2 * Real.sin δ * (Real.cos m - Real.cos u) := by
    rw [show θ₂ - θ = δ - u by linarith [hm, hδ, hu],
      show θ - θ₁ = δ + u by linarith [hm, hδ, hu],
      show θ₂ = m + δ by linarith [hm, hδ], show θ₁ = m - δ by linarith [hm, hδ],
      Real.sin_add, Real.sin_sub, Real.sin_sub, Real.sin_add]
    ring
  rw [hid1, hid2]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith),
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩

/-- Soundness of the polygonal overapproximation `G^C`: for `0 < r₁` and `0 < θ₁, θ₂ < 2 * π`,
every point of the curved turning pixel `circPixelSet r₁ r₂ θ₁ θ₂` belongs to
`circPixelPoly r₁ r₂ θ₁ θ₂`. -/
theorem circPixelSet_subset_circPixelPoly {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < 2 * Real.pi) :
    circPixelSet r₁ r₂ θ₁ θ₂ ⊆ circPixelPoly r₁ r₂ θ₁ θ₂ := by
  rintro p ⟨r, hr, θ, hθ, rfl⟩
  have hrpos : 0 < r := hr₁.trans_le hr.1
  have hθ0 : 0 < θ := hθ₁.trans_le hθ.1
  have hθ2 : θ < 2 * Real.pi := hθ.2.trans_lt hθ₂
  simp only [mem_circPixelPoly_iff, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one]
  have hsin_half : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc1 : Real.sin (θ₁ / 2) * (r * Real.sin θ - r₁ * Real.sin θ₁) ≤
      Real.cos (θ₁ / 2) * (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₁)) := by
    have hs_pos : 0 ≤ Real.sin ((θ - θ₁) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ₁, hθ2])
    have hid : Real.cos (θ₁ / 2) * (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₁)) -
        Real.sin (θ₁ / 2) * (r * Real.sin θ - r₁ * Real.sin θ₁) =
        2 * r * Real.sin (θ / 2) * Real.sin ((θ - θ₁) / 2) := by
      have ha1 := ray_anchor_cancel r₁ θ₁
      rw [show (θ - θ₁) / 2 = θ / 2 - θ₁ / 2 by ring, Real.sin_sub,
        sin_eq_two_mul_sin_cos_half θ, one_sub_cos_eq_two_mul_sin_sq θ]
      linear_combination ha1
    linarith [show 0 ≤ 2 * r * Real.sin (θ / 2) * Real.sin ((θ - θ₁) / 2) by positivity]
  have hc2 : Real.cos (θ₂ / 2) * (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₂)) ≤
      Real.sin (θ₂ / 2) * (r * Real.sin θ - r₁ * Real.sin θ₂) := by
    have hs_pos : 0 ≤ Real.sin ((θ₂ - θ) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ0, hθ₂])
    have hid : Real.sin (θ₂ / 2) * (r * Real.sin θ - r₁ * Real.sin θ₂) -
        Real.cos (θ₂ / 2) * (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₂)) =
        2 * r * Real.sin (θ / 2) * Real.sin ((θ₂ - θ) / 2) := by
      have ha2 := ray_anchor_cancel r₁ θ₂
      rw [show (θ₂ - θ) / 2 = θ₂ / 2 - θ / 2 by ring, Real.sin_sub,
        sin_eq_two_mul_sin_cos_half θ, one_sub_cos_eq_two_mul_sin_sq θ]
      linear_combination -ha2
    linarith [show 0 ≤ 2 * r * Real.sin (θ / 2) * Real.sin ((θ₂ - θ) / 2) by positivity]
  have hc3 : (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) *
        (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₁)) ≤
      (r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * (r * Real.sin θ - r₁ * Real.sin θ₁) := by
    rcases sin_chord_diff_nonpos hθ₁.le hθ.1 hθ.2 hθ₂.le with ⟨hf1, hf2⟩
    have hid : (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) *
          (r * (1 - Real.cos θ) - r₁ * (1 - Real.cos θ₁)) -
        (r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * (r * Real.sin θ - r₁ * Real.sin θ₁) =
        r₁ ^ 2 * (Real.sin (θ₂ - θ₁) - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁)) +
        r₁ * (r - r₁) * (Real.sin θ₂ - Real.sin θ₁ - Real.sin (θ₂ - θ) - Real.sin (θ - θ₁)) := by
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    have hrr₁ : 0 ≤ r - r₁ := sub_nonneg.mpr hr.1
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r₁) hf1,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr₁.le hrr₁) hf2]
  have hc4 : Real.sin θ₁ * (r * Real.sin θ - r₂ * Real.sin θ₁) ≤
      Real.cos θ₁ * (r * (1 - Real.cos θ) - r₂ * (1 - Real.cos θ₁)) := by
    have hid : Real.cos θ₁ * (r * (1 - Real.cos θ) - r₂ * (1 - Real.cos θ₁)) -
        Real.sin θ₁ * (r * Real.sin θ - r₂ * Real.sin θ₁) =
        (r₂ - r) * (1 - Real.cos θ₁) + r * (1 - Real.cos (θ - θ₁)) := by
      rw [Real.cos_sub]
      linear_combination r₂ * Real.sin_sq_add_cos_sq θ₁
    have h1 : 0 ≤ (r₂ - r) * (1 - Real.cos θ₁) :=
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr (Real.cos_le_one θ₁))
    have h2 : 0 ≤ r * (1 - Real.cos (θ - θ₁)) :=
      mul_nonneg hrpos.le (sub_nonneg.mpr (Real.cos_le_one _))
    linarith
  have hc5 : Real.sin θ₂ * (r * Real.sin θ - r₂ * Real.sin θ₂) ≤
      Real.cos θ₂ * (r * (1 - Real.cos θ) - r₂ * (1 - Real.cos θ₂)) := by
    have hid : Real.cos θ₂ * (r * (1 - Real.cos θ) - r₂ * (1 - Real.cos θ₂)) -
        Real.sin θ₂ * (r * Real.sin θ - r₂ * Real.sin θ₂) =
        (r₂ - r) * (1 - Real.cos θ₂) + r * (1 - Real.cos (θ - θ₂)) := by
      rw [Real.cos_sub]
      linear_combination r₂ * Real.sin_sq_add_cos_sq θ₂
    have h1 : 0 ≤ (r₂ - r) * (1 - Real.cos θ₂) :=
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr (Real.cos_le_one θ₂))
    have h2 : 0 ≤ r * (1 - Real.cos (θ - θ₂)) :=
      mul_nonneg hrpos.le (sub_nonneg.mpr (Real.cos_le_one _))
    linarith
  exact ⟨hc1, hc2, hc3, hc4, hc5⟩

/-- The origin `0` never belongs to `circPixelPoly r₁ r₂ θ₁ θ₂` when `0 < r₁` and
`0 < θ₁ < θ₂ < 2 * π`. -/
theorem zero_notMem_circPixelPoly {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ circPixelPoly r₁ r₂ θ₁ θ₂ := by
  intro hp
  have h3 := hp.2.2.1
  dsimp only [PiLp.zero_apply] at h3
  have hs1 : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsd : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hid : (r₁ * (1 - Real.cos θ₂) - r₁ * (1 - Real.cos θ₁)) * (0 - r₁ * Real.sin θ₁) -
      (r₁ * Real.sin θ₂ - r₁ * Real.sin θ₁) * (0 - r₁ * (1 - Real.cos θ₁)) =
      -(4 * r₁ ^ 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) *
        Real.sin ((θ₂ - θ₁) / 2)) := by
    rw [show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, Real.sin_sub,
      sin_eq_two_mul_sin_cos_half θ₁, sin_eq_two_mul_sin_cos_half θ₂,
      one_sub_cos_eq_two_mul_sin_sq θ₁, one_sub_cos_eq_two_mul_sin_sq θ₂]
    ring
  have hpos : 0 < 4 * r₁ ^ 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) *
      Real.sin ((θ₂ - θ₁) / 2) := by
    positivity
  linarith

/-- Every point `p ∈ circPixelPoly r₁ r₂ θ₁ θ₂` lies strictly in the upper half-plane `0 < p 1`
when `0 < r₁` and `0 < θ₁ < θ₂ < 2 * π`. -/
theorem pos_y_of_mem_circPixelPoly {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ circPixelPoly r₁ r₂ θ₁ θ₂) : 0 < p 1 := by
  have h1 := hp.1
  have h2 := hp.2.1
  dsimp only at h1 h2
  have ha1 := ray_anchor_cancel r₁ θ₁
  have ha2 := ray_anchor_cancel r₁ θ₂
  have hray1 : 0 ≤ Real.cos (θ₁ / 2) * p 1 - Real.sin (θ₁ / 2) * p 0 := by linarith
  have hray2 : 0 ≤ Real.sin (θ₂ / 2) * p 0 - Real.cos (θ₂ / 2) * p 1 := by linarith
  have hs1 : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsd : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcomb : Real.sin (θ₂ / 2) * (Real.cos (θ₁ / 2) * p 1 - Real.sin (θ₁ / 2) * p 0) +
      Real.sin (θ₁ / 2) * (Real.sin (θ₂ / 2) * p 0 - Real.cos (θ₂ / 2) * p 1) =
      Real.sin ((θ₂ - θ₁) / 2) * p 1 := by
    rw [show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, Real.sin_sub]
    ring
  have hmul_nn : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) * p 1 := by
    rw [← hcomb]
    exact add_nonneg (mul_nonneg hs2.le hray1) (mul_nonneg hs1.le hray2)
  have hy_nn : 0 ≤ p 1 := nonneg_of_mul_nonneg_right hmul_nn hsd
  rcases eq_or_lt_of_le hy_nn with hy0 | hypos
  · exfalso
    have hx_le : p 0 ≤ 0 := by
      rw [← hy0, mul_zero, zero_sub] at hray1
      nlinarith
    have hx_ge : 0 ≤ p 0 := by
      rw [← hy0, mul_zero, sub_zero] at hray2
      nlinarith
    have hp0 : p = 0 := planar_ext (le_antisymm hx_le hx_ge) hy0.symm
    exact zero_notMem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂ (hp0 ▸ hp)
  · exact hypos

/-- Every point `p ∈ circPixelPoly r₁ r₂ θ₁ θ₂` satisfies `thetaM (p 0) (p 1) ∈ Set.Icc θ₁ θ₂`
when `0 < r₁` and `0 < θ₁ < θ₂ < 2 * π`. -/
theorem thetaM_mem_Icc_of_mem_circPixelPoly {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ circPixelPoly r₁ r₂ θ₁ θ₂) : thetaM (p 0) (p 1) ∈ Set.Icc θ₁ θ₂ := by
  have hy : 0 < p 1 := pos_y_of_mem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂ hp
  set x := p 0
  set y := p 1
  set R := Real.sqrt (x ^ 2 + y ^ 2)
  set α := Real.arctan2 y x
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by have : 0 < y ^ 2 := sq_pos_of_pos hy; positivity)
  have hα : α ∈ Set.Ioo 0 Real.pi := arctan2_mem_Ioo_of_pos_y hy
  have hxR : R * Real.cos α = x := Real.norm_mul_cos_arctan2 y x
  have hyR : R * Real.sin α = y := Real.norm_mul_sin_arctan2 y x
  have h1 := hp.1
  have h2 := hp.2.1
  dsimp only at h1 h2
  have ha1 := ray_anchor_cancel r₁ θ₁
  have ha2 := ray_anchor_cancel r₁ θ₂
  have hray1 : 0 ≤ R * Real.sin (α - θ₁ / 2) := by
    rw [Real.sin_sub, show R * (Real.sin α * Real.cos (θ₁ / 2) - Real.cos α * Real.sin (θ₁ / 2)) =
        Real.cos (θ₁ / 2) * y - Real.sin (θ₁ / 2) * x by rw [← hxR, ← hyR]; ring]
    linarith
  have hray2 : 0 ≤ R * Real.sin (θ₂ / 2 - α) := by
    rw [Real.sin_sub, show R * (Real.sin (θ₂ / 2) * Real.cos α - Real.cos (θ₂ / 2) * Real.sin α) =
        Real.sin (θ₂ / 2) * x - Real.cos (θ₂ / 2) * y by rw [← hxR, ← hyR]; ring]
    linarith
  have habs1 : |α - θ₁ / 2| < Real.pi :=
    abs_lt.mpr ⟨by linarith [hα.1, hθ₁, hθ₁₂, hθ₂], by linarith [hα.2, hθ₁]⟩
  have habs2 : |θ₂ / 2 - α| < Real.pi :=
    abs_lt.mpr ⟨by linarith [hθ₁, hθ₁₂, hα.2], by linarith [hθ₂, hα.1]⟩
  have hle1 : θ₁ / 2 ≤ α := by
    have hs := nonneg_of_mul_nonneg_right hray1 hRpos
    linarith [(sin_nonneg_iff_nonneg_of_abs_lt_pi habs1).mp hs]
  have hle2 : α ≤ θ₂ / 2 := by
    have hs := nonneg_of_mul_nonneg_right hray2 hRpos
    linarith [(sin_nonneg_iff_nonneg_of_abs_lt_pi habs2).mp hs]
  rw [thetaM_def]
  exact ⟨by linarith, by linarith⟩

/-- Uniform circular-wavefront path-length bounds over the entire convex polygon
`circPixelPoly r₁ r₂ θ₁ θ₂`: for `0 < r₁` and `0 < θ₁ < θ₂ < 2 * π`, every point
`p ∈ circPixelPoly r₁ r₂ θ₁ θ₂` satisfies the `sinc` upper and lower bounds. -/
theorem turningArcLength_bounds_of_mem_circPixelPoly {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ circPixelPoly r₁ r₂ θ₁ θ₂) :
    Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / Real.sinc (θ₁ / 2) ≤
        pathLength (p 0) (p 1) (thetaM (p 0) (p 1)) (radiusM (p 0) (p 1)) ∧
      pathLength (p 0) (p 1) (thetaM (p 0) (p 1)) (radiusM (p 0) (p 1)) ≤
        Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / Real.sinc (θ₂ / 2) := by
  have hy := pos_y_of_mem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂ hp
  have htm := thetaM_mem_Icc_of_mem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂ hp
  exact turningArcLength_bounds hy hθ₁ htm.1 htm.2 hθ₂

/-- Non-vacuity and separation witness for `circPixelSet` and `circPixelPoly`: for the turning
pixel `(r₁, r₂, θ₁, θ₂) = (1, 2, π / 3, 2 * π / 3)`, the corner `(√3 / 2, 1 / 2)` lies in
`circPixelSet` and `circPixelPoly`, while `0` lies outside `circPixelPoly`. -/
theorem circPixelPoly_nonempty_witness :
    let p := EuclideanGeometry.planarPoint (Real.sqrt 3 / 2) (1 / 2)
    p ∈ circPixelSet 1 2 (Real.pi / 3) (2 * Real.pi / 3) ∧
      p ∈ circPixelPoly 1 2 (Real.pi / 3) (2 * Real.pi / 3) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ circPixelPoly 1 2 (Real.pi / 3) (2 * Real.pi / 3) := by
  have hp_set : EuclideanGeometry.planarPoint (Real.sqrt 3 / 2) (1 / 2) ∈
      circPixelSet 1 2 (Real.pi / 3) (2 * Real.pi / 3) := by
    refine ⟨1, ⟨le_rfl, by norm_num⟩, Real.pi / 3, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [one_mul, Real.sin_pi_div_three, Real.cos_pi_div_three]
    apply planar_ext
    · simp only [EuclideanGeometry.planarPoint_apply_zero]
    · simp only [EuclideanGeometry.planarPoint_apply_one]
      norm_num
  refine ⟨hp_set,
    circPixelSet_subset_circPixelPoly one_pos (by positivity) (by linarith [Real.pi_pos]) hp_set,
    zero_notMem_circPixelPoly one_pos (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])⟩

end CircularApprox

end Papers.arxiv_2205_04833
