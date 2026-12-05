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

public import Papers.arxiv_2205_04833.Kinematics
public import Papers.arxiv_2205_04833.TangentAngle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Path Length Ordering and Extremal Turn-to-Bearing Distances

Formalization under standard Lean axioms of the path-length ordering theorems, minimum and
maximum reachable path-length formulas, interval attainment, right-turn reflection symmetry, and
bilateral turn-to-bearing distance formulas from Section "Path Length Properties" of
Kouskoulas et al. (`arXiv:2205.04833v1`,
`horiz-analysis_of_horizontal_motion.tex`).

## Main declarations

* `IsReachableLeft`, `leftReachableLengths`, `IsReachableRight`, `rightReachableLengths`,
  `IsReachableEither`, `eitherReachableLengths`: canonical-frame reachability predicates and sets
  of positive achievable path lengths.
* `hasDerivAt_depRadius`, `hasDerivAt_pathLength_depRadius`: smooth
  angle-parameterized derivative identities for `depRadius` and `pathLength` on `(0, 2π)`.
* `depRadius_strictMono`, `depAngle_strictMono`, `pathLength_depAngle_strictMono`,
  `pathLength_depAngle_lt_turningLimit`, `pathLength_turningLimit_eq`: monotonicity of required
  turn radius in approach angle, monotonicity of approach angle and total path length in turn
  radius, and strict bound by the circular turning limit.
* `dMinLeft`, `dMaxLeft`, `dMinLeft_isLeast`, `dMaxLeft_isGreatest`,
  `leftReachableLengths_eq_Icc`, `dMinLeft_mem_leftReachableLengths`,
  `dMaxLeft_mem_leftReachableLengths`, `dMinLeft_le_dMaxLeft`, `dMinLeft_pos`: piecewise
  minimum and maximum left-turn path lengths and full interval attainment.
* `dMinRight`, `dMaxRight`, `dMinRight_isLeast`, `dMaxRight_isGreatest`,
  `rightReachableLengths_eq_Icc`, `dMinRight_mem_rightReachableLengths`,
  `dMaxRight_mem_rightReachableLengths`, `dMinRight_le_dMaxRight`, `dMinRight_pos`: right-turn
  distance formulas and attainment via reflection across the horizontal axis.
* `dMinEither`, `dMaxEither`, `dMinEither_isLeast`, `dMaxEither_isGreatest`,
  `eitherReachableLengths_eq_Icc`, `dMinEither_mem_eitherReachableLengths`,
  `dMaxEither_mem_eitherReachableLengths`, `dMinEither_le_dMaxEither`, `dMinEither_pos`,
  `dEither_unbounded_angle_erratum_witness`: bilateral distance formulas under `[-π, π]` bearing
  bounds and counterexample witness when `|θ| > π`.

## Source correspondence

* `horiz-analysis_of_horizontal_motion.tex` (`arXiv:2205.04833v1`):
  - Approach-angle radius ordering (`thm:radius-ordering`, lines 164--173):
    `depRadius_strictMono`, `depAngle_strictMono`.
  - Radius path-length ordering (`thm:path-length-ordering`, lines 175--189):
    `pathLength_depAngle_strictMono`, `pathLength_depAngle_lt_turningLimit`.
  - Minimum and maximum bearing-constrained path lengths (`thm:minlen`, `thm:maxlen`,
    `eq:min1`, `eq:max1`, lines 199--251): `dMinLeft`, `dMaxLeft`, `dMinLeft_isLeast`,
    `dMaxLeft_isGreatest`, `leftReachableLengths_eq_Icc`.
  - Right-turn reflection symmetry (lines 254--279): `dMinRight`, `dMaxRight`,
    `dMinRight_isLeast`, `dMaxRight_isGreatest`, `rightReachableLengths_eq_Icc`.
  - Bilateral distance formulas (`d^either`, lines 281--293): `dMinEither`, `dMaxEither`,
    `dMinEither_isLeast`, `dMaxEither_isGreatest`, `eitherReachableLengths_eq_Icc`.

## Formalization Notes

* Bilateral distance formula `d^either` (`horiz-analysis_of_horizontal_motion.tex`, lines
  281--293, `arXiv:2205.04833v1`): the source states `d^either` assuming only `rβ < 0 < rα`
  and `θα ≤ 0 ≤ θβ` (with `|θα|, |θβ| < 2π`) and defines `d^either(x, 0) = x`. When `θβ > π`
  (or `θα < -π`), points on the negative horizontal ray `(-∞, 0) × {0}` are reachable with
  positive length, whereas `y = 0 => x` yields negative values; similarly turns exceeding `±π`
  cross between half-planes. Under the half-plane restriction `-π ≤ θα` and `θβ ≤ π`,
  `dMinEither` and `dMaxEither` give the exact least and greatest lengths. See
  `dEither_unbounded_angle_erratum_witness`.
-/

@[expose] public section

open Filter Set
open scoped Real EuclideanGeometry

namespace Papers.arxiv_2205_04833

/-! ### Reachability Predicates and Achievable Length Sets -/

section Reachability

/-- Reachability of `(x, y)` in canonical frame `(x₀, y₀, θ₀) = (0, 0, 0)` by a left-turn
trajectory with bounds `b` and positive path length `d > 0`. -/
def IsReachableLeft (b : TurnBounds) (x y : ℝ) : Prop :=
  ∃ r θc d, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
    turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y

/-- Definitional unfolding of `IsReachableLeft`. -/
theorem isReachableLeft_def (b : TurnBounds) (x y : ℝ) : IsReachableLeft b x y ↔
    ∃ r θc d, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- Set of positive path lengths `d > 0` achieving `(x, y)` under left-turn bounds `b`. -/
def leftReachableLengths (b : TurnBounds) (x y : ℝ) : Set ℝ :=
  {d | ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
    turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y}

/-- Definitional unfolding of `leftReachableLengths`. -/
theorem leftReachableLengths_def (b : TurnBounds) (x y : ℝ) : leftReachableLengths b x y =
    {d | ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y} := rfl

/-- Membership characterization for `leftReachableLengths`. -/
theorem mem_leftReachableLengths_iff {b : TurnBounds} {x y d : ℝ} :
    d ∈ leftReachableLengths b x y ↔ ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧
      0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- `IsReachableLeft b x y` holds if and only if `leftReachableLengths b x y` is nonempty. -/
theorem isReachableLeft_iff_nonempty {b : TurnBounds} {x y : ℝ} :
    IsReachableLeft b x y ↔ (leftReachableLengths b x y).Nonempty :=
  ⟨fun ⟨r, θc, d, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨d, r, θc, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨d, r, θc, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨r, θc, d, h1, h2, h3, h4, h5, h6⟩⟩

/-- Reachability of `(x, y)` in canonical frame by a right-turn trajectory with bounds `b` and
positive path length `d > 0`. -/
def IsReachableRight (b : TurnBounds) (x y : ℝ) : Prop :=
  ∃ r θc d, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
    turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y

/-- Definitional unfolding of `IsReachableRight`. -/
theorem isReachableRight_def (b : TurnBounds) (x y : ℝ) : IsReachableRight b x y ↔
    ∃ r θc d, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- Set of positive path lengths `d > 0` achieving `(x, y)` under right-turn bounds `b`. -/
def rightReachableLengths (b : TurnBounds) (x y : ℝ) : Set ℝ :=
  {d | ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
    turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y}

/-- Definitional unfolding of `rightReachableLengths`. -/
theorem rightReachableLengths_def (b : TurnBounds) (x y : ℝ) : rightReachableLengths b x y =
    {d | ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧ 0 < d ∧
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y} := rfl

/-- Membership characterization for `rightReachableLengths`. -/
theorem mem_rightReachableLengths_iff {b : TurnBounds} {x y d : ℝ} :
    d ∈ rightReachableLengths b x y ↔ ∃ r θc, b.rα ≤ r ∧ r ≤ b.rβ ∧ b.θα ≤ θc ∧ θc ≤ b.θβ ∧
      0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- `IsReachableRight b x y` holds if and only if `rightReachableLengths b x y` is nonempty. -/
theorem isReachableRight_iff_nonempty {b : TurnBounds} {x y : ℝ} :
    IsReachableRight b x y ↔ (rightReachableLengths b x y).Nonempty :=
  ⟨fun ⟨r, θc, d, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨d, r, θc, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨d, r, θc, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨r, θc, d, h1, h2, h3, h4, h5, h6⟩⟩

/-- Bilateral reachability of `(x, y)` in canonical frame under `chiEither` bounds `b` and
positive path length `d > 0`. -/
def IsReachableEither (b : TurnBounds) (x y : ℝ) : Prop :=
  ∃ r θc d, ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) ∧
    0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y

/-- Definitional unfolding of `IsReachableEither`. -/
theorem isReachableEither_def (b : TurnBounds) (x y : ℝ) : IsReachableEither b x y ↔
    ∃ r θc d, ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) ∧
      0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- Set of positive path lengths `d > 0` achieving `(x, y)` under bilateral bounds `b`. -/
def eitherReachableLengths (b : TurnBounds) (x y : ℝ) : Set ℝ :=
  {d | ∃ r θc, ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) ∧
    0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y}

/-- Definitional unfolding of `eitherReachableLengths`. -/
theorem eitherReachableLengths_def (b : TurnBounds) (x y : ℝ) : eitherReachableLengths b x y =
    {d | ∃ r θc, ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) ∧
      0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y} := rfl

/-- Membership characterization for `eitherReachableLengths`. -/
theorem mem_eitherReachableLengths_iff {b : TurnBounds} {x y d : ℝ} :
    d ∈ eitherReachableLengths b x y ↔ ∃ r θc,
      ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) ∧
      0 < d ∧ turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := Iff.rfl

/-- `IsReachableEither b x y` holds if and only if `eitherReachableLengths b x y` is nonempty. -/
theorem isReachableEither_iff_nonempty {b : TurnBounds} {x y : ℝ} :
    IsReachableEither b x y ↔ (eitherReachableLengths b x y).Nonempty :=
  ⟨fun ⟨r, θc, d, h1, h2, h3⟩ ↦ ⟨d, r, θc, h1, h2, h3⟩,
    fun ⟨d, r, θc, h1, h2, h3⟩ ↦ ⟨r, θc, d, h1, h2, h3⟩⟩

private def flipTurnBounds (b : TurnBounds) : TurnBounds :=
  ⟨b.x₀, b.y₀, -b.θ₀, -b.rβ, -b.rα, -b.θβ, -b.θα, b.sα, b.sβ⟩

private lemma isRightTurn_iff_flip_isLeftTurn (b : TurnBounds) :
    b.IsRightTurn ↔ (flipTurnBounds b).IsLeftTurn := by
  simp only [TurnBounds.isRightTurn_def, TurnBounds.isLeftTurn_def, flipTurnBounds]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;> exact ⟨by linarith,
    by linarith, by linarith, by linarith, by linarith, h6, h7⟩

private lemma isEitherTurn_iff_flip_isEitherTurn (b : TurnBounds) :
    b.IsEitherTurn ↔ (flipTurnBounds b).IsEitherTurn := by
  simp only [TurnBounds.isEitherTurn_def, flipTurnBounds]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;> exact ⟨by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, h7, h8⟩

private lemma turnPath_neg_eq_planarPoint_iff (r θc d x y : ℝ) :
    turnPath (-r) 0 0 (-θc) d = EuclideanGeometry.planarPoint x (-y) ↔
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y := by
  rw [turnPath_neg_eq_reflectY, reflectY_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one] at h0 h1
  ext i; fin_cases i
  · simpa using h0
  · change (turnPath r 0 0 θc d) 1 = EuclideanGeometry.planarPoint x y 1
    rw [EuclideanGeometry.planarPoint_apply_one]; linarith

private lemma rightReachableLengths_eq_leftReachableLengths_flip (b : TurnBounds) (x y : ℝ) :
    rightReachableLengths b x y = leftReachableLengths (flipTurnBounds b) x (-y) := by
  ext d; simp only [mem_rightReachableLengths_iff, mem_leftReachableLengths_iff, flipTurnBounds]
  refine ⟨fun ⟨r, θc, h1, h2, h3, h4, hd, hpt⟩ ↦ ⟨-r, -θc, by linarith, by linarith, by linarith,
      by linarith, hd, (turnPath_neg_eq_planarPoint_iff r θc d x y).mpr hpt⟩,
    fun ⟨r, θc, h1, h2, h3, h4, hd, hpt⟩ ↦ ⟨-r, -θc, by linarith, by linarith, by linarith,
      by linarith, hd, by rw [← turnPath_neg_eq_planarPoint_iff (-r) (-θc) d x y]; simpa using hpt⟩⟩

private lemma isReachableRight_iff_isReachableLeft_flip (b : TurnBounds) (x y : ℝ) :
    IsReachableRight b x y ↔ IsReachableLeft (flipTurnBounds b) x (-y) := by
  rw [isReachableRight_iff_nonempty, isReachableLeft_iff_nonempty,
    rightReachableLengths_eq_leftReachableLengths_flip]

private lemma eitherReachableLengths_eq_flip (b : TurnBounds) (x y : ℝ) :
    eitherReachableLengths b x y = eitherReachableLengths (flipTurnBounds b) x (-y) := by
  ext d; simp only [mem_eitherReachableLengths_iff, flipTurnBounds]
  refine ⟨fun ⟨r, θc, hchi, hd, hpt⟩ ↦ ?_, fun ⟨r, θc, hchi, hd, hpt⟩ ↦ ?_⟩
  · rcases hchi with ⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩
    · exact ⟨-r, -θc, Or.inr ⟨by linarith, by linarith, by linarith⟩, hd,
        (turnPath_neg_eq_planarPoint_iff r θc d x y).mpr hpt⟩
    · exact ⟨-r, -θc, Or.inl ⟨by linarith, by linarith, by linarith⟩, hd,
        (turnPath_neg_eq_planarPoint_iff r θc d x y).mpr hpt⟩
  · rcases hchi with ⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩
    · exact ⟨-r, -θc, Or.inr ⟨by linarith, by linarith, by linarith⟩, hd,
        by rw [← turnPath_neg_eq_planarPoint_iff (-r) (-θc) d x y]; simpa using hpt⟩
    · exact ⟨-r, -θc, Or.inl ⟨by linarith, by linarith, by linarith⟩, hd,
        by rw [← turnPath_neg_eq_planarPoint_iff (-r) (-θc) d x y]; simpa using hpt⟩

private lemma isReachableEither_iff_flip (b : TurnBounds) (x y : ℝ) :
    IsReachableEither b x y ↔ IsReachableEither (flipTurnBounds b) x (-y) := by
  rw [isReachableEither_iff_nonempty, isReachableEither_iff_nonempty,
    eitherReachableLengths_eq_flip]

end Reachability

/-! ### Smooth Angle-Parameterized Derivatives and Ordering Theorems -/

section DerivativesAndOrdering

private lemma one_sub_cos_eq_two_sin_sq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
  linarith

private lemma one_sub_cos_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos θ := by
  have h : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [one_sub_cos_eq_two_sin_sq]; positivity

/-- Exact algebraic identity expressing the straight exit distance `d_st` in terms of `x`, `y`,
and `θ` when `1 - cos θ ≠ 0`. -/
theorem depRadius_straightDist_eq (x y : ℝ) {θ : ℝ} (hcos : 1 - Real.cos θ ≠ 0) :
    (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
        (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ =
      (x * (Real.cos θ - 1) + y * Real.sin θ) / (1 - Real.cos θ) := by
  have hr : depRadius x y θ * (1 - Real.cos θ) = x * Real.sin θ - y * Real.cos θ := by
    rw [depRadius_def]; exact div_mul_cancel₀ _ hcos
  rw [eq_div_iff hcos]; linear_combination -Real.sin θ * hr - x * Real.sin_sq_add_cos_sq θ

private lemma depRadius_dst_polar_eq (x y : ℝ) {θ : ℝ} (hcos : 1 - Real.cos θ ≠ 0) :
    let α := Real.arctan2 y x; let R := Real.sqrt (x ^ 2 + y ^ 2); let r := depRadius x y θ
    let d_st := (x - r * Real.sin θ) * Real.cos θ + (y - r * (1 - Real.cos θ)) * Real.sin θ
    Real.sin (θ / 2) ≠ 0 ∧ d_st = R * Real.sin (α - θ / 2) / Real.sin (θ / 2) := by
  intro α R r d_st
  have hxR : R * Real.cos α = x := Real.norm_mul_cos_arctan2 y x
  have hyR : R * Real.sin α = y := Real.norm_mul_sin_arctan2 y x
  have h1mc := one_sub_cos_eq_two_sin_sq θ
  have hs_ne : Real.sin (θ / 2) ≠ 0 := fun hs ↦ hcos (by rw [h1mc, hs]; ring)
  have h1 : d_st * (1 - Real.cos θ) = x * (Real.cos θ - 1) + y * Real.sin θ := by
    rw [show d_st = (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
      (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ by rfl,
      depRadius_straightDist_eq x y hcos]; exact div_mul_cancel₀ _ hcos
  have h2 : (x * (Real.cos θ - 1) + y * Real.sin θ) * Real.sin (θ / 2) =
      R * Real.sin (α - θ / 2) * (1 - Real.cos θ) := by
    rw [show Real.cos θ - 1 = -(1 - Real.cos θ) by ring, h1mc,
      show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.sin_two_mul (θ / 2),
      Real.sin_sub, ← hxR, ← hyR]; ring
  rw [← h1] at h2
  exact ⟨hs_ne, (eq_div_iff hs_ne).mpr (mul_right_cancel₀ hcos (by rwa [mul_right_comm] at h2))⟩

/-- Smooth derivative of `θ ↦ depRadius x y θ` on `(0, 2π)`:
`HasDerivAt (depRadius x y) (((x * (cos θ - 1) + y * sin θ) / (1 - cos θ)) / (1 - cos θ)) θ`. -/
theorem hasDerivAt_depRadius {x y θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (depRadius x y)
      (((x * (Real.cos θ - 1) + y * Real.sin θ) / (1 - Real.cos θ)) / (1 - Real.cos θ)) θ := by
  have h1mc := one_sub_cos_pos_of_Ioo hθ
  have hdiv := (((Real.hasDerivAt_sin θ).const_mul x).fun_sub
    ((Real.hasDerivAt_cos θ).const_mul y)).fun_div
    ((hasDerivAt_const θ 1).fun_sub (Real.hasDerivAt_cos θ)) h1mc.ne'
  rw [show (fun t ↦ (x * Real.sin t - y * Real.cos t) / (1 - Real.cos t)) = depRadius x y from
    funext fun t ↦ (depRadius_def x y t).symm] at hdiv
  convert hdiv using 1; field_simp [h1mc.ne']; linear_combination x * Real.sin_sq_add_cos_sq θ

/-- Variant of `hasDerivAt_depRadius` writing the numerator explicitly as the straight exit
distance `d_st`. -/
theorem hasDerivAt_depRadius_dst {x y θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (depRadius x y)
      (((x - depRadius x y θ * Real.sin θ) * Real.cos θ +
        (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ) / (1 - Real.cos θ)) θ := by
  rw [depRadius_straightDist_eq x y (one_sub_cos_pos_of_Ioo hθ).ne']; exact hasDerivAt_depRadius hθ

private lemma tangent_sq_eq_dst_sq (x y : ℝ) {θ : ℝ} (hcos : 1 - Real.cos θ ≠ 0) :
    let r := depRadius x y θ; let d_st := (x * (Real.cos θ - 1) + y * Real.sin θ) / (1 - Real.cos θ)
    (x - r * Real.sin θ) ^ 2 + (y - r * (1 - Real.cos θ)) ^ 2 = d_st ^ 2 := by
  intro r d_st
  have hr : r * (1 - Real.cos θ) = x * Real.sin θ - y * Real.cos θ := by
    rw [show r = depRadius x y θ by rfl, depRadius_def]; exact div_mul_cancel₀ _ hcos
  have hdst : d_st * (1 - Real.cos θ) = x * (Real.cos θ - 1) + y * Real.sin θ :=
    div_mul_cancel₀ _ hcos
  have hx : x - r * Real.sin θ = d_st * Real.cos θ := mul_right_cancel₀ hcos (by
    linear_combination -Real.sin θ * hr - Real.cos θ * hdst - x * Real.sin_sq_add_cos_sq θ)
  have hy : y - r * (1 - Real.cos θ) = d_st * Real.sin θ := mul_right_cancel₀ hcos (by
    linear_combination -(1 - Real.cos θ) * hr - Real.sin θ * hdst - y * Real.sin_sq_add_cos_sq θ)
  rw [hx, hy]; linear_combination d_st ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Smooth derivative of `θ ↦ pathLength x y θ (depRadius x y θ)` on `(0, 2π)` wherever the
straight exit distance `d_st` is strictly positive. -/
theorem hasDerivAt_pathLength_depRadius {x y θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    (hdst : 0 < (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
      (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ) :
    HasDerivAt (fun t ↦ pathLength x y t (depRadius x y t))
      ((θ - Real.sin θ) * ((x - depRadius x y θ * Real.sin θ) * Real.cos θ +
        (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ) / (1 - Real.cos θ)) θ := by
  have h1mc := one_sub_cos_pos_of_Ioo hθ
  set d_fn : ℝ → ℝ := fun t ↦ (x * (Real.cos t - 1) + y * Real.sin t) / (1 - Real.cos t)
  have hdst_eq : (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
      (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ = d_fn θ :=
    depRadius_straightDist_eq x y h1mc.ne'
  rw [hdst_eq]
  have hcont_den : ContinuousAt (fun t ↦ 1 - Real.cos t) θ :=
    (continuous_const.sub Real.continuous_cos).continuousAt
  have hcont_dfn : ContinuousAt d_fn θ := ((continuous_const.mul
    (Real.continuous_cos.sub continuous_const)).add
    (continuous_const.mul Real.continuous_sin)).continuousAt.div hcont_den h1mc.ne'
  have hev : (fun t ↦ pathLength x y t (depRadius x y t)) =ᶠ[nhds θ]
      (fun t ↦ depRadius x y t * t + d_fn t) := by
    filter_upwards [hcont_den.eventually (lt_mem_nhds h1mc),
      hcont_dfn.eventually (lt_mem_nhds (hdst_eq ▸ hdst))] with t ht_den ht_dfn
    rw [pathLength_def, tangent_sq_eq_dst_sq x y ht_den.ne', Real.sqrt_sq ht_dfn.le]
  have hmul_deriv := (hasDerivAt_depRadius (x := x) (y := y) hθ).fun_mul (hasDerivAt_id θ)
  have hdfn_deriv : HasDerivAt d_fn (-y / (1 - Real.cos θ)) θ := by
    convert ((((Real.hasDerivAt_cos θ).sub_const 1).const_mul x).fun_add
      ((Real.hasDerivAt_sin θ).const_mul y)).fun_div
      ((hasDerivAt_const θ 1).fun_sub (Real.hasDerivAt_cos θ)) h1mc.ne' using 1
    field_simp [h1mc.ne']; linear_combination y * Real.sin_sq_add_cos_sq θ
  convert (hmul_deriv.fun_add hdfn_deriv).congr_of_eventuallyEq hev using 1
  dsimp only [d_fn]; simp only [id_eq]; rw [depRadius_def]
  field_simp [h1mc.ne']; linear_combination -y * Real.sin_sq_add_cos_sq θ

private lemma reachableByAngle_Icc_Ioo {x y θ₂ θ₁ : ℝ}
    (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁)
    (hr₂ : ReachableByAngle x y θ₂) (hr₁ : ReachableByAngle x y θ₁) :
    Set.Icc θ₂ θ₁ ⊆ Set.Ioo 0 (2 * Real.pi) ∧
      (∀ θ ∈ Set.Icc θ₂ θ₁, ReachableByAngle x y θ) ∧
      (∀ θ ∈ Set.Ico θ₂ θ₁,
        0 < (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
          (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ) := by
  have hdom : Set.Icc θ₂ θ₁ ⊆ Set.Ioo 0 (2 * Real.pi) :=
    fun θ hθm ↦ ⟨hθ₂.trans_le hθm.1, hθm.2.trans_lt (abs_lt.mp hr₁.1).2⟩
  have htm_ne : thetaM x y ≠ 0 := fun h0 ↦ by rcases hr₁.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  rcases lt_or_gt_of_ne htm_ne with htm_neg | htm_pos
  · have hlo : thetaM x y / 2 + 2 * Real.pi < θ₂ := by
      rcases hr₂.2 with ⟨_, _⟩ | ⟨_, h | h⟩ <;> [linarith; linarith; exact h.1]
    refine ⟨hdom, fun θ hθm ↦ ⟨abs_lt.mpr ⟨by linarith [(hdom hθm).1, Real.pi_pos],
      (hdom hθm).2⟩, Or.inr ⟨htm_neg, Or.inr ⟨hlo.trans_le hθm.1, (hdom hθm).2⟩⟩⟩, fun θ hθm ↦ ?_⟩
    have hθIoo := hdom ⟨hθm.1, hθm.2.le⟩
    rcases depRadius_dst_polar_eq x y (one_sub_cos_pos_of_Ioo hθIoo).ne' with ⟨_, hdst_eq⟩
    have hα_neg : Real.arctan2 y x < 0 := by rw [thetaM_def] at htm_neg; linarith
    have hR_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by
      have hy0 : y ≠ 0 := fun hy ↦ by
        subst hy; linarith [Real.arctan2_nonneg_iff (y := 0) (x := x).mpr le_rfl]
      positivity)
    have hs_half : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθIoo.1]) (by linarith [hθIoo.2])
    have hs_rem : 0 < Real.sin (Real.arctan2 y x - θ / 2) := by
      rw [← Real.sin_add_two_pi]
      have hlo' : thetaM x y / 2 + 2 * Real.pi < θ := hlo.trans_le hθm.1; rw [thetaM_def] at hlo'
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.neg_pi_lt_arctan2 y x, hθIoo.2])
        (by linarith [hα_neg])
    rw [hdst_eq]; positivity
  · have htm_le : thetaM x y ≤ 2 * Real.pi := by rw [thetaM_def]; linarith [Real.arctan2_le_pi y x]
    have hlo : thetaM x y / 2 < θ₂ := by
      rcases hr₂.2 with ⟨_, h | h⟩ | ⟨_, _⟩ <;> [exact h.1; linarith; linarith]
    have hhi : θ₁ ≤ thetaM x y := by
      rcases hr₁.2 with ⟨_, h | h⟩ | ⟨_, _⟩ <;> [exact h.2; linarith; linarith]
    refine ⟨hdom, fun θ hθm ↦ ⟨abs_lt.mpr ⟨by linarith [(hdom hθm).1, Real.pi_pos],
      (hdom hθm).2⟩, Or.inl ⟨htm_pos, Or.inl ⟨hlo.trans_le hθm.1, hθm.2.trans hhi⟩⟩⟩,
      fun θ hθm ↦ ?_⟩
    have hθIoo := hdom ⟨hθm.1, hθm.2.le⟩
    rcases depRadius_dst_polar_eq x y (one_sub_cos_pos_of_Ioo hθIoo).ne' with ⟨_, hdst_eq⟩
    have hα_pos : 0 < Real.arctan2 y x := by rw [thetaM_def] at htm_pos; linarith
    have hR_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by
      by_contra h0
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      subst hx0; subst hy0; simp at hα_pos)
    have hs_half : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθIoo.1]) (by linarith [hθIoo.2])
    have hs_rem : 0 < Real.sin (Real.arctan2 y x - θ / 2) := by
      have hlo' : thetaM x y / 2 < θ := hlo.trans_le hθm.1
      have hlt_tm : θ < thetaM x y := hθm.2.trans_le hhi; rw [thetaM_def] at hlo' hlt_tm
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.arctan2_le_pi y x])
    rw [hdst_eq]; positivity

private lemma continuousOn_depRadius_of_Ioo {x y a b : ℝ}
    (hdom : Set.Icc a b ⊆ Set.Ioo 0 (2 * Real.pi)) :
    ContinuousOn (depRadius x y) (Set.Icc a b) := by
  rw [show depRadius x y = fun θ ↦ (x * Real.sin θ - y * Real.cos θ) / (1 - Real.cos θ) from
    funext fun θ ↦ depRadius_def x y θ]
  exact ContinuousOn.div ((continuous_const.mul Real.continuous_sin).sub
    (continuous_const.mul Real.continuous_cos)).continuousOn
    (continuous_const.sub Real.continuous_cos).continuousOn
    fun θ hθ ↦ (one_sub_cos_pos_of_Ioo (hdom hθ)).ne'

private lemma continuousOn_pathLength_depRadius_of_Ioo {x y a b : ℝ}
    (hdom : Set.Icc a b ⊆ Set.Ioo 0 (2 * Real.pi)) :
    ContinuousOn (fun θ ↦ pathLength x y θ (depRadius x y θ)) (Set.Icc a b) := by
  rw [show (fun θ ↦ pathLength x y θ (depRadius x y θ)) = fun θ ↦ depRadius x y θ * θ +
    Real.sqrt ((x - depRadius x y θ * Real.sin θ) ^ 2 +
      (y - depRadius x y θ * (1 - Real.cos θ)) ^ 2) from
    funext fun θ ↦ pathLength_def x y θ (depRadius x y θ)]
  have hrad := continuousOn_depRadius_of_Ioo (x := x) (y := y) hdom
  exact (hrad.mul continuousOn_id).add (ContinuousOn.sqrt
    (((continuousOn_const.sub (hrad.mul Real.continuous_sin.continuousOn)).pow 2).add
      ((continuousOn_const.sub
        (hrad.mul (continuousOn_const.sub Real.continuous_cos.continuousOn))).pow 2)))

/-- Strict positivity of `depRadius x y θ` for `0 < θ` under `ReachableByAngle x y θ`. -/
theorem depRadius_pos_of_reachableByAngle {x y θ : ℝ} (hθ : 0 < θ)
    (hr : ReachableByAngle x y θ) : 0 < depRadius x y θ :=
  pos_of_mul_pos_left (depRadius_spec hr).1 hθ.le

/-- Approach-angle ordering of turn-to-bearing path radii: for left-turn approach angles
`0 < θ₂ < θ₁` in `(0, 2π)` satisfying `ReachableByAngle`, `depRadius x y θ₂ < depRadius x y θ₁`. -/
theorem depRadius_strictMono {x y θ₁ θ₂ : ℝ} (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁)
    (hr₂ : ReachableByAngle x y θ₂) (hr₁ : ReachableByAngle x y θ₁) :
    depRadius x y θ₂ < depRadius x y θ₁ := by
  obtain ⟨hdom, _, hdst⟩ := reachableByAngle_Icc_Ioo hθ₂ hθ hr₂ hr₁
  refine strictMonoOn_of_deriv_pos (convex_Icc θ₂ θ₁)
    (continuousOn_depRadius_of_Ioo hdom) (fun θ hθint ↦ ?_)
    (left_mem_Icc.mpr hθ.le) (right_mem_Icc.mpr hθ.le) hθ
  rw [interior_Icc] at hθint; have hθIoo := hdom ⟨hθint.1.le, hθint.2.le⟩
  rw [(hasDerivAt_depRadius_dst hθIoo).deriv]
  exact div_pos (hdst θ ⟨hθint.1.le, hθint.2⟩) (one_sub_cos_pos_of_Ioo hθIoo)

/-- Non-strict monotonicity of `depRadius` for `0 < θ₂ ≤ θ₁`. -/
theorem depRadius_mono {x y θ₁ θ₂ : ℝ} (hθ₂ : 0 < θ₂) (hθ : θ₂ ≤ θ₁)
    (hr₂ : ReachableByAngle x y θ₂) (hr₁ : ReachableByAngle x y θ₁) :
    depRadius x y θ₂ ≤ depRadius x y θ₁ :=
  (eq_or_lt_of_le hθ).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (depRadius_strictMono hθ₂ h hr₂ hr₁).le

/-- Strict monotonicity of the dependent approach angle `r ↦ depAngle x y r` for `0 < r₂ < r₁`. -/
theorem depAngle_strictMono {x y r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ < r₁)
    (h₁ : ReachableByRadius x y r₁) (h₂ : ReachableByRadius x y r₂) :
    depAngle x y r₂ < depAngle x y r₁ := by
  have hs₂ := depAngle_spec h₂; have hs₁ := depAngle_spec h₁; dsimp only at hs₂ hs₁
  rcases lt_trichotomy (depAngle x y r₂) (depAngle x y r₁) with hlt | heq | hgt
  · exact hlt
  · exfalso; have hrad : depRadius x y (depAngle x y r₂) = depRadius x y (depAngle x y r₁) := by
      rw [heq]
    linarith [hs₂.2.2.2.1, hs₁.2.2.2.1]
  · exfalso; have hrad := depRadius_strictMono (pos_of_mul_pos_right hs₁.1 (hr₂.trans hr).le) hgt
      hs₁.2.2.1 hs₂.2.2.1
    linarith [hs₂.2.2.2.1, hs₁.2.2.2.1]

/-- Non-strict monotonicity of `r ↦ depAngle x y r` for `0 < r₂ ≤ r₁`. -/
theorem depAngle_mono {x y r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁)
    (h₁ : ReachableByRadius x y r₁) (h₂ : ReachableByRadius x y r₂) :
    depAngle x y r₂ ≤ depAngle x y r₁ :=
  (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (depAngle_strictMono hr₂ h h₁ h₂).le

/-- Radius ordering of turn-to-bearing path lengths: for positive turn radii `0 < r₂ < r₁`
satisfying `ReachableByRadius`, the total path length is strictly increasing in `r`. -/
theorem pathLength_depAngle_strictMono {x y r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ < r₁)
    (h₁ : ReachableByRadius x y r₁) (h₂ : ReachableByRadius x y r₂) :
    pathLength x y (depAngle x y r₂) r₂ < pathLength x y (depAngle x y r₁) r₁ := by
  have hs₂ := depAngle_spec h₂; have hs₁ := depAngle_spec h₁; dsimp only at hs₂ hs₁
  set θ₂ := depAngle x y r₂; set θ₁ := depAngle x y r₁
  have hθ := depAngle_strictMono hr₂ hr h₁ h₂
  obtain ⟨hdom, _, hdst⟩ := reachableByAngle_Icc_Ioo
    (pos_of_mul_pos_right hs₂.1 hr₂.le) hθ hs₂.2.2.1 hs₁.2.2.1
  have hlt := strictMonoOn_of_deriv_pos (convex_Icc θ₂ θ₁)
    (continuousOn_pathLength_depRadius_of_Ioo hdom) (fun θ hθint ↦ by
      rw [interior_Icc] at hθint; have hθIoo := hdom ⟨hθint.1.le, hθint.2.le⟩
      have hdst_pos := hdst θ ⟨hθint.1.le, hθint.2⟩
      rw [(hasDerivAt_pathLength_depRadius hθIoo hdst_pos).deriv]
      exact div_pos (mul_pos (sub_pos.mpr (Real.sin_lt hθIoo.1)) hdst_pos)
        (one_sub_cos_pos_of_Ioo hθIoo)) (left_mem_Icc.mpr hθ.le) (right_mem_Icc.mpr hθ.le) hθ
  dsimp only at hlt; rwa [hs₂.2.2.2.1, hs₁.2.2.2.1] at hlt

/-- Non-strict monotonicity of total path length in positive radius `0 < r₂ ≤ r₁`. -/
theorem pathLength_depAngle_mono {x y r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁)
    (h₁ : ReachableByRadius x y r₁) (h₂ : ReachableByRadius x y r₂) :
    pathLength x y (depAngle x y r₂) r₂ ≤ pathLength x y (depAngle x y r₁) r₁ :=
  (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (pathLength_depAngle_strictMono hr₂ h h₁ h₂).le

/-- Path length at the circular turning limit `(thetaM x y, radiusM x y)` for `0 < y` equals
`radiusM x y * thetaM x y`. -/
theorem pathLength_turningLimit_eq {x y : ℝ} (hy : 0 < y) :
    pathLength x y (thetaM x y) (radiusM x y) = radiusM x y * thetaM x y := by
  have hlen := pathLength_depAngle_eq (x := x) (y := y) (r := radiusM x y)
    ⟨by rw [radiusM_def]; positivity, Or.inl ⟨hy, le_rfl⟩⟩
  rw [depAngle_radiusM_eq_thetaM hy.ne'] at hlen
  have hzero : x ^ 2 - (2 * radiusM x y - y) * y = 0 := by
    rw [radiusM_def]; have hy2 : 2 * y ≠ 0 := by positivity
    field_simp [hy2]; ring
  rw [hlen, hzero, Real.sqrt_zero, add_zero]

/-- Strict path-length bound by the circular turning limit for `0 < y` and `0 < r < radiusM x y`. -/
theorem pathLength_depAngle_lt_turningLimit {x y r : ℝ} (hy : 0 < y)
    (hr0 : 0 < r) (hr : r < radiusM x y) :
    pathLength x y (depAngle x y r) r < radiusM x y * thetaM x y := by
  have hlt := pathLength_depAngle_strictMono hr0 hr
    ⟨by rw [radiusM_def]; positivity, Or.inl ⟨hy, le_rfl⟩⟩ ⟨hr0.ne', Or.inl ⟨hy, hr.le⟩⟩
  rwa [depAngle_radiusM_eq_thetaM hy.ne', pathLength_turningLimit_eq hy] at hlt

end DerivativesAndOrdering

/-! ### Extremal Left-Turn Path Lengths and Attainment -/

section LeftExtremal

/-- Piecewise minimum reachable left-turn path length `d_min(x, y)`. -/
noncomputable def dMinLeft (b : TurnBounds) (x y : ℝ) : ℝ :=
  if b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ then
    pathLength x y (depAngle x y b.rα) b.rα
  else if (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
      b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα then
    pathLength x y b.θα (depRadius x y b.θα)
  else if 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
      thetaM x y ≤ max b.θα (depAngle x y b.rα) then
    pathLength x y (thetaM x y) (radiusM x y)
  else 0

/-- Definitional unfolding of `dMinLeft`. -/
theorem dMinLeft_def (b : TurnBounds) (x y : ℝ) : dMinLeft b x y =
    if b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ then
      pathLength x y (depAngle x y b.rα) b.rα
    else if (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
        b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα then
      pathLength x y b.θα (depRadius x y b.θα)
    else if 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
        thetaM x y ≤ max b.θα (depAngle x y b.rα) then
      pathLength x y (thetaM x y) (radiusM x y)
    else 0 := rfl

/-- Piecewise maximum reachable left-turn path length `d_max(x, y)`. -/
noncomputable def dMaxLeft (b : TurnBounds) (x y : ℝ) : ℝ :=
  if x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ then
    pathLength x y (depAngle x y b.rβ) b.rβ
  else if (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
      (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y) then
    pathLength x y b.θβ (depRadius x y b.θβ)
  else if 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ then
    pathLength x y (thetaM x y) (radiusM x y)
  else 0

/-- Definitional unfolding of `dMaxLeft`. -/
theorem dMaxLeft_def (b : TurnBounds) (x y : ℝ) : dMaxLeft b x y =
    if x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ then
      pathLength x y (depAngle x y b.rβ) b.rβ
    else if (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
        (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y) then
      pathLength x y b.θβ (depRadius x y b.θβ)
    else if 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ then
      pathLength x y (thetaM x y) (radiusM x y)
    else 0 := rfl

private lemma reachableByRadius_radiusM {x y : ℝ} (hy : 0 < y) :
    ReachableByRadius x y (radiusM x y) :=
  ⟨by rw [radiusM_def]; positivity, Or.inl ⟨hy, le_rfl⟩⟩

private lemma reachableByRadius_of_depRadius {x y θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hrch : ReachableByAngle x y θ) :
    ReachableByRadius x y (depRadius x y θ) ∧ depAngle x y (depRadius x y θ) = θ := by
  have hrpos := depRadius_pos_of_reachableByAngle hθ0 hrch
  have hs := depRadius_spec hrch
  have hu := depAngle_unique (mul_pos hrpos hθ0)
    (by rw [abs_of_pos hrpos]; nlinarith) hs.2.2.1 hs.2.2.2
  exact ⟨hu.1, hu.2.symm⟩

private lemma radiusM_ge_of_reachableByRadius {x y r : ℝ}
    (hr : ReachableByRadius x y r) (hy : 0 < y) : r ≤ radiusM x y := by
  rcases hr.2 with ⟨_, hrm⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [exact hrm; linarith; linarith]

private lemma turnPath_zero_turning_eq_limit {r θc d x y : ℝ}
    (hr : 0 < r) (hθ2 : θc < 2 * Real.pi) (hd0 : 0 < d) (hdle : d ≤ r * θc)
    (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    0 < y ∧ r = radiusM x y ∧ thetaM x y = d / r ∧ thetaM x y ≤ θc ∧
      d = pathLength x y (thetaM x y) (radiusM x y) := by
  have hxy : x = r * Real.sin (d / r) ∧ y = r * (1 - Real.cos (d / r)) := by
    rcases (turnPath_zero_eq_point hd0.le).mp hpt with ⟨_, hx, hy⟩ | ⟨hstr, hx, hy⟩
    · exact ⟨hx, hy⟩
    · have hdr : d = r * θc := le_antisymm hdle hstr
      rw [hdr, mul_div_cancel_left₀ θc hr.ne']
      rw [hdr, sub_self, zero_mul, add_zero] at hx hy; exact ⟨hx, hy⟩
  set θ := d / r
  have hθ_pos : 0 < θ := div_pos hd0 hr
  have hθ_le : θ ≤ θc := (div_le_iff₀ hr).mpr (by linarith)
  have hy_pos : 0 < y := by
    rw [hxy.2]; exact mul_pos hr (one_sub_cos_pos_of_Ioo ⟨hθ_pos, hθ_le.trans_lt hθ2⟩)
  have hsq : x ^ 2 + y ^ 2 = 2 * r * y := by
    rw [hxy.1, hxy.2]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hr_eq : r = radiusM x y := by
    rw [radiusM_def, hsq]; have hy2 : 2 * y ≠ 0 := by positivity
    field_simp [hy2]
  have htgt : tangentRayPoint r θ 0 = EuclideanGeometry.planarPoint x y := by
    ext i; fin_cases i <;> simp [hxy.1, hxy.2]
  have huniq := depAngle_unique (mul_pos hr hθ_pos)
    (by rw [abs_of_pos hr]; nlinarith [hθ_le.trans_lt hθ2]) le_rfl htgt
  have htm : thetaM x y = θ := by
    have heq := huniq.2; rw [hr_eq, depAngle_radiusM_eq_thetaM hy_pos.ne'] at heq; exact heq.symm
  exact ⟨hy_pos, hr_eq, htm, htm ▸ hθ_le, by
    rw [pathLength_turningLimit_eq hy_pos, ← hr_eq, htm]; exact (mul_div_cancel₀ d hr.ne').symm⟩

private lemma turnPath_zero_straight_eq_depAngle {r θc d x y : ℝ}
    (hr : 0 < r) (hθ0 : 0 < θc) (hθ2 : θc < 2 * Real.pi) (hdge : r * θc ≤ d)
    (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    0 < d ∧ ReachableByRadius x y r ∧ ReachableByAngle x y θc ∧
      depAngle x y r = θc ∧ depRadius x y θc = r ∧ d = pathLength x y θc r := by
  have hd0 : 0 < d := (mul_pos hr hθ0).trans_le hdge
  have hxy : x = r * Real.sin θc + (d - r * θc) * Real.cos θc ∧
      y = r * (1 - Real.cos θc) + (d - r * θc) * Real.sin θc := by
    rcases (turnPath_zero_eq_point hd0.le).mp hpt with ⟨hturn, hx, hy⟩ | ⟨_, hx, hy⟩
    · have hdr : d = r * θc := le_antisymm hturn.2 hdge
      rw [hdr, mul_div_cancel_left₀ θc hr.ne'] at hx hy
      simp [hdr, hx, hy]
    · exact ⟨hx, hy⟩
  have htgt : tangentRayPoint r θc (d - r * θc) = EuclideanGeometry.planarPoint x y := by
    ext i; fin_cases i <;> simp [hxy.1, hxy.2]
  have hd_st : 0 ≤ d - r * θc := sub_nonneg.mpr hdge
  have ha := depAngle_unique (mul_pos hr hθ0) (by rw [abs_of_pos hr]; nlinarith) hd_st htgt
  have hr' := depRadius_unique (mul_pos hr hθ0) (by rw [abs_of_pos hr]; nlinarith) hd_st htgt
  have hlen : pathLength x y θc r = d := by
    have hsq : (x - r * Real.sin θc) ^ 2 + (y - r * (1 - Real.cos θc)) ^ 2 = (d - r * θc) ^ 2 := by
      rw [show x - r * Real.sin θc = (d - r * θc) * Real.cos θc by linarith [hxy.1],
        show y - r * (1 - Real.cos θc) = (d - r * θc) * Real.sin θc by linarith [hxy.2]]
      linear_combination (d - r * θc) ^ 2 * Real.sin_sq_add_cos_sq θc
    rw [pathLength_def, hsq, Real.sqrt_sq hd_st]; ring
  exact ⟨hd0, ha.1, hr'.2, ha.2.symm, hr'.1.symm, hlen.symm⟩

private lemma mem_leftReachableLengths_of_straight {b : TurnBounds}
    {x y r : ℝ} (hr : r ∈ Set.Icc b.rα b.rβ) (hrad : ReachableByRadius x y r)
    (hθ : depAngle x y r ∈ Set.Icc b.θα b.θβ) :
    pathLength x y (depAngle x y r) r ∈ leftReachableLengths b x y := by
  have hs := depAngle_spec hrad; dsimp only at hs
  set θc := depAngle x y r
  set d_st := (x - r * Real.sin θc) * Real.cos θc + (y - r * (1 - Real.cos θc)) * Real.sin θc
  have hx : x = r * Real.sin θc + d_st * Real.cos θc := by
    simpa [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero] using
      (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hs.2.2.2.2.2).symm
  have hy : y = r * (1 - Real.cos θc) + d_st * Real.sin θc := by
    simpa [tangentRayPoint_apply_one, EuclideanGeometry.planarPoint_apply_one] using
      (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hs.2.2.2.2.2).symm
  have hsq : (x - r * Real.sin θc) ^ 2 + (y - r * (1 - Real.cos θc)) ^ 2 = d_st ^ 2 := by
    rw [show x - r * Real.sin θc = d_st * Real.cos θc by linarith,
      show y - r * (1 - Real.cos θc) = d_st * Real.sin θc by linarith]
    linear_combination d_st ^ 2 * Real.sin_sq_add_cos_sq θc
  have hd_eq : pathLength x y θc r = r * θc + d_st := by
    rw [pathLength_def, hsq, Real.sqrt_sq hs.2.2.2.2.1]
  have hd_pos : 0 < pathLength x y θc r := by rw [hd_eq]; linarith [hs.1, hs.2.2.2.2.1]
  refine ⟨r, θc, hr.1, hr.2, hθ.1, hθ.2, hd_pos, ?_⟩
  rw [turnPath_zero_eq_point hd_pos.le]; right
  exact ⟨by rw [straightPhase_def]; linarith [hs.2.2.2.2.1],
    by rw [hd_eq, hx]; ring, by rw [hd_eq, hy]; ring⟩

private lemma mem_leftReachableLengths_of_angle {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y θ : ℝ} (hθ : θ ∈ Set.Icc b.θα b.θβ) (hrch : ReachableByAngle x y θ)
    (hr : depRadius x y θ ∈ Set.Icc b.rα b.rβ) :
    pathLength x y θ (depRadius x y θ) ∈ leftReachableLengths b x y := by
  obtain ⟨hrad, hda⟩ :=
    reachableByRadius_of_depRadius (hb.2.2.1.trans_le hθ.1) (hθ.2.trans_lt hb.2.2.2.2.1) hrch
  have hmem := mem_leftReachableLengths_of_straight hr hrad (by rwa [hda])
  rwa [hda] at hmem

private lemma mem_leftReachableLengths_of_turning {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hy : 0 < y) (hr : radiusM x y ∈ Set.Icc b.rα b.rβ) (hθ : thetaM x y ≤ b.θβ) :
    pathLength x y (thetaM x y) (radiusM x y) ∈ leftReachableLengths b x y := by
  set r := radiusM x y; set θm := thetaM x y; set d := pathLength x y θm r
  have hrpos : 0 < r := hb.1.trans_le hr.1
  have hseg := straight_segment_sq_eq (reachableByRadius_radiusM (x := x) hy)
  have hsq : x ^ 2 - (2 * r - y) * y = 0 := by
    rw [show r = radiusM x y from rfl, radiusM_def]; have hy2 : 2 * y ≠ 0 := by positivity
    field_simp [hy2]; ring
  rw [depAngle_radiusM_eq_thetaM hy.ne', hsq] at hseg
  have h1 := sq_nonneg (x - r * Real.sin θm); have h2 := sq_nonneg (y - r * (1 - Real.cos θm))
  have hx : x = r * Real.sin θm := by nlinarith
  have hy_eq : y = r * (1 - Real.cos θm) := by nlinarith
  have hd_eq : d = r * θm := pathLength_turningLimit_eq hy
  have hd_pos : 0 < d := by rw [hd_eq]; exact mul_pos hrpos (thetaM_mem_Ioo_of_pos (x := x) hy).1
  refine ⟨r, max b.θα θm, hr.1, hr.2, le_max_left _ _, max_le hb.2.2.2.1.le hθ, hd_pos, ?_⟩
  rw [turnPath_zero_eq_point hd_pos.le]; left
  refine ⟨⟨hd_pos.le, by rw [hd_eq]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hrpos.le⟩,
    ?_, ?_⟩ <;> [rw [hd_eq, mul_div_cancel_left₀ θm hrpos.ne'];
      rw [hd_eq, mul_div_cancel_left₀ θm hrpos.ne']] <;> [exact hx; exact hy_eq]

private lemma radius_le_of_left_mem {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y r θc d : ℝ} (hr1 : b.rα ≤ r) (hθ1 : b.θα ≤ θc) (hθ2 : θc ≤ b.θβ)
    (hd0 : 0 < d) (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    (0 < y ∧ r = radiusM x y ∧ thetaM x y ≤ θc ∧
      d = pathLength x y (thetaM x y) (radiusM x y)) ∨
    (ReachableByRadius x y r ∧ ReachableByAngle x y θc ∧
      depAngle x y r = θc ∧ depRadius x y θc = r ∧ d = pathLength x y θc r) := by
  have hrpos := hb.1.trans_le hr1; have hθlt := hθ2.trans_lt hb.2.2.2.2.1
  by_cases hle : d ≤ r * θc
  · have ht := turnPath_zero_turning_eq_limit hrpos hθlt hd0 hle hpt
    exact Or.inl ⟨ht.1, ht.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  · have hs := turnPath_zero_straight_eq_depAngle hrpos (hb.2.2.1.trans_le hθ1) hθlt
      (le_of_not_ge hle) hpt
    exact Or.inr ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

private lemma reachableByRadius_of_left_bound {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y r : ℝ} (hreach : IsReachableLeft b x y)
    (hr : r ∈ Set.Icc b.rα b.rβ) (hrm : 0 < y → r ≤ radiusM x y) : ReachableByRadius x y r := by
  have hrpos := hb.1.trans_le hr.1
  refine ⟨hrpos.ne', ?_⟩
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · right; right; refine ⟨hy_neg, le_trans ?_ hrpos.le⟩
    rw [radiusM_def]; exact div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases hreach with ⟨r', θc', d', hr1', _, hθ1', hθ2', hd', hpt'⟩
    rcases radius_le_of_left_mem hb hr1' hθ1' hθ2' hd' hpt' with ⟨_, _, _, _⟩ | ⟨hrad, _⟩
    · linarith
    · rcases hrad.2 with ⟨_, _⟩ | ⟨_, hx⟩ | ⟨_, _⟩ <;> [linarith; exact hx; linarith]
  · exact Or.inl ⟨hy_pos, hrm hy_pos⟩

private lemma radiusM_ge_rα_of_isReachableLeft {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) (hy : 0 < y) : b.rα ≤ radiusM x y := by
  rcases hreach with ⟨r, θc, d, hr1, _, hθ1, hθ2, hd, hpt⟩
  rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd hpt with ⟨_, rfl, _⟩ | ⟨hrad, _⟩
  · exact hr1
  · exact hr1.trans (radiusM_ge_of_reachableByRadius hrad hy)

private lemma reachableLeft_rα_props {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) :
    ReachableByRadius x y b.rα ∧ depAngle x y b.rα ≤ b.θβ := by
  have hradα := reachableByRadius_of_left_bound hb hreach ⟨le_rfl, hb.2.1⟩
    (radiusM_ge_rα_of_isReachableLeft hb hreach)
  refine ⟨hradα, ?_⟩
  rcases hreach with ⟨r, θc, d, hr1, _, hθ1, hθ2, hd, hpt⟩
  rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd hpt with ⟨hy, rfl, htm_le, _⟩ | ⟨hrad, _, hda, _⟩
  · have h := depAngle_mono hb.1 hr1 (reachableByRadius_radiusM hy) hradα
    rw [depAngle_radiusM_eq_thetaM hy.ne'] at h; exact h.trans (htm_le.trans hθ2)
  · have h := depAngle_mono hb.1 hr1 hrad hradα; linarith [hda]

private lemma reachableByAngle_between {x y θ₁ θ₂ θ : ℝ} (hθ₁ : 0 < θ₁) (h₁₂ : θ₁ ≤ θ)
    (h₂₃ : θ ≤ θ₂) (hr₁ : ReachableByAngle x y θ₁) (hr₂ : ReachableByAngle x y θ₂) :
    ReachableByAngle x y θ := by
  rcases eq_or_lt_of_le (h₁₂.trans h₂₃) with heq | hlt
  · rwa [show θ = θ₁ by linarith]
  · exact (reachableByAngle_Icc_Ioo hθ₁ hlt hr₁ hr₂).2.1 θ ⟨h₁₂, h₂₃⟩

private lemma sq_add_sq_gt_two_mul_iff {x y r : ℝ} (hy : 0 < y) :
    x ^ 2 + y ^ 2 > 2 * r * y ↔ r < radiusM x y := by
  rw [radiusM_def, lt_div_iff₀ (by positivity)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sq_add_sq_gt_two_mul_of_nonpos {x y r : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) (hr : 0 < r)
    (hy : y ≤ 0) : x ^ 2 + y ^ 2 > 2 * r * y := by
  have hsq : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with hx | hy' <;> [have := sq_pos_of_ne_zero hx; have := sq_pos_of_ne_zero hy'] <;>
      positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le hr.le) hy]

private lemma left_neg_x_of_y_zero {x r : ℝ} (hr : ReachableByRadius x 0 r) : x < 0 := by
  rcases hr.2 with ⟨_, _⟩ | ⟨_, hx⟩ | ⟨_, _⟩ <;> linarith

private lemma radiusM_singleton_unique {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hy : 0 < y) (htm_le : thetaM x y ≤ b.θα) :
    ∀ d ∈ leftReachableLengths b x y, d = pathLength x y (thetaM x y) (radiusM x y) := by
  intro d ⟨r, θc, hr1, _, hθ1, hθ2, hd0, hpt⟩
  rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd0 hpt with ⟨_, _, _, rfl⟩ | ⟨hrad, _, hda, heq, rfl⟩
  · rfl
  · have h := depAngle_mono (hb.1.trans_le hr1)
      (radiusM_ge_of_reachableByRadius hrad hy) (reachableByRadius_radiusM hy) hrad
    rw [depAngle_radiusM_eq_thetaM hy.ne', hda] at h
    have hθ_eq : θc = thetaM x y := le_antisymm h (htm_le.trans hθ1)
    rw [hθ_eq, show r = radiusM x y by rw [← heq, hθ_eq, depRadius_thetaM_eq_radiusM hy.ne']]

private lemma left_min_piece2_ready {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) (hlt_a : depAngle x y b.rα < b.θα)
    (hnot_turn : ¬ (0 < y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θα)) :
    ReachableByAngle x y b.θα ∧ depRadius x y b.θα ∈ Set.Icc b.rα b.rβ ∧
      b.rα < depRadius x y b.θα ∧ (0 < y → depRadius x y b.θα < radiusM x y) ∧
      (0 < y → b.θα < thetaM x y) := by
  have hsα := depAngle_spec (reachableLeft_rα_props hb hreach).1; dsimp only at hsα
  obtain ⟨r', θc', d', hr1', hr2', hθ1', hθ2', hd', hpt'⟩ := hreach
  rcases radius_le_of_left_mem hb hr1' hθ1' hθ2' hd' hpt' with
    ⟨hy, rfl, _, _⟩ | ⟨hrad', hrch', hda', hrad_eq', _⟩
  · have hgt_a : b.θα < thetaM x y := lt_of_not_ge fun hle ↦ hnot_turn ⟨hy, hr2', hle⟩
    have hsm := depAngle_spec (reachableByRadius_radiusM (x := x) hy); dsimp only at hsm
    rw [depAngle_radiusM_eq_thetaM hy.ne'] at hsm
    have hrch_a := reachableByAngle_between (pos_of_mul_pos_right hsα.1 hb.1.le)
      hlt_a.le hgt_a.le hsα.2.2.1 hsm.2.2.1
    have hlt_lo : b.rα < depRadius x y b.θα := by
      have h := depRadius_strictMono (pos_of_mul_pos_right hsα.1 hb.1.le) hlt_a hsα.2.2.1 hrch_a
      rwa [hsα.2.2.2.1] at h
    have hlt_hi : depRadius x y b.θα < radiusM x y := by
      have h := depRadius_strictMono hb.2.2.1 hgt_a hrch_a hsm.2.2.1; rwa [hsm.2.2.2.1] at h
    exact ⟨hrch_a, ⟨hlt_lo.le, hlt_hi.le.trans hr2'⟩, hlt_lo, fun _ ↦ hlt_hi, fun _ ↦ hgt_a⟩
  · have hlt_lo : b.rα < r' := lt_of_le_of_ne hr1' fun heq ↦ by rw [← heq] at hda'; linarith
    have hrch_a := reachableByAngle_between (pos_of_mul_pos_right hsα.1 hb.1.le)
      hlt_a.le hθ1' hsα.2.2.1 hrch'
    have hlt_lo' : b.rα < depRadius x y b.θα := by
      have h := depRadius_strictMono (pos_of_mul_pos_right hsα.1 hb.1.le) hlt_a hsα.2.2.1 hrch_a
      rwa [hsα.2.2.2.1] at h
    have hle_hi : depRadius x y b.θα ≤ r' :=
      hrad_eq' ▸ depRadius_mono hb.2.2.1 hθ1' hrch_a hrch'
    have hlt_rm : 0 < y → depRadius x y b.θα < radiusM x y := fun hy ↦ by
      rcases eq_or_lt_of_le hθ1' with rfl | hgt_a
      · refine hle_hi.trans_lt (lt_of_le_of_ne (radiusM_ge_of_reachableByRadius hrad' hy) ?_)
        intro heq; subst heq; rw [depAngle_radiusM_eq_thetaM hy.ne'] at hda'
        exact hnot_turn ⟨hy, hr2', by linarith⟩
      · have h := depRadius_strictMono hb.2.2.1 hgt_a hrch_a hrch'; rw [hrad_eq'] at h
        exact h.trans_le (radiusM_ge_of_reachableByRadius hrad' hy)
    have hlt_tm : 0 < y → b.θα < thetaM x y := fun hy ↦ by
      obtain ⟨hrad_a, hda_a⟩ :=
        reachableByRadius_of_depRadius hb.2.2.1 (hb.2.2.2.1.trans hb.2.2.2.2.1) hrch_a
      have h := depAngle_strictMono (hb.1.trans_le hlt_lo'.le) (hlt_rm hy)
        (reachableByRadius_radiusM hy) hrad_a
      rwa [depAngle_radiusM_eq_thetaM hy.ne', hda_a] at h
    exact ⟨hrch_a, ⟨hlt_lo'.le, hle_hi.trans hr2'⟩, hlt_lo', hlt_rm, hlt_tm⟩

private lemma left_lower_bound_of_r {b : TurnBounds} (hb : b.IsLeftTurn) {x y r_lo θ_lo : ℝ}
    (hr_lo : 0 < r_lo) (hrad_lo : ReachableByRadius x y r_lo) (hda_lo : depAngle x y r_lo = θ_lo)
    (hle : ∀ r θc d, b.rα ≤ r → b.θα ≤ θc → θc ≤ b.θβ → 0 < d →
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y →
      ((0 < y ∧ r = radiusM x y ∧ thetaM x y ≤ θc) → r_lo ≤ radiusM x y) ∧
      ((ReachableByRadius x y r ∧ ReachableByAngle x y θc ∧ depAngle x y r = θc ∧
        depRadius x y θc = r) → r_lo ≤ r)) :
    ∀ d ∈ leftReachableLengths b x y, pathLength x y θ_lo r_lo ≤ d := by
  intro d ⟨r, θc, hr1, _, hθ1, hθ2, hd0, hpt⟩
  have hchk := hle r θc d hr1 hθ1 hθ2 hd0 hpt
  rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd0 hpt with
    ⟨hy, rfl, htm_le, rfl⟩ | ⟨hrad, hrch, hda, hrad_eq, rfl⟩
  · have h := pathLength_depAngle_mono hr_lo (hchk.1 ⟨hy, rfl, htm_le⟩)
      (reachableByRadius_radiusM hy) hrad_lo
    rwa [hda_lo, depAngle_radiusM_eq_thetaM hy.ne'] at h
  · have h := pathLength_depAngle_mono hr_lo (hchk.2 ⟨hrad, hrch, hda, hrad_eq⟩) hrad hrad_lo
    rwa [hda_lo, hda] at h

private lemma left_min_case_data {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) :
    (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θα ∧
      dMinLeft b x y = pathLength x y (thetaM x y) (radiusM x y) ∧
      IsLeast (leftReachableLengths b x y) (dMinLeft b x y)) ∨
    (∃ θ_lo r_lo, θ_lo ∈ Set.Icc b.θα b.θβ ∧ r_lo ∈ Set.Icc b.rα b.rβ ∧
      ReachableByAngle x y θ_lo ∧ ReachableByRadius x y r_lo ∧
      depRadius x y θ_lo = r_lo ∧ depAngle x y r_lo = θ_lo ∧
      dMinLeft b x y = pathLength x y θ_lo r_lo ∧
      IsLeast (leftReachableLengths b x y) (dMinLeft b x y)) := by
  obtain ⟨hradα, hleβ⟩ := reachableLeft_rα_props hb hreach
  have hsα := depAngle_spec hradα; dsimp only at hsα
  by_cases hθa : b.θα ≤ depAngle x y b.rα
  · right
    have hval : dMinLeft b x y = pathLength x y (depAngle x y b.rα) b.rα := by
      rw [dMinLeft_def]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hθa, hleβ⟩)
    have hmem := mem_leftReachableLengths_of_straight ⟨le_rfl, hb.2.1⟩ hradα ⟨hθa, hleβ⟩
    refine ⟨depAngle x y b.rα, b.rα, ⟨hθa, hleβ⟩, ⟨le_rfl, hb.2.1⟩, hsα.2.2.1, hradα,
      hsα.2.2.2.1, rfl, hval, hval ▸ hmem, hval ▸ left_lower_bound_of_r hb hb.1 hradα rfl
        fun _ _ _ hr1 _ _ _ _ ↦ ⟨fun ⟨_, hreq, _⟩ ↦ hreq ▸ hr1, fun _ ↦ hr1⟩⟩
  · have hlt_a : depAngle x y b.rα < b.θα := lt_of_not_ge hθa
    have h1not : ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) := fun h ↦ hθa h.1
    by_cases hturn_min : 0 < y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θα
    · left
      have hrm_ge := radiusM_ge_rα_of_isReachableLeft hb hreach hturn_min.1
      have h2not : ¬ ((x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
          b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα) := by
        rintro ⟨⟨_, ⟨_, _, _⟩ | ⟨_, _⟩⟩, _⟩ <;> linarith [hturn_min.1, hturn_min.2.2]
      have hval : dMinLeft b x y = pathLength x y (thetaM x y) (radiusM x y) := by
        rw [dMinLeft_def, ite_eq_right_of_eq_false _ _ (eq_false h1not),
          ite_eq_right_of_eq_false _ _ (eq_false h2not)]
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hturn_min.1, hrm_ge, hturn_min.2.1,
          hturn_min.2.2.trans (le_max_left _ _)⟩)
      have hmem := mem_leftReachableLengths_of_turning hb hturn_min.1 ⟨hrm_ge, hturn_min.2.1⟩
        (hturn_min.2.2.trans hb.2.2.2.1.le)
      exact ⟨hturn_min.1, hrm_ge, hturn_min.2.1, hturn_min.2.2, hval, hval ▸ hmem,
        fun d hd ↦ by rw [hval, radiusM_singleton_unique hb hturn_min.1 hturn_min.2.2 d hd]⟩
    · right
      obtain ⟨hrch_a, hr_a_mem, hr_a_gt, hrm_a_lt, htm_a_gt⟩ :=
        left_min_piece2_ready hb hreach hlt_a hturn_min
      have h2_cond : (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
          b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα := by
        rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
        · exact ⟨⟨sq_add_sq_gt_two_mul_of_nonpos (Or.inr hy_neg.ne) hb.1 hy_neg.le,
            Or.inr ⟨hy_neg, (thetaM_mem_Ioo_of_neg hy_neg).2⟩⟩, hlt_a⟩
        · have hxneg := left_neg_x_of_y_zero hradα
          have htm0 : thetaM x 0 = 2 * Real.pi := by
            rw [thetaM_def, Real.arctan2_eq_pi_iff.mpr ⟨hxneg, rfl⟩]
          exact ⟨⟨sq_add_sq_gt_two_mul_of_nonpos (Or.inl hxneg.ne) hb.1 le_rfl,
            Or.inl ⟨le_rfl, Or.inr rfl, htm0 ▸ hb.2.2.2.1.trans hb.2.2.2.2.1⟩⟩, hlt_a⟩
        · exact ⟨⟨(sq_add_sq_gt_two_mul_iff hy_pos).mpr (hr_a_gt.trans (hrm_a_lt hy_pos)),
            Or.inl ⟨hy_pos.le, Or.inl (hr_a_gt.trans (hrm_a_lt hy_pos)).le, htm_a_gt hy_pos⟩⟩,
            hlt_a⟩
      have hval : dMinLeft b x y = pathLength x y b.θα (depRadius x y b.θα) := by
        rw [dMinLeft_def, ite_eq_right_of_eq_false _ _ (eq_false h1not)]
        exact ite_eq_left_of_eq_true _ _ (eq_true h2_cond)
      set r_lo := depRadius x y b.θα
      obtain ⟨hrad_a, hda_a⟩ :=
        reachableByRadius_of_depRadius hb.2.2.1 (hb.2.2.2.1.trans hb.2.2.2.2.1) hrch_a
      have hmem := mem_leftReachableLengths_of_angle hb ⟨le_rfl, hb.2.2.2.1.le⟩ hrch_a hr_a_mem
      refine ⟨b.θα, r_lo, ⟨le_rfl, hb.2.2.2.1.le⟩, hr_a_mem, hrch_a, hrad_a, rfl, hda_a, hval,
        hval ▸ hmem, hval ▸ left_lower_bound_of_r hb (hb.1.trans_le hr_a_mem.1) hrad_a hda_a
          fun _ _ _ _ hθ1 _ _ _ ↦ ⟨fun ⟨hy, _⟩ ↦ (hrm_a_lt hy).le,
            fun ⟨_, hrch, _, hrad_eq⟩ ↦ hrad_eq ▸ depRadius_mono hb.2.2.1 hθ1 hrch_a hrch⟩⟩

private lemma left_upper_bound_of_r {b : TurnBounds} (hb : b.IsLeftTurn) {x y r_hi θ_hi : ℝ}
    (hrad_hi : ReachableByRadius x y r_hi) (hda_hi : depAngle x y r_hi = θ_hi)
    (hle : ∀ r θc d, b.rα ≤ r → r ≤ b.rβ → b.θα ≤ θc → θc ≤ b.θβ → 0 < d →
      turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y →
      ((0 < y ∧ r = radiusM x y ∧ thetaM x y ≤ θc) → False) ∧
      ((ReachableByRadius x y r ∧ ReachableByAngle x y θc ∧ depAngle x y r = θc ∧
        depRadius x y θc = r) → r ≤ r_hi)) :
    ∀ d ∈ leftReachableLengths b x y, d ≤ pathLength x y θ_hi r_hi := by
  intro d ⟨r, θc, hr1, hr2, hθ1, hθ2, hd0, hpt⟩
  have hchk := hle r θc d hr1 hr2 hθ1 hθ2 hd0 hpt
  rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd0 hpt with
    ⟨hy, rfl, htm_le, _⟩ | ⟨hrad, hrch, hda, hrad_eq, rfl⟩
  · exact False.elim (hchk.1 ⟨hy, rfl, htm_le⟩)
  · have h := pathLength_depAngle_mono (hb.1.trans_le hr1)
      (hchk.2 ⟨hrad, hrch, hda, hrad_eq⟩) hrad_hi hrad
    rwa [hda_hi, hda] at h

private lemma left_max_piece2_solve {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y)
    (hno_turn : ¬ (0 < y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ))
    (h_end : ∃ θ_end r_end, ReachableByAngle x y θ_end ∧ ReachableByRadius x y r_end ∧
      depRadius x y θ_end = r_end ∧ b.θβ < θ_end ∧ r_end ≤ b.rβ) :
    ∃ r_hi, r_hi ∈ Set.Icc b.rα b.rβ ∧ ReachableByAngle x y b.θβ ∧
      ReachableByRadius x y r_hi ∧ depRadius x y b.θβ = r_hi ∧ depAngle x y r_hi = b.θβ ∧
      ∀ d ∈ leftReachableLengths b x y, d ≤ pathLength x y b.θβ r_hi := by
  obtain ⟨θ_end, r_end, hrch_end, _, hrad_end, hlt_end, hr_end_le⟩ := h_end
  obtain ⟨r', θc', d', hr1', hr2', hθ1', hθ2', hd', hpt'⟩ := hreach
  rcases radius_le_of_left_mem hb hr1' hθ1' hθ2' hd' hpt' with
    ⟨hy, rfl, htm_le, _⟩ | ⟨_, hrch', _, hrad_eq', _⟩
  · exact False.elim (hno_turn ⟨hy, hr2', htm_le.trans hθ2'⟩)
  · have hrch_b := reachableByAngle_between (hb.2.2.1.trans_le hθ1') hθ2' hlt_end.le hrch' hrch_end
    have hr_hi_ge : r' ≤ depRadius x y b.θβ := by
      rw [← hrad_eq']; exact depRadius_mono (hb.2.2.1.trans_le hθ1') hθ2' hrch' hrch_b
    have hr_hi_lt : depRadius x y b.θβ < r_end := by
      have h := depRadius_strictMono (hb.2.2.1.trans hb.2.2.2.1) hlt_end hrch_b hrch_end
      rwa [hrad_end] at h
    set r_hi := depRadius x y b.θβ
    obtain ⟨hrad_b, hda_b⟩ :=
      reachableByRadius_of_depRadius (hb.2.2.1.trans hb.2.2.2.1) hb.2.2.2.2.1 hrch_b
    exact ⟨r_hi, ⟨hr1'.trans hr_hi_ge, hr_hi_lt.le.trans hr_end_le⟩, hrch_b, hrad_b, rfl, hda_b,
      left_upper_bound_of_r hb hrad_b hda_b fun _ _ _ _ hr2 hθ1 hθ2 _ _ ↦
        ⟨fun ⟨hy, hreq, htm_le⟩ ↦ hno_turn ⟨hy, hreq ▸ hr2, htm_le.trans hθ2⟩,
          fun ⟨_, hrch, _, hrad_eq⟩ ↦
            hrad_eq ▸ depRadius_mono (hb.2.2.1.trans_le hθ1) hθ2 hrch hrch_b⟩⟩

private lemma left_max_case_data {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) :
    (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θα ∧
      dMaxLeft b x y = pathLength x y (thetaM x y) (radiusM x y) ∧
      IsGreatest (leftReachableLengths b x y) (dMaxLeft b x y)) ∨
    (∃ θ_hi r_hi, θ_hi ∈ Set.Icc b.θα b.θβ ∧ r_hi ∈ Set.Icc b.rα b.rβ ∧
      ReachableByAngle x y θ_hi ∧ ReachableByRadius x y r_hi ∧
      depRadius x y θ_hi = r_hi ∧ depAngle x y r_hi = θ_hi ∧
      dMaxLeft b x y = pathLength x y θ_hi r_hi ∧
      IsGreatest (leftReachableLengths b x y) (dMaxLeft b x y)) := by
  obtain ⟨hradα, _⟩ := reachableLeft_rα_props hb hreach
  by_cases hturn_dom : 0 < y ∧ radiusM x y ≤ b.rβ
  · have hrm_ge := radiusM_ge_rα_of_isReachableLeft hb hreach hturn_dom.1
    have hnot_gt : ¬ x ^ 2 + y ^ 2 > 2 * b.rβ * y := by
      rw [sq_add_sq_gt_two_mul_iff hturn_dom.1]; linarith [hturn_dom.2]
    have h1not : ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) := fun h ↦ hnot_gt h.1
    have hrad_m := reachableByRadius_radiusM (x := x) hturn_dom.1
    have hsm := depAngle_spec hrad_m; dsimp only at hsm
    rw [depAngle_radiusM_eq_thetaM hturn_dom.1.ne'] at hsm
    by_cases hθm : thetaM x y ≤ b.θβ
    · have h2not : ¬ ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
          (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y)) := by
        rintro (⟨hgt, _⟩ | ⟨_, _, _, hgt⟩) <;> [exact hnot_gt hgt; linarith]
      have hval : dMaxLeft b x y = pathLength x y (thetaM x y) (radiusM x y) := by
        rw [dMaxLeft_def, ite_eq_right_of_eq_false _ _ (eq_false h1not),
          ite_eq_right_of_eq_false _ _ (eq_false h2not)]
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hturn_dom.1, hrm_ge, hturn_dom.2, hθm⟩)
      have hmem := mem_leftReachableLengths_of_turning hb hturn_dom.1 ⟨hrm_ge, hturn_dom.2⟩ hθm
      have hupper : ∀ d ∈ leftReachableLengths b x y,
          d ≤ pathLength x y (thetaM x y) (radiusM x y) := by
        intro d ⟨r, θc, hr1, _, hθ1, hθ2, hd0, hpt⟩
        rcases radius_le_of_left_mem hb hr1 hθ1 hθ2 hd0 hpt with
          ⟨_, rfl, _, rfl⟩ | ⟨hrad, _, hda, _, rfl⟩
        · exact le_rfl
        · have h := pathLength_depAngle_mono (hb.1.trans_le hr1)
            (radiusM_ge_of_reachableByRadius hrad hturn_dom.1) hrad_m hrad
          rwa [depAngle_radiusM_eq_thetaM hturn_dom.1.ne', hda] at h
      by_cases htm_a : b.θα ≤ thetaM x y
      · right; exact ⟨thetaM x y, radiusM x y, ⟨htm_a, hθm⟩, ⟨hrm_ge, hturn_dom.2⟩, hsm.2.2.1,
          hrad_m, hsm.2.2.2.1, depAngle_radiusM_eq_thetaM hturn_dom.1.ne', hval,
          hval ▸ hmem, fun d hd ↦ hval.symm ▸ hupper d hd⟩
      · left; exact ⟨hturn_dom.1, hrm_ge, hturn_dom.2, (not_le.mp htm_a).le, hval,
          hval ▸ hmem, fun d hd ↦ hval.symm ▸ hupper d hd⟩
    · right
      have hlt_tm : b.θβ < thetaM x y := lt_of_not_ge hθm
      have hval : dMaxLeft b x y = pathLength x y b.θβ (depRadius x y b.θβ) := by
        rw [dMaxLeft_def, ite_eq_right_of_eq_false _ _ (eq_false h1not)]
        exact ite_eq_left_of_eq_true _ _
          (eq_true (Or.inr ⟨hturn_dom.1, hrm_ge, hturn_dom.2, hlt_tm⟩))
      obtain ⟨r_hi, hr_hi_mem, hrch_b, hrad_b, hrad_b_eq, hda_b, hupper⟩ :=
        left_max_piece2_solve hb hreach (fun h ↦ hθm h.2.2)
          ⟨thetaM x y, radiusM x y, hsm.2.2.1, hrad_m, hsm.2.2.2.1, hlt_tm, hturn_dom.2⟩
      have hmem := mem_leftReachableLengths_of_angle hb ⟨hb.2.2.2.1.le, le_rfl⟩ hrch_b
        (hrad_b_eq ▸ hr_hi_mem)
      rw [hrad_b_eq] at hmem hval
      exact ⟨b.θβ, r_hi, ⟨hb.2.2.2.1.le, le_rfl⟩, hr_hi_mem, hrch_b, hrad_b, hrad_b_eq, hda_b,
        hval, hval ▸ hmem, fun d hd ↦ hval.symm ▸ hupper d hd⟩
  · right
    have hgt_b : x ^ 2 + y ^ 2 > 2 * b.rβ * y := by
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · exact sq_add_sq_gt_two_mul_of_nonpos (Or.inr hy_neg.ne) (hb.1.trans_le hb.2.1) hy_neg.le
      · exact sq_add_sq_gt_two_mul_of_nonpos (Or.inl (left_neg_x_of_y_zero hradα).ne)
          (hb.1.trans_le hb.2.1) le_rfl
      · exact (sq_add_sq_gt_two_mul_iff hy_pos).mpr (lt_of_not_ge fun hle ↦ hturn_dom ⟨hy_pos, hle⟩)
    have hradβ := reachableByRadius_of_left_bound hb hreach ⟨hb.2.1, le_rfl⟩ fun hy ↦
      ((sq_add_sq_gt_two_mul_iff hy).mp hgt_b).le
    have hsβ := depAngle_spec hradβ; dsimp only at hsβ
    by_cases hle_b : depAngle x y b.rβ ≤ b.θβ
    · have hval : dMaxLeft b x y = pathLength x y (depAngle x y b.rβ) b.rβ := by
        rw [dMaxLeft_def]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hgt_b, hle_b⟩)
      have hθ_ge : b.θα ≤ depAngle x y b.rβ := by
        obtain ⟨r', θc', d', hr1', hr2', hθ1', hθ2', hd', hpt'⟩ := hreach
        rcases radius_le_of_left_mem hb hr1' hθ1' hθ2' hd' hpt' with
          ⟨hy, rfl, _, _⟩ | ⟨hrad', _, hda', _, _⟩
        · exfalso; linarith [(sq_add_sq_gt_two_mul_iff hy).mp hgt_b]
        · have h := depAngle_mono (hb.1.trans_le hr1') hr2' hradβ hrad'; linarith [hda']
      have hmem := mem_leftReachableLengths_of_straight ⟨hb.2.1, le_rfl⟩ hradβ ⟨hθ_ge, hle_b⟩
      refine ⟨depAngle x y b.rβ, b.rβ, ⟨hθ_ge, hle_b⟩, ⟨hb.2.1, le_rfl⟩, hsβ.2.2.1, hradβ,
        hsβ.2.2.2.1, rfl, hval, hval ▸ hmem, hval ▸ left_upper_bound_of_r hb hradβ rfl
          fun _ _ _ _ hr2 _ _ _ _ ↦ ⟨fun ⟨hy, hreq, _⟩ ↦
            by linarith [(sq_add_sq_gt_two_mul_iff hy).mp hgt_b, hreq ▸ hr2], fun _ ↦ hr2⟩⟩
    · have hlt_b : b.θβ < depAngle x y b.rβ := lt_of_not_ge hle_b
      have h1not : ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) := fun h ↦ hle_b h.2
      have hval : dMaxLeft b x y = pathLength x y b.θβ (depRadius x y b.θβ) := by
        rw [dMaxLeft_def, ite_eq_right_of_eq_false _ _ (eq_false h1not)]
        exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨hgt_b, hlt_b⟩))
      obtain ⟨r_hi, hr_hi_mem, hrch_b, hrad_b, hrad_b_eq, hda_b, hupper⟩ :=
        left_max_piece2_solve hb hreach (fun h ↦ hturn_dom ⟨h.1, h.2.1⟩)
          ⟨depAngle x y b.rβ, b.rβ, hsβ.2.2.1, hradβ, hsβ.2.2.2.1, hlt_b, le_rfl⟩
      have hmem := mem_leftReachableLengths_of_angle hb ⟨hb.2.2.2.1.le, le_rfl⟩ hrch_b
        (hrad_b_eq ▸ hr_hi_mem)
      rw [hrad_b_eq] at hmem hval
      exact ⟨b.θβ, r_hi, ⟨hb.2.2.2.1.le, le_rfl⟩, hr_hi_mem, hrch_b, hrad_b, hrad_b_eq, hda_b,
        hval, hval ▸ hmem, fun d hd ↦ hval.symm ▸ hupper d hd⟩

/-- Under `b.IsLeftTurn` and `IsReachableLeft b x y`, `dMinLeft b x y` is the least achievable
left-turn path length in `leftReachableLengths b x y`. -/
theorem dMinLeft_isLeast {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) : IsLeast (leftReachableLengths b x y) (dMinLeft b x y) := by
  rcases left_min_case_data hb hreach with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;>
    exact h

/-- Under `b.IsLeftTurn` and `IsReachableLeft b x y`, `dMaxLeft b x y` is the greatest achievable
left-turn path length in `leftReachableLengths b x y`. -/
theorem dMaxLeft_isGreatest {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) :
    IsGreatest (leftReachableLengths b x y) (dMaxLeft b x y) := by
  rcases left_max_case_data hb hreach with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;>
    exact h

/-- Membership of `dMinLeft b x y` in `leftReachableLengths b x y`. -/
theorem dMinLeft_mem_leftReachableLengths {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) : dMinLeft b x y ∈ leftReachableLengths b x y :=
  (dMinLeft_isLeast hb hreach).1

/-- Membership of `dMaxLeft b x y` in `leftReachableLengths b x y`. -/
theorem dMaxLeft_mem_leftReachableLengths {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) : dMaxLeft b x y ∈ leftReachableLengths b x y :=
  (dMaxLeft_isGreatest hb hreach).1

/-- Ordering `dMinLeft b x y ≤ dMaxLeft b x y` for every left-turn reachable point `(x, y)`. -/
theorem dMinLeft_le_dMaxLeft {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) : dMinLeft b x y ≤ dMaxLeft b x y :=
  (dMinLeft_isLeast hb hreach).2 (dMaxLeft_mem_leftReachableLengths hb hreach)

/-- Strict positivity `0 < dMinLeft b x y` for every left-turn reachable point `(x, y)`. -/
theorem dMinLeft_pos {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) : 0 < dMinLeft b x y := by
  obtain ⟨_, _, _, _, _, _, hd, _⟩ := dMinLeft_mem_leftReachableLengths hb hreach; exact hd

/-- Exact interval attainment: under `b.IsLeftTurn` and `IsReachableLeft b x y`, every length in
`[dMinLeft b x y, dMaxLeft b x y]` is realized by a feasible left-turn trajectory. -/
theorem leftReachableLengths_eq_Icc {b : TurnBounds} (hb : b.IsLeftTurn) {x y : ℝ}
    (hreach : IsReachableLeft b x y) :
    leftReachableLengths b x y = Set.Icc (dMinLeft b x y) (dMaxLeft b x y) := by
  have hmin := dMinLeft_isLeast hb hreach; have hmax := dMaxLeft_isGreatest hb hreach
  refine Set.Subset.antisymm (fun d hd ↦ ⟨hmin.2 hd, hmax.2 hd⟩) (fun d hd ↦ ?_)
  rcases left_min_case_data hb hreach with ⟨hy, _, _, htm_le, hmin_eq, _⟩ |
      ⟨θ_lo, r_lo, hθ_lo_mem, hr_lo_mem, hrch_lo, hrad_lo, hrad_lo_eq, hda_lo_eq, hmin_eq, _⟩
  · have hmax_eq := radiusM_singleton_unique hb hy htm_le (dMaxLeft b x y) hmax.1
    rw [le_antisymm (by linarith [hd.2, hmin_eq, hmax_eq]) hd.1]; exact hmin.1
  · rcases left_max_case_data hb hreach with ⟨hy, _, _, htm_le, hmax_eq, _⟩ |
        ⟨θ_hi, r_hi, hθ_hi_mem, hr_hi_mem, hrch_hi, hrad_hi, hrad_hi_eq, hda_hi_eq, hmax_eq, _⟩
    · have hmin_eq' := radiusM_singleton_unique hb hy htm_le (dMinLeft b x y) hmin.1
      rw [le_antisymm (by linarith [hd.2, hmin_eq', hmax_eq]) hd.1]; exact hmin.1
    · have hr_le : r_lo ≤ r_hi := by
        by_contra hlt; push Not at hlt
        have hlen := pathLength_depAngle_strictMono (hb.1.trans_le hr_hi_mem.1) hlt hrad_lo hrad_hi
        rw [hda_lo_eq, hda_hi_eq, ← hmin_eq, ← hmax_eq] at hlen; linarith [hd.1, hd.2]
      have hθ_le : θ_lo ≤ θ_hi := by
        rw [← hda_lo_eq, ← hda_hi_eq]
        exact depAngle_mono (hb.1.trans_le hr_lo_mem.1) hr_le hrad_hi hrad_lo
      have hθ_lo_pos : 0 < θ_lo := hb.2.2.1.trans_le hθ_lo_mem.1
      have hdom : Set.Icc θ_lo θ_hi ⊆ Set.Ioo 0 (2 * Real.pi) := fun θ hθm ↦
        ⟨hθ_lo_pos.trans_le hθm.1, hθm.2.trans_lt (hθ_hi_mem.2.trans_lt hb.2.2.2.2.1)⟩
      have hd_mem : d ∈ Set.Icc (pathLength x y θ_lo (depRadius x y θ_lo))
          (pathLength x y θ_hi (depRadius x y θ_hi)) := by
        rw [hrad_lo_eq, hrad_hi_eq, ← hmin_eq, ← hmax_eq]; exact hd
      obtain ⟨θ, hθ_icc, hθ_eq⟩ := intermediate_value_Icc hθ_le
        (continuousOn_pathLength_depRadius_of_Ioo hdom) hd_mem
      have hrch := reachableByAngle_between hθ_lo_pos hθ_icc.1 hθ_icc.2 hrch_lo hrch_hi
      have hr_mem : depRadius x y θ ∈ Set.Icc b.rα b.rβ :=
        ⟨hr_lo_mem.1.trans (hrad_lo_eq ▸ depRadius_mono hθ_lo_pos hθ_icc.1 hrch_lo hrch),
          (depRadius_mono (hθ_lo_pos.trans_le hθ_icc.1) hθ_icc.2 hrch hrch_hi).trans
            (hrad_hi_eq ▸ hr_hi_mem.2)⟩
      rw [← hθ_eq]
      exact mem_leftReachableLengths_of_angle hb
        ⟨hθ_lo_mem.1.trans hθ_icc.1, hθ_icc.2.trans hθ_hi_mem.2⟩ hrch hr_mem

end LeftExtremal

/-! ### Right-Turn Reflection Symmetry -/

section RightExtremal

/-- Minimum reachable right-turn path length `d_min^right(x, y)` obtained by reflection symmetry
across the horizontal axis. -/
noncomputable def dMinRight (b : TurnBounds) (x y : ℝ) : ℝ :=
  dMinLeft ⟨b.x₀, b.y₀, -b.θ₀, -b.rβ, -b.rα, -b.θβ, -b.θα, b.sα, b.sβ⟩ x (-y)

/-- Definitional unfolding of `dMinRight`. -/
theorem dMinRight_def (b : TurnBounds) (x y : ℝ) : dMinRight b x y =
    dMinLeft ⟨b.x₀, b.y₀, -b.θ₀, -b.rβ, -b.rα, -b.θβ, -b.θα, b.sα, b.sβ⟩ x (-y) := rfl

/-- Maximum reachable right-turn path length `d_max^right(x, y)` obtained by reflection symmetry
across the horizontal axis. -/
noncomputable def dMaxRight (b : TurnBounds) (x y : ℝ) : ℝ :=
  dMaxLeft ⟨b.x₀, b.y₀, -b.θ₀, -b.rβ, -b.rα, -b.θβ, -b.θα, b.sα, b.sβ⟩ x (-y)

/-- Definitional unfolding of `dMaxRight`. -/
theorem dMaxRight_def (b : TurnBounds) (x y : ℝ) : dMaxRight b x y =
    dMaxLeft ⟨b.x₀, b.y₀, -b.θ₀, -b.rβ, -b.rα, -b.θβ, -b.θα, b.sα, b.sβ⟩ x (-y) := rfl

/-- Under `b.IsRightTurn` and `IsReachableRight b x y`, `dMinRight b x y` is the least
achievable right-turn path length in `rightReachableLengths b x y`. -/
theorem dMinRight_isLeast {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) :
    IsLeast (rightReachableLengths b x y) (dMinRight b x y) := by
  rw [rightReachableLengths_eq_leftReachableLengths_flip, dMinRight_def]
  exact dMinLeft_isLeast ((isRightTurn_iff_flip_isLeftTurn b).mp hb)
    ((isReachableRight_iff_isReachableLeft_flip b x y).mp hreach)

/-- Under `b.IsRightTurn` and `IsReachableRight b x y`, `dMaxRight b x y` is the greatest
achievable right-turn path length in `rightReachableLengths b x y`. -/
theorem dMaxRight_isGreatest {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) :
    IsGreatest (rightReachableLengths b x y) (dMaxRight b x y) := by
  rw [rightReachableLengths_eq_leftReachableLengths_flip, dMaxRight_def]
  exact dMaxLeft_isGreatest ((isRightTurn_iff_flip_isLeftTurn b).mp hb)
    ((isReachableRight_iff_isReachableLeft_flip b x y).mp hreach)

/-- Membership of `dMinRight b x y` in `rightReachableLengths b x y`. -/
theorem dMinRight_mem_rightReachableLengths {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) : dMinRight b x y ∈ rightReachableLengths b x y :=
  (dMinRight_isLeast hb hreach).1

/-- Membership of `dMaxRight b x y` in `rightReachableLengths b x y`. -/
theorem dMaxRight_mem_rightReachableLengths {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) : dMaxRight b x y ∈ rightReachableLengths b x y :=
  (dMaxRight_isGreatest hb hreach).1

/-- Ordering `dMinRight b x y ≤ dMaxRight b x y` for every right-turn reachable point `(x, y)`. -/
theorem dMinRight_le_dMaxRight {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) : dMinRight b x y ≤ dMaxRight b x y :=
  (dMinRight_isLeast hb hreach).2 (dMaxRight_mem_rightReachableLengths hb hreach)

/-- Strict positivity `0 < dMinRight b x y` for every right-turn reachable point `(x, y)`. -/
theorem dMinRight_pos {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) : 0 < dMinRight b x y := by
  obtain ⟨_, _, _, _, _, _, hd, _⟩ := dMinRight_mem_rightReachableLengths hb hreach; exact hd

/-- Exact interval attainment for right turns under `b.IsRightTurn` and
`IsReachableRight b x y`. -/
theorem rightReachableLengths_eq_Icc {b : TurnBounds} (hb : b.IsRightTurn) {x y : ℝ}
    (hreach : IsReachableRight b x y) :
    rightReachableLengths b x y = Set.Icc (dMinRight b x y) (dMaxRight b x y) := by
  rw [rightReachableLengths_eq_leftReachableLengths_flip, dMinRight_def, dMaxRight_def]
  exact leftReachableLengths_eq_Icc ((isRightTurn_iff_flip_isLeftTurn b).mp hb)
    ((isReachableRight_iff_isReachableLeft_flip b x y).mp hreach)

end RightExtremal

/-! ### Bilateral (`Either`) Distance Formulas and Unbounded-Angle Erratum -/

section EitherExtremal

/-- Minimum reachable bilateral path length `d_min^either(x, y)` modeling the source formula
with `θα = 0` and `rβ = ∞` on `y > 0`, reflected to `y < 0`, and `x` on `y = 0`. -/
noncomputable def dMinEither (b : TurnBounds) (x y : ℝ) : ℝ :=
  if 0 < y then pathLength x y (depAngle x y b.rα) b.rα
  else if y < 0 then pathLength x (-y) (depAngle x (-y) (-b.rβ)) (-b.rβ) else x

/-- Definitional unfolding of `dMinEither`. -/
theorem dMinEither_def (b : TurnBounds) (x y : ℝ) : dMinEither b x y =
    if 0 < y then pathLength x y (depAngle x y b.rα) b.rα
    else if y < 0 then pathLength x (-y) (depAngle x (-y) (-b.rβ)) (-b.rβ) else x := rfl

/-- Maximum reachable bilateral path length `d_max^either(x, y)` modeling the source formula
with `θα = 0` and `rβ = ∞` on `y > 0`, reflected to `y < 0`, and `x` on `y = 0`. -/
noncomputable def dMaxEither (b : TurnBounds) (x y : ℝ) : ℝ :=
  if 0 < y then
    if b.θβ < thetaM x y then pathLength x y b.θβ (depRadius x y b.θβ)
    else pathLength x y (thetaM x y) (radiusM x y)
  else if y < 0 then
    if -b.θα < thetaM x (-y) then pathLength x (-y) (-b.θα) (depRadius x (-y) (-b.θα))
    else pathLength x (-y) (thetaM x (-y)) (radiusM x (-y))
  else x

/-- Definitional unfolding of `dMaxEither`. -/
theorem dMaxEither_def (b : TurnBounds) (x y : ℝ) : dMaxEither b x y =
    if 0 < y then
      if b.θβ < thetaM x y then pathLength x y b.θβ (depRadius x y b.θβ)
      else pathLength x y (thetaM x y) (radiusM x y)
    else if y < 0 then
      if -b.θα < thetaM x (-y) then pathLength x (-y) (-b.θα) (depRadius x (-y) (-b.θα))
      else pathLength x (-y) (thetaM x (-y)) (radiusM x (-y))
    else x := rfl

private lemma dEither_flip_of_neg (b : TurnBounds) {x y : ℝ} (hy : y < 0) :
    dMinEither b x y = dMinEither (flipTurnBounds b) x (-y) ∧
      dMaxEither b x y = dMaxEither (flipTurnBounds b) x (-y) := by
  have h1 := eq_false (not_lt.mpr hy.le); have h2 := eq_true hy; have h3 := eq_true (neg_pos.mpr hy)
  exact ⟨by rw [dMinEither_def, ite_eq_right_of_eq_false _ _ h1, ite_eq_left_of_eq_true _ _ h2,
      dMinEither_def, ite_eq_left_of_eq_true _ _ h3]; rfl,
    by rw [dMaxEither_def, ite_eq_right_of_eq_false _ _ h1, ite_eq_left_of_eq_true _ _ h2,
      dMaxEither_def, ite_eq_left_of_eq_true _ _ h3]; rfl⟩

private lemma turnPath_zero_either_pos_sign {r θc d x y : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θc) (hθpi : θc ≤ Real.pi) (hd : 0 < d)
    (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    (θc = 0 ∧ x = d ∧ y = 0) ∨ (0 < θc ∧ 0 < y) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · left; rw [turnPath_theta_zero hd.le] at hpt
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
    simp at h0 h1; exact ⟨rfl, h0.symm, h1.symm⟩
  · right; refine ⟨hθpos, ?_⟩
    rcases (turnPath_zero_eq_point hd.le).mp hpt with ⟨hturn, _, hy⟩ | ⟨hstr, _, hy⟩
    · have hle : d / r ≤ θc := (div_le_iff₀ hr).mpr (by linarith [hturn.2])
      rw [hy]; exact mul_pos hr (one_sub_cos_pos_of_Ioo ⟨div_pos hd hr, by linarith [Real.pi_pos]⟩)
    · have h1mc := one_sub_cos_pos_of_Ioo ⟨hθpos, by linarith [Real.pi_pos]⟩
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
      have hst : 0 ≤ d - r * θc := sub_nonneg.mpr hstr
      rw [hy]; nlinarith

private lemma turnPath_zero_either_neg_sign {r θc d x y : ℝ}
    (hr : r < 0) (hθpi : -Real.pi ≤ θc) (hθ0 : θc ≤ 0) (hd : 0 < d)
    (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    (θc = 0 ∧ x = d ∧ y = 0) ∨ (θc < 0 ∧ y < 0) := by
  rcases turnPath_zero_either_pos_sign (neg_pos.mpr hr) (neg_nonneg.mpr hθ0) (by linarith) hd
    ((turnPath_neg_eq_planarPoint_iff r θc d x y).mpr hpt) with ⟨h0, hx, hy⟩ | ⟨hpos, hy⟩
  · exact Or.inl ⟨by linarith, hx, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma either_pos_reduction {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hy : 0 < y) (hreach : IsReachableEither b x y) :
    ∃ b' : TurnBounds, b'.IsLeftTurn ∧ IsReachableLeft b' x y ∧
      eitherReachableLengths b x y = leftReachableLengths b' x y ∧
      dMinEither b x y = dMinLeft b' x y ∧ dMaxEither b x y = dMaxLeft b' x y := by
  have hwitness : ∀ {r θc d : ℝ},
      ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) →
      0 < d → turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y →
      0 < θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r ∧ r ≤ radiusM x y ∧
        ReachableByRadius x y b.rα ∧ depAngle x y b.rα ≤ θc := by
    intro r θc d hchi hd hpt
    rcases hchi with ⟨hθ0, hθ2, hr1⟩ | ⟨hθ1, hθ0, hr2⟩
    · have hrpos : 0 < r := hb.2.1.trans_le hr1
      rcases turnPath_zero_either_pos_sign hrpos hθ0 (hθ2.trans hθβ) hd hpt with
        ⟨_, _, _⟩ | ⟨hθpos, _⟩
      · exfalso; linarith
      · have hθlt : θc < 2 * Real.pi := hθ2.trans_lt (by linarith [Real.pi_pos])
        by_cases hle : d ≤ r * θc
        · have ht := turnPath_zero_turning_eq_limit hrpos hθlt hd hle hpt
          have hradα : ReachableByRadius x y b.rα := ⟨hb.2.1.ne', Or.inl ⟨hy, hr1.trans ht.2.1.le⟩⟩
          have h := depAngle_mono hb.2.1 (hr1.trans ht.2.1.le) (reachableByRadius_radiusM hy) hradα
          rw [depAngle_radiusM_eq_thetaM hy.ne'] at h
          exact ⟨hθpos, hθ2, hr1, ht.2.1.le, hradα, h.trans ht.2.2.2.1⟩
        · have hs := turnPath_zero_straight_eq_depAngle hrpos hθpos hθlt (le_of_not_ge hle) hpt
          have hrm := radiusM_ge_of_reachableByRadius hs.2.1 hy
          have hradα : ReachableByRadius x y b.rα := ⟨hb.2.1.ne', Or.inl ⟨hy, hr1.trans hrm⟩⟩
          have h := depAngle_mono hb.2.1 hr1 hs.2.1 hradα
          exact ⟨hθpos, hθ2, hr1, hrm, hradα, by linarith [hs.2.2.2.1]⟩
    · exfalso; rcases turnPath_zero_either_neg_sign (hr2.trans_lt hb.1) (hθα.trans hθ1) hθ0 hd hpt
        with ⟨_, _, _⟩ | ⟨_, _⟩ <;> linarith
  obtain ⟨r₀, θc₀, d₀, hchi₀, hd₀, hpt₀⟩ := hreach
  obtain ⟨hθ₀_pos, hθ₀_le, hr₀_ge, hrm_le, hradα, hda_le₀⟩ := hwitness hchi₀ hd₀ hpt₀
  have hθβ_pos : 0 < b.θβ := hθ₀_pos.trans_le hθ₀_le
  have hsα := depAngle_spec hradα; dsimp only at hsα
  have hda_pos : 0 < depAngle x y b.rα := pos_of_mul_pos_right hsα.1 hb.2.1.le
  set b' : TurnBounds := ⟨b.x₀, b.y₀, b.θ₀, b.rα, max b.rα (radiusM x y) + 1,
    min (b.θβ / 2) (depAngle x y b.rα / 2), b.θβ, b.sα, b.sβ⟩
  have hb' : b'.IsLeftTurn := ⟨hb.2.1, le_trans (le_max_left _ _) (by linarith),
    lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith),
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  have heq_set : eitherReachableLengths b x y = leftReachableLengths b' x y := by
    ext d; simp only [mem_eitherReachableLengths_iff, mem_leftReachableLengths_iff]
    exact ⟨fun ⟨r, θc, hchi, hd, hpt⟩ ↦ let h := hwitness hchi hd hpt
        ⟨r, θc, h.2.2.1, h.2.2.2.1.trans ((le_max_right _ _).trans (by linarith)),
          (min_le_right _ _).trans (by linarith), h.2.1, hd, hpt⟩,
      fun ⟨r, θc, hr1, _, hθ1, hθ2, hd, hpt⟩ ↦
        ⟨r, θc, Or.inl ⟨(hb'.2.2.1.trans_le hθ1).le, hθ2, hr1⟩, hd, hpt⟩⟩
  have hreach' : IsReachableLeft b' x y := isReachableLeft_iff_nonempty.mpr
    (heq_set ▸ isReachableEither_iff_nonempty.mp ⟨r₀, θc₀, d₀, hchi₀, hd₀, hpt₀⟩)
  have hmin : dMinEither b x y = dMinLeft b' x y := by
    rw [dMinEither_def, ite_eq_left_of_eq_true _ _ (eq_true hy), dMinLeft_def]
    exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨(min_le_right _ _).trans (by linarith [hda_pos]),
      hda_le₀.trans hθ₀_le⟩)).symm
  have hmax : dMaxEither b x y = dMaxLeft b' x y := by
    have hrm_lt : radiusM x y < b'.rβ := (le_max_right _ _).trans_lt (by linarith)
    have hnot_gt : ¬ x ^ 2 + y ^ 2 > 2 * b'.rβ * y := by
      rw [sq_add_sq_gt_two_mul_iff hy]; exact not_lt.mpr hrm_lt.le
    have h1not : ¬ (x ^ 2 + y ^ 2 > 2 * b'.rβ * y ∧ depAngle x y b'.rβ ≤ b'.θβ) :=
      fun h ↦ hnot_gt h.1
    rw [dMaxEither_def, ite_eq_left_of_eq_true _ _ (eq_true hy), dMaxLeft_def,
      ite_eq_right_of_eq_false _ _ (eq_false h1not)]
    by_cases hθm : b.θβ < thetaM x y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hθm)]
      exact (ite_eq_left_of_eq_true _ _
        (eq_true (Or.inr ⟨hy, hr₀_ge.trans hrm_le, hrm_lt.le, hθm⟩))).symm
    · have h2not : ¬ ((x ^ 2 + y ^ 2 > 2 * b'.rβ * y ∧ b'.θβ < depAngle x y b'.rβ) ∨
          (0 < y ∧ b'.rα ≤ radiusM x y ∧ radiusM x y ≤ b'.rβ ∧ b'.θβ < thetaM x y)) := by
        rintro (⟨hgt, _⟩ | ⟨_, _, _, hgt⟩) <;> [exact hnot_gt hgt; exact hθm hgt]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hθm),
        ite_eq_right_of_eq_false _ _ (eq_false h2not)]
      exact (ite_eq_left_of_eq_true _ _
        (eq_true ⟨hy, hr₀_ge.trans hrm_le, hrm_lt.le, not_lt.mp hθm⟩)).symm
  exact ⟨b', hb', hreach', heq_set, hmin, hmax⟩

private lemma either_zero_eq_singleton {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x : ℝ} (hreach : IsReachableEither b x 0) : eitherReachableLengths b x 0 = {x} := by
  have hmem_eq : ∀ {r θc d : ℝ},
      ((0 ≤ θc ∧ θc ≤ b.θβ ∧ b.rα ≤ r) ∨ (b.θα ≤ θc ∧ θc ≤ 0 ∧ r ≤ b.rβ)) →
      0 < d → turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x 0 → d = x := by
    intro r θc d hchi hd hpt
    rcases hchi with ⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩
    · rcases turnPath_zero_either_pos_sign (hb.2.1.trans_le hr) h1 (h2.trans hθβ) hd hpt with
        ⟨_, rfl, _⟩ | ⟨_, _⟩ <;> [rfl; linarith]
    · rcases turnPath_zero_either_neg_sign (hr.trans_lt hb.1) (hθα.trans h1) h2 hd hpt with
        ⟨_, rfl, _⟩ | ⟨_, _⟩ <;> [rfl; linarith]
  have hxpos : 0 < x := by
    obtain ⟨r, θc, d, hchi, hd, hpt⟩ := hreach; rwa [← hmem_eq hchi hd hpt]
  ext d; simp only [mem_eitherReachableLengths_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨r, θc, hchi, hd, hpt⟩ ↦ hmem_eq hchi hd hpt, fun hdx ↦ ?_⟩
  subst hdx; refine ⟨b.rα, 0, Or.inl ⟨le_rfl, hb.2.2.2.2.1, le_rfl⟩, hxpos, ?_⟩
  rw [turnPath_theta_zero hxpos.le]; ext i; fin_cases i <;> simp

/-- Exact interval attainment for bilateral (`Either`) turns under `-π ≤ b.θα` and `b.θβ ≤ π`. -/
theorem eitherReachableLengths_eq_Icc {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hreach : IsReachableEither b x y) :
    eitherReachableLengths b x y = Set.Icc (dMinEither b x y) (dMaxEither b x y) := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · obtain ⟨b', hb', hreach', heq, hmin, hmax⟩ := either_pos_reduction
      ((isEitherTurn_iff_flip_isEitherTurn b).mp hb) (by simp [flipTurnBounds]; linarith)
      (by simp [flipTurnBounds]; linarith) (neg_pos.mpr hy_neg)
      ((isReachableEither_iff_flip b x y).mp hreach)
    have hfl := dEither_flip_of_neg b (x := x) hy_neg
    rw [eitherReachableLengths_eq_flip, heq, hfl.1, hfl.2, hmin, hmax]
    exact leftReachableLengths_eq_Icc hb' hreach'
  · rw [either_zero_eq_singleton hb hθα hθβ hreach, dMinEither_def, dMaxEither_def]; simp
  · obtain ⟨b', hb', hreach', heq, hmin, hmax⟩ :=
      either_pos_reduction hb hθα hθβ hy_pos hreach
    rw [heq, hmin, hmax]; exact leftReachableLengths_eq_Icc hb' hreach'

/-- Under `b.IsEitherTurn`, `-π ≤ b.θα`, `b.θβ ≤ π`, and `IsReachableEither b x y`,
`dMinEither b x y` is the least achievable bilateral path length. -/
theorem dMinEither_isLeast {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hreach : IsReachableEither b x y) :
    IsLeast (eitherReachableLengths b x y) (dMinEither b x y) := by
  have heq := eitherReachableLengths_eq_Icc hb hθα hθβ hreach
  rw [heq]; refine isLeast_Icc (by
    obtain ⟨d, hd⟩ := isReachableEither_iff_nonempty.mp hreach
    rw [heq] at hd; exact hd.1.trans hd.2)

/-- Under `b.IsEitherTurn`, `-π ≤ b.θα`, `b.θβ ≤ π`, and `IsReachableEither b x y`,
`dMaxEither b x y` is the greatest achievable bilateral path length. -/
theorem dMaxEither_isGreatest {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hreach : IsReachableEither b x y) :
    IsGreatest (eitherReachableLengths b x y) (dMaxEither b x y) := by
  have heq := eitherReachableLengths_eq_Icc hb hθα hθβ hreach
  rw [heq]; refine isGreatest_Icc (by
    obtain ⟨d, hd⟩ := isReachableEither_iff_nonempty.mp hreach
    rw [heq] at hd; exact hd.1.trans hd.2)

/-- Membership of `dMinEither b x y` in `eitherReachableLengths b x y`. -/
theorem dMinEither_mem_eitherReachableLengths {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi) {x y : ℝ}
    (hreach : IsReachableEither b x y) : dMinEither b x y ∈ eitherReachableLengths b x y :=
  (dMinEither_isLeast hb hθα hθβ hreach).1

/-- Membership of `dMaxEither b x y` in `eitherReachableLengths b x y`. -/
theorem dMaxEither_mem_eitherReachableLengths {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi) {x y : ℝ}
    (hreach : IsReachableEither b x y) : dMaxEither b x y ∈ eitherReachableLengths b x y :=
  (dMaxEither_isGreatest hb hθα hθβ hreach).1

/-- Ordering `dMinEither b x y ≤ dMaxEither b x y` under bilateral half-plane bounds. -/
theorem dMinEither_le_dMaxEither {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hreach : IsReachableEither b x y) : dMinEither b x y ≤ dMaxEither b x y :=
  (dMinEither_isLeast hb hθα hθβ hreach).2 (dMaxEither_mem_eitherReachableLengths hb hθα hθβ hreach)

/-- Strict positivity `0 < dMinEither b x y` under bilateral half-plane bounds. -/
theorem dMinEither_pos {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {x y : ℝ} (hreach : IsReachableEither b x y) : 0 < dMinEither b x y := by
  obtain ⟨_, _, _, hd, _⟩ := dMinEither_mem_eitherReachableLengths hb hθα hθβ hreach; exact hd

/-- Source erratum witness for `d^either`: when `b.θβ = 3π / 2 > π`, the point `(-1, 0)` on the
negative horizontal axis is reachable under `b.IsEitherTurn` with positive path length
`3π / 2 + 1 > 0`, whereas the source `y = 0 => x` formula gives `dMinEither b (-1) 0 = -1 < 0`
and `dMaxEither b (-1) 0 = -1 < 0`. -/
theorem dEither_unbounded_angle_erratum_witness :
    let b : TurnBounds := ⟨0, 0, 0, 1, -1, -(3 * Real.pi / 2), 3 * Real.pi / 2, 1, 2⟩
    b.IsEitherTurn ∧ Real.pi < b.θβ ∧ IsReachableEither b (-1) 0 ∧
      (3 * Real.pi / 2 + 1) ∈ eitherReachableLengths b (-1) 0 ∧ 0 < (3 * Real.pi / 2 + 1 : ℝ) ∧
      dMinEither b (-1) 0 = -1 ∧ dMaxEither b (-1) 0 = -1 ∧ dMinEither b (-1) 0 < 0 := by
  intro b
  have hb : b.IsEitherTurn := by
    rw [TurnBounds.isEitherTurn_def]
    refine ⟨by norm_num [b], by norm_num [b], by dsimp [b]; linarith [Real.pi_pos],
      by dsimp [b]; linarith [Real.pi_pos], by dsimp [b]; linarith [Real.pi_pos],
      by dsimp [b]; linarith [Real.pi_pos], by norm_num [b], by norm_num [b]⟩
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hd_pos : 0 < (3 * Real.pi / 2 + 1 : ℝ) := by linarith [Real.pi_pos]
  have hpt : turnPath 1 0 0 (3 * Real.pi / 2) (3 * Real.pi / 2 + 1) =
      EuclideanGeometry.planarPoint (-1) 0 := by
    rw [turnPath_zero_eq_point hd_pos.le]
    right; refine ⟨by rw [straightPhase_def]; linarith, ?_, ?_⟩ <;> [rw [hs, hc]; rw [hs, hc]] <;>
      ring
  have hmem : (3 * Real.pi / 2 + 1) ∈ eitherReachableLengths b (-1) 0 :=
    ⟨1, 3 * Real.pi / 2, Or.inl ⟨by linarith [Real.pi_pos], le_rfl, le_rfl⟩, hd_pos, hpt⟩
  exact ⟨hb, by dsimp [b]; linarith [Real.pi_pos], isReachableEither_iff_nonempty.mpr ⟨_, hmem⟩,
    hmem, hd_pos, by simp [dMinEither], by simp [dMaxEither], by simp [dMinEither]⟩

end EitherExtremal

end Papers.arxiv_2205_04833
