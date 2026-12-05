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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turn-to-Bearing Kinematics and Path-Length Parameterization

Formalization under standard Lean axioms of the horizontal non-deterministic turn-to-bearing
kinematics and path-segment interface from Sections "Non-deterministic Turn-to-Bearing Kinematics"
and "Library Interface" of Kouskoulas et al. (`arXiv:2205.04833v1`,
`horiz-proof.tex`).

## Main declarations

* `Papers.arxiv_2205_04833.TurnBounds`, `TurnBounds.initPos`, `TurnBounds.IsLeftTurn`,
  `TurnBounds.IsLeftTurnNonneg`, `TurnBounds.IsRightTurn`, `TurnBounds.IsEitherTurn`,
  `TurnBounds.chi`, `TurnBounds.chiEither`, and the paper benchmark `exampleTurnBounds`.
* `Papers.arxiv_2205_04833.distanceTraveled`, `hasDerivAt_distanceTraveled`,
  `strictMono_distanceTraveled`, `mul_le_distanceTraveled`, `distanceTraveled_le_mul`,
  `distanceTraveled_const`, and `exists_time_distanceTraveled_eq`.
* `Papers.arxiv_2205_04833.turnPath`, `turnPathX`, `turnPathY`, `turnTraj`, `PathSegment`,
  `StraightPhase`, `TurningPhase`, `ValidTurnParam`, `validTurnParam_iff`,
  `continuous_turnPath`, `hasDerivAt_turnPath`, `deriv_turnPath_eq`,
  `norm_deriv_turnPath_eq_one`, and `pathSegment_turnPath`.
* `Papers.arxiv_2205_04833.toLocalCoords`, `turnPath_eq_add_planarRot`,
  `turnPath_eq_iff_toLocalCoords`, `reflectY`, `turnPath_neg_eq_reflectY`, and
  `turnPath_zero_eq_point`.

## Source correspondence

* `horiz-proof.tex` (`arXiv:2205.04833v1`):
  - Non-deterministic turn-to-bearing parameter tuple, left/right turn bounds, benchmark witness,
    and constraint predicate `\chi`: `TurnBounds`, `TurnBounds.IsLeftTurn`,
    `TurnBounds.IsRightTurn`, `exampleTurnBounds`, `TurnBounds.chi`, `distanceTraveled`.
  - Trajectory equations `(jx)`--`(jy)` and distance-parameterized paths `H_x`, `H_y`:
    `turnPathX`, `turnPathY`, `turnPath`, `turnTraj`.
  - Library interface `\pathsegment`, `\straight`, `\turning`, and `rtp`: `PathSegment`,
    `StraightPhase`, `TurningPhase`, `ValidTurnParam`, `validTurnParam_iff`,
    `continuous_turnPath`, `hasDerivAt_turnPath`, `norm_deriv_turnPath_eq_one`,
    `pathSegment_turnPath`.
  - Canonical frame reduction Eqs. `(4)`--`(5)`: `toLocalCoords`, `toLocalCoords_apply_zero`,
    `toLocalCoords_apply_one`, `turnPath_eq_add_planarRot`, `turnPath_eq_iff_toLocalCoords`.
* `horiz-analysis_of_horizontal_motion.tex`:
  - Nonnegative left-turn bounds, right-turn reflection symmetry, and either-direction bounds:
    `TurnBounds.IsLeftTurnNonneg`, `TurnBounds.IsEitherTurn`, `TurnBounds.chiEither`,
    `reflectY`, `turnPath_neg_eq_reflectY`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Real EuclideanGeometry InnerProductSpace Interval

namespace Papers.arxiv_2205_04833

/-! ### Non-Deterministic Turn-to-Bearing Parameter Bounds -/

section TurnBounds

/-- Parameter tuple `(x₀, y₀, θ₀, rα, rβ, θα, θβ, sα, sβ)` specifying non-deterministic
one-turn-to-bearing horizontal motion bounds for a vehicle: initial position `(x₀, y₀)`, initial
heading `θ₀`, turn-radius interval `[rα, rβ]`, bearing-offset interval `[θα, θβ]`, and speed
interval `[sα, sβ]`. -/
@[ext]
structure TurnBounds where
  /-- Initial $x$-coordinate $x_0$. -/
  x₀ : ℝ
  /-- Initial $y$-coordinate $y_0$. -/
  y₀ : ℝ
  /-- Initial orientation angle $\theta_0$. -/
  θ₀ : ℝ
  /-- Lower turn-radius bound $r_\alpha$. -/
  rα : ℝ
  /-- Upper turn-radius bound $r_\beta$. -/
  rβ : ℝ
  /-- Lower bearing-offset bound $\theta_\alpha$. -/
  θα : ℝ
  /-- Upper bearing-offset bound $\theta_\beta$. -/
  θβ : ℝ
  /-- Minimum speed bound $s_\alpha$. -/
  sα : ℝ
  /-- Maximum speed bound $s_\beta$. -/
  sβ : ℝ

/-- Initial position `(x₀, y₀)` of `b : TurnBounds` in `EuclideanSpace ℝ (Fin 2)`. -/
def TurnBounds.initPos (b : TurnBounds) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint b.x₀ b.y₀

/-- Definitional unfolding of `TurnBounds.initPos`. -/
theorem TurnBounds.initPos_def (b : TurnBounds) :
    b.initPos = EuclideanGeometry.planarPoint b.x₀ b.y₀ :=
  rfl

/-- First coordinate of `b.initPos` is `b.x₀`. -/
@[simp, grind =]
theorem TurnBounds.initPos_apply_zero (b : TurnBounds) : b.initPos 0 = b.x₀ :=
  EuclideanGeometry.planarPoint_apply_zero _ _

/-- Second coordinate of `b.initPos` is `b.y₀`. -/
@[simp, grind =]
theorem TurnBounds.initPos_apply_one (b : TurnBounds) : b.initPos 1 = b.y₀ :=
  EuclideanGeometry.planarPoint_apply_one _ _

/-- Strict left-turn parameter validity: `0 < rα ≤ rβ`, `0 < θα < θβ < 2 * π`, and `0 < sα ≤ sβ`. -/
def TurnBounds.IsLeftTurn (b : TurnBounds) : Prop :=
  0 < b.rα ∧ b.rα ≤ b.rβ ∧ 0 < b.θα ∧ b.θα < b.θβ ∧ b.θβ < 2 * Real.pi ∧
    0 < b.sα ∧ b.sα ≤ b.sβ

/-- Definitional unfolding of `TurnBounds.IsLeftTurn`. -/
theorem TurnBounds.isLeftTurn_def (b : TurnBounds) :
    b.IsLeftTurn ↔
      0 < b.rα ∧ b.rα ≤ b.rβ ∧ 0 < b.θα ∧ b.θα < b.θβ ∧ b.θβ < 2 * Real.pi ∧
        0 < b.sα ∧ b.sα ≤ b.sβ :=
  Iff.rfl

/-- Nonnegative left-turn parameter validity allowing `0 ≤ θα ≤ θβ < 2 * π`. -/
def TurnBounds.IsLeftTurnNonneg (b : TurnBounds) : Prop :=
  0 < b.rα ∧ b.rα ≤ b.rβ ∧ 0 ≤ b.θα ∧ b.θα ≤ b.θβ ∧ b.θβ < 2 * Real.pi ∧
    0 < b.sα ∧ b.sα ≤ b.sβ

/-- Definitional unfolding of `TurnBounds.IsLeftTurnNonneg`. -/
theorem TurnBounds.isLeftTurnNonneg_def (b : TurnBounds) :
    b.IsLeftTurnNonneg ↔
      0 < b.rα ∧ b.rα ≤ b.rβ ∧ 0 ≤ b.θα ∧ b.θα ≤ b.θβ ∧ b.θβ < 2 * Real.pi ∧
        0 < b.sα ∧ b.sα ≤ b.sβ :=
  Iff.rfl

/-- Every strict left-turn specification satisfies `TurnBounds.IsLeftTurnNonneg`. -/
theorem TurnBounds.IsLeftTurn.isLeftTurnNonneg {b : TurnBounds} (hb : b.IsLeftTurn) :
    b.IsLeftTurnNonneg :=
  ⟨hb.1, hb.2.1, hb.2.2.1.le, hb.2.2.2.1.le, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-- Strict right-turn parameter validity: `rα ≤ rβ < 0`, `-2 * π < θα < θβ < 0`, and
`0 < sα ≤ sβ`. -/
def TurnBounds.IsRightTurn (b : TurnBounds) : Prop :=
  b.rα ≤ b.rβ ∧ b.rβ < 0 ∧ -2 * Real.pi < b.θα ∧ b.θα < b.θβ ∧ b.θβ < 0 ∧
    0 < b.sα ∧ b.sα ≤ b.sβ

/-- Definitional unfolding of `TurnBounds.IsRightTurn`. -/
theorem TurnBounds.isRightTurn_def (b : TurnBounds) :
    b.IsRightTurn ↔
      b.rα ≤ b.rβ ∧ b.rβ < 0 ∧ -2 * Real.pi < b.θα ∧ b.θα < b.θβ ∧ b.θβ < 0 ∧
        0 < b.sα ∧ b.sα ≤ b.sβ :=
  Iff.rfl

/-- Bilateral ("either-turn") parameter validity allowing either left or right turns:
`rβ < 0 < rα`, `-2 * π < θα ≤ 0 ≤ θβ < 2 * π`, and `0 < sα ≤ sβ`. -/
def TurnBounds.IsEitherTurn (b : TurnBounds) : Prop :=
  b.rβ < 0 ∧ 0 < b.rα ∧ -2 * Real.pi < b.θα ∧ b.θα ≤ 0 ∧ 0 ≤ b.θβ ∧ b.θβ < 2 * Real.pi ∧
    0 < b.sα ∧ b.sα ≤ b.sβ

/-- Definitional unfolding of `TurnBounds.IsEitherTurn`. -/
theorem TurnBounds.isEitherTurn_def (b : TurnBounds) :
    b.IsEitherTurn ↔
      b.rβ < 0 ∧ 0 < b.rα ∧ -2 * Real.pi < b.θα ∧ b.θα ≤ 0 ∧ 0 ≤ b.θβ ∧ b.θβ < 2 * Real.pi ∧
        0 < b.sα ∧ b.sα ≤ b.sβ :=
  Iff.rfl

/-- Concrete benchmark turn bounds `(0, 0, 0, 3.22, 6.89, 2.41, 3.62, 1, 2)` from the source
example. -/
def exampleTurnBounds : TurnBounds :=
  ⟨0, 0, 0, 3.22, 6.89, 2.41, 3.62, 1, 2⟩

/-- Definitional unfolding of `exampleTurnBounds`. -/
theorem exampleTurnBounds_def :
    exampleTurnBounds = ⟨0, 0, 0, 3.22, 6.89, 2.41, 3.62, 1, 2⟩ :=
  rfl

/-- The benchmark tuple `exampleTurnBounds` satisfies `TurnBounds.IsLeftTurn`. -/
theorem exampleTurnBounds_isLeftTurn : exampleTurnBounds.IsLeftTurn := by
  rw [TurnBounds.isLeftTurn_def]
  refine ⟨by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds],
    by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds], ?_,
    by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds]⟩
  dsimp [exampleTurnBounds]
  linarith [Real.pi_gt_three]

/-- Trajectory parameter admissibility predicate `χ(r, θc, s)` for one-turn-to-bearing bounds `b`:
`θc ∈ [θα, θβ]`, `r ∈ [rα, rβ]`, `s` is continuous, and `s u ∈ [sα, sβ]` for all `u : ℝ`. -/
def TurnBounds.chi (b : TurnBounds) (r θc : ℝ) (s : ℝ → ℝ) : Prop :=
  θc ∈ Set.Icc b.θα b.θβ ∧ r ∈ Set.Icc b.rα b.rβ ∧ Continuous s ∧
    ∀ u, s u ∈ Set.Icc b.sα b.sβ

/-- Definitional unfolding of `TurnBounds.chi`. -/
theorem TurnBounds.chi_def (b : TurnBounds) (r θc : ℝ) (s : ℝ → ℝ) :
    b.chi r θc s ↔
      θc ∈ Set.Icc b.θα b.θβ ∧ r ∈ Set.Icc b.rα b.rβ ∧ Continuous s ∧
        ∀ u, s u ∈ Set.Icc b.sα b.sβ :=
  Iff.rfl

/-- Bilateral trajectory admissibility predicate `chiEither` allowing either left-turning or
straight parameters `(θc ∈ [0, θβ] ∧ rα ≤ r)` or right-turning or straight parameters
`(θc ∈ [θα, 0] ∧ r ≤ rβ)`, together with continuous speed `s` bounded in `[sα, sβ]`. -/
def TurnBounds.chiEither (b : TurnBounds) (r θc : ℝ) (s : ℝ → ℝ) : Prop :=
  ((θc ∈ Set.Icc 0 b.θβ ∧ b.rα ≤ r) ∨ (θc ∈ Set.Icc b.θα 0 ∧ r ≤ b.rβ)) ∧
    Continuous s ∧ ∀ u, s u ∈ Set.Icc b.sα b.sβ

/-- Definitional unfolding of `TurnBounds.chiEither`. -/
theorem TurnBounds.chiEither_def (b : TurnBounds) (r θc : ℝ) (s : ℝ → ℝ) :
    b.chiEither r θc s ↔
      ((θc ∈ Set.Icc 0 b.θβ ∧ b.rα ≤ r) ∨ (θc ∈ Set.Icc b.θα 0 ∧ r ≤ b.rβ)) ∧
        Continuous s ∧ ∀ u, s u ∈ Set.Icc b.sα b.sβ :=
  Iff.rfl

/-- Any strict left-turn bounds admit at least one trajectory parameter triple `(r, θc, s)`
satisfying `b.chi`. -/
theorem TurnBounds.IsLeftTurn.chi_nonempty {b : TurnBounds} (hb : b.IsLeftTurn) :
    ∃ r θc s, b.chi r θc s :=
  ⟨b.rα, b.θα, fun _ ↦ b.sα, ⟨le_rfl, hb.2.2.2.1.le⟩, ⟨le_rfl, hb.2.1⟩, continuous_const,
    fun _ ↦ ⟨le_rfl, hb.2.2.2.2.2.2⟩⟩

/-- Concrete trajectory witness in `exampleTurnBounds.chi`. -/
theorem exampleTurnBounds_chi_witness :
    exampleTurnBounds.chi 4 3 (fun _ ↦ (3 / 2 : ℝ)) := by
  refine ⟨⟨by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds]⟩,
    ⟨by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds]⟩, continuous_const,
    fun _ ↦ ⟨by norm_num [exampleTurnBounds], by norm_num [exampleTurnBounds]⟩⟩

/-- Any strict right-turn bounds admit at least one trajectory parameter triple `(r, θc, s)`
satisfying `b.chi`. -/
theorem TurnBounds.IsRightTurn.chi_nonempty {b : TurnBounds} (hb : b.IsRightTurn) :
    ∃ r θc s, b.chi r θc s :=
  ⟨b.rβ, b.θβ, fun _ ↦ b.sα, ⟨hb.2.2.2.1.le, le_rfl⟩, ⟨hb.1, le_rfl⟩, continuous_const,
    fun _ ↦ ⟨le_rfl, hb.2.2.2.2.2.2⟩⟩

/-- Any bilateral turn bounds admit at least one trajectory parameter triple `(r, θc, s)`
satisfying `b.chiEither`. -/
theorem TurnBounds.IsEitherTurn.chiEither_nonempty {b : TurnBounds} (hb : b.IsEitherTurn) :
    ∃ r θc s, b.chiEither r θc s :=
  ⟨b.rα, 0, fun _ ↦ b.sα, Or.inl ⟨⟨le_rfl, hb.2.2.2.2.1⟩, le_rfl⟩, continuous_const,
    fun _ ↦ ⟨le_rfl, hb.2.2.2.2.2.2.2⟩⟩

end TurnBounds

/-! ### Distance Traveled Along a Continuously Varying Speed Profile -/

section DistanceTraveled

/-- Distance traveled `d(t) = ∫₀ᵗ s(u) du` along speed profile `s : ℝ → ℝ` up to time `t`. -/
noncomputable def distanceTraveled (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, s u

/-- Definitional unfolding of `distanceTraveled`. -/
theorem distanceTraveled_def (s : ℝ → ℝ) (t : ℝ) :
    distanceTraveled s t = ∫ u in (0 : ℝ)..t, s u :=
  rfl

/-- At `t = 0`, the distance traveled is `0`. -/
@[simp, grind =]
theorem distanceTraveled_zero (s : ℝ → ℝ) : distanceTraveled s 0 = 0 := by
  simp [distanceTraveled]

/-- Constant-speed distance formula `distanceTraveled (fun _ ↦ c) t = c * t`. -/
theorem distanceTraveled_const (c t : ℝ) : distanceTraveled (fun _ ↦ c) t = c * t := by
  rw [distanceTraveled_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Fundamental Theorem of Calculus for `distanceTraveled`: if `s` is continuous, then
`t ↦ distanceTraveled s t` has derivative `s t` at every `t : ℝ`. -/
theorem hasDerivAt_distanceTraveled {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    HasDerivAt (distanceTraveled s) (s t) t :=
  intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 t)
    hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt

/-- Differentiability of `distanceTraveled s` when `s` is continuous. -/
theorem differentiableAt_distanceTraveled {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    DifferentiableAt ℝ (distanceTraveled s) t :=
  (hasDerivAt_distanceTraveled hs t).differentiableAt

/-- Continuity of `distanceTraveled s` when `s` is continuous. -/
theorem continuous_distanceTraveled {s : ℝ → ℝ} (hs : Continuous s) :
    Continuous (distanceTraveled s) :=
  continuous_iff_continuousAt.mpr fun t ↦ (differentiableAt_distanceTraveled hs t).continuousAt

/-- Derivative of `distanceTraveled s` equals `s` when `s` is continuous. -/
theorem deriv_distanceTraveled {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    deriv (distanceTraveled s) t = s t :=
  (hasDerivAt_distanceTraveled hs t).deriv

/-- If `s` is continuous and strictly positive everywhere, then `distanceTraveled s` is strictly
monotone increasing on `ℝ`. -/
theorem strictMono_distanceTraveled {s : ℝ → ℝ} (hs : Continuous s) (hpos : ∀ u, 0 < s u) :
    StrictMono (distanceTraveled s) := by
  intro t₁ t₂ ht
  have hsplit : distanceTraveled s t₁ + ∫ u in t₁..t₂, s u = distanceTraveled s t₂ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable 0 t₁) (hs.intervalIntegrable t₁ t₂)
  have hpos_int : 0 < ∫ u in t₁..t₂, s u :=
    intervalIntegral.integral_pos ht hs.continuousOn (fun u _ ↦ (hpos u).le)
      ⟨t₁, left_mem_Icc.mpr ht.le, hpos t₁⟩
  linarith

/-- Nonnegativity of `distanceTraveled s t` for `0 ≤ t` and nonnegative `s`. -/
theorem distanceTraveled_nonneg {s : ℝ → ℝ} (hnn : ∀ u, 0 ≤ s u)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ distanceTraveled s t :=
  intervalIntegral.integral_nonneg_of_forall ht hnn

/-- Lower linear bound `sα * t ≤ distanceTraveled s t` for `0 ≤ t` when `s` is continuous and
bounded in `[sα, sβ]`. -/
theorem mul_le_distanceTraveled {s : ℝ → ℝ} {sα sβ t : ℝ} (hs : Continuous s)
    (hbound : ∀ u, s u ∈ Set.Icc sα sβ) (ht : 0 ≤ t) :
    sα * t ≤ distanceTraveled s t := by
  calc
    sα * t = distanceTraveled (fun _ ↦ sα) t := (distanceTraveled_const sα t).symm
    _ ≤ distanceTraveled s t :=
      intervalIntegral.integral_mono_on ht (continuous_const.intervalIntegrable 0 t)
        (hs.intervalIntegrable 0 t) fun u _ ↦ (hbound u).1

/-- Upper linear bound `distanceTraveled s t ≤ sβ * t` for `0 ≤ t` when `s` is continuous and
bounded in `[sα, sβ]`. -/
theorem distanceTraveled_le_mul {s : ℝ → ℝ} {sα sβ t : ℝ} (hs : Continuous s)
    (hbound : ∀ u, s u ∈ Set.Icc sα sβ) (ht : 0 ≤ t) :
    distanceTraveled s t ≤ sβ * t := by
  calc
    distanceTraveled s t ≤ distanceTraveled (fun _ ↦ sβ) t :=
      intervalIntegral.integral_mono_on ht (hs.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun u _ ↦ (hbound u).2
    _ = sβ * t := distanceTraveled_const sβ t

/-- Arrival-time existence and linear bounds: for continuous speed `s` valued in `[sα, sβ]` with
`0 < sα`, any target path length `D ≥ 0` is reached at a unique time `t ∈ [D / sβ, D / sα]`. -/
theorem exists_time_distanceTraveled_eq {s : ℝ → ℝ} {sα sβ D : ℝ} (hs : Continuous s)
    (hsα : 0 < sα) (hbound : ∀ u, s u ∈ Set.Icc sα sβ) (hD : 0 ≤ D) :
    ∃! t : ℝ, 0 ≤ t ∧ distanceTraveled s t = D ∧ t ∈ Set.Icc (D / sβ) (D / sα) := by
  have hsβ : 0 < sβ := hsα.trans_le ((hbound 0).1.trans (hbound 0).2)
  have hT_nonneg : 0 ≤ D / sα := div_nonneg hD hsα.le
  have hD_mem : D ∈ Set.Icc (distanceTraveled s 0) (distanceTraveled s (D / sα)) := by
    rw [distanceTraveled_zero]
    refine ⟨hD, ?_⟩
    calc
      D = sα * (D / sα) := (mul_div_cancel₀ D hsα.ne').symm
      _ ≤ distanceTraveled s (D / sα) := mul_le_distanceTraveled hs hbound hT_nonneg
  obtain ⟨t, ht_icc, ht_eq⟩ :=
    intermediate_value_Icc hT_nonneg (continuous_distanceTraveled hs).continuousOn hD_mem
  have h_upper : D / sβ ≤ t := by
    rw [div_le_iff₀ hsβ]
    calc
      D = distanceTraveled s t := ht_eq.symm
      _ ≤ sβ * t := distanceTraveled_le_mul hs hbound ht_icc.1
      _ = t * sβ := mul_comm _ _
  refine ⟨t, ⟨ht_icc.1, ht_eq, h_upper, ht_icc.2⟩, ?_⟩
  rintro t' ⟨_, ht'_eq, _⟩
  exact (strictMono_distanceTraveled hs fun u ↦ hsα.trans_le (hbound u).1).injective
    (ht'_eq.trans ht_eq.symm)

end DistanceTraveled

/-! ### Turn-to-Bearing Paths, Trajectories, and Path-Segment Interface -/

section TurnPath

/-- Distance-parameterized $x$-coordinate `H_x(r, θ₀, x₀, θc, d)` of a turn-to-bearing path. -/
noncomputable def turnPathX (r θ₀ x₀ θc d : ℝ) : ℝ :=
  if d ≤ r * θc then
    x₀ + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀
  else
    x₀ + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀

/-- Distance-parameterized $y$-coordinate `H_y(r, θ₀, y₀, θc, d)` of a turn-to-bearing path. -/
noncomputable def turnPathY (r θ₀ y₀ θc d : ℝ) : ℝ :=
  if d ≤ r * θc then
    y₀ - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀
  else
    y₀ + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀

/-- Distance-parameterized turn-to-bearing path in `EuclideanSpace ℝ (Fin 2)` starting at `p₀`
with initial heading `θ₀`, turn radius `r`, and cumulative bearing offset `θc`. -/
noncomputable def turnPath (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if d ≤ r * θc then
    EuclideanGeometry.planarPoint
      (p₀ 0 + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀)
      (p₀ 1 - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀)
  else
    EuclideanGeometry.planarPoint
      (p₀ 0 + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀)
      (p₀ 1 + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀)

/-- Definitional unfolding of `turnPath`. -/
theorem turnPath_def (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d =
      if d ≤ r * θc then
        EuclideanGeometry.planarPoint
          (p₀ 0 + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀)
          (p₀ 1 - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀)
      else
        EuclideanGeometry.planarPoint
          (p₀ 0 + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀)
          (p₀ 1 + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) +
            r * Real.cos θ₀) :=
  rfl

/-- First coordinate of `turnPath` is `turnPathX`. -/
@[simp, grind =]
theorem turnPath_apply_zero (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d 0 = turnPathX r θ₀ (p₀ 0) θc d := by
  by_cases h : d ≤ r * θc <;> simp [turnPath, turnPathX, h]

/-- Second coordinate of `turnPath` is `turnPathY`. -/
@[simp, grind =]
theorem turnPath_apply_one (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d 1 = turnPathY r θ₀ (p₀ 1) θc d := by
  by_cases h : d ≤ r * θc <;> simp [turnPath, turnPathY, h]

/-- Coordinate reconstruction of `turnPath` from `turnPathX` and `turnPathY`. -/
theorem turnPath_eq_planarPoint (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d =
      EuclideanGeometry.planarPoint (turnPathX r θ₀ (p₀ 0) θc d) (turnPathY r θ₀ (p₀ 1) θc d) := by
  ext i
  fin_cases i <;> simp

/-- Simplification of `turnPathX` on the circular-turn branch `d ≤ r * θc`. -/
theorem turnPathX_of_le {r θ₀ x₀ θc d : ℝ} (h : d ≤ r * θc) :
    turnPathX r θ₀ x₀ θc d = x₀ + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀ := by
  rw [turnPathX]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Simplification of `turnPathX` on the straight-tangent branch `r * θc < d`. -/
theorem turnPathX_of_gt {r θ₀ x₀ θc d : ℝ} (h : r * θc < d) :
    turnPathX r θ₀ x₀ θc d =
      x₀ + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀ := by
  rw [turnPathX]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))

/-- Simplification of `turnPathY` on the circular-turn branch `d ≤ r * θc`. -/
theorem turnPathY_of_le {r θ₀ y₀ θc d : ℝ} (h : d ≤ r * θc) :
    turnPathY r θ₀ y₀ θc d = y₀ - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀ := by
  rw [turnPathY]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Simplification of `turnPathY` on the straight-tangent branch `r * θc < d`. -/
theorem turnPathY_of_gt {r θ₀ y₀ θc d : ℝ} (h : r * θc < d) :
    turnPathY r θ₀ y₀ θc d =
      y₀ + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀ := by
  rw [turnPathY]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))

/-- Simplification of `turnPath` on the circular-turn branch `d ≤ r * θc`. -/
theorem turnPath_of_le {r θ₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {θc d : ℝ} (h : d ≤ r * θc) :
    turnPath r θ₀ p₀ θc d =
      EuclideanGeometry.planarPoint
        (p₀ 0 + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀)
        (p₀ 1 - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀) := by
  rw [turnPath_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Simplification of `turnPath` on the straight-tangent branch `r * θc < d`. -/
theorem turnPath_of_gt {r θ₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {θc d : ℝ} (h : r * θc < d) :
    turnPath r θ₀ p₀ θc d =
      EuclideanGeometry.planarPoint
        (p₀ 0 + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀)
        (p₀ 1 + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀) := by
  rw [turnPath_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))

/-- Time-parameterized turn-to-bearing trajectory
`J(t) = turnPath r θ₀ p₀ θc (distanceTraveled s t)`. -/
noncomputable def turnTraj (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ)
    (s : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  turnPath r θ₀ p₀ θc (distanceTraveled s t)

/-- Definitional unfolding of `turnTraj`. -/
theorem turnTraj_def (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    turnTraj r θ₀ p₀ θc s t = turnPath r θ₀ p₀ θc (distanceTraveled s t) :=
  rfl

/-- First coordinate of `turnTraj` equals `turnPathX` evaluated at `distanceTraveled s t`. -/
@[simp, grind =]
theorem turnTraj_apply_zero (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    turnTraj r θ₀ p₀ θc s t 0 = turnPathX r θ₀ (p₀ 0) θc (distanceTraveled s t) :=
  turnPath_apply_zero _ _ _ _ _

/-- Second coordinate of `turnTraj` equals `turnPathY` evaluated at `distanceTraveled s t`. -/
@[simp, grind =]
theorem turnTraj_apply_one (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    turnTraj r θ₀ p₀ θc s t 1 = turnPathY r θ₀ (p₀ 1) θc (distanceTraveled s t) :=
  turnPath_apply_one _ _ _ _ _

/-- At distance `d = 0`, `turnPath` evaluates to the starting point `p₀` whenever `0 ≤ r * θc`. -/
theorem turnPath_zero_dist {r θ₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {θc : ℝ}
    (hrθ : 0 ≤ r * θc) : turnPath r θ₀ p₀ θc 0 = p₀ := by
  rw [turnPath_of_le hrθ]
  ext i
  fin_cases i <;> simp

/-- At time `t = 0`, `turnTraj` evaluates to the starting point `p₀` whenever `0 ≤ r * θc`. -/
theorem turnTraj_zero {r θ₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {θc : ℝ} (s : ℝ → ℝ)
    (hrθ : 0 ≤ r * θc) : turnTraj r θ₀ p₀ θc s 0 = p₀ := by
  rw [turnTraj_def, distanceTraveled_zero, turnPath_zero_dist hrθ]

/-- When `θc = 0`, `turnPath` reduces to straight motion along `EuclideanGeometry.unitDir θ₀` for
all `0 ≤ d`. -/
theorem turnPath_theta_zero {r θ₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d) :
    turnPath r θ₀ p₀ 0 d = p₀ + d • EuclideanGeometry.unitDir θ₀ := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · rw [turnPath_zero_dist (by simp), zero_smul, add_zero]
  · rw [turnPath_of_gt (by simpa using hpos)]
    ext i
    fin_cases i <;> simp [add_comm]

/-- Arc-length-parameterized path segment predicate `\pathsegment(D, f, p₀, p₁)` asserting
`0 ≤ D`, continuity of `f`, differentiability on `[0, D]`, unit-speed arc-length parameterization
`∫₀ᵈ ‖deriv f α‖ dα = d` for all `d ∈ [0, D]`, and endpoint conditions `f 0 = p₀` and
`f D = p₁`. -/
def PathSegment (D : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ D ∧ Continuous f ∧ (∀ d ∈ Set.Icc 0 D, DifferentiableAt ℝ f d) ∧
    (∀ d ∈ Set.Icc 0 D,
      IntervalIntegrable (fun α ↦ ‖deriv f α‖) MeasureTheory.volume 0 d ∧
        ∫ α in (0 : ℝ)..d, ‖deriv f α‖ = d) ∧
    f 0 = p₀ ∧ f D = p₁

/-- Definitional unfolding of `PathSegment`. -/
theorem pathSegment_def (D : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) :
    PathSegment D f p₀ p₁ ↔
      0 ≤ D ∧ Continuous f ∧ (∀ d ∈ Set.Icc 0 D, DifferentiableAt ℝ f d) ∧
        (∀ d ∈ Set.Icc 0 D,
          IntervalIntegrable (fun α ↦ ‖deriv f α‖) MeasureTheory.volume 0 d ∧
            ∫ α in (0 : ℝ)..d, ‖deriv f α‖ = d) ∧
        f 0 = p₀ ∧ f D = p₁ :=
  Iff.rfl

/-- Predicate `\straight` indicating that distance `d` reaches or passes the tangent exit point
`r * θc` (the straight-line phase `r * θc ≤ d`). -/
def StraightPhase (r θc d : ℝ) : Prop :=
  r * θc ≤ d

/-- Definitional unfolding of `StraightPhase`. -/
theorem straightPhase_def (r θc d : ℝ) : StraightPhase r θc d ↔ r * θc ≤ d :=
  Iff.rfl

/-- Predicate `\turning` indicating that distance `d` lies along the initial circular turning arc
`0 ≤ d ≤ r * θc`. -/
def TurningPhase (r θc d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ r * θc

/-- Definitional unfolding of `TurningPhase`. -/
theorem turningPhase_def (r θc d : ℝ) : TurningPhase r θc d ↔ 0 ≤ d ∧ d ≤ r * θc :=
  Iff.rfl

/-- Well-formedness condition `rtp` (`0 < r * θc < 2 * π * |r|`) ensuring nonzero matching signs
of turn radius `r` and bearing offset `θc` with turn angle strictly less than a full circle. -/
def ValidTurnParam (r θc : ℝ) : Prop :=
  0 < r * θc ∧ r * θc < 2 * Real.pi * |r|

/-- Definitional unfolding of `ValidTurnParam`. -/
theorem validTurnParam_def (r θc : ℝ) :
    ValidTurnParam r θc ↔ 0 < r * θc ∧ r * θc < 2 * Real.pi * |r| :=
  Iff.rfl

/-- Characterization of `ValidTurnParam`: `r ≠ 0`, and either `(0 < r ∧ 0 < θc ∧ θc < 2 * π)`
(valid left turn) or `(r < 0 ∧ -2 * π < θc ∧ θc < 0)` (valid right turn). -/
theorem validTurnParam_iff (r θc : ℝ) :
    ValidTurnParam r θc ↔
      r ≠ 0 ∧ ((0 < r ∧ 0 < θc ∧ θc < 2 * Real.pi) ∨
        (r < 0 ∧ -2 * Real.pi < θc ∧ θc < 0)) := by
  constructor
  · rintro ⟨hpos, hlt⟩
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hpos
    refine ⟨hr, ?_⟩
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · refine Or.inr ⟨hr_neg, ?_, neg_of_mul_pos_right hpos hr_neg.le⟩
      rw [abs_of_neg hr_neg] at hlt
      nlinarith
    · refine Or.inl ⟨hr_pos, pos_of_mul_pos_right hpos hr_pos.le, ?_⟩
      rw [abs_of_pos hr_pos] at hlt
      nlinarith
  · rintro ⟨_, ⟨hr, hθ0, hθ2⟩ | ⟨hr, hθ2, hθ0⟩⟩
    · refine ⟨mul_pos hr hθ0, ?_⟩
      rw [abs_of_pos hr]
      nlinarith
    · refine ⟨mul_pos_of_neg_of_neg hr hθ0, ?_⟩
      rw [abs_of_neg hr]
      nlinarith

/-- Nonzero radius extracted from `ValidTurnParam`. -/
theorem ValidTurnParam.r_ne_zero {r θc : ℝ} (h : ValidTurnParam r θc) : r ≠ 0 :=
  ((validTurnParam_iff r θc).mp h).1

/-- Nonnegative product `0 ≤ r * θc` extracted from `ValidTurnParam`. -/
theorem ValidTurnParam.mul_nonneg {r θc : ℝ} (h : ValidTurnParam r θc) : 0 ≤ r * θc :=
  h.1.le

/-- Any parameter pair `(r, θc)` admissible under strict left-turn bounds satisfies
`ValidTurnParam r θc`. -/
theorem TurnBounds.IsLeftTurn.validTurnParam {b : TurnBounds} (hb : b.IsLeftTurn) {r θc : ℝ}
    (hr : r ∈ Set.Icc b.rα b.rβ) (hθ : θc ∈ Set.Icc b.θα b.θβ) :
    ValidTurnParam r θc :=
  (validTurnParam_iff r θc).mpr ⟨(hb.1.trans_le hr.1).ne',
    Or.inl ⟨hb.1.trans_le hr.1, hb.2.2.1.trans_le hθ.1, hθ.2.trans_lt hb.2.2.2.2.1⟩⟩

/-- Any parameter pair `(r, θc)` admissible under strict right-turn bounds satisfies
`ValidTurnParam r θc`. -/
theorem TurnBounds.IsRightTurn.validTurnParam {b : TurnBounds} (hb : b.IsRightTurn) {r θc : ℝ}
    (hr : r ∈ Set.Icc b.rα b.rβ) (hθ : θc ∈ Set.Icc b.θα b.θβ) :
    ValidTurnParam r θc :=
  (validTurnParam_iff r θc).mpr ⟨(hr.2.trans_lt hb.2.1).ne,
    Or.inr ⟨hr.2.trans_lt hb.2.1, hb.2.2.1.trans_le hθ.1, hθ.2.trans_lt hb.2.2.2.2.1⟩⟩

/-- Under `IsLeftTurnNonneg`, every admissible `(r, θc)` satisfies `r ≠ 0` and `0 ≤ r * θc`. -/
theorem TurnBounds.IsLeftTurnNonneg.nonneg_mul_of_mem {b : TurnBounds} (hb : b.IsLeftTurnNonneg)
    {r θc : ℝ} (hr : r ∈ Set.Icc b.rα b.rβ) (hθ : θc ∈ Set.Icc b.θα b.θβ) :
    r ≠ 0 ∧ 0 ≤ r * θc :=
  ⟨(hb.1.trans_le hr.1).ne', mul_nonneg (hb.1.trans_le hr.1).le (hb.2.2.1.trans hθ.1)⟩

/-- Under `IsEitherTurn` and `chiEither`, every admissible `(r, θc)` satisfies `r ≠ 0` and
`0 ≤ r * θc`. -/
theorem TurnBounds.IsEitherTurn.nonneg_mul_of_chiEither {b : TurnBounds} (hb : b.IsEitherTurn)
    {r θc : ℝ} {s : ℝ → ℝ} (hchi : b.chiEither r θc s) : r ≠ 0 ∧ 0 ≤ r * θc := by
  rcases hchi.1 with ⟨hθ, hr⟩ | ⟨hθ, hr⟩
  · have hrpos : 0 < r := hb.2.1.trans_le hr
    exact ⟨hrpos.ne', mul_nonneg hrpos.le hθ.1⟩
  · have hrneg : r < 0 := hr.trans_lt hb.1
    exact ⟨hrneg.ne, mul_nonneg_of_nonpos_of_nonpos hrneg.le hθ.2⟩

private noncomputable def turnArc (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint
    (p₀ 0 + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀)
    (p₀ 1 - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀)

private noncomputable def turnRay (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint
    (p₀ 0 + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀)
    (p₀ 1 + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀)

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) :
    EuclideanGeometry.planarPoint x y =
      x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_planarPoint {f g : ℝ → ℝ} {f' g' d : ℝ}
    (hf : HasDerivAt f f' d) (hg : HasDerivAt g g' d) :
    HasDerivAt (fun x ↦ EuclideanGeometry.planarPoint (f x) (g x))
      (EuclideanGeometry.planarPoint f' g') d := by
  convert (hf.smul_const (EuclideanGeometry.planarPoint 1 0)).add
    (hg.smul_const (EuclideanGeometry.planarPoint 0 1)) using 1
  · funext x
    ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

private lemma continuous_turnArc (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (turnArc r θ₀ p₀) := by
  have hfun : turnArc r θ₀ p₀ = fun d ↦
      (p₀ 0 + r * Real.sin (d / r + θ₀) - r * Real.sin θ₀) •
        EuclideanGeometry.planarPoint 1 0 +
      (p₀ 1 - r * Real.cos (d / r + θ₀) + r * Real.cos θ₀) •
        EuclideanGeometry.planarPoint 0 1 :=
    funext fun d ↦ planarPoint_eq_smul_add_smul _ _
  rw [hfun]
  have hang : Continuous (fun d ↦ d / r + θ₀) := (continuous_id.div_const r).add continuous_const
  exact ((continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hang))).sub
      continuous_const).smul continuous_const |>.add
    (((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp hang))).add
      continuous_const).smul continuous_const)

private lemma continuous_turnRay (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ) :
    Continuous (turnRay r θ₀ p₀ θc) := by
  have hfun : turnRay r θ₀ p₀ θc = fun d ↦
      (p₀ 0 + (d - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) - r * Real.sin θ₀) •
        EuclideanGeometry.planarPoint 1 0 +
      (p₀ 1 + (d - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) + r * Real.cos θ₀) •
        EuclideanGeometry.planarPoint 0 1 :=
    funext fun d ↦ planarPoint_eq_smul_add_smul _ _
  rw [hfun]
  have hdiff : Continuous (fun d ↦ d - r * θc) := continuous_id.sub continuous_const
  exact (((continuous_const.add (hdiff.mul continuous_const)).add continuous_const).sub
      continuous_const).smul continuous_const |>.add
    ((((continuous_const.add (hdiff.mul continuous_const)).sub continuous_const).add
      continuous_const).smul continuous_const)

private lemma turnArc_at_switch (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ) :
    turnArc r θ₀ p₀ (r * θc) = turnRay r θ₀ p₀ θc (r * θc) := by
  by_cases hr : r = 0
  · subst hr
    simp [turnArc, turnRay]
  · simp [turnArc, turnRay, mul_div_cancel_left₀ θc hr]

/-- Continuity of `d ↦ turnPath r θ₀ p₀ θc d` on all of `ℝ` (even when `r = 0`). -/
theorem continuous_turnPath (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ) :
    Continuous (turnPath r θ₀ p₀ θc) := by
  have hfun : turnPath r θ₀ p₀ θc =
      fun d ↦ if d ≤ r * θc then turnArc r θ₀ p₀ d else turnRay r θ₀ p₀ θc d :=
    funext fun d ↦ rfl
  rw [hfun]
  exact Continuous.if_le (continuous_turnArc r θ₀ p₀) (continuous_turnRay r θ₀ p₀ θc)
    continuous_id continuous_const fun d hd ↦ by
      change d = r * θc at hd
      rw [hd, turnArc_at_switch]

private lemma hasDerivAt_turnArc {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (d : ℝ) :
    HasDerivAt (turnArc r θ₀ p₀) (EuclideanGeometry.unitDir (d / r + θ₀)) d := by
  have hlin : HasDerivAt (fun x ↦ x / r + θ₀) (1 / r) d := by
    simpa using ((hasDerivAt_id d).div_const r).add_const θ₀
  have hsin := hlin.sin
  have hcos := hlin.cos
  have hx : HasDerivAt (fun x ↦ p₀ 0 + r * Real.sin (x / r + θ₀) - r * Real.sin θ₀)
      (Real.cos (d / r + θ₀)) d := by
    have h1 := ((hsin.const_mul r).const_add (p₀ 0)).sub_const (r * Real.sin θ₀)
    convert h1 using 1
    field_simp [hr]
  have hy : HasDerivAt (fun x ↦ p₀ 1 - r * Real.cos (x / r + θ₀) + r * Real.cos θ₀)
      (Real.sin (d / r + θ₀)) d := by
    have h1 := ((hcos.const_mul r).const_sub (p₀ 1)).add_const (r * Real.cos θ₀)
    convert h1 using 1
    field_simp [hr]
  unfold turnArc
  rw [EuclideanGeometry.unitDir_def]
  exact hasDerivAt_planarPoint hx hy

private lemma hasDerivAt_turnRay (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    HasDerivAt (turnRay r θ₀ p₀ θc) (EuclideanGeometry.unitDir (θc + θ₀)) d := by
  have hlin : HasDerivAt (fun x ↦ x - r * θc) 1 d := (hasDerivAt_id d).sub_const (r * θc)
  have hx : HasDerivAt
      (fun x ↦ p₀ 0 + (x - r * θc) * Real.cos (θc + θ₀) + r * Real.sin (θc + θ₀) -
        r * Real.sin θ₀)
      (Real.cos (θc + θ₀)) d := by
    have h1 := (((hlin.mul_const (Real.cos (θc + θ₀))).const_add (p₀ 0)).add_const
      (r * Real.sin (θc + θ₀))).sub_const (r * Real.sin θ₀)
    simpa using h1
  have hy : HasDerivAt
      (fun x ↦ p₀ 1 + (x - r * θc) * Real.sin (θc + θ₀) - r * Real.cos (θc + θ₀) +
        r * Real.cos θ₀)
      (Real.sin (θc + θ₀)) d := by
    have h1 := (((hlin.mul_const (Real.sin (θc + θ₀))).const_add (p₀ 1)).sub_const
      (r * Real.cos (θc + θ₀))).add_const (r * Real.cos θ₀)
    simpa using h1
  unfold turnRay
  rw [EuclideanGeometry.unitDir_def]
  exact hasDerivAt_planarPoint hx hy

/-- Global differentiability and exact unit-tangent derivative of `turnPath` on `ℝ` whenever
`r ≠ 0`, including across the join point `d = r * θc`. -/
theorem hasDerivAt_turnPath {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc d : ℝ) :
    HasDerivAt (turnPath r θ₀ p₀ θc)
      (if d ≤ r * θc then EuclideanGeometry.unitDir (d / r + θ₀)
       else EuclideanGeometry.unitDir (θc + θ₀)) d := by
  rcases lt_trichotomy d (r * θc) with hlt | rfl | hgt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt.le)]
    refine (hasDerivAt_turnArc hr θ₀ p₀ d).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    exact turnPath_of_le (le_of_lt hu)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl), mul_div_cancel_left₀ θc hr]
    have hleft : HasDerivWithinAt (turnPath r θ₀ p₀ θc)
        (EuclideanGeometry.unitDir (θc + θ₀)) (Set.Iic (r * θc)) (r * θc) := by
      have h1 := (hasDerivAt_turnArc hr θ₀ p₀ (r * θc)).hasDerivWithinAt
        (s := Set.Iic (r * θc))
      rw [mul_div_cancel_left₀ θc hr] at h1
      exact h1.congr (fun u hu ↦ turnPath_of_le hu) (turnPath_of_le le_rfl)
    have hright : HasDerivWithinAt (turnPath r θ₀ p₀ θc)
        (EuclideanGeometry.unitDir (θc + θ₀)) (Set.Ici (r * θc)) (r * θc) := by
      have h1 := (hasDerivAt_turnRay r θ₀ p₀ θc (r * θc)).hasDerivWithinAt
        (s := Set.Ici (r * θc))
      refine h1.congr (fun u hu ↦ ?_) ?_
      · rcases eq_or_lt_of_le hu with rfl | hu_gt
        · rw [turnPath_of_le le_rfl]
          exact turnArc_at_switch r θ₀ p₀ θc
        · exact turnPath_of_gt hu_gt
      · rw [turnPath_of_le le_rfl]
        exact turnArc_at_switch r θ₀ p₀ θc
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := r * θc)]
    exact hleft.union hright
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hgt))]
    refine (hasDerivAt_turnRay r θ₀ p₀ θc d).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu
    exact turnPath_of_gt hu

/-- Differentiability of `turnPath r θ₀ p₀ θc` at every `d : ℝ` when `r ≠ 0`. -/
theorem differentiableAt_turnPath {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc d : ℝ) : DifferentiableAt ℝ (turnPath r θ₀ p₀ θc) d :=
  (hasDerivAt_turnPath hr θ₀ p₀ θc d).differentiableAt

/-- Global differentiability of `turnPath r θ₀ p₀ θc` on `ℝ` when `r ≠ 0`. -/
theorem differentiable_turnPath {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc : ℝ) : Differentiable ℝ (turnPath r θ₀ p₀ θc) :=
  differentiableAt_turnPath hr θ₀ p₀ θc

/-- Exact derivative formula for `turnPath` at every `d : ℝ` when `r ≠ 0`. -/
theorem deriv_turnPath_eq {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc d : ℝ) :
    deriv (turnPath r θ₀ p₀ θc) d =
      if d ≤ r * θc then EuclideanGeometry.unitDir (d / r + θ₀)
      else EuclideanGeometry.unitDir (θc + θ₀) :=
  (hasDerivAt_turnPath hr θ₀ p₀ θc d).deriv

/-- `turnPath` is unit-speed parameterized everywhere on `ℝ` when `r ≠ 0`:
`‖deriv (turnPath r θ₀ p₀ θc) d‖ = 1`. -/
@[simp]
theorem norm_deriv_turnPath_eq_one {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc d : ℝ) :
    ‖deriv (turnPath r θ₀ p₀ θc) d‖ = 1 := by
  rw [deriv_turnPath_eq hr θ₀ p₀ θc d]
  split_ifs <;> simp

/-- Chain-rule derivative of the time-parameterized trajectory `turnTraj r θ₀ p₀ θc s` when
`r ≠ 0` and speed `s` is continuous. -/
theorem hasDerivAt_turnTraj {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc : ℝ) {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    HasDerivAt (turnTraj r θ₀ p₀ θc s)
      (s t •
        (if distanceTraveled s t ≤ r * θc then
          EuclideanGeometry.unitDir (distanceTraveled s t / r + θ₀)
         else EuclideanGeometry.unitDir (θc + θ₀))) t :=
  (hasDerivAt_turnPath hr θ₀ p₀ θc (distanceTraveled s t)).scomp t
    (hasDerivAt_distanceTraveled hs t)

/-- Instantaneous speed norm of `turnTraj r θ₀ p₀ θc s` equals `|s t|` when `r ≠ 0` and `s` is
continuous. -/
theorem norm_deriv_turnTraj_eq {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (θc : ℝ) {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    ‖deriv (turnTraj r θ₀ p₀ θc s) t‖ = |s t| := by
  rw [(hasDerivAt_turnTraj hr θ₀ p₀ θc hs t).deriv, norm_smul, Real.norm_eq_abs]
  split_ifs <;> simp

/-- Any `turnPath` with `r ≠ 0`, `0 ≤ r * θc`, `0 ≤ D`, and endpoint `p₁` satisfies `PathSegment`.
Here `0 ≤ r * θc` ensures the initial-position condition `turnPath r θ₀ p₀ θc 0 = p₀`. -/
theorem pathSegment_turnPath {r θc : ℝ} (hr : r ≠ 0) (hrθ : 0 ≤ r * θc) (θ₀ : ℝ)
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (D : ℝ) (hD : 0 ≤ D)
    (hp₁ : turnPath r θ₀ p₀ θc D = p₁) :
    PathSegment D (turnPath r θ₀ p₀ θc) p₀ p₁ := by
  refine ⟨hD, continuous_turnPath r θ₀ p₀ θc,
    fun d _ ↦ differentiableAt_turnPath hr θ₀ p₀ θc d, fun d _ ↦ ?_,
    turnPath_zero_dist hrθ, hp₁⟩
  have hnorm : (fun α ↦ ‖deriv (turnPath r θ₀ p₀ θc) α‖) = fun _ ↦ (1 : ℝ) :=
    funext fun α ↦ norm_deriv_turnPath_eq_one hr θ₀ p₀ θc α
  rw [hnorm]
  exact ⟨continuous_const.intervalIntegrable 0 d, by simp⟩

/-- Corollary of `pathSegment_turnPath` directly consuming `ValidTurnParam r θc`. -/
theorem pathSegment_turnPath_of_validTurnParam {r θc : ℝ} (hv : ValidTurnParam r θc)
    (θ₀ : ℝ) (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (D : ℝ) (hD : 0 ≤ D)
    (hp₁ : turnPath r θ₀ p₀ θc D = p₁) :
    PathSegment D (turnPath r θ₀ p₀ θc) p₀ p₁ :=
  pathSegment_turnPath hv.r_ne_zero hv.mul_nonneg θ₀ p₀ p₁ D hD hp₁

end TurnPath

/-! ### Canonical Frame Reduction, Right-Turn Reflection, and Point Characterization -/

section FrameAndSymmetry

/-- Rigid transformation mapping a world point `p₁` into the local vehicle frame with origin `p₀`
and initial heading `θ₀`: `planarRot (-θ₀) (p₁ - p₀)`. -/
noncomputable def toLocalCoords (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarRot (-θ₀) (p₁ - p₀)

/-- Definitional unfolding of `toLocalCoords`. -/
theorem toLocalCoords_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) :
    toLocalCoords p₀ θ₀ p₁ = EuclideanGeometry.planarRot (-θ₀) (p₁ - p₀) :=
  rfl

/-- Canonical frame reduction for the local $x$-coordinate:
`x = (x₁ - x₀) cos θ₀ + (y₁ - y₀) sin θ₀`. -/
@[simp, grind =]
theorem toLocalCoords_apply_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) :
    toLocalCoords p₀ θ₀ p₁ 0 =
      (p₁ 0 - p₀ 0) * Real.cos θ₀ + (p₁ 1 - p₀ 1) * Real.sin θ₀ := by
  simp only [toLocalCoords_def, EuclideanGeometry.planarRot_apply_zero, Real.cos_neg,
    Real.sin_neg, PiLp.sub_apply]
  ring

/-- Canonical frame reduction for the local $y$-coordinate:
`y = -(x₁ - x₀) sin θ₀ + (y₁ - y₀) cos θ₀`. -/
@[simp, grind =]
theorem toLocalCoords_apply_one (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) :
    toLocalCoords p₀ θ₀ p₁ 1 =
      -(p₁ 0 - p₀ 0) * Real.sin θ₀ + (p₁ 1 - p₀ 1) * Real.cos θ₀ := by
  simp only [toLocalCoords_def, EuclideanGeometry.planarRot_apply_one, Real.cos_neg,
    Real.sin_neg, PiLp.sub_apply]
  ring

/-- The origin `p₀` maps to `0` in local coordinates. -/
@[simp]
theorem toLocalCoords_self (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    toLocalCoords p₀ θ₀ p₀ = 0 := by
  simp [toLocalCoords_def]

/-- Left-inverse property of `toLocalCoords` for `p₀ + planarRot θ₀ q`. -/
@[simp]
theorem toLocalCoords_add_planarRot (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    toLocalCoords p₀ θ₀ (p₀ + EuclideanGeometry.planarRot θ₀ q) = q := by
  rw [toLocalCoords_def, add_sub_cancel_left, ← EuclideanGeometry.planarRot_symm,
    LinearIsometryEquiv.symm_apply_apply]

/-- Right-inverse property recovering world coordinates from `toLocalCoords`. -/
@[simp]
theorem add_planarRot_toLocalCoords (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) :
    p₀ + EuclideanGeometry.planarRot θ₀ (toLocalCoords p₀ θ₀ p₁) = p₁ := by
  rw [toLocalCoords_def, ← EuclideanGeometry.planarRot_symm,
    LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

/-- Euclidean norm of `toLocalCoords p₀ θ₀ p₁` equals `dist p₁ p₀`. -/
@[simp]
theorem norm_toLocalCoords (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (p₁ : EuclideanSpace ℝ (Fin 2)) :
    ‖toLocalCoords p₀ θ₀ p₁‖ = dist p₁ p₀ := by
  rw [toLocalCoords_def, LinearIsometryEquiv.norm_map, dist_eq_norm]

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Rigid-motion factorization of `turnPath`: any turn-to-bearing path equals the `p₀`-translate
and `θ₀`-rotation of the canonical path starting at `(0, 0)` with initial heading `0`. -/
theorem turnPath_eq_add_planarRot (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d = p₀ + EuclideanGeometry.planarRot θ₀ (turnPath r 0 0 θc d) := by
  by_cases h : d ≤ r * θc
  · rw [turnPath_of_le h, turnPath_of_le h]
    apply planar_ext
    · simp [Real.sin_add]
      ring
    · simp [Real.cos_add]
      ring
  · have hgt : r * θc < d := lt_of_not_ge h
    rw [turnPath_of_gt hgt, turnPath_of_gt hgt]
    apply planar_ext
    · simp [Real.cos_add, Real.sin_add]
      ring
    · simp [Real.cos_add, Real.sin_add]
      ring

/-- Rigid-motion factorization of the time-parameterized trajectory `turnTraj`. -/
theorem turnTraj_eq_add_planarRot (r θ₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (θc : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    turnTraj r θ₀ p₀ θc s t = p₀ + EuclideanGeometry.planarRot θ₀ (turnTraj r 0 0 θc s t) :=
  turnPath_eq_add_planarRot r θ₀ p₀ θc (distanceTraveled s t)

/-- Canonical frame equivalence: `turnPath r θ₀ p₀ θc d = p₁` holds in world coordinates if and
only if `turnPath r 0 0 θc d = toLocalCoords p₀ θ₀ p₁` in local coordinates. -/
theorem turnPath_eq_iff_toLocalCoords (r θ₀ : ℝ) (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (θc d : ℝ) :
    turnPath r θ₀ p₀ θc d = p₁ ↔ turnPath r 0 0 θc d = toLocalCoords p₀ θ₀ p₁ := by
  rw [turnPath_eq_add_planarRot]
  constructor
  · intro h
    calc
      turnPath r 0 0 θc d = toLocalCoords p₀ θ₀ (p₀ + EuclideanGeometry.planarRot θ₀
          (turnPath r 0 0 θc d)) := (toLocalCoords_add_planarRot p₀ θ₀ _).symm
      _ = toLocalCoords p₀ θ₀ p₁ := by rw [h]
  · intro h
    rw [h, add_planarRot_toLocalCoords]

/-- Reflection across the horizontal $x$-axis `(x, y) ↦ (x, -y)`. -/
def reflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint (p 0) (-p 1)

/-- Definitional unfolding of `reflectY`. -/
theorem reflectY_def (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY p = EuclideanGeometry.planarPoint (p 0) (-p 1) :=
  rfl

/-- First coordinate of `reflectY p` is `p 0`. -/
@[simp, grind =]
theorem reflectY_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 0 = p 0 :=
  EuclideanGeometry.planarPoint_apply_zero _ _

/-- Second coordinate of `reflectY p` is `-p 1`. -/
@[simp, grind =]
theorem reflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 1 = -p 1 :=
  EuclideanGeometry.planarPoint_apply_one _ _

/-- `reflectY` is an involution. -/
@[simp]
theorem reflectY_reflectY (p : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY p) = p := by
  ext i
  fin_cases i <;> simp

/-- `reflectY` fixes the origin. -/
@[simp]
theorem reflectY_zero : reflectY 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Injectivity of `reflectY`. -/
@[simp]
theorem reflectY_inj {p q : EuclideanSpace ℝ (Fin 2)} : reflectY p = reflectY q ↔ p = q := by
  constructor
  · intro h
    calc
      p = reflectY (reflectY p) := (reflectY_reflectY p).symm
      _ = reflectY (reflectY q) := by rw [h]
      _ = q := reflectY_reflectY q
  · rintro rfl
    rfl

/-- Reflection of `unitDir θ` across the $x$-axis equals `unitDir (-θ)`. -/
@[simp]
theorem reflectY_unitDir (θ : ℝ) :
    reflectY (EuclideanGeometry.unitDir θ) = EuclideanGeometry.unitDir (-θ) := by
  ext i
  fin_cases i <;> simp

/-- Right-turn $y$-reflection symmetry: negating both `r` and `θc` in canonical frame reflects
`turnPath r 0 0 θc d` across the $x$-axis. -/
theorem turnPath_neg_eq_reflectY (r θc d : ℝ) :
    turnPath (-r) 0 0 (-θc) d = reflectY (turnPath r 0 0 θc d) := by
  by_cases h : d ≤ r * θc
  · have hneg : d ≤ -r * -θc := by linarith
    rw [turnPath_of_le hneg, turnPath_of_le h]
    apply planar_ext
    · simp [div_neg]
    · simp [div_neg]
      ring
  · have hgt : r * θc < d := lt_of_not_ge h
    have hneg : -r * -θc < d := by linarith
    rw [turnPath_of_gt hneg, turnPath_of_gt hgt]
    apply planar_ext
    · simp
    · simp
      ring

/-- Right-turn $y$-reflection symmetry for time-parameterized canonical trajectories `turnTraj`. -/
theorem turnTraj_neg_eq_reflectY (r θc : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    turnTraj (-r) 0 0 (-θc) s t = reflectY (turnTraj r 0 0 θc s t) :=
  turnPath_neg_eq_reflectY r θc (distanceTraveled s t)

/-- Exact closed-form of `turnPath r 0 0 θc d` on the turning phase `TurningPhase r θc d`. -/
theorem turnPath_zero_of_turningPhase {r θc d : ℝ} (h : TurningPhase r θc d) :
    turnPath r 0 0 θc d =
      EuclideanGeometry.planarPoint (r * Real.sin (d / r)) (r * (1 - Real.cos (d / r))) := by
  rw [turnPath_of_le h.2]
  apply planar_ext
  · simp
  · simp
    ring

/-- Exact closed-form of `turnPath r 0 0 θc d` on the straight phase `StraightPhase r θc d`
as the exit point `(r sin θc, r (1 - cos θc))` plus `(d - r θc) • unitDir θc`. -/
theorem turnPath_zero_of_straightPhase {r θc d : ℝ} (h : StraightPhase r θc d) :
    turnPath r 0 0 θc d =
      EuclideanGeometry.planarPoint (r * Real.sin θc) (r * (1 - Real.cos θc)) +
        (d - r * θc) • EuclideanGeometry.unitDir θc := by
  rcases eq_or_lt_of_le h with rfl | hgt
  · by_cases hr : r = 0
    · subst hr
      rw [zero_mul, turnPath_zero_dist (by simp)]
      apply planar_ext <;> simp
    · rw [turnPath_of_le le_rfl]
      apply planar_ext
      · simp [mul_div_cancel_left₀ θc hr]
      · simp [mul_div_cancel_left₀ θc hr]
        ring
  · rw [turnPath_of_gt hgt]
    apply planar_ext
    · simp
      ring
    · simp
      ring

/-- Every turning-phase point of `turnPath r 0 0 θc` lies on the circle of radius `|r|` centered at
`(0, r)`. -/
theorem turnPath_zero_turningPhase_circle {r θc d : ℝ} (h : d ≤ r * θc) :
    turnPath r 0 0 θc d 0 ^ 2 + (turnPath r 0 0 θc d 1 - r) ^ 2 = r ^ 2 := by
  rw [turnPath_of_le h]
  simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    PiLp.zero_apply, zero_add, add_zero, Real.sin_zero, mul_zero, sub_zero, zero_sub,
    Real.cos_zero, mul_one]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (d / r)

/-- Exact straight-segment distance along the tangent ray from the turn exit point
`(r sin θc, r (1 - cos θc))` in `StraightPhase r θc d`. -/
theorem turnPath_zero_straightPhase_norm {r θc d : ℝ} (h : StraightPhase r θc d) :
    ‖turnPath r 0 0 θc d -
        EuclideanGeometry.planarPoint (r * Real.sin θc) (r * (1 - Real.cos θc))‖ =
      d - r * θc := by
  rw [turnPath_zero_of_straightPhase h, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h), EuclideanGeometry.norm_unitDir, mul_one]

/-- Exact algebraic characterization of `turnPath r 0 0 θc d = planarPoint x y` for `0 ≤ d`,
splitting into the circular turning arc (`TurningPhase`) and the straight tangent ray
(`StraightPhase`). -/
theorem turnPath_zero_eq_point {r θc d x y : ℝ} (hd : 0 ≤ d) :
    turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y ↔
      (TurningPhase r θc d ∧
        x = r * Real.sin (d / r) ∧ y = r * (1 - Real.cos (d / r))) ∨
      (StraightPhase r θc d ∧
        x = r * Real.sin θc + (d - r * θc) * Real.cos θc ∧
        y = r * (1 - Real.cos θc) + (d - r * θc) * Real.sin θc) := by
  constructor
  · intro h
    by_cases hle : d ≤ r * θc
    · refine Or.inl ⟨⟨hd, hle⟩, ?_⟩
      rw [turnPath_zero_of_turningPhase ⟨hd, hle⟩, EuclideanGeometry.planarPoint_inj] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · have hgt : r * θc < d := lt_of_not_ge hle
      refine Or.inr ⟨hgt.le, ?_⟩
      rw [turnPath_zero_of_straightPhase hgt.le] at h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
        EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
  · rintro (⟨hturn, rfl, rfl⟩ | ⟨hstr, rfl, rfl⟩)
    · exact turnPath_zero_of_turningPhase hturn
    · rw [turnPath_zero_of_straightPhase hstr]
      apply planar_ext <;> simp

end FrameAndSymmetry

end Papers.arxiv_2205_04833
