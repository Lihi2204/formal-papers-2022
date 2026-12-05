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

public import Papers.arxiv_2205_04833.ConflictLoci
public import Papers.arxiv_2205_04833.EnvelopePartition

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Linear Wavefront Collision-Timing Program on Region D

Formalization under standard Lean axioms of the purely linear wavefront collision-timing linear
program on Region D (`regionD own ∩ regionD intr`), establishing world-frame front and back
linear wavefront distance functions, exact arrival-time and position-wave equivalences on
fixed-bearing domains, `Matrix.matrixPolyhedron` representation in `ℝ³`, polyhedral convexity and
Farkas infeasibility duality, exact collision-timing minimization and maximization equivalences,
and a concrete two-vehicle positive-area witness for Kouskoulas et al. (`arXiv:2205.04833v1`).

## Main declarations

* `linearFrontCoeffX`, `linearFrontCoeffY`, `linearBackCoeffX`, `linearBackCoeffY`,
  `linearFrontDist`, `linearBackDist`, `linearFrontDist_eq_localWavefront`,
  `linearBackDist_eq_localWavefront`, `linearFrontDist_of_thetaZero`,
  `linearBackDist_of_thetaZero`, `linearFrontDist_of_origin`, `linearBackDist_of_origin`:
  world-frame linear wavefront coefficients, affine distance functions, and frame specializations.
* `earliestArrival_eq_linearFrontDist_div`, `latestArrival_eq_linearBackDist_div`,
  `mem_positionWave_iff_linear_of_mem_regionD`: exact arrival-time and position-wave identities on
  `minLinDom`, `maxLinDom`, and `regionD`.
* `linearWaveFeasibleSet`, `linearWaveMatrix`, `linearWaveRhs`,
  `mem_matrixPolyhedron_linearWave_iff`, `convex_linearWaveFeasibleSet`,
  `isClosed_linearWaveFeasibleSet`, `isConvexPolyhedron_linearWavePolyhedron`,
  `linearWaveFeasibleSet_nonempty_iff_not_exists_dual`: joint linear program feasible set, `ℝ³`
  matrix polyhedron encoding, convexity, closedness, and Farkas duality.
* `pos_time_of_mem_linearWaveFeasibleSet`, `mem_linearWaveFeasibleSet_iff_collisionAtTime`,
  `snd_image_linearWaveFeasibleSet_eq`, `linearWaveFeasibleSet_eq_empty_iff`,
  `isGLB_linearWave_earliestTime`, `isCompact_linearWaveFeasibleSet`,
  `exists_isLeast_linearWave_earliestTime_of_isCompact`, `isLUB_linearWave_latestTime`,
  `exists_isGreatest_linearWave_latestTime_of_isCompact`,
  `regionLatestTime_eq_top_of_not_bddAbove_linearWave`, `linearWaveProgram_nonempty_witness`:
  exact Region-D collision-timing equivalence, LP optimality, and intended-domain witness.

## Source correspondence

* `happrox-approx.tex` (`arXiv:2205.04833v1`):
  - Subsection "The case with purely linear wavefronts" (`ss:linearwaves`, lines 291--360,
    `eq:firstlincons`--`eq:lastlincons`, `eq:linoptmin`).

## Formalization Notes

None.
-/

public section

open Set
open scoped Real ENNReal EuclideanGeometry Matrix

namespace Papers.arxiv_2205_04833

/-! ### World-Frame Linear Wavefront Coefficients and Distance Functions -/

/-- World-frame horizontal coefficient of the fixed-bearing (`θα`) front linear wavefront. -/
noncomputable def linearFrontCoeffX (b : TurnBounds) : ℝ :=
  linearWaveCoeffX b.θα * Real.cos b.θ₀ - linearWaveCoeffY b.θα * Real.sin b.θ₀
/-- Definitional unfolding of `linearFrontCoeffX`. -/
theorem linearFrontCoeffX_def (b : TurnBounds) : linearFrontCoeffX b =
    linearWaveCoeffX b.θα * Real.cos b.θ₀ - linearWaveCoeffY b.θα * Real.sin b.θ₀ := by rfl

/-- World-frame vertical coefficient of the fixed-bearing (`θα`) front linear wavefront. -/
noncomputable def linearFrontCoeffY (b : TurnBounds) : ℝ :=
  linearWaveCoeffX b.θα * Real.sin b.θ₀ + linearWaveCoeffY b.θα * Real.cos b.θ₀
/-- Definitional unfolding of `linearFrontCoeffY`. -/
theorem linearFrontCoeffY_def (b : TurnBounds) : linearFrontCoeffY b =
    linearWaveCoeffX b.θα * Real.sin b.θ₀ + linearWaveCoeffY b.θα * Real.cos b.θ₀ := by rfl

/-- World-frame horizontal coefficient of the fixed-bearing (`θβ`) back linear wavefront. -/
noncomputable def linearBackCoeffX (b : TurnBounds) : ℝ :=
  linearWaveCoeffX b.θβ * Real.cos b.θ₀ - linearWaveCoeffY b.θβ * Real.sin b.θ₀
/-- Definitional unfolding of `linearBackCoeffX`. -/
theorem linearBackCoeffX_def (b : TurnBounds) : linearBackCoeffX b =
    linearWaveCoeffX b.θβ * Real.cos b.θ₀ - linearWaveCoeffY b.θβ * Real.sin b.θ₀ := by rfl

/-- World-frame vertical coefficient of the fixed-bearing (`θβ`) back linear wavefront. -/
noncomputable def linearBackCoeffY (b : TurnBounds) : ℝ :=
  linearWaveCoeffX b.θβ * Real.sin b.θ₀ + linearWaveCoeffY b.θβ * Real.cos b.θ₀
/-- Definitional unfolding of `linearBackCoeffY`. -/
theorem linearBackCoeffY_def (b : TurnBounds) : linearBackCoeffY b =
    linearWaveCoeffX b.θβ * Real.sin b.θ₀ + linearWaveCoeffY b.θβ * Real.cos b.θ₀ := by rfl

/-- World-frame front linear wavefront path-length functional anchored at `(b.x₀, b.y₀)`. -/
noncomputable def linearFrontDist (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearFrontCoeffX b * (p 0 - b.x₀) + linearFrontCoeffY b * (p 1 - b.y₀)
/-- Unapplied definitional unfolding of `linearFrontDist`. -/
theorem linearFrontDist_def (b : TurnBounds) : linearFrontDist b =
    fun p ↦ linearFrontCoeffX b * (p 0 - b.x₀) + linearFrontCoeffY b * (p 1 - b.y₀) := by rfl
/-- Pointwise evaluation of `linearFrontDist`. -/
@[simp, grind =] theorem linearFrontDist_apply (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    linearFrontDist b p =
      linearFrontCoeffX b * (p 0 - b.x₀) + linearFrontCoeffY b * (p 1 - b.y₀) := by rfl

/-- World-frame back linear wavefront path-length functional anchored at `(b.x₀, b.y₀)`. -/
noncomputable def linearBackDist (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearBackCoeffX b * (p 0 - b.x₀) + linearBackCoeffY b * (p 1 - b.y₀)
/-- Unapplied definitional unfolding of `linearBackDist`. -/
theorem linearBackDist_def (b : TurnBounds) : linearBackDist b =
    fun p ↦ linearBackCoeffX b * (p 0 - b.x₀) + linearBackCoeffY b * (p 1 - b.y₀) := by rfl
/-- Pointwise evaluation of `linearBackDist`. -/
@[simp, grind =] theorem linearBackDist_apply (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    linearBackDist b p =
      linearBackCoeffX b * (p 0 - b.x₀) + linearBackCoeffY b * (p 1 - b.y₀) := by rfl

/-- Agreement of `linearFrontDist` with `linearWavefront b.θα` in vehicle-local coordinates. -/
theorem linearFrontDist_eq_localWavefront (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    linearFrontDist b p = linearWavefront b.θα (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) := by
  rw [linearFrontDist_apply, linearFrontCoeffX_def, linearFrontCoeffY_def, linearWavefront_def,
    toLocalCoords_apply_zero, toLocalCoords_apply_one, TurnBounds.initPos_apply_zero,
    TurnBounds.initPos_apply_one]; ring

/-- Agreement of `linearBackDist` with `linearWavefront b.θβ` in vehicle-local coordinates. -/
theorem linearBackDist_eq_localWavefront (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    linearBackDist b p = linearWavefront b.θβ (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) := by
  rw [linearBackDist_apply, linearBackCoeffX_def, linearBackCoeffY_def, linearWavefront_def,
    toLocalCoords_apply_zero, toLocalCoords_apply_one, TurnBounds.initPos_apply_zero,
    TurnBounds.initPos_apply_one]; ring

/-- Zero-heading specialization (`b.θ₀ = 0`) of `linearFrontDist` for a translated vehicle. -/
theorem linearFrontDist_of_thetaZero {b : TurnBounds} (hθ : b.θ₀ = 0)
    (p : EuclideanSpace ℝ (Fin 2)) : linearFrontDist b p =
      linearWaveCoeffX b.θα * (p 0 - b.x₀) + linearWaveCoeffY b.θα * (p 1 - b.y₀) := by
  rw [linearFrontDist_apply, linearFrontCoeffX_def, linearFrontCoeffY_def, hθ, Real.cos_zero,
    Real.sin_zero]; ring

/-- Zero-heading specialization (`b.θ₀ = 0`) of `linearBackDist` for a translated vehicle. -/
theorem linearBackDist_of_thetaZero {b : TurnBounds} (hθ : b.θ₀ = 0)
    (p : EuclideanSpace ℝ (Fin 2)) : linearBackDist b p =
      linearWaveCoeffX b.θβ * (p 0 - b.x₀) + linearWaveCoeffY b.θβ * (p 1 - b.y₀) := by
  rw [linearBackDist_apply, linearBackCoeffX_def, linearBackCoeffY_def, hθ, Real.cos_zero,
    Real.sin_zero]; ring

/-- Canonical origin specialization (`b.x₀ = 0`, `b.y₀ = 0`, `b.θ₀ = 0`) of `linearFrontDist`. -/
theorem linearFrontDist_of_origin {b : TurnBounds} (hx : b.x₀ = 0) (hy : b.y₀ = 0)
    (hθ : b.θ₀ = 0) (p : EuclideanSpace ℝ (Fin 2)) :
    linearFrontDist b p = linearWaveCoeffX b.θα * p 0 + linearWaveCoeffY b.θα * p 1 := by
  rw [linearFrontDist_of_thetaZero hθ, hx, hy, sub_zero, sub_zero]

/-- Canonical origin specialization (`b.x₀ = 0`, `b.y₀ = 0`, `b.θ₀ = 0`) of `linearBackDist`. -/
theorem linearBackDist_of_origin {b : TurnBounds} (hx : b.x₀ = 0) (hy : b.y₀ = 0)
    (hθ : b.θ₀ = 0) (p : EuclideanSpace ℝ (Fin 2)) :
    linearBackDist b p = linearWaveCoeffX b.θβ * p 0 + linearWaveCoeffY b.θβ * p 1 := by
  rw [linearBackDist_of_thetaZero hθ, hx, hy, sub_zero, sub_zero]

private lemma reachableByAngle_of_depRadius_halfSpace {x y θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ < 2 * Real.pi) (hr : 0 < depRadius x y θ)
    (hs : 0 ≤ y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x) : ReachableByAngle x y θ := by
  set r := depRadius x y θ; set s := y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x
  have hs2 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.sin_two_mul (θ / 2)
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.cos_two_mul' (θ / 2)
  have h1mc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  have hx : r * Real.sin θ + s * Real.cos θ = x := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]; field_simp [hs2.ne']
    linear_combination x * Real.sin (θ / 2) * hsc2
  have hy : r * (1 - Real.cos θ) + s * Real.sin θ = y := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]; field_simp [hs2.ne']
    linear_combination y * hsc2
  have htgt : tangentRayPoint r θ s = EuclideanGeometry.planarPoint x y := by
    ext i; fin_cases i <;> simp [hx, hy]
  exact (depRadius_unique (mul_pos hr hθ0) (by rw [abs_of_pos hr]; nlinarith) hs htgt).2

/-- Exact linear-wavefront formula for `earliestArrival` on `minLinDom b`. -/
theorem earliestArrival_eq_linearFrontDist_div {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ minLinDom b) :
    earliestArrival b p = linearFrontDist b p / b.sβ := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hθ2 : b.θα < 2 * Real.pi := hbd.2.2.2.1.trans hbd.2.2.2.2.1
  obtain ⟨hr_gt, _, hs_pos⟩ := (mem_minLinDom_iff_halfSpaces hb).mp hp
  have hreach := reachableByAngle_of_depRadius_halfSpace hbd.2.2.1 hθ2 (hbd.1.trans hr_gt)
    hs_pos.le
  rw [earliestArrival_eq_of_mem_minLinDom hb hp,
    pathLength_depRadius_eq_linearWavefront hbd.2.2.1 hθ2 hreach,
    ← linearFrontDist_eq_localWavefront]

/-- Exact linear-wavefront formula for `latestArrival` on `maxLinDom b`. -/
theorem latestArrival_eq_linearBackDist_div {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ maxLinDom b) :
    latestArrival b p = linearBackDist b p / b.sα := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hθ0 : 0 < b.θβ := hbd.2.2.1.trans hbd.2.2.2.1
  obtain ⟨hr_ge, _, hs_pos⟩ := (mem_maxLinDom_iff_halfSpaces hb).mp hp
  have hreach := reachableByAngle_of_depRadius_halfSpace hθ0 hbd.2.2.2.2.1
    (hbd.1.trans_le hr_ge) hs_pos.le
  rw [latestArrival_eq_of_mem_maxLinDom hb hp,
    pathLength_depRadius_eq_linearWavefront hθ0 hbd.2.2.2.2.1 hreach,
    ← linearBackDist_eq_localWavefront]

/-- Exact characterization of `positionWave b t` by two affine wavefront inequalities on
`regionD b`. -/
theorem mem_positionWave_iff_linear_of_mem_regionD {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ regionD b) (t : ℝ) :
    p ∈ positionWave b t ↔ linearFrontDist b p ≤ b.sβ * t ∧ b.sα * t ≤ linearBackDist b p := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsα : 0 < b.sα := hbd.2.2.2.2.2.1; have hsβ : 0 < b.sβ := hsα.trans_le hbd.2.2.2.2.2.2
  obtain ⟨hp_min, hp_max⟩ := mem_regionD_iff.mp hp
  rw [mem_positionWave_iff, Set.mem_Icc, earliestArrival_eq_linearFrontDist_div hb hp_min,
    latestArrival_eq_linearBackDist_div hb hp_max, div_le_iff₀ hsβ, le_div_iff₀ hsα]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(mem_minLinDom_iff.mp hp_min).1, by linarith, by linarith⟩⟩

/-! ### Joint Linear Program Feasible Set, Matrix Polyhedron, and Farkas Duality -/

/-- Joint space-time feasible set `(p, t) ∈ ℝ² × ℝ` of the purely linear wavefront constraints
over a planar region `P`. -/
def linearWaveFeasibleSet (own intr : TurnBounds)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ linearFrontDist own pt.1 ≤ own.sβ * pt.2 ∧
    own.sα * pt.2 ≤ linearBackDist own pt.1 ∧ linearFrontDist intr pt.1 ≤ intr.sβ * pt.2 ∧
    intr.sα * pt.2 ≤ linearBackDist intr pt.1}
/-- Definitional unfolding of `linearWaveFeasibleSet`. -/
theorem linearWaveFeasibleSet_def (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    linearWaveFeasibleSet own intr P = {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧
      linearFrontDist own pt.1 ≤ own.sβ * pt.2 ∧ own.sα * pt.2 ≤ linearBackDist own pt.1 ∧
      linearFrontDist intr pt.1 ≤ intr.sβ * pt.2 ∧
      intr.sα * pt.2 ≤ linearBackDist intr pt.1} := by rfl
/-- Membership characterization for `linearWaveFeasibleSet`. -/
@[simp, grind =] theorem mem_linearWaveFeasibleSet_iff {own intr : TurnBounds}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {pt : EuclideanSpace ℝ (Fin 2) × ℝ} :
    pt ∈ linearWaveFeasibleSet own intr P ↔ pt.1 ∈ P ∧ 0 ≤ pt.2 ∧
      linearFrontDist own pt.1 ≤ own.sβ * pt.2 ∧ own.sα * pt.2 ≤ linearBackDist own pt.1 ∧
      linearFrontDist intr pt.1 ≤ intr.sβ * pt.2 ∧
      intr.sα * pt.2 ≤ linearBackDist intr pt.1 := by rfl

/-- Constraint matrix in `ℝ^{(5 + k) × 3}` acting on `![x, y, t]` for the four linear wavefront
inequalities, nonnegativity `-t ≤ 0`, and planar polygon inequalities `A x ≤ rhs`. -/
noncomputable def linearWaveMatrix (own intr : TurnBounds) {k : Type*}
    (A : Matrix k (Fin 2) ℝ) : Matrix (Fin 5 ⊕ k) (Fin 3) ℝ :=
  Matrix.of (Sum.elim ![![linearFrontCoeffX own, linearFrontCoeffY own, -own.sβ],
    ![-linearBackCoeffX own, -linearBackCoeffY own, own.sα],
    ![linearFrontCoeffX intr, linearFrontCoeffY intr, -intr.sβ],
    ![-linearBackCoeffX intr, -linearBackCoeffY intr, intr.sα], ![0, 0, -1]]
    fun j ↦ ![A j 0, A j 1, 0])
/-- Definitional unfolding of `linearWaveMatrix`. -/
theorem linearWaveMatrix_def (own intr : TurnBounds) {k : Type*} (A : Matrix k (Fin 2) ℝ) :
    linearWaveMatrix own intr A = Matrix.of (Sum.elim
      ![![linearFrontCoeffX own, linearFrontCoeffY own, -own.sβ],
        ![-linearBackCoeffX own, -linearBackCoeffY own, own.sα],
        ![linearFrontCoeffX intr, linearFrontCoeffY intr, -intr.sβ],
        ![-linearBackCoeffX intr, -linearBackCoeffY intr, intr.sα], ![0, 0, -1]]
      fun j ↦ ![A j 0, A j 1, 0]) := by rfl

/-- Right-hand-side vector in `ℝ^{5 + k}` paired with `linearWaveMatrix`. -/
noncomputable def linearWaveRhs (own intr : TurnBounds) {k : Type*}
    (rhs : k → ℝ) : Fin 5 ⊕ k → ℝ :=
  Sum.elim ![linearFrontCoeffX own * own.x₀ + linearFrontCoeffY own * own.y₀,
    -(linearBackCoeffX own * own.x₀ + linearBackCoeffY own * own.y₀),
    linearFrontCoeffX intr * intr.x₀ + linearFrontCoeffY intr * intr.y₀,
    -(linearBackCoeffX intr * intr.x₀ + linearBackCoeffY intr * intr.y₀), 0] rhs
/-- Definitional unfolding of `linearWaveRhs`. -/
theorem linearWaveRhs_def (own intr : TurnBounds) {k : Type*} (rhs : k → ℝ) :
    linearWaveRhs own intr rhs = Sum.elim
      ![linearFrontCoeffX own * own.x₀ + linearFrontCoeffY own * own.y₀,
        -(linearBackCoeffX own * own.x₀ + linearBackCoeffY own * own.y₀),
        linearFrontCoeffX intr * intr.x₀ + linearFrontCoeffY intr * intr.y₀,
        -(linearBackCoeffX intr * intr.x₀ + linearBackCoeffY intr * intr.y₀), 0] rhs := by rfl

/-- Exact equivalence between `Matrix.matrixPolyhedron` membership of `![p 0, p 1, t]` and
`linearWaveFeasibleSet` membership over `planarPolyhedron A rhs`. -/
theorem mem_matrixPolyhedron_linearWave_iff (own intr : TurnBounds) {k : Type*}
    (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ![p 0, p 1, t] ∈ Matrix.matrixPolyhedron (linearWaveMatrix own intr A)
        (linearWaveRhs own intr rhs) ↔
      (p, t) ∈ linearWaveFeasibleSet own intr (planarPolyhedron A rhs) := by
  have hv2 (a b c : ℝ) : ![a, b, c] (2 : Fin 3) = c := rfl
  rw [Matrix.mem_matrixPolyhedron_iff, mem_linearWaveFeasibleSet_iff, mem_planarPolyhedron_iff,
    Pi.le_def, Pi.le_def, Sum.forall, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [linearWaveMatrix_def, linearWaveRhs_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, hv2, linearFrontDist_apply,
    linearBackDist_apply]
  exact ⟨fun ⟨⟨h0, h1, h2, h3, h4⟩, hk⟩ ↦ ⟨fun j ↦ by linarith [hk j], by linarith, by linarith,
    by linarith, by linarith, by linarith⟩,
    fun ⟨hk, ht, h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith,
      by linarith⟩, fun j ↦ by linarith [hk j]⟩⟩

private lemma continuous_linearFrontDist (b : TurnBounds) : Continuous (linearFrontDist b) := by
  rw [linearFrontDist_def]; fun_prop
private lemma continuous_linearBackDist (b : TurnBounds) : Continuous (linearBackDist b) := by
  rw [linearBackDist_def]; fun_prop

private lemma linearFrontDist_affine_comb (b : TurnBounds) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    {a c : ℝ} (hac : a + c = 1) : linearFrontDist b (a • p₁ + c • p₂) =
      a * linearFrontDist b p₁ + c * linearFrontDist b p₂ := by
  simp only [linearFrontDist_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (linearFrontCoeffX b * b.x₀ + linearFrontCoeffY b * b.y₀) * hac

private lemma linearBackDist_affine_comb (b : TurnBounds) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    {a c : ℝ} (hac : a + c = 1) : linearBackDist b (a • p₁ + c • p₂) =
      a * linearBackDist b p₁ + c * linearBackDist b p₂ := by
  simp only [linearBackDist_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (linearBackCoeffX b * b.x₀ + linearBackCoeffY b * b.y₀) * hac

/-- Convexity of `linearWaveFeasibleSet own intr P` whenever `P` is convex. -/
theorem convex_linearWaveFeasibleSet (own intr : TurnBounds)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : Convex ℝ P) :
    Convex ℝ (linearWaveFeasibleSet own intr P) := by
  intro pt₁ h₁ pt₂ h₂ a c ha hc hac; rw [mem_linearWaveFeasibleSet_iff] at h₁ h₂ ⊢
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
    linearFrontDist_affine_comb _ hac, linearBackDist_affine_comb _ hac]
  exact ⟨hP h₁.1 h₂.1 ha hc hac, by nlinarith [h₁.2.1, h₂.2.1],
    by nlinarith [h₁.2.2.1, h₂.2.2.1], by nlinarith [h₁.2.2.2.1, h₂.2.2.2.1],
    by nlinarith [h₁.2.2.2.2.1, h₂.2.2.2.2.1], by nlinarith [h₁.2.2.2.2.2, h₂.2.2.2.2.2]⟩

/-- Closedness of `linearWaveFeasibleSet own intr P` whenever `P` is closed. -/
theorem isClosed_linearWaveFeasibleSet (own intr : TurnBounds)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsClosed P) :
    IsClosed (linearWaveFeasibleSet own intr P) := by
  have heq : linearWaveFeasibleSet own intr P = (Prod.fst ⁻¹' P) ∩ {pt | 0 ≤ pt.2} ∩
      {pt | linearFrontDist own pt.1 ≤ own.sβ * pt.2} ∩
      {pt | own.sα * pt.2 ≤ linearBackDist own pt.1} ∩
      {pt | linearFrontDist intr pt.1 ≤ intr.sβ * pt.2} ∩
      {pt | intr.sα * pt.2 ≤ linearBackDist intr pt.1} := by
    ext pt; simp only [mem_linearWaveFeasibleSet_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq]; tauto
  rw [heq]
  have hc1 := continuous_linearFrontDist own; have hc2 := continuous_linearBackDist own
  have hc3 := continuous_linearFrontDist intr; have hc4 := continuous_linearBackDist intr
  exact (((((hP.preimage continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).inter
    (isClosed_le (hc1.comp continuous_fst) (continuous_const.mul continuous_snd))).inter
    (isClosed_le (continuous_const.mul continuous_snd) (hc2.comp continuous_fst))).inter
    (isClosed_le (hc3.comp continuous_fst) (continuous_const.mul continuous_snd))).inter
    (isClosed_le (continuous_const.mul continuous_snd) (hc4.comp continuous_fst))

/-- Every `ℝ³` Euclidean preimage of the joint linear-wave `Matrix.matrixPolyhedron` for finite
index type `k` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_linearWavePolyhedron (own intr : TurnBounds) {k : Type*} [Finite k]
    (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) : TauCeti.IsConvexPolyhedron
      ((WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' Matrix.matrixPolyhedron
        (linearWaveMatrix own intr A) (linearWaveRhs own intr rhs)) := by
  set M := linearWaveMatrix own intr A; set g := linearWaveRhs own intr rhs
  let f : Fin 5 ⊕ k → EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ := fun i ↦
    (M i 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      M i 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
      M i 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (g i)
  have hf (i : Fin 5 ⊕ k) (z : EuclideanSpace ℝ (Fin 3)) :
      f i z = M i 0 * z 0 + M i 1 * z 1 + M i 2 * z 2 - g i := by simp [f]
  have heq : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      Matrix.matrixPolyhedron M g) = {z | ∀ i : Fin 5 ⊕ k, f i z ≤ 0} := by
    ext z; simp only [Set.mem_preimage, Matrix.mem_matrixPolyhedron_iff, Pi.le_def,
      Set.mem_ofPred_eq, hf, sub_nonpos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall f

/-- Farkas feasibility/infeasibility duality for `linearWaveFeasibleSet` over a finite planar
polyhedron `planarPolyhedron A rhs`. -/
theorem linearWaveFeasibleSet_nonempty_iff_not_exists_dual (own intr : TurnBounds) {k : Type*}
    [Fintype k] (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) :
    (linearWaveFeasibleSet own intr (planarPolyhedron A rhs)).Nonempty ↔
      ¬ ∃ w : Fin 5 ⊕ k → ℝ, 0 ≤ w ∧ (linearWaveMatrix own intr A)ᵀ *ᵥ w = 0 ∧
        w ⬝ᵥ linearWaveRhs own intr rhs < 0 := by
  rw [← Matrix.exists_mulVec_le_iff_not_exists_dual]
  refine ⟨fun ⟨⟨p, t⟩, hpt⟩ ↦ ⟨![p 0, p 1, t], ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  · rwa [← Matrix.mem_matrixPolyhedron_iff, mem_matrixPolyhedron_linearWave_iff]
  · let p := EuclideanGeometry.planarPoint (z 0) (z 1)
    have hvec : ![p 0, p 1, z 2] = z := by ext i; fin_cases i <;> simp [p]
    refine ⟨(p, z 2), (mem_matrixPolyhedron_linearWave_iff own intr A rhs p (z 2)).mp ?_⟩
    rwa [hvec, Matrix.mem_matrixPolyhedron_iff]

/-! ### Exact Region-D Collision Equivalence and LP Optimality -/

/-- Strict positivity `0 < t` of every feasible time in `linearWaveFeasibleSet own intr P` when
`P ⊆ regionD own` (automatically excluding `t = 0`). -/
theorem pos_time_of_mem_linearWaveFeasibleSet {own intr : TurnBounds} (hown : own.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P ⊆ regionD own)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ linearWaveFeasibleSet own intr P) :
    0 < t := by
  have hbd := (TurnBounds.isLeftTurn_def own).mp hown
  have hsβ : 0 < own.sβ := hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2
  have hp_min : p ∈ minLinDom own := (mem_regionD_iff.mp (hP hpt.1)).1
  have hpos := earliestArrival_pos hown.isOneSidedTurn (mem_minLinDom_iff.mp hp_min).1
  rw [earliestArrival_eq_linearFrontDist_div hown hp_min] at hpos
  exact hpos.trans_le ((div_le_iff₀ hsβ).mpr (by linarith [hpt.2.2.1]))

/-- Exact equivalence on `P ⊆ regionD own ∩ regionD intr` between LP feasibility of `(p, t)` and
`p ∈ P ∧ CollisionAtTime own intr p t`. -/
theorem mem_linearWaveFeasibleSet_iff_collisionAtTime {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P ⊆ regionD own ∩ regionD intr)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    (p, t) ∈ linearWaveFeasibleSet own intr P ↔ p ∈ P ∧ CollisionAtTime own intr p t := by
  refine ⟨fun hpt ↦ ?_, fun ⟨hpP, hcol⟩ ↦ ?_⟩
  · have ht := pos_time_of_mem_linearWaveFeasibleSet hown (hP.trans Set.inter_subset_left) hpt
    obtain ⟨hp_own, hp_intr⟩ := hP hpt.1
    have hw_own := (mem_positionWave_iff_linear_of_mem_regionD hown hp_own t).mpr
      ⟨hpt.2.2.1, hpt.2.2.2.1⟩
    have hw_intr := (mem_positionWave_iff_linear_of_mem_regionD hintr hp_intr t).mpr
      ⟨hpt.2.2.2.2.1, hpt.2.2.2.2.2⟩
    exact ⟨hpt.1, (mem_conflictWave_iff_collisionAtTime hown.isOneSidedTurn
      hintr.isOneSidedTurn ht).mp (mem_conflictWave_iff.mpr ⟨hw_own, hw_intr⟩)⟩
  · obtain ⟨hp_own, hp_intr⟩ := hP hpP
    obtain ⟨hw_own, hw_intr⟩ := mem_conflictWave_iff.mp
      ((mem_conflictWave_iff_collisionAtTime hown.isOneSidedTurn hintr.isOneSidedTurn
        hcol.pos).mpr hcol)
    obtain ⟨hfo, hbo⟩ := (mem_positionWave_iff_linear_of_mem_regionD hown hp_own t).mp hw_own
    obtain ⟨hfi, hbi⟩ := (mem_positionWave_iff_linear_of_mem_regionD hintr hp_intr t).mp hw_intr
    exact ⟨hpP, hcol.pos.le, hfo, hbo, hfi, hbi⟩

/-- On `P ⊆ regionD own ∩ regionD intr`, projecting `linearWaveFeasibleSet own intr P` onto its
time coordinate yields the exact set `regionCollisionTimes own intr P`. -/
theorem snd_image_linearWaveFeasibleSet_eq {own intr : TurnBounds} (hown : own.IsLeftTurn)
    (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) :
    Prod.snd '' linearWaveFeasibleSet own intr P = regionCollisionTimes own intr P := by
  ext t; simp only [Set.mem_image, Prod.exists,
    mem_linearWaveFeasibleSet_iff_collisionAtTime hown hintr hP, mem_regionCollisionTimes_iff,
    exists_eq_right]

/-- Infeasibility of `linearWaveFeasibleSet own intr P` on `P ⊆ regionD own ∩ regionD intr` holds
if and only if no collision can occur at any point of `P` at any time. -/
theorem linearWaveFeasibleSet_eq_empty_iff {own intr : TurnBounds} (hown : own.IsLeftTurn)
    (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) : linearWaveFeasibleSet own intr P = ∅ ↔
      (regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t) := by
  have himg := snd_image_linearWaveFeasibleSet_eq hown hintr hP
  refine ⟨fun hemp ↦ ⟨by rw [← himg, hemp, Set.image_empty], fun p hpP t hcol ↦
    Set.eq_empty_iff_forall_notMem.mp hemp (p, t)
      ((mem_linearWaveFeasibleSet_iff_collisionAtTime hown hintr hP).mpr ⟨hpP, hcol⟩)⟩,
    fun ⟨_, hno⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨p, t⟩ hpt ↦ ?_⟩
  obtain ⟨hpP, hcol⟩ := (mem_linearWaveFeasibleSet_iff_collisionAtTime hown hintr hP).mp hpt
  exact hno p hpP t hcol

private lemma activeConflictSet_nonempty_of_linearWaveFeasible {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) (hne : (linearWaveFeasibleSet own intr P).Nonempty) :
    (P ∩ activeConflictSet own intr).Nonempty := by
  obtain ⟨⟨p, t⟩, hpt⟩ := hne
  obtain ⟨hpP, hcol⟩ := (mem_linearWaveFeasibleSet_iff_collisionAtTime hown hintr hP).mp hpt
  exact ⟨p, hpP, mem_activeConflictSet_iff.mpr
    ((collisionPossibleAt_iff hown.isOneSidedTurn hintr.isOneSidedTurn).mp
      ((collisionPossibleAt_def own intr p).mpr ⟨t, hcol⟩))⟩

/-- Earliest-time LP optimality: when feasible on `P ⊆ regionD own ∩ regionD intr`, minimizing `t`
over `linearWaveFeasibleSet own intr P` yields `regionEarliestTime own intr P`. -/
theorem isGLB_linearWave_earliestTime {own intr : TurnBounds} (hown : own.IsLeftTurn)
    (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) (hne : (linearWaveFeasibleSet own intr P).Nonempty) :
    IsGLB (Prod.snd '' linearWaveFeasibleSet own intr P) (regionEarliestTime own intr P) ∧
      sInf (Prod.snd '' linearWaveFeasibleSet own intr P) = regionEarliestTime own intr P := by
  have hact := activeConflictSet_nonempty_of_linearWaveFeasible hown hintr hP hne
  have hglb : IsGLB (Prod.snd '' linearWaveFeasibleSet own intr P)
      (regionEarliestTime own intr P) := by
    rw [snd_image_linearWaveFeasibleSet_eq hown hintr hP]
    exact isGLB_regionEarliestTime hown.isOneSidedTurn hintr.isOneSidedTurn hact
  exact ⟨hglb, hglb.csInf_eq (hne.image Prod.snd)⟩

/-- Compactness of `linearWaveFeasibleSet own intr P` whenever `P` is compact and `own` satisfies
`IsLeftTurn`. -/
theorem isCompact_linearWaveFeasibleSet {own : TurnBounds} (hown : own.IsLeftTurn)
    (intr : TurnBounds) {P : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact P) :
    IsCompact (linearWaveFeasibleSet own intr P) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · have hemp : linearWaveFeasibleSet own intr ∅ = ∅ := by ext pt; simp
    rw [hemp]; exact isCompact_empty
  · have hsα : 0 < own.sα := ((TurnBounds.isLeftTurn_def own).mp hown).2.2.2.2.2.1
    obtain ⟨M, hM⟩ := (hK.image (continuous_linearBackDist own)).bddAbove
    refine (hK.prod (isCompact_Icc (a := 0) (b := M / own.sα))).of_isClosed_subset
      (isClosed_linearWaveFeasibleSet own intr hK.isClosed) fun pt hpt ↦ ?_
    rw [mem_linearWaveFeasibleSet_iff] at hpt
    have hleM : linearBackDist own pt.1 ≤ M := hM ⟨pt.1, hpt.1, rfl⟩
    exact ⟨hpt.1, hpt.2.1, (le_div_iff₀ hsα).mpr (by linarith [hpt.2.2.2.1])⟩

/-- Attainment of `regionEarliestTime own intr P` as the minimum of `t` on
`linearWaveFeasibleSet own intr P` when `P` is compact and feasible on Region D. -/
theorem exists_isLeast_linearWave_earliestTime_of_isCompact {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) (hK : IsCompact P)
    (hne : (linearWaveFeasibleSet own intr P).Nonempty) :
    IsCompact (linearWaveFeasibleSet own intr P) ∧
      ∃ pt ∈ linearWaveFeasibleSet own intr P, pt.2 = regionEarliestTime own intr P ∧
        IsLeast (Prod.snd '' linearWaveFeasibleSet own intr P) pt.2 := by
  have hKc := isCompact_linearWaveFeasibleSet hown intr hK
  obtain ⟨t₀, hleast⟩ := (hKc.image continuous_snd).exists_isLeast (hne.image Prod.snd)
  obtain ⟨pt, hpt, rfl⟩ := hleast.1
  exact ⟨hKc, pt, hpt, hleast.isGLB.unique (isGLB_linearWave_earliestTime hown hintr hP hne).1,
    hleast⟩

/-- Latest-time LP optimality: when feasible and bounded above on Region D, maximizing `t` over
`linearWaveFeasibleSet own intr P` yields `regionLatestTimeReal own intr P`. -/
theorem isLUB_linearWave_latestTime {own intr : TurnBounds} (hown : own.IsLeftTurn)
    (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) (hne : (linearWaveFeasibleSet own intr P).Nonempty)
    (hbdd : BddAbove (Prod.snd '' linearWaveFeasibleSet own intr P)) :
    IsLUB (Prod.snd '' linearWaveFeasibleSet own intr P) (regionLatestTimeReal own intr P) ∧
      sSup (Prod.snd '' linearWaveFeasibleSet own intr P) = regionLatestTimeReal own intr P := by
  have hact := activeConflictSet_nonempty_of_linearWaveFeasible hown hintr hP hne
  have heq := snd_image_linearWaveFeasibleSet_eq hown hintr hP
  have hlub : IsLUB (Prod.snd '' linearWaveFeasibleSet own intr P)
      (regionLatestTimeReal own intr P) := by
    rw [heq]
    exact isLUB_regionLatestTimeReal hown.isOneSidedTurn hintr.isOneSidedTurn hact (heq ▸ hbdd)
  exact ⟨hlub, hlub.csSup_eq (hne.image Prod.snd)⟩

/-- Attainment of `regionLatestTimeReal own intr P` as the maximum of `t` on
`linearWaveFeasibleSet own intr P` when `P` is compact and feasible on Region D. -/
theorem exists_isGreatest_linearWave_latestTime_of_isCompact {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr) (hK : IsCompact P)
    (hne : (linearWaveFeasibleSet own intr P).Nonempty) :
    ∃ pt ∈ linearWaveFeasibleSet own intr P, pt.2 = regionLatestTimeReal own intr P ∧
      IsGreatest (Prod.snd '' linearWaveFeasibleSet own intr P) pt.2 := by
  have himg := (isCompact_linearWaveFeasibleSet hown intr hK).image continuous_snd
  obtain ⟨t₀, hgreat⟩ := himg.exists_isGreatest (hne.image Prod.snd)
  obtain ⟨pt, hpt, rfl⟩ := hgreat.1
  exact ⟨pt, hpt, hgreat.isLUB.unique
    (isLUB_linearWave_latestTime hown hintr hP hne himg.bddAbove).1, hgreat⟩

/-- Unbounded latest-time divergence: when `Prod.snd '' linearWaveFeasibleSet own intr P` is not
bounded above on `P ⊆ regionD own ∩ regionD intr`, `regionLatestTime own intr P = ⊤`. -/
theorem regionLatestTime_eq_top_of_not_bddAbove_linearWave {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ regionD own ∩ regionD intr)
    (hunbdd : ¬ BddAbove (Prod.snd '' linearWaveFeasibleSet own intr P)) :
    regionLatestTime own intr P = ⊤ := by
  rw [snd_image_linearWaveFeasibleSet_eq hown hintr hP] at hunbdd
  exact regionLatestTime_eq_top_of_not_bddAbove hown.isOneSidedTurn hintr.isOneSidedTurn hunbdd

/-! ### Intended-Domain Two-Vehicle Non-Vacuity Witness -/

private lemma box_halfSpaces_witness (x y : ℝ) (hx1 : 29 / 20 ≤ x) (hx2 : x ≤ 31 / 20)
    (hy1 : 59 / 20 ≤ y) (hy2 : y ≤ 61 / 20) :
    1 < depRadius x y (Real.pi / 2) ∧ depRadius x y (Real.pi / 2) ≤ 3 ∧
      0 < y * (Real.cos ((Real.pi / 2) / 2) / Real.sin ((Real.pi / 2) / 2)) - x ∧
      1 ≤ depRadius x y (2 * Real.pi / 3) ∧ depRadius x y (2 * Real.pi / 3) < 3 ∧
      0 < y * (Real.cos ((2 * Real.pi / 3) / 2) / Real.sin ((2 * Real.pi / 3) / 2)) - x := by
  have hrt3_lo : (17 / 10 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hrt3_hi : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsinb : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcosb : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcot_a : Real.cos ((Real.pi / 2) / 2) / Real.sin ((Real.pi / 2) / 2) = 1 := by
    rw [show (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity)]
  have hcot_b : Real.cos ((2 * Real.pi / 3) / 2) / Real.sin ((2 * Real.pi / 3) / 2) =
      Real.sqrt 3 / 3 := by
    rw [show (2 * Real.pi / 3 : ℝ) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 3).ne']
    rw [Real.sq_sqrt (by norm_num)]
  have hdr_a : depRadius x y (Real.pi / 2) = x := by
    rw [depRadius_def, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hdr_b : depRadius x y (2 * Real.pi / 3) = (x * Real.sqrt 3 + y) / 3 := by
    rw [depRadius_def, hsinb, hcosb]; ring
  rw [hdr_a, hdr_b, hcot_a, hcot_b]
  exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Concrete non-vacuity witness: two distinct-origin strict left-turn vehicles and a compact
planar box `planarPolyhedron A rhs` with nonempty interior contained in
`regionD own ∩ regionD intr` on which `linearWaveFeasibleSet` is nonempty. -/
theorem linearWaveProgram_nonempty_witness :
    ∃ (own intr : TurnBounds) (A : Matrix (Fin 4) (Fin 2) ℝ) (rhs : Fin 4 → ℝ),
      own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
        planarPolyhedron A rhs ⊆ regionD own ∩ regionD intr ∧
        (interior (planarPolyhedron A rhs)).Nonempty ∧ IsCompact (planarPolyhedron A rhs) ∧
        (linearWaveFeasibleSet own intr (planarPolyhedron A rhs)).Nonempty := by
  let own : TurnBounds := ⟨0, 0, 0, 1, 3, Real.pi / 2, 2 * Real.pi / 3, 1, 2⟩
  let intr : TurnBounds := ⟨3, 6, Real.pi, 1, 3, Real.pi / 2, 2 * Real.pi / 3, 1, 2⟩
  let A : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let rhs : Fin 4 → ℝ := ![31 / 20, -(29 / 20), 61 / 20, -(59 / 20)]
  have hown : own.IsLeftTurn := (TurnBounds.isLeftTurn_def own).mpr
    ⟨by norm_num [own], by norm_num [own], by dsimp [own]; positivity,
      by dsimp [own]; linarith [Real.pi_pos], by dsimp [own]; linarith [Real.pi_pos],
      by norm_num [own], by norm_num [own]⟩
  have hintr : intr.IsLeftTurn := (TurnBounds.isLeftTurn_def intr).mpr
    ⟨by norm_num [intr], by norm_num [intr], by dsimp [intr]; positivity,
      by dsimp [intr]; linarith [Real.pi_pos], by dsimp [intr]; linarith [Real.pi_pos],
      by norm_num [intr], by norm_num [intr]⟩
  have hne_init : own.initPos ≠ intr.initPos := fun h ↦ by
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp [own, intr] at h0
  have hmemP (q : EuclideanSpace ℝ (Fin 2)) : q ∈ planarPolyhedron A rhs ↔
      29 / 20 ≤ q 0 ∧ q 0 ≤ 31 / 20 ∧ 59 / 20 ≤ q 1 ∧ q 1 ≤ 61 / 20 := by
    rw [mem_planarPolyhedron_iff, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [A, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨hx1, hx2, hy1, hy2⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hsub : planarPolyhedron A rhs ⊆ regionD own ∩ regionD intr := by
    intro q hq; obtain ⟨hx1, hx2, hy1, hy2⟩ := (hmemP q).mp hq
    have hloc_o0 : toLocalCoords own.initPos own.θ₀ q 0 = q 0 := by simp [own]
    have hloc_o1 : toLocalCoords own.initPos own.θ₀ q 1 = q 1 := by simp [own]
    have hloc_i0 : toLocalCoords intr.initPos intr.θ₀ q 0 = 3 - q 0 := by
      rw [toLocalCoords_apply_zero]; simp [intr]
    have hloc_i1 : toLocalCoords intr.initPos intr.θ₀ q 1 = 6 - q 1 := by
      rw [toLocalCoords_apply_one]; simp [intr]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := box_halfSpaces_witness (q 0) (q 1) hx1 hx2 hy1 hy2
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := box_halfSpaces_witness (3 - q 0) (6 - q 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨mem_regionD_iff.mpr ⟨(mem_minLinDom_iff_halfSpaces hown).mpr ?_,
        (mem_maxLinDom_iff_halfSpaces hown).mpr ?_⟩,
      mem_regionD_iff.mpr ⟨(mem_minLinDom_iff_halfSpaces hintr).mpr ?_,
        (mem_maxLinDom_iff_halfSpaces hintr).mpr ?_⟩⟩
    · dsimp only; rw [hloc_o0, hloc_o1]; exact ⟨o1, o2, o3⟩
    · dsimp only; rw [hloc_o0, hloc_o1]; exact ⟨o4, o5, o6⟩
    · dsimp only; rw [hloc_i0, hloc_i1]; exact ⟨i1, i2, i3⟩
    · dsimp only; rw [hloc_i0, hloc_i1]; exact ⟨i4, i5, i6⟩
  let pc := EuclideanGeometry.planarPoint (3 / 2) 3
  have hint_ne : (interior (planarPolyhedron A rhs)).Nonempty := by
    refine ⟨pc, mem_interior.mpr ⟨Metric.ball pc (1 / 20), fun q hq ↦ (hmemP q).mpr ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    have hn : ‖q - pc‖ < 1 / 20 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have h0 : |q 0 - 3 / 2| < 1 / 20 := by
      simpa [PiLp.sub_apply, pc, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (q - pc) 0).trans_lt hn
    have h1 : |q 1 - 3| < 1 / 20 := by
      simpa [PiLp.sub_apply, pc, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (q - pc) 1).trans_lt hn
    rw [abs_lt] at h0 h1; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcomp : IsCompact (planarPolyhedron A rhs) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).of_isClosed_subset
      (isClosed_planarPolyhedron A rhs) fun q hq ↦ ?_
    obtain ⟨hx1, hx2, hy1, hy2⟩ := (hmemP q).mp hq; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg q]
  have hpc_mem : pc ∈ planarPolyhedron A rhs :=
    (hmemP pc).mpr (by simp [pc]; constructor <;> norm_num)
  have hpcD := hsub hpc_mem; let tc := earliestArrival own pc
  have hfeas : (linearWaveFeasibleSet own intr (planarPolyhedron A rhs)).Nonempty := by
    refine ⟨(pc, tc), ?_⟩
    have hp_env := (mem_minLinDom_iff.mp (mem_regionD_iff.mp hpcD.1).1).1
    have hfo_eq : linearFrontDist intr pc = linearFrontDist own pc := by
      rw [linearFrontDist_eq_localWavefront, linearFrontDist_eq_localWavefront]
      congr 1 <;> simp [own, intr, pc] <;> norm_num
    have hbo_eq : linearBackDist intr pc = linearBackDist own pc := by
      rw [linearBackDist_eq_localWavefront, linearBackDist_eq_localWavefront]
      congr 1 <;> simp [own, intr, pc] <;> norm_num
    have hw_own : pc ∈ positionWave own tc := mem_positionWave_iff.mpr
      ⟨hp_env, le_rfl, earliestArrival_le_latestArrival hown.isOneSidedTurn hp_env⟩
    obtain ⟨h1, h2⟩ := (mem_positionWave_iff_linear_of_mem_regionD hown hpcD.1 tc).mp hw_own
    have hsβ_eq : intr.sβ = own.sβ := rfl; have hsα_eq : intr.sα = own.sα := rfl
    exact ⟨hpc_mem, (earliestArrival_pos hown.isOneSidedTurn hp_env).le, h1, h2,
      hfo_eq ▸ hsβ_eq ▸ h1, hbo_eq ▸ hsα_eq ▸ h2⟩
  exact ⟨own, intr, A, rhs, hne_init, hown, hintr, hsub, hint_ne, hcomp, hfeas⟩

end Papers.arxiv_2205_04833
