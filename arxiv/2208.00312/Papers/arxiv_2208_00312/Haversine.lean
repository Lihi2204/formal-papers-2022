module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Y. Chen, "An Improved A* Search
   Algorithm for Road Networks Using New Heuristic Estimation", arXiv:2208.00312,
   https://arxiv.org/abs/2208.00312. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00312.DijkstraAndAStar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Haversine Great-Circle Distance Formula and Spherical Consistency

Formalizes the Haversine great-circle distance formula used as the geographic heuristic estimator
in Section 5.2 of `arXiv:2208.00312` (`main.tex:334-346`):
`d = 2 r arcsin (√(sin²((φ₂ - φ₁)/2) + cos(φ₁) cos(φ₂) sin²((lam₂ - lam₁)/2)))`.

## Main definitions

* `haversineArg`: the radicand `sin²((φ₂ - φ₁)/2) + cos(φ₁) cos(φ₂) sin²((lam₂ - lam₁)/2)`.
* `haversineDist`: the Haversine distance formula (`main.tex:337`).
* `unitSpherePoint`: unit vector `(cos φ cos lam, cos φ sin lam, sin φ)` in
  `EuclideanSpace ℝ (Fin 3)`.
* `haversineHeuristic`: `ℝ≥0∞`-valued Haversine heuristic for a geographic road network.

## Main results

* `haversineArg_mem_Icc`: the radicand lies in `[0, 1]` for all real coordinates.
* `haversineDist_eq_mul_angle`: `haversineDist` equals the spherical geodesic distance
  `r * InnerProductGeometry.angle (unitSpherePoint φ₁ lam₁) (unitSpherePoint φ₂ lam₂)`.
* `haversineDist_nonneg`, `haversineDist_self`, `haversineDist_symm`, `haversineDist_triangle`:
  pseudo-metric axioms on the sphere of radius `r ≥ 0`.
* `chordDist_le_haversineDist`: 3D straight-line chord distance is bounded above by the
  great-circle distance.
* `isConsistent_haversine`: consistency (and hence admissibility) of `haversineHeuristic` when
  road segment lengths bound great-circle distance.
-/

open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2208_00312

/-- The Haversine radicand `sin²((φ₂ - φ₁)/2) + cos(φ₁) cos(φ₂) sin²((lam₂ - lam₁)/2)`
(`main.tex:337`). -/
@[expose]
noncomputable def haversineArg (φ₁ lam₁ φ₂ lam₂ : ℝ) : ℝ :=
  Real.sin ((φ₂ - φ₁) / 2) ^ 2 + Real.cos φ₁ * Real.cos φ₂ * Real.sin ((lam₂ - lam₁) / 2) ^ 2

/-- The Haversine great-circle distance formula on a sphere of radius `r` (`main.tex:337`):
`d = 2 r arcsin(√(haversineArg φ₁ lam₁ φ₂ lam₂))`. -/
@[expose]
noncomputable def haversineDist (r φ₁ lam₁ φ₂ lam₂ : ℝ) : ℝ :=
  2 * r * Real.arcsin (Real.sqrt (haversineArg φ₁ lam₁ φ₂ lam₂))

/-- Point on the unit sphere `S² ⊂ EuclideanSpace ℝ (Fin 3)` with latitude `φ` and longitude `lam`
in radians (`main.tex:343`). -/
@[expose]
noncomputable def unitSpherePoint (φ lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos φ * Real.cos lam, Real.cos φ * Real.sin lam, Real.sin φ]

/-- Every spherical coordinate point has unit Euclidean norm. -/
theorem norm_unitSpherePoint (φ lam : ℝ) : ‖unitSpherePoint φ lam‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitSpherePoint, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsum : (Real.cos φ * Real.cos lam) ^ 2 + (Real.cos φ * Real.sin lam) ^ 2 +
      Real.sin φ ^ 2 = 1 := by
    calc
      (Real.cos φ * Real.cos lam) ^ 2 + (Real.cos φ * Real.sin lam) ^ 2 + Real.sin φ ^ 2
          = Real.cos φ ^ 2 * (Real.cos lam ^ 2 + Real.sin lam ^ 2) + Real.sin φ ^ 2 := by ring
      _ = Real.cos φ ^ 2 * 1 + Real.sin φ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq φ
  rw [hsum, Real.sqrt_one]

/-- Every unit sphere point is nonzero. -/
theorem unitSpherePoint_ne_zero (φ lam : ℝ) : unitSpherePoint φ lam ≠ 0 := by
  intro h
  have h1 := norm_unitSpherePoint φ lam
  rw [h, norm_zero] at h1
  norm_num at h1

private theorem cos_eq_one_sub_two_sin_sq_half (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have hx : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

/-- Exact dot-product identity linking `unitSpherePoint` and `haversineArg`:
`⟪u(φ₁, lam₁), u(φ₂, lam₂)⟫ = 1 - 2 * haversineArg φ₁ lam₁ φ₂ lam₂`. -/
theorem inner_unitSpherePoint (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    ⟪unitSpherePoint φ₁ lam₁, unitSpherePoint φ₂ lam₂⟫ = 1 - 2 * haversineArg φ₁ lam₁ φ₂ lam₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, unitSpherePoint, Fin.sum_univ_three, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcos_lam :
      Real.cos (lam₂ - lam₁) = Real.cos lam₂ * Real.cos lam₁ + Real.sin lam₂ * Real.sin lam₁ :=
    Real.cos_sub lam₂ lam₁
  have hcos_phi : Real.cos (φ₂ - φ₁) = Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁ :=
    Real.cos_sub φ₂ φ₁
  have hhalf_lam := cos_eq_one_sub_two_sin_sq_half (lam₂ - lam₁)
  have hhalf_phi := cos_eq_one_sub_two_sin_sq_half (φ₂ - φ₁)
  calc
    Real.cos φ₂ * Real.cos lam₂ * (Real.cos φ₁ * Real.cos lam₁) +
        Real.cos φ₂ * Real.sin lam₂ * (Real.cos φ₁ * Real.sin lam₁) +
        Real.sin φ₂ * Real.sin φ₁
        = Real.cos φ₁ * Real.cos φ₂ *
            (Real.cos lam₂ * Real.cos lam₁ + Real.sin lam₂ * Real.sin lam₁) +
          Real.sin φ₂ * Real.sin φ₁ := by ring
    _ = Real.cos φ₁ * Real.cos φ₂ * Real.cos (lam₂ - lam₁) + Real.sin φ₂ * Real.sin φ₁ := by
          rw [← hcos_lam]
    _ = Real.cos φ₁ * Real.cos φ₂ * (1 - 2 * Real.sin ((lam₂ - lam₁) / 2) ^ 2) +
          Real.sin φ₂ * Real.sin φ₁ := by rw [hhalf_lam]
    _ = (Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁) -
          2 * (Real.cos φ₁ * Real.cos φ₂ * Real.sin ((lam₂ - lam₁) / 2) ^ 2) := by ring
    _ = Real.cos (φ₂ - φ₁) -
          2 * (Real.cos φ₁ * Real.cos φ₂ * Real.sin ((lam₂ - lam₁) / 2) ^ 2) := by
          rw [← hcos_phi]
    _ = 1 - 2 * haversineArg φ₁ lam₁ φ₂ lam₂ := by
          rw [hhalf_phi]; unfold haversineArg; ring

/-- The Haversine radicand always lies in `[0, 1]`, guaranteeing that both `Real.sqrt` and
`Real.arcsin` in `main.tex:337` are evaluated strictly within their domains. -/
theorem haversineArg_mem_Icc (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    0 ≤ haversineArg φ₁ lam₁ φ₂ lam₂ ∧ haversineArg φ₁ lam₁ φ₂ lam₂ ≤ 1 := by
  have hcs : |⟪unitSpherePoint φ₁ lam₁, unitSpherePoint φ₂ lam₂⟫| ≤
      ‖unitSpherePoint φ₁ lam₁‖ * ‖unitSpherePoint φ₂ lam₂‖ :=
    abs_real_inner_le_norm _ _
  rw [norm_unitSpherePoint, norm_unitSpherePoint, mul_one, inner_unitSpherePoint,
    abs_le] at hcs
  constructor <;> linarith

/-- **Exact spherical geodesic identity (`main.tex:337-346`)**: `haversineDist` equals `r` times
the unoriented angle between the two unit-sphere points in `ℝ³` (the great-circle distance on the
sphere of radius `r`). -/
theorem haversineDist_eq_mul_angle (r φ₁ lam₁ φ₂ lam₂ : ℝ) :
    haversineDist r φ₁ lam₁ φ₂ lam₂ =
      r * InnerProductGeometry.angle (unitSpherePoint φ₁ lam₁) (unitSpherePoint φ₂ lam₂) := by
  set θ := InnerProductGeometry.angle (unitSpherePoint φ₁ lam₁) (unitSpherePoint φ₂ lam₂)
  have hθ_nonneg : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hcos_θ : Real.cos θ = 1 - 2 * haversineArg φ₁ lam₁ φ₂ lam₂ := by
    rw [InnerProductGeometry.cos_angle, norm_unitSpherePoint, norm_unitSpherePoint, mul_one,
      div_one, inner_unitSpherePoint]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = haversineArg φ₁ lam₁ φ₂ lam₂ := by
    have hhalf := cos_eq_one_sub_two_sin_sq_half θ
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsqrt : Real.sqrt (haversineArg φ₁ lam₁ φ₂ lam₂) = Real.sin (θ / 2) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nonneg]
  have harcsin : Real.arcsin (Real.sin (θ / 2)) = θ / 2 :=
    Real.arcsin_sin (by linarith) (by linarith)
  unfold haversineDist
  rw [hsqrt, harcsin]
  ring

/-- Great-circle distance is nonnegative for `r ≥ 0`. -/
theorem haversineDist_nonneg {r : ℝ} (hr : 0 ≤ r) (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    0 ≤ haversineDist r φ₁ lam₁ φ₂ lam₂ := by
  rw [haversineDist_eq_mul_angle]
  exact mul_nonneg hr (InnerProductGeometry.angle_nonneg _ _)

/-- Great-circle distance from any point to itself is `0`. -/
@[simp]
theorem haversineDist_self (r φ lam : ℝ) : haversineDist r φ lam φ lam = 0 := by
  rw [haversineDist_eq_mul_angle, InnerProductGeometry.angle_self (unitSpherePoint_ne_zero φ lam),
    mul_zero]

/-- Great-circle distance is symmetric. -/
theorem haversineDist_symm (r φ₁ lam₁ φ₂ lam₂ : ℝ) :
    haversineDist r φ₁ lam₁ φ₂ lam₂ = haversineDist r φ₂ lam₂ φ₁ lam₁ := by
  rw [haversineDist_eq_mul_angle, haversineDist_eq_mul_angle, InnerProductGeometry.angle_comm]

/-- Great-circle distance is bounded above by `r * π` for `r ≥ 0`. -/
theorem haversineDist_le_pi_mul {r : ℝ} (hr : 0 ≤ r) (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    haversineDist r φ₁ lam₁ φ₂ lam₂ ≤ r * Real.pi := by
  rw [haversineDist_eq_mul_angle]
  exact mul_le_mul_of_nonneg_left (InnerProductGeometry.angle_le_pi _ _) hr

/-- **Spherical triangle inequality** for the Haversine great-circle distance (`r ≥ 0`). -/
theorem haversineDist_triangle {r : ℝ} (hr : 0 ≤ r) (φ₁ lam₁ φ₂ lam₂ φ₃ lam₃ : ℝ) :
    haversineDist r φ₁ lam₁ φ₃ lam₃ ≤
      haversineDist r φ₁ lam₁ φ₂ lam₂ + haversineDist r φ₂ lam₂ φ₃ lam₃ := by
  rw [haversineDist_eq_mul_angle, haversineDist_eq_mul_angle, haversineDist_eq_mul_angle,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (InnerProductGeometry.angle_le_angle_add_angle
      (unitSpherePoint φ₁ lam₁) (unitSpherePoint φ₂ lam₂) (unitSpherePoint φ₃ lam₃)) hr

/-- Great-circle surface distance is at least the 3D straight-line chord distance on the sphere of
radius `r ≥ 0`. -/
theorem chordDist_le_haversineDist {r : ℝ} (hr : 0 ≤ r) (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    r * dist (unitSpherePoint φ₁ lam₁) (unitSpherePoint φ₂ lam₂) ≤
      haversineDist r φ₁ lam₁ φ₂ lam₂ := by
  set u₁ := unitSpherePoint φ₁ lam₁
  set u₂ := unitSpherePoint φ₂ lam₂
  set θ := InnerProductGeometry.angle u₁ u₂
  have hθ_nonneg : 0 ≤ θ := InnerProductGeometry.angle_nonneg u₁ u₂
  have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u₁ u₂
  have hdist_sq : dist u₁ u₂ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_unitSpherePoint, norm_unitSpherePoint,
      inner_unitSpherePoint]
    have hcos_θ : Real.cos θ = 1 - 2 * haversineArg φ₁ lam₁ φ₂ lam₂ := by
      rw [InnerProductGeometry.cos_angle, norm_unitSpherePoint, norm_unitSpherePoint, mul_one,
        div_one, inner_unitSpherePoint]
    have hhalf := cos_eq_one_sub_two_sin_sq_half θ
    nlinarith
  have hsin_nonneg : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hdist_eq : dist u₁ u₂ = 2 * Real.sin (θ / 2) := by
    have h1 := congrArg Real.sqrt hdist_sq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hsin_nonneg] at h1
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  rw [haversineDist_eq_mul_angle, hdist_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) hr

/-- Geographic Haversine heuristic `n ↦ ENNReal.ofReal (haversineDist r φ_n lam_n φ_t lam_t)`
(`main.tex:334-346`). -/
@[expose]
noncomputable def haversineHeuristic {V : Type*} (r : ℝ) (coord : V → ℝ × ℝ) (t n : V) : ℝ≥0∞ :=
  ENNReal.ofReal (haversineDist r (coord n).1 (coord n).2 (coord t).1 (coord t).2)

/-- On any geographic road network on a sphere of radius `r ≥ 0` whose road-segment lengths are
at least the great-circle distance between their endpoints, `haversineHeuristic` is consistent
(and hence admissible, `main.tex:234, 334-346`). -/
theorem isConsistent_haversine {V : Type*} {G : WeightedDigraph V} {r : ℝ} (hr : 0 ≤ r)
    (coord : V → ℝ × ℝ)
    (hbound : ∀ u v c, G.weight u v = some c →
      ENNReal.ofReal (haversineDist r (coord u).1 (coord u).2 (coord v).1 (coord v).2) ≤
        (c : ℝ≥0∞))
    (t : V) :
    G.IsConsistent t (haversineHeuristic r coord t) := by
  refine ⟨by simp [haversineHeuristic], fun u v c hw => ?_⟩
  unfold haversineHeuristic
  calc
    ENNReal.ofReal (haversineDist r (coord u).1 (coord u).2 (coord t).1 (coord t).2)
        ≤ ENNReal.ofReal
            (haversineDist r (coord u).1 (coord u).2 (coord v).1 (coord v).2 +
              haversineDist r (coord v).1 (coord v).2 (coord t).1 (coord t).2) :=
          ENNReal.ofReal_le_ofReal (haversineDist_triangle hr _ _ _ _ _ _)
    _ = ENNReal.ofReal (haversineDist r (coord u).1 (coord u).2 (coord v).1 (coord v).2) +
          ENNReal.ofReal (haversineDist r (coord v).1 (coord v).2 (coord t).1 (coord t).2) :=
          ENNReal.ofReal_add (haversineDist_nonneg hr _ _ _ _) (haversineDist_nonneg hr _ _ _ _)
    _ ≤ (c : ℝ≥0∞) +
          ENNReal.ofReal (haversineDist r (coord v).1 (coord v).2 (coord t).1 (coord t).2) :=
          add_le_add_left (hbound u v c hw) _

/-- Admissibility of the geographic Haversine heuristic on any spherical road network whose
segment lengths bound great-circle distances (`main.tex:234, 334-346`). -/
theorem isAdmissible_haversine {V : Type*} {G : WeightedDigraph V} {r : ℝ} (hr : 0 ≤ r)
    (coord : V → ℝ × ℝ)
    (hbound : ∀ u v c, G.weight u v = some c →
      ENNReal.ofReal (haversineDist r (coord u).1 (coord u).2 (coord v).1 (coord v).2) ≤
        (c : ℝ≥0∞))
    (t : V) :
    G.IsAdmissible t (haversineHeuristic r coord t) :=
  isAdmissible_of_isConsistent (isConsistent_haversine hr coord hbound t)

end Papers.arxiv_2208_00312
