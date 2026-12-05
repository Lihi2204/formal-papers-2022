module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v1), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralProof
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Metric Polyhedral Realizations, Cut-Trees, and Isometric Planar Edge-Unfoldings

Formalizes the geometric and combinatorial foundations for edge-unfoldings of convex polyhedra in
$\mathbb{R}^3$ (`arXiv:2212.14721v1`, Sections 1–3) under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2212_14721.mkE2`, `Papers.arxiv_2212_14721.det2D`,
  `Papers.arxiv_2212_14721.rot2D`, `Papers.arxiv_2212_14721.rotAbout2D`:
  planar coordinate constructor, $2 \times 2$ determinant, counterclockwise rotation in
  `EuclideanSpace ℝ (Fin 2)`, and the positive-orientation vector rotation characterization
  `Papers.arxiv_2212_14721.rot2D_angle_unit`.
* `Papers.arxiv_2212_14721.PolyhedralRealization`: dual-symmetric metric convex polyhedral
  realization of a combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D` in
  `EuclideanSpace ℝ (Fin 3)`, together with its $3$-polytope `R.polytope`, facial polygons
  `R.faceSet y`, $0$-faces `R.isPolytopeZeroFace_v`, and explicit $1$-skeleton isomorphism
  `R.skeletonIso : M.graph ≃g SimpleGraph.polytopeOneSkeleton R.polytope`.
* `Papers.arxiv_2212_14721.PolyhedralRealization.cornerAngle`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.vertexCurvature`: interior face corner angles
  and vertex curvature ($2\pi$ minus the sum of incident face angles).
* `Papers.arxiv_2212_14721.isCutDart`, `Papers.arxiv_2212_14721.dualCutCompl`,
  `Papers.arxiv_2212_14721.dualCutCompl_connected_of_isAcyclic`: primal cut darts of a
  subgraph `T : SimpleGraph M.Vert`, the dual uncut face graph `dualCutCompl M T`, and proof that
  acyclicity of `T` implies connectedness of `dualCutCompl M T`.
* `Papers.arxiv_2212_14721.IsPlanarUnfolding`, `Papers.arxiv_2212_14721.unfoldedFace`,
  `Papers.arxiv_2212_14721.HasFaceOverlap`,
  `Papers.arxiv_2212_14721.unfolded_ray_rot_along_uncut_fan`: isometric planar edge-unfoldings
  of `(R, T)`, unfolded planar face polygons, interior self-overlap, and the uncut vertex-fan
  ray-rotation formula across consecutive uncut darts at a vertex.

## Source correspondence

* Section 1 & Abstract (lines 126–160): metric convex polyhedron realizations $P \subset
  \mathbb{R}^3$, spanning cut-trees $T$, edge-unfoldings of $P \setminus T$, and planar overlap.
* Section 2 (lines 185–292): Steinitz $1$-skeleton correspondence and unfolding across uncut dual
  hinges.
* Section 3 (lines 295–356): interior face corner angles, vertex curvature (angle gap
  $2\pi - \sum \alpha_i$, line 309), and cumulative planar rotation around an uncut vertex fan.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm

/-! ### 1. 2D Euclidean Helpers (`EuclideanSpace ℝ (Fin 2)`) -/

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 2)` from its two real coordinates. -/
def mkE2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional expansion of `mkE2`. -/
theorem mkE2_def (x y : ℝ) : mkE2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp] theorem mkE2_zero (x y : ℝ) : (mkE2 x y).ofLp 0 = x := rfl

@[simp] theorem mkE2_one (x y : ℝ) : (mkE2 x y).ofLp 1 = y := rfl

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` is equal to `mkE2` of its two coordinates. -/
theorem eq_mkE2 (u : EuclideanSpace ℝ (Fin 2)) : u = mkE2 (u.ofLp 0) (u.ofLp 1) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mkE2_zero_zero : mkE2 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp] theorem mkE2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkE2 x₁ y₁ + mkE2 x₂ y₂ = mkE2 (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> rfl

@[simp] theorem mkE2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkE2 x₁ y₁ - mkE2 x₂ y₂ = mkE2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl

@[simp] theorem mkE2_neg (x y : ℝ) : -mkE2 x y = mkE2 (-x) (-y) := by ext i; fin_cases i <;> rfl

@[simp] theorem mkE2_smul (c x y : ℝ) : c • mkE2 x y = mkE2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

private theorem inner_eq_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp] theorem inner_mkE2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkE2 x₁ y₁, mkE2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_two, mkE2_zero, mkE2_one, mkE2_zero, mkE2_one]

private theorem norm_sq_eq_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem norm_sq_mkE2 (x y : ℝ) : ‖mkE2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_two, mkE2_zero, mkE2_one]

theorem norm_mkE2 (x y : ℝ) : ‖mkE2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mkE2 x y)), norm_sq_mkE2]

/-- Two-dimensional determinant (signed area / planar cross product) of two vectors in
`EuclideanSpace ℝ (Fin 2)`. -/
def det2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- Definitional expansion of `det2D`. -/
theorem det2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := rfl

@[simp] theorem det2D_mkE2 (x₁ y₁ x₂ y₂ : ℝ) :
    det2D (mkE2 x₁ y₁) (mkE2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := rfl

@[simp] theorem det2D_self (u : EuclideanSpace ℝ (Fin 2)) : det2D u u = 0 := by
  simp [det2D_def, mul_comm]

@[simp] theorem det2D_zero_left (v : EuclideanSpace ℝ (Fin 2)) : det2D 0 v = 0 := by
  simp [det2D_def]

@[simp] theorem det2D_zero_right (u : EuclideanSpace ℝ (Fin 2)) : det2D u 0 = 0 := by
  simp [det2D_def]

theorem det2D_swap (u v : EuclideanSpace ℝ (Fin 2)) : det2D v u = -det2D u v := by
  simp only [det2D_def]; ring

@[simp] theorem det2D_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D (c • u) v = c * det2D u v := by
  simp only [det2D_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem det2D_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D u (c • v) = c * det2D u v := by
  simp only [det2D_def, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2D_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2D (u₁ + u₂) v = det2D u₁ v + det2D u₂ v := by
  simp only [det2D_def, PiLp.add_apply]; ring

theorem det2D_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2D u (v₁ + v₂) = det2D u v₁ + det2D u v₂ := by
  simp only [det2D_def, PiLp.add_apply]; ring

theorem det2D_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2D (u₁ - u₂) v = det2D u₁ v - det2D u₂ v := by
  simp only [det2D_def, PiLp.sub_apply]; ring

theorem det2D_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2D u (v₁ - v₂) = det2D u v₁ - det2D u v₂ := by
  simp only [det2D_def, PiLp.sub_apply]; ring

/-- Lagrange's identity in $\mathbb{R}^2$:
$\langle u, u\rangle \langle v, v\rangle - \langle u, v\rangle^2 = (\det(u, v))^2$. -/
theorem inner_mul_inner_sub_sq_eq_det2D_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ = det2D u v ^ 2 := by
  simp only [inner_eq_two, det2D_def]; ring

/-- In $\mathbb{R}^2$, $\sin(\angle(u, v)) \|u\| \|v\| = |\det(u, v)|$. -/
theorem sin_angle_mul_norm_mul_norm_eq_abs_det2D (u v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = |det2D u v| := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, inner_mul_inner_sub_sq_eq_det2D_sq,
    Real.sqrt_sq_eq_abs]

/-- When $\det(u, v) \ge 0$, $\sin(\angle(u, v)) \|u\| \|v\| = \det(u, v)$. -/
theorem sin_angle_mul_norm_mul_norm_eq_det2D {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 ≤ det2D u v) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = det2D u v := by
  rw [sin_angle_mul_norm_mul_norm_eq_abs_det2D, abs_of_nonneg hdet]

/-- Counterclockwise rotation by angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkE2 (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1)
    (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1)

/-- Definitional expansion of `rot2D`. -/
theorem rot2D_def (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ u =
      mkE2 (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1)
        (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) := rfl

@[simp] theorem rot2D_ofLp_zero (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ u).ofLp 0 = Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1 := rfl

@[simp] theorem rot2D_ofLp_one (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ u).ofLp 1 = Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1 := rfl

@[simp] theorem rot2D_zero (u : EuclideanSpace ℝ (Fin 2)) : rot2D 0 u = u := by
  ext i; fin_cases i <;> simp [rot2D]

@[simp] theorem rot2D_map_zero (θ : ℝ) : rot2D θ 0 = 0 := by
  ext i; fin_cases i <;> simp [rot2D]

theorem rot2D_add_right (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ (u + v) = rot2D θ u + rot2D θ v := by ext i; fin_cases i <;> simp [rot2D] <;> ring

theorem rot2D_sub_right (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ (u - v) = rot2D θ u - rot2D θ v := by ext i; fin_cases i <;> simp [rot2D] <;> ring

theorem rot2D_smul (θ : ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ (c • u) = c • rot2D θ u := by ext i; fin_cases i <;> simp [rot2D] <;> ring

/-- Group law for planar rotations: `rot2D (θ₁ + θ₂) u = rot2D θ₁ (rot2D θ₂ u)`. -/
theorem rot2D_add (θ₁ θ₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    rot2D (θ₁ + θ₂) u = rot2D θ₁ (rot2D θ₂ u) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, rot2D_ofLp_zero, rot2D_ofLp_one,
      Real.cos_add, Real.sin_add] <;>
    ring

/-- Planar rotation preserves the inner product. -/
@[simp] theorem inner_rot2D (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot2D θ u, rot2D θ v⟫ = ⟪u, v⟫ := by
  rw [inner_eq_two, inner_eq_two, rot2D_ofLp_zero, rot2D_ofLp_one, rot2D_ofLp_zero,
    rot2D_ofLp_one]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) *
          (Real.cos θ * v.ofLp 0 - Real.sin θ * v.ofLp 1) +
        (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) *
          (Real.sin θ * v.ofLp 0 + Real.cos θ * v.ofLp 1)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) := by
        ring
    _ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by rw [hcs, one_mul]

/-- Planar rotation preserves the Euclidean norm. -/
@[simp]
theorem norm_rot2D (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ‖rot2D θ u‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rot2D θ u)), ← Real.sqrt_sq (norm_nonneg u),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rot2D]

/-- Planar rotation preserves the $2 \times 2$ determinant `det2D`. -/
@[simp]
theorem det2D_rot2D (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D (rot2D θ u) (rot2D θ v) = det2D u v := by
  simp only [det2D_def, rot2D_ofLp_zero, rot2D_ofLp_one]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) *
          (Real.sin θ * v.ofLp 0 + Real.cos θ * v.ofLp 1) -
        (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) *
          (Real.cos θ * v.ofLp 0 - Real.sin θ * v.ofLp 1)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) := by
        ring
    _ = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rw [hcs, one_mul]

/-- Counterclockwise rotation by angle `θ` about a center `c` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotAbout2D (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  c + rot2D θ (p - c)

/-- Definitional expansion of `rotAbout2D`. -/
theorem rotAbout2D_def (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotAbout2D c θ p = c + rot2D θ (p - c) := rfl

@[simp]
theorem rotAbout2D_self (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotAbout2D c θ c = c := by simp [rotAbout2D]

@[simp]
theorem rotAbout2D_zero (c p : EuclideanSpace ℝ (Fin 2)) :
    rotAbout2D c 0 p = p := by simp [rotAbout2D]

theorem rotAbout2D_add (c : EuclideanSpace ℝ (Fin 2)) (θ₁ θ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    rotAbout2D c (θ₁ + θ₂) p = rotAbout2D c θ₁ (rotAbout2D c θ₂ p) := by
  simp [rotAbout2D, rot2D_add]

theorem rotAbout2D_sub_rotAbout2D (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    rotAbout2D c θ p - rotAbout2D c θ q = rot2D θ (p - q) := by
  simp only [rotAbout2D, add_sub_add_left_eq_sub, ← rot2D_sub_right, sub_sub_sub_cancel_right]

/-- Rotation about a center `c` in $\mathbb{R}^2$ is an isometry. -/
@[simp]
theorem dist_rotAbout2D (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (rotAbout2D c θ p) (rotAbout2D c θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, rotAbout2D_sub_rotAbout2D, norm_rot2D]

/-- Polynomial identity relating `rot2D (angle u v) u` and `v` when `0 ≤ det2D u v`:
$(\|u\| \|v\|) \cdot \mathrm{rot}_{2\mathrm{D}}(\angle(u, v), u) = \|u\|^2 \cdot v$. -/
theorem norm_mul_norm_smul_rot2D_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 ≤ det2D u v) :
    (‖u‖ * ‖v‖) • rot2D (InnerProductGeometry.angle u v) u = (‖u‖ ^ 2) • v := by
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
  have hsin := sin_angle_mul_norm_mul_norm_eq_det2D hdet
  rw [inner_eq_two] at hcos
  rw [det2D_def] at hsin
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, rot2D_ofLp_zero, norm_sq_eq_two]
    calc ‖u‖ * ‖v‖ *
          (Real.cos (InnerProductGeometry.angle u v) * u.ofLp 0 -
            Real.sin (InnerProductGeometry.angle u v) * u.ofLp 1)
        = (Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) * u.ofLp 0 -
            (Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) * u.ofLp 1 := by ring
      _ = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * v.ofLp 0 := by rw [hcos, hsin]; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, rot2D_ofLp_one, norm_sq_eq_two]
    calc ‖u‖ * ‖v‖ *
          (Real.sin (InnerProductGeometry.angle u v) * u.ofLp 0 +
            Real.cos (InnerProductGeometry.angle u v) * u.ofLp 1)
        = (Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) * u.ofLp 0 +
            (Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) * u.ofLp 1 := by ring
      _ = (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * v.ofLp 1 := by rw [hcos, hsin]; ring

/-- If `u, v : EuclideanSpace ℝ (Fin 2)` are nonzero with `0 ≤ det2D u v`, then rotating the unit
vector `(‖u‖⁻¹) • u` counterclockwise by `InnerProductGeometry.angle u v` yields `(‖v‖⁻¹) • v`. -/
theorem rot2D_angle_unit {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hdet : 0 ≤ det2D u v) :
    rot2D (InnerProductGeometry.angle u v) (‖u‖⁻¹ • u) = ‖v‖⁻¹ • v := by
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hkey := congrArg ((‖u‖ ^ 2 * ‖v‖)⁻¹ • ·) (norm_mul_norm_smul_rot2D_angle hdet)
  rw [smul_smul, smul_smul] at hkey
  rw [rot2D_smul]
  have h1 : (‖u‖ ^ 2 * ‖v‖)⁻¹ * (‖u‖ * ‖v‖) = ‖u‖⁻¹ := by field_simp
  have h2 : (‖u‖ ^ 2 * ‖v‖)⁻¹ * ‖u‖ ^ 2 = ‖v‖⁻¹ := by field_simp
  rwa [h1, h2] at hkey

/-- If `u, v : EuclideanSpace ℝ (Fin 2)` are nonzero with `0 ≤ det2D u v`, then
`rot2D (InnerProductGeometry.angle u v) u = (‖u‖ / ‖v‖) • v`. -/
theorem rot2D_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hdet : 0 ≤ det2D u v) :
    rot2D (InnerProductGeometry.angle u v) u = (‖u‖ / ‖v‖) • v := by
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have h := congrArg (‖u‖ • ·) (rot2D_angle_unit hu hv hdet)
  rw [← rot2D_smul, smul_smul, mul_inv_cancel₀ hun, one_smul, smul_smul, ← div_eq_mul_inv] at h
  exact h

/-- If `u : EuclideanSpace ℝ (Fin 2)` is nonzero and `0 ≤ det2D u v`, then
`v = (‖v‖ / ‖u‖) • rot2D (InnerProductGeometry.angle u v) u`. -/
theorem eq_smul_rot2D_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hdet : 0 ≤ det2D u v) :
    v = (‖v‖ / ‖u‖) • rot2D (InnerProductGeometry.angle u v) u := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h1 : ‖v‖ / ‖u‖ * (‖u‖ / ‖v‖) = 1 := by field_simp
    rw [rot2D_angle hu hv hdet, smul_smul, h1, one_smul]

/-! ### 2. Metric Convex Polyhedral Realizations (`PolyhedralRealization M`) -/

/-- A dual-symmetric metric convex polyhedral realization of a combinatorial polyhedral map
`M : SimpleGraph.PolyhedralMap D` in `EuclideanSpace ℝ (Fin 3)`. -/
structure PolyhedralRealization {D : Type} [Fintype D] (M : PolyhedralMap D) where
  /-- Vertex coordinates in $\mathbb{R}^3$. -/
  v : M.Vert → EuclideanSpace ℝ (Fin 3)
  /-- Outward face normal functionals in $\mathbb{R}^3$. -/
  f : M.Face → EuclideanSpace ℝ (Fin 3)
  /-- Incident vertex-face pairs satisfy $\langle v(x), f(y)\rangle = 1$. -/
  incident_inner : ∀ x y, M.Incident x y → ⟪v x, f y⟫ = 1
  /-- Non-incident vertex-face pairs satisfy $\langle v(x), f(y)\rangle < 1$. -/
  not_incident_inner : ∀ x y, ¬ M.Incident x y → ⟪v x, f y⟫ < 1
  /-- The primal convex hull equals the intersection of the facial half-spaces. -/
  polytope_eq :
    convexHull ℝ (Set.range v) =
      {p : EuclideanSpace ℝ (Fin 3) | ∀ y : M.Face, ⟪p, f y⟫ ≤ 1}
  /-- The dual convex hull equals the intersection of the vertex half-spaces. -/
  dual_polytope_eq :
    convexHull ℝ (Set.range f) =
      {q : EuclideanSpace ℝ (Fin 3) | ∀ x : M.Vert, ⟪v x, q⟫ ≤ 1}

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- Every `PolyhedralRealization M` witnesses `SimpleGraph.RealizesMap M`. -/
theorem realizesMap (R : PolyhedralRealization M) : RealizesMap M :=
  ⟨R.v, R.f, R.incident_inner, R.not_incident_inner, R.polytope_eq, R.dual_polytope_eq⟩

/-- Any witness of `SimpleGraph.RealizesMap M` yields a `PolyhedralRealization M`. -/
theorem nonempty_of_realizesMap (h : RealizesMap M) : Nonempty (PolyhedralRealization M) :=
  let ⟨v, f, hinc, hninc, hP, hQ⟩ := h
  ⟨⟨v, f, hinc, hninc, hP, hQ⟩⟩

/-- By Steinitz's polyhedral realization theorem, every combinatorial `PolyhedralMap` admits a
metric `PolyhedralRealization` in $\mathbb{R}^3$. -/
theorem nonempty (M : PolyhedralMap D) : Nonempty (PolyhedralRealization M) :=
  nonempty_of_realizesMap (realizesMap_of_reducesToK4 (reducesToK4_of_polyhedralMap M))

/-- Canonical choice of a metric convex polyhedral realization of `M`, witnessing that
`PolyhedralRealization M` is inhabited for every `PolyhedralMap D`. -/
noncomputable def default (M : PolyhedralMap D) : PolyhedralRealization M :=
  (nonempty M).some

/-- Concrete instantiation of `PolyhedralRealization` on the $12$-dart tetrahedral map
`SimpleGraph.tetrahedronMap`. -/
noncomputable def tetrahedronRealization : PolyhedralRealization tetrahedronMap :=
  default tetrahedronMap

/-- The realized convex $3$-polytope $\mathrm{conv}(\mathrm{range}(v)) \subset \mathbb{R}^3$. -/
def polytope : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range R.v)

/-- Definitional expansion of `PolyhedralRealization.polytope`. -/
theorem polytope_def : R.polytope = convexHull ℝ (Set.range R.v) := rfl

/-- Half-space membership characterization of `R.polytope`. -/
theorem mem_polytope_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ R.polytope ↔ ∀ y : M.Face, ⟪p, R.f y⟫ ≤ 1 := by
  change p ∈ convexHull ℝ (Set.range R.v) ↔ _
  rw [R.polytope_eq]; rfl

/-- Every vertex position `R.v x` belongs to `R.polytope`. -/
theorem v_mem_polytope (x : M.Vert) : R.v x ∈ R.polytope :=
  subset_convexHull ℝ (Set.range R.v) ⟨x, rfl⟩

/-- For every vertex `x` and face `y`, $\langle v(x), f(y)\rangle \le 1$. -/
theorem inner_v_f_le_one (x : M.Vert) (y : M.Face) : ⟪R.v x, R.f y⟫ ≤ 1 := by
  by_cases h : M.Incident x y
  · exact (R.incident_inner x y h).le
  · exact (R.not_incident_inner x y h).le

/-- A vertex `x` and face `y` satisfy $\langle v(x), f(y)\rangle = 1$ if and only if they are
incident in `M`. -/
@[simp]
theorem inner_v_f_eq_one_iff (x : M.Vert) (y : M.Face) :
    ⟪R.v x, R.f y⟫ = 1 ↔ M.Incident x y :=
  ⟨fun h ↦ by_contra fun hn ↦ (R.not_incident_inner x y hn).ne h, R.incident_inner x y⟩

/-- The realized $2$-dimensional face polygon of `y : M.Face`, defined as the convex hull of the
positions of all vertices incident to `y`. -/
def faceSet (y : M.Face) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (R.v '' {x : M.Vert | M.Incident x y})

/-- Definitional expansion of `PolyhedralRealization.faceSet`. -/
theorem faceSet_def (y : M.Face) :
    R.faceSet y = convexHull ℝ (R.v '' {x : M.Vert | M.Incident x y}) := rfl

/-- Every vertex `x` incident to face `y` has `R.v x ∈ R.faceSet y`. -/
theorem v_mem_faceSet {x : M.Vert} {y : M.Face} (h : M.Incident x y) :
    R.v x ∈ R.faceSet y :=
  subset_convexHull ℝ _ ⟨x, h, rfl⟩

/-- Every facial polygon `R.faceSet y` is a subset of `R.polytope`. -/
theorem faceSet_subset_polytope (y : M.Face) : R.faceSet y ⊆ R.polytope :=
  convexHull_mono (Set.image_subset_range R.v _)

/-- Every point `p ∈ R.faceSet y` lies on the supporting hyperplane $\langle p, f(y)\rangle = 1$. -/
theorem inner_eq_one_of_mem_faceSet {y : M.Face} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ R.faceSet y) : ⟪p, R.f y⟫ = 1 := by
  have hsub : R.faceSet y ⊆ {q : EuclideanSpace ℝ (Fin 3) | ⟪q, R.f y⟫ = 1} := by
    refine convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact R.incident_inner x y hx) ?_
    intro p₁ hp₁ p₂ hp₂ a b _ _ hab
    change ⟪a • p₁ + b • p₂, R.f y⟫ = 1
    change ⟪p₁, R.f y⟫ = 1 at hp₁
    change ⟪p₂, R.f y⟫ = 1 at hp₂
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp₁, hp₂, ← add_mul, hab,
      one_mul]
  exact hsub hp

private theorem exists_incident_face_not_incident {x₁ x₂ : M.Vert} (hne : x₁ ≠ x₂) :
    ∃ y : M.Face, M.Incident x₁ y ∧ ¬ M.Incident x₂ y := by
  classical
  have hdeg : 3 ≤ M.degree x₁ := M.three_le_degree x₁
  let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = x₁
  have hS_card : S.card = M.degree x₁ := by
    rw [M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [S]
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hv1 : M.vertOf d₁ = x₁ := (Finset.mem_filter.mp hd₁).2
  have hv2 : M.vertOf d₂ = x₁ := (Finset.mem_filter.mp hd₂).2
  have hv3 : M.vertOf d₃ = x₁ := (Finset.mem_filter.mp hd₃).2
  have hf12 : M.faceOf d₁ ≠ M.faceOf d₂ := fun h ↦
    h12 (M.same_vert_same_face_eq (hv1.trans hv2.symm) h)
  have hf13 : M.faceOf d₁ ≠ M.faceOf d₃ := fun h ↦
    h13 (M.same_vert_same_face_eq (hv1.trans hv3.symm) h)
  have hf23 : M.faceOf d₂ ≠ M.faceOf d₃ := fun h ↦
    h23 (M.same_vert_same_face_eq (hv2.trans hv3.symm) h)
  by_contra hno; push Not at hno
  obtain ⟨e₁, he₁u, he₁v, he₁f⟩ := M.exists_shared_edge_of_two_common_verts hf12 hne
    ⟨d₁, hv1, rfl⟩ ⟨d₂, hv2, rfl⟩ (hno _ ⟨d₁, hv1, rfl⟩) (hno _ ⟨d₂, hv2, rfl⟩)
  obtain ⟨e₂, he₂u, he₂v, he₂f⟩ := M.exists_shared_edge_of_two_common_verts hf13 hne
    ⟨d₁, hv1, rfl⟩ ⟨d₃, hv3, rfl⟩ (hno _ ⟨d₁, hv1, rfl⟩) (hno _ ⟨d₃, hv3, rfl⟩)
  have heq : e₁ = e₂ := M.no_parallel e₁ e₂
    (M.vertOf_eq_iff.mp (he₁u.trans he₂u.symm)) (M.vertOf_eq_iff.mp (he₁v.trans he₂v.symm))
  subst heq
  rcases he₁f with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂f with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hf23 (h2.symm.trans h4)
  · exact hf13 (h1.symm.trans h3)
  · exact hf12 (h3.symm.trans h1)
  · exact hf23 (h1.symm.trans h3)

private theorem exists_third_vert_incident_face (y : M.Face) (x₁ x₂ : M.Vert) :
    ∃ x₃ : M.Vert, M.Incident x₃ y ∧ x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
  classical
  let S : Finset D := Finset.univ.filter fun e : D ↦ M.faceOf e = y
  have hS_card : S.card = M.faceSize y := by
    rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp [S]
  have hS3 : 3 ≤ S.card := by have := M.three_le_faceSize y; omega
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hf1 : M.faceOf e₁ = y := (Finset.mem_filter.mp he₁).2
  have hf2 : M.faceOf e₂ = y := (Finset.mem_filter.mp he₂).2
  have hf3 : M.faceOf e₃ = y := (Finset.mem_filter.mp he₃).2
  have hv12 : M.vertOf e₁ ≠ M.vertOf e₂ := fun h ↦
    h12 (M.same_vert_same_face_eq h (hf1.trans hf2.symm))
  have hv13 : M.vertOf e₁ ≠ M.vertOf e₃ := fun h ↦
    h13 (M.same_vert_same_face_eq h (hf1.trans hf3.symm))
  have hv23 : M.vertOf e₂ ≠ M.vertOf e₃ := fun h ↦
    h23 (M.same_vert_same_face_eq h (hf2.trans hf3.symm))
  by_cases h1 : M.vertOf e₁ ≠ x₁ ∧ M.vertOf e₁ ≠ x₂
  · exact ⟨M.vertOf e₁, ⟨e₁, rfl, hf1⟩, h1.1, h1.2⟩
  · by_cases h2 : M.vertOf e₂ ≠ x₁ ∧ M.vertOf e₂ ≠ x₂
    · exact ⟨M.vertOf e₂, ⟨e₂, rfl, hf2⟩, h2.1, h2.2⟩
    · refine ⟨M.vertOf e₃, ⟨e₃, rfl, hf3⟩, ?_, ?_⟩ <;> push Not at h1 h2 <;> intro h3
      · by_cases h1a : M.vertOf e₁ = x₁
        · exact hv13 (h1a.trans h3.symm)
        · by_cases h2a : M.vertOf e₂ = x₁
          · exact hv23 (h2a.trans h3.symm)
          · exact hv12 ((h1 h1a).trans (h2 h2a).symm)
      · by_cases h1a : M.vertOf e₁ = x₁
        · by_cases h2a : M.vertOf e₂ = x₁
          · exact hv12 (h1a.trans h2a.symm)
          · exact hv23 ((h2 h2a).trans h3.symm)
        · exact hv13 ((h1 h1a).trans h3.symm)

/-- The vertex coordinate map `R.v` is injective. -/
theorem v_injective : Function.Injective R.v := fun x₁ x₂ hEq ↦ by
  by_contra hne
  obtain ⟨y, hy1, hy2⟩ := exists_incident_face_not_incident hne
  have h1 := R.incident_inner x₁ y hy1
  have h2 := R.not_incident_inner x₂ y hy2
  rw [hEq] at h1; linarith

private theorem supp_weights_zero {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))} {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hpc : ℓ p = c) (hle : ∀ u ∈ S, ℓ u ≤ c) :
    ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
      (∀ u ∈ S, 0 ≤ w u) ∧ (∑ u ∈ S, w u = 1) ∧
      (∑ u ∈ S, w u • u = p) ∧ (∀ u ∈ S, ℓ u < c → w u = 0) := by
  obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.mp hp
  have hmap : ℓ p = ∑ u ∈ S, w u * ℓ u := by
    rw [← hwp, map_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]
  have hdiff0 : ∑ u ∈ S, w u * (c - ℓ u) = 0 := by
    calc ∑ u ∈ S, w u * (c - ℓ u)
        = (∑ u ∈ S, w u) * c - ∑ u ∈ S, w u * ℓ u := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hw1, one_mul, ← hmap, hpc, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
    mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hle u hu))).mp hdiff0
  exact ⟨w, hw0, hw1, hwp, fun u hu hlt ↦
    (mul_eq_zero.mp (hterm u hu)).resolve_right (sub_pos.mpr hlt).ne'⟩

/-- The facial polygon `R.faceSet y` equals the intersection of `R.polytope` with the supporting
hyperplane $\langle p, f(y)\rangle = 1$. -/
private theorem exposed_face_eq_convexHull {P : M.Vert → Prop}
    (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (heq : ∀ x, P x → ℓ (R.v x) = c) (hlt : ∀ x, ¬ P x → ℓ (R.v x) < c) :
    (∀ p ∈ R.polytope, ℓ p ≤ c) ∧
      {p ∈ R.polytope | ℓ p = c} = convexHull ℝ (R.v '' {x : M.Vert | P x}) := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have hle_v : ∀ x : M.Vert, ℓ (R.v x) ≤ c := fun x ↦
    if hP : P x then (heq x hP).le else (hlt x hP).le
  have hle_all : ∀ p ∈ R.polytope, ℓ p ≤ c :=
    convexHull_min (by rintro _ ⟨x, rfl⟩; exact hle_v x) (convex_halfSpace_le ℓ.isLinear c)
  refine ⟨hle_all, Set.Subset.antisymm ?_ ?_⟩
  · rintro p ⟨hp, hpc⟩
    have hp_fin : p ∈ convexHull ℝ ((Finset.univ.image R.v : Finset _) : Set _) := by
      simpa [polytope, Finset.coe_image] using hp
    have hle_u : ∀ u ∈ Finset.univ.image R.v, ℓ u ≤ c := fun u hu ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact hle_v x
    obtain ⟨w, hw0, hw1, hwp, hwz⟩ := supp_weights_zero hp_fin hpc hle_u
    let FP : Finset (EuclideanSpace ℝ (Fin 3)) :=
      (Finset.univ.filter fun x : M.Vert ↦ P x).image R.v
    have hFP_sub : FP ⊆ Finset.univ.image R.v :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hw_zero_outside : ∀ u ∈ Finset.univ.image R.v, u ∉ FP → w u = 0 := fun u hu hnot ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hnP : ¬ P x := fun hP ↦
        hnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hP⟩, rfl⟩)
      exact hwz (R.v x) hu (hlt x hnP)
    have hp_FP : p ∈ convexHull ℝ (FP : Set (EuclideanSpace ℝ (Fin 3))) :=
      Finset.mem_convexHull'.mpr ⟨w, fun u hu ↦ hw0 u (hFP_sub hu),
        by rw [← hw1, ← Finset.sum_subset hFP_sub (fun u hu hnot ↦ hw_zero_outside u hu hnot)],
        by rw [← hwp, ← Finset.sum_subset hFP_sub (fun u hu hnot ↦ by
          rw [hw_zero_outside u hu hnot, zero_smul])]⟩
    have hFP_coe : (FP : Set (EuclideanSpace ℝ (Fin 3))) = R.v '' {x : M.Vert | P x} := by
      ext u; simp [FP]
    rwa [hFP_coe] at hp_FP
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨R.v_mem_polytope x, heq x hx⟩
    · intro p₁ ⟨hp₁, hc₁⟩ p₂ ⟨hp₂, hc₂⟩ a b ha hb hab
      refine ⟨(convex_convexHull ℝ _) hp₁ hp₂ ha hb hab, ?_⟩
      change ℓ (a • p₁ + b • p₂) = c
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc₁, hc₂, ← add_mul, hab, one_mul]

/-- The facial polygon `R.faceSet y` equals the intersection of `R.polytope` with the supporting
hyperplane $\langle p, f(y)\rangle = 1$. -/
theorem faceSet_eq_inter_hyperplane (y : M.Face) :
    R.faceSet y = {p ∈ R.polytope | ⟪p, R.f y⟫ = 1} := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (R.f y)
  have hℓ : ∀ p : EuclideanSpace ℝ (Fin 3), ℓ p = ⟪p, R.f y⟫ := fun p ↦ by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have h := (R.exposed_face_eq_convexHull (P := fun x ↦ M.Incident x y) ℓ 1
    (fun x hx ↦ by rw [hℓ]; exact R.incident_inner x y hx)
    (fun x hx ↦ by rw [hℓ]; exact R.not_incident_inner x y hx)).2
  simpa [faceSet_def, hℓ] using h.symm

private theorem exists_closedBall_subset_polytope :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ R.polytope := by
  classical
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let r : ℝ := 1 / (1 + ∑ y : M.Face, ‖R.f y‖)
  have hsum : 0 ≤ ∑ y : M.Face, ‖R.f y‖ := Finset.sum_nonneg fun y _ ↦ norm_nonneg (R.f y)
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  refine ⟨r, hr_pos, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rw [R.mem_polytope_iff]
  intro y
  have hle : ‖R.f y‖ ≤ ∑ z : M.Face, ‖R.f z‖ :=
    Finset.single_le_sum (fun z _ ↦ norm_nonneg (R.f z)) (Finset.mem_univ y)
  have hden : 0 < 1 + ∑ z : M.Face, ‖R.f z‖ := by linarith [norm_nonneg (R.f y)]
  calc ⟪p, R.f y⟫ ≤ ‖p‖ * ‖R.f y‖ := real_inner_le_norm p (R.f y)
    _ ≤ r * (1 + ∑ z : M.Face, ‖R.f z‖) :=
      mul_le_mul hp (by linarith) (norm_nonneg _) hr_pos.le
    _ = 1 := one_div_mul_cancel hden.ne'

/-- `R.polytope` is a convex $3$-polytope (`SimpleGraph.IsConvexThreePolytope R.polytope`). -/
theorem isConvexThreePolytope : IsConvexThreePolytope R.polytope := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  obtain ⟨r, hr_pos, hball⟩ := R.exists_closedBall_subset_polytope
  refine ⟨Finset.univ.image R.v, by simp [polytope, Finset.coe_image], ?_⟩
  have hspan_top : vectorSpan ℝ R.polytope = ⊤ := by
    rw [eq_top_iff]
    intro u _
    by_cases hu : u = 0
    · rw [hu]; exact Submodule.zero_mem _
    · have h0P : (0 : EuclideanSpace ℝ (Fin 3)) ∈ R.polytope :=
        hball (Metric.mem_closedBall_self hr_pos.le)
      let s : ℝ := r / ‖u‖
      have hs_pos : 0 < s := div_pos hr_pos (norm_pos_iff.mpr hu)
      have hsuP : s • u ∈ R.polytope := hball (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
          div_mul_cancel₀ _ (norm_pos_iff.mpr hu).ne'])
      have hmem : s • u ∈ vectorSpan ℝ R.polytope := by
        simpa using vsub_mem_vectorSpan ℝ hsuP h0P
      have hEq : u = s⁻¹ • (s • u) := by
        rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
      rw [hEq]; exact Submodule.smul_mem _ _ hmem
  rw [hspan_top, finrank_top, finrank_euclideanSpace_fin]

/-- Every vertex position `R.v x` is a $0$-face of `R.polytope`. -/
theorem isPolytopeZeroFace_v (x : M.Vert) : IsPolytopeZeroFace R.polytope (R.v x) := by
  classical
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let Fx : Finset M.Face := Finset.univ.filter fun y : M.Face ↦ M.Incident x y
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∑ y ∈ Fx, R.f y)
  have hℓ_apply : ∀ p : EuclideanSpace ℝ (Fin 3), ℓ p = ∑ y ∈ Fx, ⟪p, R.f y⟫ := fun p ↦ by
    simp only [ℓ, InnerProductSpace.toDual_apply_apply, sum_inner]
    exact Finset.sum_congr rfl fun y _ ↦ real_inner_comm p (R.f y)
  have hℓ_x : ℓ (R.v x) = (Fx.card : ℝ) := by
    rw [hℓ_apply,
      Finset.sum_congr rfl fun y hy ↦ R.incident_inner x y (Finset.mem_filter.mp hy).2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hℓ_lt : ∀ x' : M.Vert, x' ≠ x → ℓ (R.v x') < (Fx.card : ℝ) := fun x' hx' ↦ by
    obtain ⟨y₀, hy₀x, hy₀x'⟩ := exists_incident_face_not_incident hx'.symm
    have hy₀_mem : y₀ ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀x⟩
    rw [hℓ_apply]
    simpa using Finset.sum_lt_sum (fun y _ ↦ R.inner_v_f_le_one x' y)
      ⟨y₀, hy₀_mem, R.not_incident_inner x' y₀ hy₀x'⟩
  have hFx_pos : 0 < Fx.card := by
    obtain ⟨d, hd⟩ := Quotient.exists_rep x
    exact Finset.card_pos.mpr
      ⟨M.faceOf d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, rfl⟩⟩
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    have h1 := hℓ_x; rw [h0] at h1; simp at h1
    have : (0 : ℝ) < (Fx.card : ℝ) := Nat.cast_pos.mpr hFx_pos
    linarith
  have hexp := R.exposed_face_eq_convexHull (P := fun x' ↦ x' = x) ℓ (Fx.card : ℝ)
    (fun _ hEq ↦ hEq ▸ hℓ_x) hℓ_lt
  rw [isPolytopeZeroFace_iff, isSupportingHyperplaneFace_iff]
  refine ⟨ℓ, (Fx.card : ℝ), hℓ_ne, hexp.1, ?_⟩
  rw [hexp.2]
  have himg : R.v '' {x' : M.Vert | x' = x} = {R.v x} := by ext p; simp
  rw [himg, convexHull_singleton]

/-- The map `x ↦ ⟨R.v x, R.isPolytopeZeroFace_v x⟩` is a bijection onto the $0$-faces of
`R.polytope`. -/
theorem bijective_zeroFaceMap :
    Function.Bijective (fun x : M.Vert ↦
      (⟨R.v x, R.isPolytopeZeroFace_v x⟩ :
        {p : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace R.polytope p})) :=
  ⟨fun _ _ h ↦ R.v_injective (congrArg Subtype.val h), fun ⟨_, hp⟩ ↦
    let ⟨x, hx⟩ := extremePoints_convexHull_subset hp.mem_extremePoints
    ⟨x, Subtype.ext hx⟩⟩

/-- Explicit equivalence between `M.Vert` and the $0$-faces of `R.polytope`. -/
noncomputable def zeroFaceEquiv :
    M.Vert ≃ {p : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace R.polytope p} :=
  Equiv.ofBijective (fun x : M.Vert ↦ ⟨R.v x, R.isPolytopeZeroFace_v x⟩) R.bijective_zeroFaceMap

@[simp]
theorem zeroFaceEquiv_coe (x : M.Vert) : (R.zeroFaceEquiv x).1 = R.v x := rfl

/-- Explicit graph isomorphism `M.graph ≃g SimpleGraph.polytopeOneSkeleton R.polytope` sending each
combinatorial vertex `x : M.Vert` to `⟨R.v x, R.isPolytopeZeroFace_v x⟩`. -/
noncomputable def skeletonIso : M.graph ≃g polytopeOneSkeleton R.polytope where
  toEquiv := R.zeroFaceEquiv
  map_rel_iff' := fun {x₁ x₂} ↦ by
    classical
    let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
    let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
    obtain ⟨r, hr_pos, hball⟩ := R.exists_closedBall_subset_polytope
    rw [polytopeOneSkeleton_adj]
    change IsPolytopeOneFace R.polytope (R.v x₁) (R.v x₂) ↔ M.graph.Adj x₁ x₂
    constructor
    · intro h1face
      rw [isPolytopeOneFace_iff, isSupportingHyperplaneFace_iff] at h1face
      rcases h1face with ⟨hne_v, ℓ, c, hℓne, hℓ_le, hseg_eq⟩
      have hx12 : x₁ ≠ x₂ := fun h ↦ hne_v (congrArg R.v h)
      let q₀ : EuclideanSpace ℝ (Fin 3) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ℓ
      have hℓ_eq : ∀ p : EuclideanSpace ℝ (Fin 3), ℓ p = ⟪p, q₀⟫ := fun p ↦ by
        rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
          LinearIsometryEquiv.apply_symm_apply]
      have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hℓne (by ext p; rw [hℓ_eq, h0, inner_zero_right]; rfl)
      have hc_pos : 0 < c := by
        have hmem : (r / ‖q₀‖) • q₀ ∈ R.polytope := hball (by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr_pos.le (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_pos_iff.mpr hq₀_ne).ne'])
        have h1 := hℓ_le _ hmem
        rw [hℓ_eq, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
        have hpos : 0 < r / ‖q₀‖ * ‖q₀‖ ^ 2 := by positivity
        linarith
      let q : EuclideanSpace ℝ (Fin 3) := (1 / c) • q₀
      have hq_fin : q ∈ convexHull ℝ ((Finset.univ.image R.f : Finset _) : Set _) := by
        have hq_mem : q ∈ convexHull ℝ (Set.range R.f) := by
          rw [R.dual_polytope_eq]; intro x; dsimp only [q]
          rw [real_inner_smul_right, ← hℓ_eq, one_div, inv_mul_le_iff₀ hc_pos, mul_one]
          exact hℓ_le (R.v x) (R.v_mem_polytope x)
        simpa [Finset.coe_image] using hq_mem
      obtain ⟨w, hw0, hw1, hwq⟩ := Finset.mem_convexHull'.mp hq_fin
      have hq_v1 : ⟪R.v x₁, q⟫ = 1 := by
        have h1 : R.v x₁ ∈ {p ∈ R.polytope | ℓ p = c} :=
          hseg_eq ▸ left_mem_segment ℝ (R.v x₁) (R.v x₂)
        dsimp only [q]; rw [real_inner_smul_right, ← hℓ_eq, h1.2, one_div_mul_cancel hc_pos.ne']
      have hq_v2 : ⟪R.v x₂, q⟫ = 1 := by
        have h2 : R.v x₂ ∈ {p ∈ R.polytope | ℓ p = c} :=
          hseg_eq ▸ right_mem_segment ℝ (R.v x₁) (R.v x₂)
        dsimp only [q]; rw [real_inner_smul_right, ← hℓ_eq, h2.2, one_div_mul_cancel hc_pos.ne']
      have hinc_of_pos : ∀ (x : M.Vert) (y : M.Face),
          ⟪R.v x, q⟫ = 1 → R.f y ∈ Finset.univ.image R.f → 0 < w (R.f y) → M.Incident x y := by
        intro x y hxq hu hwu
        by_contra hnI
        have hle_all : ∀ z ∈ Finset.univ.image R.f, w z * ⟪R.v x, z⟫ ≤ w z := fun z hz ↦ by
          obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hz
          exact mul_le_of_le_one_right (hw0 _ hz) (R.inner_v_f_le_one x y')
        have hsum_lt := Finset.sum_lt_sum hle_all
          ⟨R.f y, hu, mul_lt_of_lt_one_right hwu (R.not_incident_inner x y hnI)⟩
        have hinner_eq : ⟪R.v x, q⟫ = ∑ z ∈ Finset.univ.image R.f, w z * ⟪R.v x, z⟫ := by
          rw [← hwq, inner_sum]; exact Finset.sum_congr rfl fun z _ ↦ by rw [real_inner_smul_right]
        linarith
      have hsupp_inc : ∀ u ∈ Finset.univ.image R.f, 0 < w u →
          ∃ y : M.Face, R.f y = u ∧ M.Incident x₁ y ∧ M.Incident x₂ y := fun u hu hwu ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨y, rfl, hinc_of_pos x₁ y hq_v1 hu hwu, hinc_of_pos x₂ y hq_v2 hu hwu⟩
      let supp : Finset (EuclideanSpace ℝ (Fin 3)) :=
        (Finset.univ.image R.f).filter fun u ↦ 0 < w u
      have hsupp_ne : supp.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : ∑ u ∈ Finset.univ.image R.f, w u = 0 := Finset.sum_eq_zero fun u hu ↦ by
          have hnot : u ∉ supp := hempty ▸ Finset.notMem_empty u
          exact le_antisymm (by_contra fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨hu, not_le.mp hgt⟩))
            (hw0 u hu)
        linarith
      by_cases htwo : 1 < supp.card
      · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp htwo
        obtain ⟨y₁, hy₁, hx1y1, hx2y1⟩ :=
          hsupp_inc u₁ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₁).2
        obtain ⟨y₂, hy₂, hx1y2, hx2y2⟩ :=
          hsupp_inc u₂ (Finset.mem_filter.mp hu₂).1 (Finset.mem_filter.mp hu₂).2
        have hy12 : y₁ ≠ y₂ := fun h ↦ hu12 (hy₁.symm.trans (h ▸ hy₂))
        obtain ⟨d, hd1, hd2, _⟩ :=
          M.exists_shared_edge_of_two_common_verts hy12 hx12 hx1y1 hx1y2 hx2y1 hx2y2
        exact M.graph_adj_iff.mpr ⟨hx12, d, hd1, hd2⟩
      · exfalso
        have hcard1 : supp.card = 1 := by have := Finset.card_pos.mpr hsupp_ne; omega
        obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hu₀_mem : u₀ ∈ supp := hu₀_eq ▸ Finset.mem_singleton_self u₀
        have hu₀_img : u₀ ∈ Finset.univ.image R.f := (Finset.mem_filter.mp hu₀_mem).1
        obtain ⟨y₀, hy₀_eq, _, _⟩ := hsupp_inc u₀ hu₀_img (Finset.mem_filter.mp hu₀_mem).2
        have hw_zero : ∀ u ∈ Finset.univ.image R.f, u ≠ u₀ → w u = 0 := fun u hu hne ↦ by
          by_contra hnz
          have hmem : u ∈ supp :=
            Finset.mem_filter.mpr ⟨hu, lt_of_le_of_ne (hw0 u hu) (Ne.symm hnz)⟩
          rw [hu₀_eq, Finset.mem_singleton] at hmem; exact hne hmem
        have hwu0 : w u₀ = 1 := by
          rw [← hw1, ← Finset.add_sum_erase _ w hu₀_img,
            Finset.sum_eq_zero fun u hu ↦ hw_zero u (Finset.mem_of_mem_erase hu)
              (Finset.ne_of_mem_erase hu), add_zero]
        have hq_eq_f : q = R.f y₀ := by
          rw [← hwq, ← Finset.add_sum_erase _ (fun u ↦ w u • u) hu₀_img, hwu0, one_smul,
            Finset.sum_eq_zero fun u hu ↦ by
              rw [hw_zero u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), zero_smul],
            add_zero, hy₀_eq]
        obtain ⟨x₃, hx3_inc, hx31, hx32⟩ := exists_third_vert_incident_face y₀ x₁ x₂
        have hℓ_x3 : ℓ (R.v x₃) = c := by
          have h1 : ⟪R.v x₃, q⟫ = 1 := by rw [hq_eq_f]; exact R.incident_inner x₃ y₀ hx3_inc
          dsimp only [q] at h1
          rw [real_inner_smul_right, ← hℓ_eq, one_div, inv_mul_eq_one₀ hc_pos.ne'] at h1
          exact h1.symm
        have hx3_seg : R.v x₃ ∈ segment ℝ (R.v x₁) (R.v x₂) :=
          hseg_eq ▸ ⟨R.v_mem_polytope x₃, hℓ_x3⟩
        rcases hx3_seg with ⟨a, b, ha, hb, hab, hcomb⟩
        have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ by
          have hb1 : b = 1 := by linarith
          rw [← ha0, hb1, zero_smul, one_smul, zero_add] at hcomb
          exact hx32 (R.v_injective hcomb.symm)
        have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
          have ha1 : a = 1 := by linarith
          rw [ha1, ← hb0, zero_smul, one_smul, add_zero] at hcomb
          exact hx31 (R.v_injective hcomb.symm)
        have hEq := (R.isPolytopeZeroFace_v x₃).mem_extremePoints.2 (R.v_mem_polytope x₁)
          (R.v_mem_polytope x₂) ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
        exact hx31 (R.v_injective hEq.symm)
    · intro hadj
      obtain ⟨hx12, d, hd1, hd2⟩ := M.graph_adj_iff.mp hadj
      let y₁ : M.Face := M.faceOf d
      let y₂ : M.Face := M.faceOf (M.inv d)
      have hy12 : y₁ ≠ y₂ := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp h)
      have h11 : M.Incident x₁ y₁ := ⟨d, hd1, rfl⟩
      have h21 : M.Incident x₂ y₁ := hd2 ▸ M.incident_vertOf_inv_faceOf d
      have h12 : M.Incident x₁ y₂ := hd1 ▸ M.incident_vertOf_faceOf_inv d
      have h22 : M.Incident x₂ y₂ := ⟨M.inv d, hd2, rfl⟩
      let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (R.f y₁ + R.f y₂)
      have hℓ_apply : ∀ p : EuclideanSpace ℝ (Fin 3), ℓ p = ⟪p, R.f y₁⟫ + ⟪p, R.f y₂⟫ := fun p ↦ by
        simp only [ℓ, InnerProductSpace.toDual_apply_apply, inner_add_left]
        rw [real_inner_comm (R.f y₁), real_inner_comm (R.f y₂)]
      have hℓ_x1 : ℓ (R.v x₁) = 2 := by
        rw [hℓ_apply, R.incident_inner x₁ y₁ h11, R.incident_inner x₁ y₂ h12]; norm_num
      have hℓ_x2 : ℓ (R.v x₂) = 2 := by
        rw [hℓ_apply, R.incident_inner x₂ y₁ h21, R.incident_inner x₂ y₂ h22]; norm_num
      have hℓ_lt : ∀ x : M.Vert, ¬ (x = x₁ ∨ x = x₂) → ℓ (R.v x) < 2 := fun x hnot ↦ by
        push Not at hnot
        rcases hnot with ⟨hx1, hx2⟩
        rw [hℓ_apply]
        by_cases hIx1 : M.Incident x y₁
        · have hIx2 : ¬ M.Incident x y₂ := fun hI ↦ by
            rcases M.common_verts_subsingleton_or_pair hy12 h11 h12 h21 h22 hIx1 hI with
              h | h | h
            · exact hx12 h
            · exact hx1 h.symm
            · exact hx2 h.symm
          linarith [R.incident_inner x y₁ hIx1, R.not_incident_inner x y₂ hIx2]
        · linarith [R.not_incident_inner x y₁ hIx1, R.inner_v_f_le_one x y₂]
      have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
        have h1 := hℓ_x1; rw [h0] at h1; simp at h1
      have hexp := R.exposed_face_eq_convexHull (P := fun x ↦ x = x₁ ∨ x = x₂) ℓ 2
        (fun x hx ↦ hx.elim (fun h ↦ h ▸ hℓ_x1) (fun h ↦ h ▸ hℓ_x2)) hℓ_lt
      rw [isPolytopeOneFace_iff, isSupportingHyperplaneFace_iff]
      refine ⟨fun h ↦ hx12 (R.v_injective h), ℓ, 2, hℓ_ne, hexp.1, ?_⟩
      rw [hexp.2]
      have himg : R.v '' {x : M.Vert | x = x₁ ∨ x = x₂} = {R.v x₁, R.v x₂} := by
        ext p; aesop
      rw [himg, convexHull_pair]

@[simp]
theorem skeletonIso_coe (x : M.Vert) : (R.skeletonIso x).1 = R.v x := rfl

/-- The $1$-skeleton of `R.polytope` is isomorphic to `M.graph`. -/
theorem nonempty_skeletonIso : Nonempty (M.graph ≃g polytopeOneSkeleton R.polytope) :=
  ⟨R.skeletonIso⟩

end PolyhedralRealization

/-! ### 3. Corner Angles and Vertex Curvature (`Section 3`, line 309) -/

section CornerAnglesAndCurvature

variable {D : Type} [Fintype D] (M : PolyhedralMap D)

/-- The incoming boundary neighbor vertex at corner dart `d`, namely `M.vertOf (M.inv d)`. -/
def prevCornerVert (d : D) : M.Vert :=
  M.vertOf (M.inv d)

/-- Definitional expansion of `prevCornerVert`. -/
theorem prevCornerVert_def (d : D) : prevCornerVert M d = M.vertOf (M.inv d) := rfl

/-- The outgoing boundary neighbor vertex at corner dart `d`, namely
`M.vertOf (M.inv (M.rot d))` (`= M.vertOf (M.faceRot d)`). -/
def nextCornerVert (d : D) : M.Vert :=
  M.vertOf (M.inv (M.rot d))

/-- Definitional expansion of `nextCornerVert`. -/
theorem nextCornerVert_def (d : D) : nextCornerVert M d = M.vertOf (M.inv (M.rot d)) := rfl

/-- Rotating to the next dart `M.rot d` around `M.vertOf d` sends `prevCornerVert` to
`nextCornerVert`. -/
@[simp]
theorem prevCornerVert_rot (d : D) : prevCornerVert M (M.rot d) = nextCornerVert M d := rfl

/-- `nextCornerVert M d` equals `M.vertOf (M.faceRot d)`. -/
theorem nextCornerVert_eq_vertOf_faceRot (d : D) :
    nextCornerVert M d = M.vertOf (M.faceRot d) := rfl

/-- The incoming corner neighbor `prevCornerVert M d` is distinct from the corner vertex
`M.vertOf d`. -/
theorem prevCornerVert_ne_vertOf (d : D) : prevCornerVert M d ≠ M.vertOf d :=
  M.vertOf_inv_ne d

/-- The outgoing corner neighbor `nextCornerVert M d` is distinct from the corner vertex
`M.vertOf d`. -/
theorem nextCornerVert_ne_vertOf (d : D) : nextCornerVert M d ≠ M.vertOf d := by
  rw [nextCornerVert_def, ← M.vertOf_rot d]
  exact M.vertOf_inv_ne (M.rot d)

/-- `prevCornerVert M d` is incident to the corner face `M.faceOf d`. -/
theorem incident_prevCornerVert_faceOf (d : D) :
    M.Incident (prevCornerVert M d) (M.faceOf d) :=
  M.incident_vertOf_inv_faceOf d

/-- `nextCornerVert M d` is incident to the corner face `M.faceOf d`. -/
theorem incident_nextCornerVert_faceOf (d : D) :
    M.Incident (nextCornerVert M d) (M.faceOf d) :=
  ⟨M.faceRot d, rfl, M.faceOf_faceRot d⟩

/-- The map `k ↦ (M.rot ^ k) d₀` is injective on `Finset.range (M.degree (M.vertOf d₀))`. -/
theorem injOn_rot_pow_range_degree (d₀ : D) :
    Set.InjOn (fun k : ℕ ↦ (M.rot ^ k) d₀) (Finset.range (M.degree (M.vertOf d₀))) := by
  have hlen : (permCycleList M.rot d₀).length = M.degree (M.vertOf d₀) := by
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hnodup := permCycleList_nodup M.rot d₀
  rw [List.nodup_iff_injective_getElem] at hnodup
  intro i hi j hj hEq
  rw [Finset.mem_coe, Finset.mem_range, ← hlen] at hi hj
  have hget : (permCycleList M.rot d₀)[i]'hi = (permCycleList M.rot d₀)[j]'hj := by
    simpa [permCycleList_getElem] using hEq
  exact congrArg Fin.val (@hnodup ⟨i, hi⟩ ⟨j, hj⟩ hget)

/-- Classical decidable equality on `M.Vert`, scoped to `Papers.arxiv_2212_14721`. -/
noncomputable scoped instance instDecidableEqVert : DecidableEq M.Vert :=
  Classical.decEq M.Vert

/-- The set of darts incident to vertex `x = M.vertOf d₀` equals the image of
`Finset.range (M.degree x)` under `k ↦ (M.rot ^ k) d₀`. -/
theorem filter_vertOf_eq_image_range [DecidableEq D] {d₀ : D} {x : M.Vert}
    (hd₀ : M.vertOf d₀ = x) :
    Finset.univ.filter (fun d : D ↦ M.vertOf d = x) =
      (Finset.range (M.degree x)).image (fun k : ℕ ↦ (M.rot ^ k) d₀) := by
  subst hd₀
  have hlen : (permCycleList M.rot d₀).length = M.degree (M.vertOf d₀) := by
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  rw [← hlen, M.vertOf_eq_iff]
  have hsc : M.rot.SameCycle e d₀ ↔ M.rot.SameCycle d₀ e :=
    ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  rw [hsc, ← mem_permCycleList_iff, List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk, hke⟩ ↦ ⟨k, hk, (permCycleList_getElem M.rot d₀ k hk).symm.trans hke⟩,
    fun ⟨k, hk, hke⟩ ↦ ⟨k, hk, (permCycleList_getElem M.rot d₀ k hk).trans hke⟩⟩

/-- Rewrites a sum over `{d : D | M.vertOf d = x}` as a sum over the cyclic vertex orbit
`(M.rot ^ k) d₀` for `k ∈ Finset.range (M.degree x)`. -/
theorem sum_filter_vertOf_eq_sum_range_degree {β : Type*} [AddCommMonoid β]
    (g : D → β) {d₀ : D} {x : M.Vert} (hd₀ : M.vertOf d₀ = x) :
    ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = x), g d =
      ∑ k ∈ Finset.range (M.degree x), g ((M.rot ^ k) d₀) := by
  classical
  subst hd₀
  rw [filter_vertOf_eq_image_range M rfl,
    Finset.sum_image (injOn_rot_pow_range_degree M d₀)]

namespace PolyhedralRealization

variable {M} (R : PolyhedralRealization M)
include R

/-- The incoming 3D corner edge vector `R.v (prevCornerVert M d) - R.v (M.vertOf d)` at dart `d`. -/
def prevCornerVec (d : D) : EuclideanSpace ℝ (Fin 3) :=
  R.v (prevCornerVert M d) - R.v (M.vertOf d)

/-- Definitional expansion of `PolyhedralRealization.prevCornerVec`. -/
theorem prevCornerVec_def (d : D) :
    R.prevCornerVec d = R.v (prevCornerVert M d) - R.v (M.vertOf d) := rfl

/-- The outgoing 3D corner edge vector `R.v (nextCornerVert M d) - R.v (M.vertOf d)` at dart `d`. -/
def nextCornerVec (d : D) : EuclideanSpace ℝ (Fin 3) :=
  R.v (nextCornerVert M d) - R.v (M.vertOf d)

/-- Definitional expansion of `PolyhedralRealization.nextCornerVec`. -/
theorem nextCornerVec_def (d : D) :
    R.nextCornerVec d = R.v (nextCornerVert M d) - R.v (M.vertOf d) := rfl

/-- Advancing from `d` to `M.rot d` around `M.vertOf d` sends `prevCornerVec` to
`nextCornerVec`. -/
@[simp]
theorem prevCornerVec_rot (d : D) : R.prevCornerVec (M.rot d) = R.nextCornerVec d := by
  simp [prevCornerVec_def, nextCornerVec_def]

/-- The incoming corner edge vector `R.prevCornerVec d` is nonzero. -/
theorem prevCornerVec_ne_zero (d : D) : R.prevCornerVec d ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ prevCornerVert_ne_vertOf M d (R.v_injective h)

/-- The outgoing corner edge vector `R.nextCornerVec d` is nonzero. -/
theorem nextCornerVec_ne_zero (d : D) : R.nextCornerVec d ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ nextCornerVert_ne_vertOf M d (R.v_injective h)

/-- The interior face angle at corner dart `d`, defined as the Euclidean angle between
`R.prevCornerVec d` and `R.nextCornerVec d`. -/
noncomputable def cornerAngle (d : D) : ℝ :=
  InnerProductGeometry.angle (R.prevCornerVec d) (R.nextCornerVec d)

/-- Definitional expansion of `PolyhedralRealization.cornerAngle`. -/
theorem cornerAngle_def (d : D) :
    R.cornerAngle d = InnerProductGeometry.angle (R.prevCornerVec d) (R.nextCornerVec d) := rfl

/-- Every interior corner angle is nonnegative. -/
theorem cornerAngle_nonneg (d : D) : 0 ≤ R.cornerAngle d :=
  InnerProductGeometry.angle_nonneg _ _

/-- Every interior corner angle is at most $\pi$. -/
theorem cornerAngle_le_pi (d : D) : R.cornerAngle d ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- The vertex curvature (angle gap, Section 3, line 309) at vertex `x : M.Vert`, defined as
$2\pi$ minus the sum of the incident interior face corner angles. -/
noncomputable def vertexCurvature (x : M.Vert) : ℝ :=
  2 * Real.pi - ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = x), R.cornerAngle d

/-- Definitional expansion of `PolyhedralRealization.vertexCurvature`. -/
theorem vertexCurvature_def (x : M.Vert) :
    R.vertexCurvature x =
      2 * Real.pi - ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = x), R.cornerAngle d := rfl

/-- Rewrites `R.vertexCurvature x` along the cyclic vertex rotation orbit `(M.rot ^ k) d₀` for
`k ∈ Finset.range (M.degree x)` when `M.vertOf d₀ = x`. -/
theorem vertexCurvature_eq_sub_sum_range {d₀ : D} {x : M.Vert} (hd₀ : M.vertOf d₀ = x) :
    R.vertexCurvature x =
      2 * Real.pi - ∑ k ∈ Finset.range (M.degree x), R.cornerAngle ((M.rot ^ k) d₀) := by
  rw [vertexCurvature_def, sum_filter_vertOf_eq_sum_range_degree M R.cornerAngle hd₀]

end PolyhedralRealization

end CornerAnglesAndCurvature

/-! ### 4. Spanning Cut-Trees, Dual Uncut Trees, and Planar Edge-Unfoldings (`Sections 1–3`) -/

section PlanarUnfoldings

variable {D : Type} [Fintype D]

/-- A dart `d : D` of `M` is cut by a subgraph `T : SimpleGraph M.Vert` if its two endpoint
vertices `M.vertOf d` and `M.vertOf (M.inv d)` are adjacent in `T`. -/
def isCutDart (M : PolyhedralMap D) (T : SimpleGraph M.Vert) (d : D) : Prop :=
  T.Adj (M.vertOf d) (M.vertOf (M.inv d))

/-- Definitional expansion of `isCutDart`. -/
theorem isCutDart_def (M : PolyhedralMap D) (T : SimpleGraph M.Vert) (d : D) :
    isCutDart M T d = T.Adj (M.vertOf d) (M.vertOf (M.inv d)) := rfl

@[simp, grind =]
theorem isCutDart_iff {M : PolyhedralMap D} {T : SimpleGraph M.Vert} {d : D} :
    isCutDart M T d ↔ T.Adj (M.vertOf d) (M.vertOf (M.inv d)) := Iff.rfl

/-- Reversing a dart preserves `isCutDart`. -/
theorem isCutDart_inv (M : PolyhedralMap D) (T : SimpleGraph M.Vert) (d : D) :
    isCutDart M T (M.inv d) ↔ isCutDart M T d := by
  simp [T.adj_comm]

/-- The dual uncut graph on `M.Face` complementary to a cut-graph `T : SimpleGraph M.Vert`:
two distinct faces are adjacent if and only if they share a dart `d` not cut by `T`. -/
def dualCutCompl (M : PolyhedralMap D) (T : SimpleGraph M.Vert) : SimpleGraph M.Face where
  Adj f₁ f₂ :=
    f₁ ≠ f₂ ∧ ∃ d : D, ¬ isCutDart M T d ∧ M.faceOf d = f₁ ∧ M.faceOf (M.inv d) = f₂
  symm := ⟨fun _ _ ⟨hne, d, hnc, h1, h2⟩ ↦
    ⟨hne.symm, M.inv d, by rwa [isCutDart_inv], h2, by rwa [M.inv_inv]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem dualCutCompl_adj {M : PolyhedralMap D} {T : SimpleGraph M.Vert} {f₁ f₂ : M.Face} :
    (dualCutCompl M T).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧ ∃ d : D, ¬ isCutDart M T d ∧ M.faceOf d = f₁ ∧ M.faceOf (M.inv d) = f₂ :=
  Iff.rfl

/-- Every edge of `dualCutCompl M T` is an edge of `M.dualGraph`. -/
theorem dualCutCompl_le_dualGraph (M : PolyhedralMap D) (T : SimpleGraph M.Vert) :
    dualCutCompl M T ≤ M.dualGraph := fun _ _ ⟨hne, d, _, h1, h2⟩ ↦
  (dartGraph_adj_iff M.inv_involutive).mpr ⟨hne, d, h1, h2⟩

/-- If `T : SimpleGraph M.Vert` is acyclic (`T.IsAcyclic`), then the dual uncut graph
`dualCutCompl M T` is connected. -/
theorem dualCutCompl_connected_of_isAcyclic (M : PolyhedralMap D) {T : SimpleGraph M.Vert}
    (hT : T.IsAcyclic) : (dualCutCompl M T).Connected := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  obtain ⟨d_base⟩ := M.nonempty_dart
  let f₀ : M.Face := M.faceOf d_base
  have : Nonempty M.Vert := ⟨M.vertOf d_base⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f₀, fun y ↦ ?_⟩
  let A : Set M.Face := {f : M.Face | (dualCutCompl M T).Reachable f₀ f}
  have hf₀A : f₀ ∈ A := Reachable.refl f₀
  by_contra hyA
  change y ∉ A at hyA
  have hpre_empty : (M.dualGraph.induce (∅ : Set M.Face)ᶜ).Preconnected :=
    (isVertexConnected_iff.mp M.dualGraph_isVertexConnected_three).2 (by simp)
  obtain ⟨w_ind⟩ := hpre_empty ⟨f₀, by simp⟩ ⟨y, by simp⟩
  let w_dual : M.dualGraph.Walk f₀ y := w_ind.map (Embedding.induce _).toHom
  have hex_bndry : ∃ d : D, (M.faceOf d ∈ A ↔ M.faceOf (M.inv d) ∉ A) := by
    have hwalk : ∀ {a b : M.Face}, M.dualGraph.Walk a b → a ∈ A → b ∉ A →
        ∃ d : D, (M.faceOf d ∈ A ↔ M.faceOf (M.inv d) ∉ A) := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a b c hadj q ih =>
        intro ha hc
        by_cases hb : b ∈ A
        · exact ih hb hc
        · obtain ⟨_, d, hda, hdb⟩ := (dartGraph_adj_iff M.inv_involutive).mp hadj
          change M.faceOf d = a at hda
          change M.faceOf (M.inv d) = b at hdb
          exact ⟨d, by rw [hda, hdb]; exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩⟩
    exact hwalk w_dual hf₀A hyA
  let isBndry : D → Prop := fun d ↦ (M.faceOf d ∈ A ↔ M.faceOf (M.inv d) ∉ A)
  have hbndry_inv : ∀ d : D, isBndry (M.inv d) ↔ isBndry d := fun d ↦ by
    dsimp only [isBndry]; rw [M.inv_inv]; tauto
  have hbndry_cut : ∀ d : D, isBndry d → isCutDart M T d := fun d hd ↦ by
    by_contra hnc
    have hne : M.faceOf d ≠ M.faceOf (M.inv d) := fun hEq ↦ by
      dsimp only [isBndry] at hd; rw [hEq] at hd; exact iff_not_self hd
    have hadj : (dualCutCompl M T).Adj (M.faceOf d) (M.faceOf (M.inv d)) :=
      ⟨hne, d, hnc, rfl, rfl⟩
    have hiff : M.faceOf d ∈ A ↔ M.faceOf (M.inv d) ∈ A :=
      ⟨fun h1 ↦ h1.trans hadj.reachable, fun h2 ↦ h2.trans hadj.symm.reachable⟩
    dsimp only [isBndry] at hd; tauto
  let H : SimpleGraph M.Vert :=
    { Adj := fun u v ↦ ∃ d : D, isBndry d ∧ M.vertOf d = u ∧ M.vertOf (M.inv d) = v
      symm := ⟨fun _ _ ⟨d, hd, h1, h2⟩ ↦ ⟨M.inv d, (hbndry_inv d).mpr hd, h2, by rwa [M.inv_inv]⟩⟩
      loopless := ⟨fun _ ⟨d, _, h1, h2⟩ ↦ M.vertOf_inv_ne d (h2.trans h1.symm)⟩ }
  have hH_le_T : H ≤ T := fun _ _ ⟨d, hd, h1, h2⟩ ↦ h1 ▸ h2 ▸ hbndry_cut d hd
  have hH_acyc : H.IsAcyclic := hT.anti hH_le_T
  let : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  obtain ⟨d_init, hd_init⟩ := hex_bndry
  have hadj_init : H.Adj (M.vertOf d_init) (M.vertOf (M.inv d_init)) :=
    ⟨d_init, hd_init, rfl, rfl⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have hp_pos : 1 ≤ p.length := hmax _ _ hadj_init.toWalk hadj_init.isPath_toWalk
  have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hp_pos
  have hadj_u : H.Adj u p.snd := p.adj_snd hnil
  have huniq_u : ∀ w : M.Vert, H.Adj u w → w = p.snd := fun w hadj ↦ by
    have hw_supp : w ∈ p.support := by
      by_contra hw
      have hlen_lt := hmax w v (Walk.cons hadj.symm p) (hp.cons hw)
      rw [Walk.length_cons] at hlen_lt; omega
    exact hH_acyc.eq_snd_of_adj_start hp hadj hw_supp
  obtain ⟨d₀, hd₀_bndry, hd₀_u, hd₀_v⟩ := hadj_u
  have huniq_dart : ∀ e : D, M.vertOf e = u → isBndry e → e = d₀ := fun e heu heb ↦ by
    have hadj_e : H.Adj u (M.vertOf (M.inv e)) := ⟨e, heb, heu, rfl⟩
    have hve : M.vertOf (M.inv e) = M.vertOf (M.inv d₀) := (huniq_u _ hadj_e).trans hd₀_v.symm
    exact M.no_parallel e d₀
      (M.vertOf_eq_iff.mp (heu.trans hd₀_u.symm)) (M.vertOf_eq_iff.mp hve)
  let n : ℕ := M.degree u
  have hn_len : (permCycleList M.rot d₀).length = n := by
    dsimp only [n]; rw [permCycleList_length, ← hd₀_u, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hn3 : 3 ≤ n := M.three_le_degree u
  have hpow_n : (M.rot ^ n) d₀ = d₀ := hn_len ▸ permCycleList_pow_length M.rot d₀
  have hface_const : ∀ k < n, M.faceOf ((M.rot ^ k) d₀) ∈ A ↔ M.faceOf d₀ ∈ A := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      let e : D := (M.rot ^ (k + 1)) d₀
      have he_vert : M.vertOf e = u :=
        (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)).trans hd₀_u
      have he_ne : e ≠ d₀ := fun hEq ↦ by
        have hinj := injOn_rot_pow_range_degree M d₀
        have hk1_mem : k + 1 ∈ Finset.range (M.degree (M.vertOf d₀)) := by
          rw [Finset.mem_range, hd₀_u]; exact hk
        have h0_mem : 0 ∈ Finset.range (M.degree (M.vertOf d₀)) := by
          rw [Finset.mem_range, hd₀_u]; omega
        have : k + 1 = 0 := hinj hk1_mem h0_mem hEq
        omega
      have he_not_bndry : ¬ isBndry e := fun hb ↦ he_ne (huniq_dart e he_vert hb)
      have he_iff : M.faceOf e ∈ A ↔ M.faceOf (M.inv e) ∈ A := by
        dsimp only [isBndry] at he_not_bndry; tauto
      have hinv_e : M.faceOf (M.inv e) = M.faceOf ((M.rot ^ k) d₀) := by
        change M.faceOf (M.inv ((M.rot ^ (k + 1)) d₀)) = M.faceOf ((M.rot ^ k) d₀)
        rw [pow_succ', Perm.mul_apply]; exact M.faceOf_faceRot ((M.rot ^ k) d₀)
      exact he_iff.trans (hinv_e ▸ ih (by omega))
  have hlast := hface_const (n - 1) (by omega)
  have hlast_eq : M.faceOf ((M.rot ^ (n - 1)) d₀) = M.faceOf (M.inv d₀) := by
    calc M.faceOf ((M.rot ^ (n - 1)) d₀)
        = M.faceOf (M.faceRot ((M.rot ^ (n - 1)) d₀)) := (M.faceOf_faceRot _).symm
      _ = M.faceOf (M.inv ((M.rot ^ (n - 1 + 1)) d₀)) := by rw [pow_succ', Perm.mul_apply]; rfl
      _ = M.faceOf (M.inv d₀) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hpow_n]
  rw [hlast_eq] at hlast; dsimp only [isBndry] at hd₀_bndry; tauto

/-- If `T : SimpleGraph M.Vert` is a tree (`T.IsTree`), then the dual uncut graph
`dualCutCompl M T` is connected. -/
theorem dualCutCompl_connected_of_isTree (M : PolyhedralMap D) {T : SimpleGraph M.Vert}
    (hT : T.IsTree) : (dualCutCompl M T).Connected :=
  dualCutCompl_connected_of_isAcyclic M hT.isAcyclic

variable {M : PolyhedralMap D}

/-- An **isometric planar edge-unfolding** of a metric convex polyhedron
`R : PolyhedralRealization M` cut along a subgraph `T : SimpleGraph M.Vert`, represented by a family
of planar placements `ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)` that:
1. acts isometrically on each facial polygon `R.faceSet y`;
2. maps each `R.faceSet y` onto the planar convex hull of its unfolded incident vertices;
3. places every corner dart `d` with positive counterclockwise 2D orientation (`0 < det2D ...`);
4. agrees on the two endpoint vertices of every uncut hinge dart `¬ isCutDart M T d`. -/
def IsPlanarUnfolding (R : PolyhedralRealization M) (T : SimpleGraph M.Vert)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ (y : M.Face) {p q : EuclideanSpace ℝ (Fin 3)},
    p ∈ R.faceSet y → q ∈ R.faceSet y → dist (ι y p) (ι y q) = dist p q) ∧
  (∀ (y : M.Face),
    ι y '' R.faceSet y = convexHull ℝ (ι y '' (R.v '' {x : M.Vert | M.Incident x y}))) ∧
  (∀ (d : D),
    0 < det2D
      (ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))
      (ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))) ∧
  (∀ (d : D), ¬ isCutDart M T d →
    ι (M.faceOf d) (R.v (M.vertOf d)) = ι (M.faceOf (M.inv d)) (R.v (M.vertOf d)) ∧
    ι (M.faceOf d) (R.v (M.vertOf (M.inv d))) =
      ι (M.faceOf (M.inv d)) (R.v (M.vertOf (M.inv d))))

/-- Definitional expansion of `IsPlanarUnfolding`. -/
theorem isPlanarUnfolding_def (R : PolyhedralRealization M) (T : SimpleGraph M.Vert)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarUnfolding R T ι =
      ((∀ (y : M.Face) {p q : EuclideanSpace ℝ (Fin 3)},
        p ∈ R.faceSet y → q ∈ R.faceSet y → dist (ι y p) (ι y q) = dist p q) ∧
      (∀ (y : M.Face),
        ι y '' R.faceSet y = convexHull ℝ (ι y '' (R.v '' {x : M.Vert | M.Incident x y}))) ∧
      (∀ (d : D),
        0 < det2D
          (ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))
          (ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))) ∧
      (∀ (d : D), ¬ isCutDart M T d →
        ι (M.faceOf d) (R.v (M.vertOf d)) = ι (M.faceOf (M.inv d)) (R.v (M.vertOf d)) ∧
        ι (M.faceOf d) (R.v (M.vertOf (M.inv d))) =
          ι (M.faceOf (M.inv d)) (R.v (M.vertOf (M.inv d))))) := rfl

@[simp, grind =]
theorem isPlanarUnfolding_iff {R : PolyhedralRealization M} {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)} :
    IsPlanarUnfolding R T ι ↔
      (∀ (y : M.Face) {p q : EuclideanSpace ℝ (Fin 3)},
        p ∈ R.faceSet y → q ∈ R.faceSet y → dist (ι y p) (ι y q) = dist p q) ∧
      (∀ (y : M.Face),
        ι y '' R.faceSet y = convexHull ℝ (ι y '' (R.v '' {x : M.Vert | M.Incident x y}))) ∧
      (∀ (d : D),
        0 < det2D
          (ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))
          (ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))) ∧
      (∀ (d : D), ¬ isCutDart M T d →
        ι (M.faceOf d) (R.v (M.vertOf d)) = ι (M.faceOf (M.inv d)) (R.v (M.vertOf d)) ∧
        ι (M.faceOf d) (R.v (M.vertOf (M.inv d))) =
          ι (M.faceOf (M.inv d)) (R.v (M.vertOf (M.inv d)))) := Iff.rfl

namespace IsPlanarUnfolding

variable {R : PolyhedralRealization M} {T : SimpleGraph M.Vert}
  {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  (hι : IsPlanarUnfolding R T ι)

include hι

/-- An unfolding `ι` preserves pairwise distances on each facial polygon `R.faceSet y`. -/
theorem isometry_on_face (y : M.Face) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ R.faceSet y) (hq : q ∈ R.faceSet y) :
    dist (ι y p) (ι y q) = dist p q := hι.1 y hp hq

/-- An unfolding `ι` maps each facial polygon `R.faceSet y` onto the convex hull of its unfolded
incident vertices. -/
theorem map_convexHull (y : M.Face) :
    ι y '' R.faceSet y = convexHull ℝ (ι y '' (R.v '' {x : M.Vert | M.Incident x y})) :=
  hι.2.1 y

/-- Every corner dart `d` is unfolded with positive counterclockwise 2D orientation. -/
theorem oriented_corner (d : D) :
    0 < det2D
      (ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))
      (ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))) :=
  hι.2.2.1 d

/-- Across any uncut dart `d`, the two incident face placements `ι (M.faceOf d)` and
`ι (M.faceOf (M.inv d))` agree on both endpoints `R.v (M.vertOf d)` and
`R.v (M.vertOf (M.inv d))`. -/
theorem hinge_agree (d : D) (hnc : ¬ isCutDart M T d) :
    ι (M.faceOf d) (R.v (M.vertOf d)) = ι (M.faceOf (M.inv d)) (R.v (M.vertOf d)) ∧
    ι (M.faceOf d) (R.v (M.vertOf (M.inv d))) =
      ι (M.faceOf (M.inv d)) (R.v (M.vertOf (M.inv d))) :=
  hι.2.2.2 d hnc

/-- An unfolding preserves the norm of difference vectors between points of `R.faceSet y`. -/
theorem norm_sub_eq (y : M.Face) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ R.faceSet y) (hq : q ∈ R.faceSet y) :
    ‖ι y p - ι y q‖ = ‖p - q‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm]; exact hι.isometry_on_face y hp hq

/-- An unfolding preserves the inner product of difference vectors rooted at a point
`o ∈ R.faceSet y`. -/
theorem inner_sub_eq (y : M.Face) {p q o : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ R.faceSet y) (hq : q ∈ R.faceSet y) (ho : o ∈ R.faceSet y) :
    ⟪ι y p - ι y o, ι y q - ι y o⟫ = ⟪p - o, q - o⟫ := by
  have h1 : ‖ι y p - ι y o‖ = ‖p - o‖ := hι.norm_sub_eq y hp ho
  have h2 : ‖ι y q - ι y o‖ = ‖q - o‖ := hι.norm_sub_eq y hq ho
  have h3 : ‖(ι y p - ι y o) - (ι y q - ι y o)‖ = ‖(p - o) - (q - o)‖ := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact hι.norm_sub_eq y hp hq
  have hsq2 := norm_sub_sq_real (ι y p - ι y o) (ι y q - ι y o)
  have hsq3 := norm_sub_sq_real (p - o) (q - o)
  rw [h1, h2, h3] at hsq2
  linarith

/-- An unfolding preserves the Euclidean angle between difference vectors rooted at a point
`o ∈ R.faceSet y`. -/
theorem angle_sub_eq (y : M.Face) {p q o : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ R.faceSet y) (hq : q ∈ R.faceSet y) (ho : o ∈ R.faceSet y) :
    InnerProductGeometry.angle (ι y p - ι y o) (ι y q - ι y o) =
      InnerProductGeometry.angle (p - o) (q - o) := by
  simp only [InnerProductGeometry.angle, hι.inner_sub_eq y hp hq ho,
    hι.norm_sub_eq y hp ho, hι.norm_sub_eq y hq ho]

/-- The norm of the unfolded incoming corner vector at `d` equals `‖R.prevCornerVec d‖`. -/
theorem norm_prevCorner_sub (d : D) :
    ‖ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))‖ =
      ‖R.prevCornerVec d‖ :=
  hι.norm_sub_eq (M.faceOf d) (R.v_mem_faceSet (incident_prevCornerVert_faceOf M d))
    (R.v_mem_faceSet (M.incident_vertOf_faceOf d))

/-- The norm of the unfolded outgoing corner vector at `d` equals `‖R.nextCornerVec d‖`. -/
theorem norm_nextCorner_sub (d : D) :
    ‖ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))‖ =
      ‖R.nextCornerVec d‖ :=
  hι.norm_sub_eq (M.faceOf d) (R.v_mem_faceSet (incident_nextCornerVert_faceOf M d))
    (R.v_mem_faceSet (M.incident_vertOf_faceOf d))

/-- The angle between the unfolded corner vectors at `d` equals `R.cornerAngle d`. -/
theorem angle_corner_eq (d : D) :
    InnerProductGeometry.angle
      (ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d)))
      (ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))) =
      R.cornerAngle d :=
  hι.angle_sub_eq (M.faceOf d) (R.v_mem_faceSet (incident_prevCornerVert_faceOf M d))
    (R.v_mem_faceSet (incident_nextCornerVert_faceOf M d))
    (R.v_mem_faceSet (M.incident_vertOf_faceOf d))

/-- Single-corner unit ray rotation: in the unfolded face of dart `d`, the unit outgoing corner
vector equals the unit incoming corner vector rotated counterclockwise by `R.cornerAngle d`. -/
theorem nextCorner_unit_eq_rot2D_prevCorner_unit (d : D) :
    let y := M.faceOf d
    let x := M.vertOf d
    ‖R.nextCornerVec d‖⁻¹ • (ι y (R.v (nextCornerVert M d)) - ι y (R.v x)) =
      rot2D (R.cornerAngle d)
        (‖R.prevCornerVec d‖⁻¹ • (ι y (R.v (prevCornerVert M d)) - ι y (R.v x))) := by
  dsimp only
  let u2 := ι (M.faceOf d) (R.v (prevCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))
  let v2 := ι (M.faceOf d) (R.v (nextCornerVert M d)) - ι (M.faceOf d) (R.v (M.vertOf d))
  have hu2_norm : ‖u2‖ = ‖R.prevCornerVec d‖ := hι.norm_prevCorner_sub d
  have hv2_norm : ‖v2‖ = ‖R.nextCornerVec d‖ := hι.norm_nextCorner_sub d
  have hu2_ne : u2 ≠ 0 :=
    norm_ne_zero_iff.mp (hu2_norm.trans_ne (norm_ne_zero_iff.mpr (R.prevCornerVec_ne_zero d)))
  have hv2_ne : v2 ≠ 0 :=
    norm_ne_zero_iff.mp (hv2_norm.trans_ne (norm_ne_zero_iff.mpr (R.nextCornerVec_ne_zero d)))
  have hrot := rot2D_angle_unit hu2_ne hv2_ne (hι.oriented_corner d).le
  rw [hι.angle_corner_eq d, hu2_norm, hv2_norm] at hrot
  exact hrot.symm

end IsPlanarUnfolding

/-- The unfolded planar face polygon `ι y '' R.faceSet y ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def unfoldedFace (R : PolyhedralRealization M)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (y : M.Face) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ι y '' R.faceSet y

/-- Definitional expansion of `unfoldedFace`. -/
theorem unfoldedFace_def (R : PolyhedralRealization M)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (y : M.Face) :
    unfoldedFace R ι y = ι y '' R.faceSet y := rfl

/-- Under `IsPlanarUnfolding R T ι`, `unfoldedFace R ι y` is the planar convex hull of the
unfolded vertices incident to `y`. -/
theorem IsPlanarUnfolding.unfoldedFace_eq_convexHull {R : PolyhedralRealization M}
    {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hι : IsPlanarUnfolding R T ι) (y : M.Face) :
    unfoldedFace R ι y = convexHull ℝ (ι y '' (R.v '' {x : M.Vert | M.Incident x y})) :=
  hι.map_convexHull y

/-- A planar unfolding `ι` of `R` overlaps in the plane if two distinct faces `y₁ ≠ y₂` have
unfolded polygons with overlapping topological interiors in `EuclideanSpace ℝ (Fin 2)`. -/
def HasFaceOverlap (R : PolyhedralRealization M)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ y₁ y₂ : M.Face, y₁ ≠ y₂ ∧
    (interior (unfoldedFace R ι y₁) ∩ interior (unfoldedFace R ι y₂)).Nonempty

/-- Definitional expansion of `HasFaceOverlap`. -/
theorem hasFaceOverlap_def (R : PolyhedralRealization M)
    (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    HasFaceOverlap R ι =
      ∃ y₁ y₂ : M.Face, y₁ ≠ y₂ ∧
        (interior (unfoldedFace R ι y₁) ∩ interior (unfoldedFace R ι y₂)).Nonempty := rfl

@[simp, grind =]
theorem hasFaceOverlap_iff {R : PolyhedralRealization M}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)} :
    HasFaceOverlap R ι ↔
      ∃ y₁ y₂ : M.Face, y₁ ≠ y₂ ∧
        (interior (unfoldedFace R ι y₁) ∩ interior (unfoldedFace R ι y₂)).Nonempty := Iff.rfl

/-- **Uncut Vertex-Fan Rotation Lemma**: if an isometric planar edge-unfolding `ι` has `m`
consecutive uncut darts `(M.rot ^ (k + 1)) d₀` (`k < m`) around vertex `x = M.vertOf d₀`, then:
1. the center vertex `R.v x` is placed at the same planar position `ι y₀ (R.v x)` by face
   `ym = M.faceOf ((M.rot ^ m) d₀)` as by `y₀ = M.faceOf d₀`; and
2. the unit outgoing ray of `dm = (M.rot ^ m) d₀` in face `ym` equals the unit incoming ray of
   `d₀` in face `y₀` rotated counterclockwise by the cumulative corner angle sum
   `∑ k ∈ Finset.range (m + 1), R.cornerAngle ((M.rot ^ k) d₀)`. -/
theorem unfolded_ray_rot_along_uncut_fan {R : PolyhedralRealization M} {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hι : IsPlanarUnfolding R T ι) (d₀ : D) (m : ℕ)
    (huncut : ∀ k < m, ¬ isCutDart M T ((M.rot ^ (k + 1)) d₀)) :
    let x := M.vertOf d₀
    let y₀ := M.faceOf d₀
    let dm := (M.rot ^ m) d₀
    let ym := M.faceOf dm
    ι ym (R.v x) = ι y₀ (R.v x) ∧
      ‖R.nextCornerVec dm‖⁻¹ • (ι ym (R.v (nextCornerVert M dm)) - ι y₀ (R.v x)) =
        rot2D (∑ k ∈ Finset.range (m + 1), R.cornerAngle ((M.rot ^ k) d₀))
          (‖R.prevCornerVec d₀‖⁻¹ • (ι y₀ (R.v (prevCornerVert M d₀)) - ι y₀ (R.v x))) := by
  dsimp only
  induction m with
  | zero =>
    simp only [pow_zero, Perm.one_apply, zero_add, Finset.range_one, Finset.sum_singleton,
      true_and]
    exact hι.nextCorner_unit_eq_rot2D_prevCorner_unit d₀
  | succ m ih =>
    obtain ⟨hcenter_m, hray_m⟩ := ih (fun k hk ↦ huncut k (Nat.lt_succ_of_lt hk))
    let dm := (M.rot ^ m) d₀
    let e := (M.rot ^ (m + 1)) d₀
    have he_eq : e = M.rot dm := by
      change (M.rot ^ (m + 1)) d₀ = M.rot dm; rw [pow_succ', Perm.mul_apply]
    have hdm_vert : M.vertOf dm = M.vertOf d₀ :=
      M.vertOf_eq_iff.mpr ⟨-(m : ℤ), by simp [dm]⟩
    have he_vert : M.vertOf e = M.vertOf d₀ := by rw [he_eq, M.vertOf_rot, hdm_vert]
    have he_inv_face : M.faceOf (M.inv e) = M.faceOf dm := by
      rw [he_eq]; exact M.faceOf_faceRot dm
    have hhinge := hι.hinge_agree e (huncut m (Nat.lt_succ_self m))
    have hcenter_succ : ι (M.faceOf e) (R.v (M.vertOf d₀)) =
        ι (M.faceOf d₀) (R.v (M.vertOf d₀)) := by
      have h1 := hhinge.1; rw [he_vert, he_inv_face] at h1; exact h1.trans hcenter_m
    have hprev_e : prevCornerVert M e = nextCornerVert M dm := by rw [he_eq, prevCornerVert_rot]
    have hprev_vec_e : R.prevCornerVec e = R.nextCornerVec dm := by
      rw [he_eq, R.prevCornerVec_rot]
    have hhinge_tip : ι (M.faceOf e) (R.v (prevCornerVert M e)) =
        ι (M.faceOf dm) (R.v (nextCornerVert M dm)) := by
      have h2 := hhinge.2; rw [← prevCornerVert_def, he_inv_face] at h2; rw [h2, hprev_e]
    have hstep := hι.nextCorner_unit_eq_rot2D_prevCorner_unit e
    dsimp only at hstep
    rw [he_vert, hcenter_succ, hprev_vec_e, hhinge_tip, hray_m, ← rot2D_add, add_comm,
      ← Finset.sum_range_succ] at hstep
    exact ⟨hcenter_succ, hstep⟩

end PlanarUnfoldings

end Papers.arxiv_2212_14721
