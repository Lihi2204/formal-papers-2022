module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Papers.arxiv_2212_14721.FaceSharingTetrahedron

/-!
# Linear & Projective Transformations of Polyhedral Realizations and Positive Vertex Curvature

Develops the linear, orthogonal, and projective transformations on `PolyhedralRealization M`, the
2D cyclic fan angle-sum theorem, and strict positivity of vertex curvature (`0 < R.vertexCurvature`)
for `arXiv:2212.14721v2` (Sections 2–5) under standard Lean axioms:

1. **3D Coordinate & Projection Helpers** (`mkE3`, `proj2D`, `conjE2`): explicit 3D coordinate
   constructor, horizontal projection `EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`,
   and 2D reflection `conjE2` preserving `InnerProductGeometry.angle` and negating `det2D`.
2. **Linear, Orthogonal, and Projective Realization Transforms**
   (`PolyhedralRealization.mapLinear`, `PolyhedralRealization.mapOrthogonalInvolution`,
   `householderToE3`, `PolyhedralRealization.translateDual`):
   - `mapLinear` transports a `PolyhedralRealization M` across any dual pair of invertible linear
     maps preserving the inner product;
   - `mapOrthogonalInvolution` specializes `mapLinear` to self-adjoint linear involutions and
     proves invariance of edge lengths, `cornerAngle`, and `vertexCurvature`;
   - `householderToE3` constructs the explicit self-adjoint Householder involution sending any
     nonzero vector `u` to `‖u‖ • mkE3 0 0 1` with `(householderToE3 u p).ofLp 2 = ⟪p, u⟫ / ‖u‖`;
   - `translateDual` shifts dual face normals by `-q₀` (`∀ x, ⟪R.v x, q₀⟫ < 1`) and projectively
     rescales primal vertices by `(1 - ⟪R.v x, q₀⟫)⁻¹`.
3. **2D Cyclic Fan Angle-Sum Theorem** (`det2D_mul_inner_add_det2D_mul_inner`, `det2D_cramer`,
   `det2D_cramer_sub`, `sum_angle_eq_two_pi_of_det2D_pos_and_separated`,
   `sum_angle_eq_two_pi_of_det2D_same_sign_and_separated`): proves that any cyclic fan of 2D rays
   with consistent consecutive orientation and half-plane separation from ray `0` has angle sum
   $2\pi$.
4. **Strict Positivity of Vertex Curvature (Euclid XI.21)**
   (`PolyhedralRealization.vertexCurvature_pos`): proves `0 < R.vertexCurvature x` at every vertex
   `x : M.Vert` of every metric convex polyhedral realization `R : PolyhedralRealization M`.

## Main declarations

* `Papers.arxiv_2212_14721.mkE3`, `Papers.arxiv_2212_14721.proj2D`,
  `Papers.arxiv_2212_14721.conjE2`
* `Papers.arxiv_2212_14721.PolyhedralRealization.mapLinear`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.mapOrthogonalInvolution`,
  `Papers.arxiv_2212_14721.householderToE3`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.alignToE3`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.translateDual`
* `Papers.arxiv_2212_14721.sum_angle_eq_two_pi_of_det2D_pos_and_separated`,
  `Papers.arxiv_2212_14721.sum_angle_eq_two_pi_of_det2D_same_sign_and_separated`
* `Papers.arxiv_2212_14721.PolyhedralRealization.vertexCurvature_pos`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Sections 2–3 (lines 167–377):
linear/projective polyhedral transforms and positivity of vertex curvature.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm

section PolyhedralScaling

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. 3D Coordinate Constructors, Horizontal Projection, and 2D Determinant Identities -/

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 3)` from its three real coordinates. -/
def mkE3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional expansion of `mkE3`. -/
theorem mkE3_def (x y z : ℝ) : mkE3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp] theorem mkE3_zero (x y z : ℝ) : (mkE3 x y z).ofLp 0 = x := rfl
@[simp] theorem mkE3_one (x y z : ℝ) : (mkE3 x y z).ofLp 1 = y := rfl
@[simp] theorem mkE3_two (x y z : ℝ) : (mkE3 x y z).ofLp 2 = z := rfl

/-- Coordinate decomposition of any `p : EuclideanSpace ℝ (Fin 3)`. -/
theorem eq_mkE3 (p : EuclideanSpace ℝ (Fin 3)) :
    p = mkE3 (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mkE3_zero_zero_zero : mkE3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp] theorem mkE3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkE3 x₁ y₁ z₁ + mkE3 x₂ y₂ z₂ = mkE3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mkE3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkE3 x₁ y₁ z₁ - mkE3 x₂ y₂ z₂ = mkE3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mkE3_neg (x y z : ℝ) : -mkE3 x y z = mkE3 (-x) (-y) (-z) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem mkE3_smul (c x y z : ℝ) : c • mkE3 x y z = mkE3 (c * x) (c * y) (c * z) := by
  ext i; fin_cases i <;> rfl

theorem inner_eq_three (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 + p.ofLp 2 * q.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[simp] theorem inner_mkE3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪mkE3 x₁ y₁ z₁, mkE3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_three]; rfl

private theorem norm_sq_eq_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

@[simp] theorem norm_sq_mkE3 (x y z : ℝ) :
    ‖mkE3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_eq_three]; rfl

theorem norm_mkE3 (x y z : ℝ) : ‖mkE3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mkE3 x y z)), norm_sq_mkE3]

/-- Horizontal projection `(x, y, z) ↦ (x, y)` as a linear map `E3 →ₗ[ℝ] E2`. -/
def proj2D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkE2 (p.ofLp 0) (p.ofLp 1)
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

@[simp] theorem proj2D_apply (p : EuclideanSpace ℝ (Fin 3)) :
    proj2D p = mkE2 (p.ofLp 0) (p.ofLp 1) := rfl

@[simp] theorem proj2D_ofLp_zero (p : EuclideanSpace ℝ (Fin 3)) :
    (proj2D p).ofLp 0 = p.ofLp 0 := rfl

@[simp] theorem proj2D_ofLp_one (p : EuclideanSpace ℝ (Fin 3)) :
    (proj2D p).ofLp 1 = p.ofLp 1 := rfl

/-- For any `p, q : E3`, `⟪p, q⟫ = ⟪proj2D p, proj2D q⟫ + p.ofLp 2 * q.ofLp 2`. -/
theorem inner_eq_inner_proj2D_add (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = ⟪proj2D p, proj2D q⟫ + p.ofLp 2 * q.ofLp 2 := by
  rw [inner_eq_three, proj2D_apply, proj2D_apply, inner_mkE2]

/-- For any `p : E3`, `‖p‖ ^ 2 = ‖proj2D p‖ ^ 2 + p.ofLp 2 ^ 2`. -/
theorem norm_sq_eq_norm_sq_proj2D_add (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ‖proj2D p‖ ^ 2 + p.ofLp 2 ^ 2 := by
  rw [norm_sq_eq_three, proj2D_apply, norm_sq_mkE2]

/-- Planar reflection `(x, y) ↦ (-x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def conjE2 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkE2 (-u.ofLp 0) (u.ofLp 1)

@[simp] theorem conjE2_ofLp_zero (u : E2) : (conjE2 u).ofLp 0 = -u.ofLp 0 := rfl
@[simp] theorem conjE2_ofLp_one (u : E2) : (conjE2 u).ofLp 1 = u.ofLp 1 := rfl

@[simp] theorem conjE2_conjE2 (u : E2) : conjE2 (conjE2 u) = u := by
  ext i; fin_cases i <;> simp [conjE2]

@[simp] theorem inner_conjE2 (u v : E2) : ⟪conjE2 u, conjE2 v⟫ = ⟪u, v⟫ := by
  rw [conjE2, conjE2, inner_mkE2, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[simp] theorem norm_conjE2 (u : E2) : ‖conjE2 u‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (conjE2 u)), ← Real.sqrt_sq (norm_nonneg u),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conjE2]

@[simp] theorem angle_conjE2 (u v : E2) :
    InnerProductGeometry.angle (conjE2 u) (conjE2 v) = InnerProductGeometry.angle u v := by
  simp only [InnerProductGeometry.angle, inner_conjE2, norm_conjE2]

@[simp] theorem det2D_conjE2 (u v : E2) : det2D (conjE2 u) (conjE2 v) = -det2D u v := by
  simp only [det2D_def, conjE2_ofLp_zero, conjE2_ofLp_one]; ring

/-- **Four-Vector 2D Determinant-Inner Identity**: for any `v₁, u, v₂, g : E2`,
$\det(v_1, u)\langle v_2, g\rangle + \det(u, v_2)\langle v_1, g\rangle =
\det(v_1, v_2)\langle u, g\rangle$. -/
theorem det2D_mul_inner_add_det2D_mul_inner (v₁ u v₂ g : E2) :
    det2D v₁ u * ⟪v₂, g⟫ + det2D u v₂ * ⟪v₁, g⟫ = det2D v₁ v₂ * ⟪u, g⟫ := by
  rw [eq_mkE2 v₁, eq_mkE2 u, eq_mkE2 v₂, eq_mkE2 g]
  simp only [det2D_mkE2, inner_mkE2]
  ring

/-- **2D Cramer Identity**: for any `a, b, c : E2`,
$\det(a, c) \cdot b = \det(b, c) \cdot a + \det(a, b) \cdot c$. -/
theorem det2D_cramer (a b c : E2) :
    det2D a c • b = det2D b c • a + det2D a b • c := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      det2D_def] <;>
    ring

/-- **Difference-Form 2D Cramer Identity**: for any `a, b, c : E2`,
$\det(c - b, a - b) \cdot (-b) = \det(b, c) \cdot (a - b) + \det(a, b) \cdot (c - b)$. -/
theorem det2D_cramer_sub (a b c : E2) :
    det2D (c - b) (a - b) • (-b) = det2D b c • (a - b) + det2D a b • (c - b) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, det2D_def] <;>
    ring

/-! ### 2. Linear, Orthogonal, and Projective Transformations on `PolyhedralRealization` -/

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- Every face normal `R.f y` of a `PolyhedralRealization M` is nonzero. -/
theorem f_ne_zero (y : M.Face) : R.f y ≠ 0 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep y
  intro h0
  have h1 := R.incident_inner (M.vertOf d) ⟦d⟧ (M.incident_vertOf_faceOf d)
  rw [h0, inner_zero_right] at h1
  exact zero_ne_one h1

/-- Every vertex position `R.v x` of a `PolyhedralRealization M` is nonzero. -/
theorem v_ne_zero (x : M.Vert) : R.v x ≠ 0 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep x
  intro h0
  have h1 := R.incident_inner ⟦d⟧ (M.faceOf d) (M.incident_vertOf_faceOf d)
  rw [h0, inner_zero_left] at h1
  exact zero_ne_one h1

/-- Transports a `PolyhedralRealization M` along any dual pair of right-invertible linear maps
`(L, L_inv, L_dual, L_dual_inv)` satisfying `⟪L p, L_dual q⟫ = ⟪p, q⟫`. -/
def mapLinear (L L_inv L_dual L_dual_inv : E3 →ₗ[ℝ] E3)
    (hL_right : ∀ p, L (L_inv p) = p)
    (hLd_right : ∀ q, L_dual (L_dual_inv q) = q)
    (hinner : ∀ p q, ⟪L p, L_dual q⟫ = ⟪p, q⟫) :
    PolyhedralRealization M where
  v x := L (R.v x)
  f y := L_dual (R.f y)
  incident_inner x y h := by rw [hinner]; exact R.incident_inner x y h
  not_incident_inner x y h := by rw [hinner]; exact R.not_incident_inner x y h
  polytope_eq := by
    have hrange : Set.range (fun x ↦ L (R.v x)) = L '' Set.range R.v := Set.range_comp L R.v
    rw [hrange, ← L.image_convexHull, R.polytope_eq]
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p', hp', rfl⟩ y
      rw [hinner]; exact hp' y
    · intro hp
      refine ⟨L_inv p, fun y ↦ ?_, hL_right p⟩
      rw [← hinner, hL_right]; exact hp y
  dual_polytope_eq := by
    have hrange : Set.range (fun y ↦ L_dual (R.f y)) = L_dual '' Set.range R.f :=
      Set.range_comp L_dual R.f
    rw [hrange, ← L_dual.image_convexHull, R.dual_polytope_eq]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q', hq', rfl⟩ x
      rw [hinner]; exact hq' x
    · intro hq
      refine ⟨L_dual_inv q, fun x ↦ ?_, hLd_right q⟩
      rw [← hinner, hLd_right]; exact hq x

@[simp]
theorem mapLinear_v (L L_inv L_dual L_dual_inv : E3 →ₗ[ℝ] E3)
    (hL_right hLd_right hinner) (x : M.Vert) :
    (R.mapLinear L L_inv L_dual L_dual_inv hL_right hLd_right hinner).v x =
      L (R.v x) := rfl

@[simp]
theorem mapLinear_f (L L_inv L_dual L_dual_inv : E3 →ₗ[ℝ] E3)
    (hL_right hLd_right hinner) (y : M.Face) :
    (R.mapLinear L L_inv L_dual L_dual_inv hL_right hLd_right hinner).f y =
      L_dual (R.f y) := rfl

/-- Transports a `PolyhedralRealization M` along a self-adjoint linear involution `H : E3 →ₗ[ℝ] E3`
(`H (H p) = p`, `⟪H p, H q⟫ = ⟪p, q⟫`). -/
def mapOrthogonalInvolution (H : E3 →ₗ[ℝ] E3)
    (hinv : ∀ p, H (H p) = p) (hinner : ∀ p q, ⟪H p, H q⟫ = ⟪p, q⟫) :
    PolyhedralRealization M :=
  R.mapLinear H H H H hinv hinv hinner

@[simp]
theorem mapOrthogonalInvolution_v (H : E3 →ₗ[ℝ] E3) (hinv hinner) (x : M.Vert) :
    (R.mapOrthogonalInvolution H hinv hinner).v x = H (R.v x) := rfl

@[simp]
theorem mapOrthogonalInvolution_f (H : E3 →ₗ[ℝ] E3) (hinv hinner) (y : M.Face) :
    (R.mapOrthogonalInvolution H hinv hinner).f y = H (R.f y) := rfl

@[simp]
theorem mapOrthogonalInvolution_prevCornerVec (H : E3 →ₗ[ℝ] E3) (hinv hinner) (d : D) :
    (R.mapOrthogonalInvolution H hinv hinner).prevCornerVec d = H (R.prevCornerVec d) := by
  simp [prevCornerVec_def]

@[simp]
theorem mapOrthogonalInvolution_nextCornerVec (H : E3 →ₗ[ℝ] E3) (hinv hinner) (d : D) :
    (R.mapOrthogonalInvolution H hinv hinner).nextCornerVec d = H (R.nextCornerVec d) := by
  simp [nextCornerVec_def]

private theorem norm_map_of_inner_eq (H : E3 →ₗ[ℝ] E3) (hinner : ∀ p q, ⟪H p, H q⟫ = ⟪p, q⟫)
    (p : E3) : ‖H p‖ = ‖p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (H p)), ← Real.sqrt_sq (norm_nonneg p),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]

@[simp]
theorem mapOrthogonalInvolution_cornerAngle (H : E3 →ₗ[ℝ] E3) (hinv hinner) (d : D) :
    (R.mapOrthogonalInvolution H hinv hinner).cornerAngle d = R.cornerAngle d := by
  simp only [cornerAngle_def, mapOrthogonalInvolution_prevCornerVec,
    mapOrthogonalInvolution_nextCornerVec, InnerProductGeometry.angle, hinner,
    norm_map_of_inner_eq H hinner]

@[simp]
theorem mapOrthogonalInvolution_vertexCurvature (H : E3 →ₗ[ℝ] E3) (hinv hinner) (x : M.Vert) :
    (R.mapOrthogonalInvolution H hinv hinner).vertexCurvature x = R.vertexCurvature x := by
  simp [vertexCurvature_def, mapOrthogonalInvolution_cornerAngle]

end PolyhedralRealization

/-- The Householder difference vector `u - ‖u‖ • mkE3 0 0 1` used to reflect `u` onto the positive
$z$-axis. -/
noncomputable def householderVec (u : E3) : E3 :=
  u - ‖u‖ • mkE3 0 0 1

/-- Explicit self-adjoint linear involution on `E3` sending any nonzero `u : E3` to
`‖u‖ • mkE3 0 0 1` (and equal to the identity when `householderVec u = 0`). -/
noncomputable def householderToE3 (u : E3) : E3 →ₗ[ℝ] E3 where
  toFun p :=
    let w := householderVec u
    p - (2 * ⟪p, w⟫ / ⟪w, w⟫) • w
  map_add' p q := by
    dsimp only
    rw [inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c p := by
    dsimp only
    rw [real_inner_smul_left, smul_sub, smul_smul]
    simp only [RingHom.id_apply]
    congr 2; ring

private theorem householderToE3_self_apply (w : E3) :
    w - (2 * ⟪w, w⟫ / ⟪w, w⟫) • w = -w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
    rw [mul_div_cancel_right₀ 2 hww, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- `householderToE3 u` is an involution (`H (H p) = p`). -/
theorem householderToE3_involutive (u p : E3) :
    householderToE3 u (householderToE3 u p) = p := by
  dsimp only [householderToE3, LinearMap.coe_mk, AddHom.coe_mk]
  set w := householderVec u
  by_cases hw : w = 0
  · simp [hw]
  · have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
    have h1 : ⟪p - (2 * ⟪p, w⟫ / ⟪w, w⟫) • w, w⟫ = -⟪p, w⟫ := by
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hww]; ring
    rw [h1]
    have h2 : 2 * -⟪p, w⟫ / ⟪w, w⟫ = -(2 * ⟪p, w⟫ / ⟪w, w⟫) := by ring
    rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `householderToE3 u` preserves the Euclidean inner product. -/
theorem inner_householderToE3 (u p q : E3) :
    ⟪householderToE3 u p, householderToE3 u q⟫ = ⟪p, q⟫ := by
  dsimp only [householderToE3, LinearMap.coe_mk, AddHom.coe_mk]
  set w := householderVec u
  by_cases hw : w = 0
  · simp [hw]
  · have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w q]
    field_simp
    ring

/-- `householderToE3 u` sends `u` to `‖u‖ • mkE3 0 0 1`. -/
theorem householderToE3_self (u : E3) :
    householderToE3 u u = ‖u‖ • mkE3 0 0 1 := by
  dsimp only [householderToE3, LinearMap.coe_mk, AddHom.coe_mk]
  set w := householderVec u
  by_cases hw : w = 0
  · have hu : u = ‖u‖ • mkE3 0 0 1 := sub_eq_zero.mp hw
    simp [hw, ← hu]
  · have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
    have hnorm_e3 : ‖mkE3 0 0 1‖ ^ 2 = 1 := by rw [norm_sq_mkE3]; norm_num
    have htarget_sq : ⟪‖u‖ • mkE3 0 0 1, ‖u‖ • mkE3 0 0 1⟫ = ⟪u, u⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
        (norm_nonneg u), mul_pow, hnorm_e3, mul_one]
    have h2uw : 2 * ⟪u, w⟫ = ⟪w, w⟫ := by
      dsimp only [w, householderVec]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (‖u‖ • mkE3 0 0 1) u,
        htarget_sq]
      ring
    rw [h2uw, div_self hww, one_smul]
    dsimp only [w, householderVec]
    abel

/-- For every `u ≠ 0` and every `p : E3`, the third coordinate of `householderToE3 u p` equals
`⟪p, u⟫ / ‖u‖`. -/
theorem householderToE3_ofLp_two {u : E3} (hu : u ≠ 0) (p : E3) :
    (householderToE3 u p).ofLp 2 = ⟪p, u⟫ / ‖u‖ := by
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have h1 : ⟪householderToE3 u p, householderToE3 u u⟫ = ⟪p, u⟫ := inner_householderToE3 u p u
  rw [householderToE3_self, real_inner_smul_right, inner_eq_three] at h1
  simp only [mkE3_zero, mkE3_one, mkE3_two, mul_zero, add_zero, zero_add, mul_one] at h1
  exact eq_div_of_mul_eq hun (by linarith)

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- Rotates/reflects `R : PolyhedralRealization M` by `householderToE3 u` so that `u ≠ 0` aligns
with the positive $z$-axis `‖u‖ • mkE3 0 0 1`. -/
noncomputable def alignToE3 (u : E3) : PolyhedralRealization M :=
  R.mapOrthogonalInvolution (householderToE3 u) (householderToE3_involutive u)
    (inner_householderToE3 u)

/-- **Projective Dual-Origin Shift (`translateDual`)**: given `q₀ : E3` satisfying
`∀ x : M.Vert, ⟪R.v x, q₀⟫ < 1`, shifts dual face normals to `f' y = R.f y - q₀` and projectively
rescales primal vertex positions to `v' x = (1 - ⟪R.v x, q₀⟫)⁻¹ • R.v x`. -/
noncomputable def translateDual (q₀ : E3) (hq₀ : ∀ x : M.Vert, ⟪R.v x, q₀⟫ < 1) :
    PolyhedralRealization M where
  v x := (1 - ⟪R.v x, q₀⟫)⁻¹ • R.v x
  f y := R.f y - q₀
  incident_inner x y h := by
    have hpos : 1 - ⟪R.v x, q₀⟫ ≠ 0 := (sub_pos.mpr (hq₀ x)).ne'
    rw [real_inner_smul_left, inner_sub_right, R.incident_inner x y h, inv_mul_cancel₀ hpos]
  not_incident_inner x y h := by
    have hpos : 0 < 1 - ⟪R.v x, q₀⟫ := sub_pos.mpr (hq₀ x)
    rw [real_inner_smul_left, inner_sub_right, inv_mul_lt_iff₀ hpos, mul_one]
    linarith [R.not_incident_inner x y h]
  polytope_eq := by
    classical
    let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
    let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
    let v' : M.Vert → E3 := fun x ↦ (1 - ⟪R.v x, q₀⟫)⁻¹ • R.v x
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨x, rfl⟩ y
        have hpos : 0 < 1 - ⟪R.v x, q₀⟫ := sub_pos.mpr (hq₀ x)
        dsimp only [v']
        rw [real_inner_smul_left, inner_sub_right, inv_mul_le_iff₀ hpos, mul_one]
        linarith [R.inner_v_f_le_one x y]
      · intro p₁ hp₁ p₂ hp₂ a b ha hb hab y
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith [hp₁ y, hp₂ y]
    · intro p hp
      have hpy : ∀ y : M.Face, ⟪p, R.f y⟫ ≤ 1 + ⟪p, q₀⟫ := fun y ↦ by
        have h := hp y; rw [inner_sub_right] at h; linarith
      -- Show `c := 1 + ⟪p, q₀⟫ > 0` by finding `-η • q₀ ∈ convexHull ℝ (Set.range R.f)`.
      let η : ℝ := 1 / (1 + ‖q₀‖ * ∑ x : M.Vert, ‖R.v x‖)
      have hsum_nonneg : 0 ≤ ∑ x : M.Vert, ‖R.v x‖ :=
        Finset.sum_nonneg fun x _ ↦ norm_nonneg (R.v x)
      have hden_pos : 0 < 1 + ‖q₀‖ * ∑ x : M.Vert, ‖R.v x‖ :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (norm_nonneg q₀) hsum_nonneg)
      have hη_pos : 0 < η := one_div_pos.mpr hden_pos
      have hneg_mem : (-η) • q₀ ∈ convexHull ℝ (Set.range R.f) := by
        rw [R.dual_polytope_eq]
        intro x
        rw [real_inner_smul_right]
        have hvx_le : ‖R.v x‖ ≤ ∑ z : M.Vert, ‖R.v z‖ :=
          Finset.single_le_sum (fun z _ ↦ norm_nonneg (R.v z)) (Finset.mem_univ x)
        have hcs : -⟪R.v x, q₀⟫ ≤ ‖R.v x‖ * ‖q₀‖ := by
          linarith [neg_le_abs ⟪R.v x, q₀⟫, abs_real_inner_le_norm (R.v x) q₀]
        calc -η * ⟪R.v x, q₀⟫ = η * (-⟪R.v x, q₀⟫) := by ring
          _ ≤ η * (‖R.v x‖ * ‖q₀‖) := mul_le_mul_of_nonneg_left hcs hη_pos.le
          _ ≤ η * (‖q₀‖ * ∑ z : M.Vert, ‖R.v z‖) := by
            apply mul_le_mul_of_nonneg_left _ hη_pos.le
            nlinarith [norm_nonneg q₀]
          _ ≤ η * (1 + ‖q₀‖ * ∑ z : M.Vert, ‖R.v z‖) := by
            apply mul_le_mul_of_nonneg_left _ hη_pos.le; linarith
          _ = 1 := one_div_mul_cancel hden_pos.ne'
      have hle_half : convexHull ℝ (Set.range R.f) ⊆ {q : E3 | ⟪p, q⟫ ≤ 1 + ⟪p, q₀⟫} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨y, rfl⟩; exact hpy y
        · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
          change ⟪p, a • q₁ + b • q₂⟫ ≤ 1 + ⟪p, q₀⟫
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have h1 : a * ⟪p, q₁⟫ ≤ a * (1 + ⟪p, q₀⟫) := mul_le_mul_of_nonneg_left hq₁ ha
          have h2 : b * ⟪p, q₂⟫ ≤ b * (1 + ⟪p, q₀⟫) := mul_le_mul_of_nonneg_left hq₂ hb
          calc a * ⟪p, q₁⟫ + b * ⟪p, q₂⟫
              ≤ a * (1 + ⟪p, q₀⟫) + b * (1 + ⟪p, q₀⟫) := add_le_add h1 h2
            _ = (a + b) * (1 + ⟪p, q₀⟫) := by ring
            _ = 1 + ⟪p, q₀⟫ := by rw [hab, one_mul]
      have hneg_le : ⟪p, (-η) • q₀⟫ ≤ 1 + ⟪p, q₀⟫ := hle_half hneg_mem
      rw [real_inner_smul_right] at hneg_le
      have hc_pos : 0 < 1 + ⟪p, q₀⟫ := by
        have h1 : η ≤ (1 + η) * (1 + ⟪p, q₀⟫) := by linarith
        exact pos_of_mul_pos_right (lt_of_lt_of_le hη_pos h1) (by positivity)
      set c := 1 + ⟪p, q₀⟫
      have hcp_mem : c⁻¹ • p ∈ convexHull ℝ ((Finset.univ : Finset M.Vert).image R.v : Set E3) := by
        have hmem : c⁻¹ • p ∈ convexHull ℝ (Set.range R.v) := by
          rw [R.polytope_eq]
          intro y
          rw [real_inner_smul_left, inv_mul_le_iff₀ hc_pos, mul_one]
          exact hpy y
        simpa [Finset.coe_image] using hmem
      obtain ⟨u, hu0, hu1, hup⟩ := Finset.mem_convexHull.mp hcp_mem
      let g : M.Vert → ℝ := fun x ↦ c * u (R.v x) * (1 - ⟪R.v x, q₀⟫)
      have hg0 : ∀ x ∈ (Finset.univ : Finset M.Vert), 0 ≤ g x := fun x _ ↦ by
        dsimp only [g]
        have h1 : 0 ≤ u (R.v x) := hu0 (R.v x) (Finset.mem_image_of_mem R.v (Finset.mem_univ x))
        have h2 : 0 ≤ 1 - ⟪R.v x, q₀⟫ := (sub_pos.mpr (hq₀ x)).le
        positivity
      have hsum_u : ∑ x : M.Vert, u (R.v x) = 1 := by
        rw [← Finset.sum_image (fun x _ y _ hxy ↦ R.v_injective hxy)]; exact hu1
      have hsum_uv : ∑ x : M.Vert, u (R.v x) • R.v x = c⁻¹ • p := by
        have himg := Finset.sum_image (f := fun y : E3 ↦ u y • y)
          (s := (Finset.univ : Finset M.Vert)) (g := R.v)
          (fun x _ y _ hxy ↦ R.v_injective hxy)
        rw [← himg]
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hu1] using hup
      have hg1 : ∑ x : M.Vert, g x = 1 := by
        have hinner_cp : ⟪c⁻¹ • p, q₀⟫ = c⁻¹ * (c - 1) := by
          rw [real_inner_smul_left]; dsimp only [c]; ring
        have hsum_inner : ∑ x : M.Vert, u (R.v x) * ⟪R.v x, q₀⟫ = ⟪c⁻¹ • p, q₀⟫ := by
          rw [← hsum_uv, sum_inner]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [real_inner_smul_left]
        calc ∑ x : M.Vert, g x
            = c * (∑ x : M.Vert, u (R.v x) - ∑ x : M.Vert, u (R.v x) * ⟪R.v x, q₀⟫) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [g]; ring
          _ = c * (1 - c⁻¹ * (c - 1)) := by rw [hsum_u, hsum_inner, hinner_cp]
          _ = 1 := by field_simp [hc_pos.ne']; ring
      have hgv : (Finset.univ : Finset M.Vert).centerMass g v' = p := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hg1]
        have hterm : ∀ x : M.Vert, g x • v' x = c • (u (R.v x) • R.v x) := fun x ↦ by
          have hpos : 1 - ⟪R.v x, q₀⟫ ≠ 0 := (sub_pos.mpr (hq₀ x)).ne'
          dsimp only [g, v']
          rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hpos, mul_one]
        simp_rw [hterm, ← Finset.smul_sum, hsum_uv, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      rw [← hgv]
      exact Finset.centerMass_mem_convexHull _ hg0 (by rw [hg1]; exact zero_lt_one)
        (fun x _ ↦ ⟨x, rfl⟩)
  dual_polytope_eq := by
    let T_aff : E3 →ᵃ[ℝ] E3 := AffineMap.id ℝ E3 - AffineMap.const ℝ E3 q₀
    have hT_apply : ∀ q : E3, T_aff q = q - q₀ := fun _ ↦ rfl
    have hrange : Set.range (fun y ↦ R.f y - q₀) = T_aff '' Set.range R.f := by
      ext q
      simp only [Set.mem_range, Set.mem_image, hT_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨R.f y, ⟨y, rfl⟩, hy⟩,
        fun ⟨_, ⟨y, rfl⟩, hq⟩ ↦ ⟨y, hq⟩⟩
    rw [hrange, ← T_aff.image_convexHull, R.dual_polytope_eq]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, hT_apply]
    constructor
    · rintro ⟨q', hq', rfl⟩ x
      have hpos : 0 < 1 - ⟪R.v x, q₀⟫ := sub_pos.mpr (hq₀ x)
      rw [real_inner_smul_left, inv_mul_le_iff₀ hpos, mul_one, inner_sub_right]
      linarith [hq' x]
    · intro hq
      refine ⟨q + q₀, fun x ↦ ?_, add_sub_cancel_right q q₀⟩
      have hpos : 0 < 1 - ⟪R.v x, q₀⟫ := sub_pos.mpr (hq₀ x)
      have hx := hq x
      rw [real_inner_smul_left, inv_mul_le_iff₀ hpos, mul_one] at hx
      rw [inner_add_right]
      linarith

@[simp]
theorem translateDual_v (q₀ : E3) (hq₀ : ∀ x : M.Vert, ⟪R.v x, q₀⟫ < 1) (x : M.Vert) :
    (R.translateDual q₀ hq₀).v x = (1 - ⟪R.v x, q₀⟫)⁻¹ • R.v x := rfl

@[simp]
theorem translateDual_f (q₀ : E3) (hq₀ : ∀ x : M.Vert, ⟪R.v x, q₀⟫ < 1) (y : M.Face) :
    (R.translateDual q₀ hq₀).f y = R.f y - q₀ := rfl

end PolyhedralRealization

/-! ### 3. 2D Cyclic Fan Angle-Sum Theorem ($\sum_{k=0}^{m-1} \angle(u_k, u_{k+1}) = 2\pi$) -/

private theorem det2D_rot2D_right {e : E2} (he : ‖e‖ = 1) (θ : ℝ) :
    det2D e (rot2D θ e) = Real.sin θ := by
  have he2 : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
    have h := norm_sq_mkE2 (e.ofLp 0) (e.ofLp 1)
    rw [← eq_mkE2 e, he, one_pow] at h
    exact h.symm
  calc det2D e (rot2D θ e)
      = (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2) * Real.sin θ := by
        simp only [det2D_def, rot2D_ofLp_zero, rot2D_ofLp_one]; ring
    _ = Real.sin θ := by rw [he2, one_mul]

private theorem inner_rot2D_right {e : E2} (he : ‖e‖ = 1) (θ : ℝ) :
    ⟪e, rot2D θ e⟫ = Real.cos θ := by
  have he2 : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
    have h := norm_sq_mkE2 (e.ofLp 0) (e.ofLp 1)
    rw [← eq_mkE2 e, he, one_pow] at h
    exact h.symm
  calc ⟪e, rot2D θ e⟫
      = (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2) * Real.cos θ := by
        rw [eq_mkE2 e, mkE2_zero, mkE2_one, rot2D_def, mkE2_zero, mkE2_one, inner_mkE2]; ring
    _ = Real.cos θ := by rw [he2, one_mul]

private theorem det2D_rot2D_pair {e : E2} (he : ‖e‖ = 1) (α β : ℝ) :
    det2D (rot2D α e) (rot2D β e) = Real.sin (β - α) := by
  have h : rot2D β e = rot2D α (rot2D (β - α) e) := by
    rw [← rot2D_add, add_sub_cancel]
  rw [h, det2D_rot2D, det2D_rot2D_right he]

/-- **2D Cyclic Fan Angle-Sum Theorem**: if a cyclic sequence `u : ℕ → E2` of period `m ≥ 3`
(`u m = u 0`) has `0 < det2D (u k) (u (k + 1))` for all `k < m`, and every non-adjacent sector
(`1 ≤ k ≤ m - 2`) is separated from `u 0` by a vector `g : E2` with `0 < ⟪u 0, g⟫`,
`⟪u k, g⟫ ≤ 0`, and `⟪u (k + 1), g⟫ ≤ 0`, then
`∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) = 2 * Real.pi`. -/
theorem sum_angle_eq_two_pi_of_det2D_pos_and_separated {m : ℕ} (hm : 3 ≤ m)
    (u : ℕ → E2) (hper : u m = u 0)
    (hdet : ∀ k < m, 0 < det2D (u k) (u (k + 1)))
    (hsep : ∀ k, 1 ≤ k → k ≤ m - 2 →
      ∃ g : E2, 0 < ⟪u 0, g⟫ ∧ ⟪u k, g⟫ ≤ 0 ∧ ⟪u (k + 1), g⟫ ≤ 0) :
    ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) = 2 * Real.pi := by
  have hu_ne : ∀ k ≤ m, u k ≠ 0 := fun k hk ↦ by
    by_cases hlt : k < m
    · intro h0; have h := hdet k hlt; rw [h0, det2D_zero_left] at h; exact lt_irrefl 0 h
    · have hkm : k = m := by omega
      rw [hkm, hper]; intro h0; have h := hdet 0 (by omega)
      rw [h0, det2D_zero_left] at h; exact lt_irrefl 0 h
  let uhat : ℕ → E2 := fun k ↦ ‖u k‖⁻¹ • u k
  have huhat_norm : ∀ k ≤ m, ‖uhat k‖ = 1 := fun k hk ↦ by
    dsimp only [uhat]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne k hk))]
  let θ : ℕ → ℝ := fun k ↦ InnerProductGeometry.angle (u k) (u (k + 1))
  let Φ : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, θ j
  have hθ_pos : ∀ k < m, 0 < θ k := fun k hk ↦ by
    have hsin : 0 < Real.sin (θ k) := by
      have h1 := sin_angle_mul_norm_mul_norm_eq_det2D (hdet k hk).le
      have h2 : 0 < ‖u k‖ * ‖u (k + 1)‖ :=
        mul_pos (norm_pos_iff.mpr (hu_ne k hk.le)) (norm_pos_iff.mpr (hu_ne (k + 1) hk))
      exact pos_of_mul_pos_left (h1.symm ▸ hdet k hk) h2.le
    by_contra hle
    have h0 : θ k = 0 :=
      le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg (u k) (u (k + 1)))
    rw [h0, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  have hθ_lt_pi : ∀ k < m, θ k < Real.pi := fun k hk ↦ by
    have hsin : 0 < Real.sin (θ k) := by
      have h1 := sin_angle_mul_norm_mul_norm_eq_det2D (hdet k hk).le
      have h2 : 0 < ‖u k‖ * ‖u (k + 1)‖ :=
        mul_pos (norm_pos_iff.mpr (hu_ne k hk.le)) (norm_pos_iff.mpr (hu_ne (k + 1) hk))
      exact pos_of_mul_pos_left (h1.symm ▸ hdet k hk) h2.le
    refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi (u k) (u (k + 1))) fun hpi ↦ ?_
    rw [hpi, Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin
  have huhat_rot : ∀ k ≤ m, uhat k = rot2D (Φ k) (uhat 0) := by
    intro k hk
    induction k with
    | zero => simp [Φ]
    | succ k ih =>
      have hk_lt : k < m := hk
      have hstep := rot2D_angle_unit (hu_ne k hk_lt.le) (hu_ne (k + 1) hk) (hdet k hk_lt).le
      change rot2D (θ k) (uhat k) = uhat (k + 1) at hstep
      rw [← hstep, ih hk_lt.le, ← rot2D_add, add_comm]
      simp [Φ, Finset.sum_range_succ]
  have hΦ_pos : ∀ k, 1 ≤ k → k ≤ m → 0 < Φ k := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      dsimp only [Φ]
      rw [Finset.sum_range_succ]
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range k, θ j :=
        Finset.sum_nonneg fun j _ ↦ InnerProductGeometry.angle_nonneg (u j) (u (j + 1))
      linarith [hθ_pos k hkm]
  have hΦ_lt_two_pi : ∀ k, 1 ≤ k → k ≤ m - 1 → Φ k < 2 * Real.pi := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        dsimp only [Φ]
        rw [Finset.range_one, Finset.sum_singleton]
        linarith [hθ_lt_pi 0 (by omega), Real.pi_pos]
      · have hk_ge1 : 1 ≤ k := by omega
        have hk_le : k ≤ m - 2 := by omega
        have hprev : Φ k < 2 * Real.pi := ih hk_ge1 (by omega)
        have hsucc_eq : Φ (k + 1) = Φ k + θ k := by dsimp only [Φ]; exact Finset.sum_range_succ _ k
        by_contra hge
        have hge' : 2 * Real.pi ≤ Φ (k + 1) := not_lt.mp hge
        obtain ⟨g, hg0, hgk, hgk1⟩ := hsep k hk_ge1 hk_le
        have he_norm : ‖uhat 0‖ = 1 := huhat_norm 0 (by omega)
        have hcramer := det2D_cramer (uhat k) (uhat 0) (uhat (k + 1))
        have hrot_2pi : rot2D (2 * Real.pi) (uhat 0) = uhat 0 := by
          ext i; fin_cases i <;> simp [rot2D_ofLp_zero, rot2D_ofLp_one]
        have h1 : det2D (uhat k) (uhat (k + 1)) = Real.sin (θ k) := by
          have hpair := det2D_rot2D_pair he_norm (Φ k) (Φ (k + 1))
          rw [← huhat_rot k (by omega), ← huhat_rot (k + 1) (by omega), hsucc_eq,
            add_sub_cancel_left] at hpair
          exact hpair
        have h2 : det2D (uhat 0) (uhat (k + 1)) = Real.sin (Φ (k + 1) - 2 * Real.pi) := by
          have hpair := det2D_rot2D_pair he_norm (2 * Real.pi) (Φ (k + 1))
          rw [hrot_2pi, ← huhat_rot (k + 1) (by omega)] at hpair
          exact hpair
        have h3 : det2D (uhat k) (uhat 0) = Real.sin (2 * Real.pi - Φ k) := by
          have hpair := det2D_rot2D_pair he_norm (Φ k) (2 * Real.pi)
          rw [hrot_2pi, ← huhat_rot k (by omega)] at hpair
          exact hpair
        rw [h1, h2, h3] at hcramer
        have hinner_eq := congrArg (fun v : E2 ↦ ⟪v, g⟫) hcramer
        simp only [inner_add_left, real_inner_smul_left] at hinner_eq
        have huhat0_g : 0 < ⟪uhat 0, g⟫ := by
          dsimp only [uhat]
          rw [real_inner_smul_left]
          exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hu_ne 0 (by omega)))) hg0
        have huhatk_g : ⟪uhat k, g⟫ ≤ 0 := by
          dsimp only [uhat]
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos
            (inv_nonneg.mpr (norm_nonneg (u k))) hgk
        have huhatk1_g : ⟪uhat (k + 1), g⟫ ≤ 0 := by
          dsimp only [uhat]
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos
            (inv_nonneg.mpr (norm_nonneg (u (k + 1)))) hgk1
        have hθk_lt : θ k < Real.pi := hθ_lt_pi k (by omega)
        have hsin_θ : 0 < Real.sin (θ k) :=
          Real.sin_pos_of_pos_of_lt_pi (hθ_pos k (by omega)) hθk_lt
        have hsin1 : 0 ≤ Real.sin (Φ (k + 1) - 2 * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsin2 : 0 < Real.sin (2 * Real.pi - Φ k) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hlhs_pos : 0 < Real.sin (θ k) * ⟪uhat 0, g⟫ := mul_pos hsin_θ huhat0_g
        have hrhs_nonpos :
            Real.sin (Φ (k + 1) - 2 * Real.pi) * ⟪uhat k, g⟫ +
              Real.sin (2 * Real.pi - Φ k) * ⟪uhat (k + 1), g⟫ ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos hsin1 huhatk_g)
            (mul_nonpos_of_nonneg_of_nonpos hsin2.le huhatk1_g)
        linarith
  have hΦm_pos : 0 < Φ m := hΦ_pos m (by omega) le_rfl
  have hΦm_lt_3pi : Φ m < 3 * Real.pi := by
    have h1 : Φ (m - 1) < 2 * Real.pi := hΦ_lt_two_pi (m - 1) (by omega) le_rfl
    have h2 : θ (m - 1) < Real.pi := hθ_lt_pi (m - 1) (by omega)
    have h3 : Φ m = Φ (m - 1) + θ (m - 1) := by
      dsimp only [Φ]
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Finset.sum_range_succ]
    linarith
  have huhat_m : uhat m = uhat 0 := by dsimp only [uhat]; rw [hper]
  have hcos_m : Real.cos (Φ m) = 1 := by
    have h1 := huhat_rot m le_rfl
    rw [huhat_m] at h1
    have h2 := inner_rot2D_right (huhat_norm 0 (by omega)) (Φ m)
    rw [← h1, real_inner_self_eq_norm_sq, huhat_norm 0 (by omega), one_pow] at h2
    exact h2.symm
  by_cases hle_pi : Φ m ≤ Real.pi
  · have hEq := Real.injOn_cos ⟨hΦm_pos.le, hle_pi⟩ ⟨le_rfl, Real.pi_pos.le⟩
      (hcos_m.trans Real.cos_zero.symm)
    linarith
  · by_cases hlt_2pi : Φ m < 2 * Real.pi
    · have hcos_sub : Real.cos (2 * Real.pi - Φ m) = 1 := by
        rw [Real.cos_two_pi_sub, hcos_m]
      have hEq := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (hcos_sub.trans Real.cos_zero.symm)
      linarith
    · have hcos_sub : Real.cos (Φ m - 2 * Real.pi) = 1 := by
        have h : Real.cos (Φ m - 2 * Real.pi + 2 * Real.pi) = Real.cos (Φ m - 2 * Real.pi) :=
          Real.cos_add_two_pi (Φ m - 2 * Real.pi)
        rw [sub_add_cancel] at h
        exact h.symm.trans hcos_m
      have hEq := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (hcos_sub.trans Real.cos_zero.symm)
      linarith

/-- Sign-agnostic version of `sum_angle_eq_two_pi_of_det2D_pos_and_separated`: if `det2D (u 0) (u 1)
≠ 0` and all consecutive `det2D (u k) (u (k + 1))` have the same sign as `det2D (u 0) (u 1)`, then
`∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) = 2 * Real.pi`. -/
theorem sum_angle_eq_two_pi_of_det2D_same_sign_and_separated {m : ℕ} (hm : 3 ≤ m)
    (u : ℕ → E2) (hper : u m = u 0)
    (hdet0 : det2D (u 0) (u 1) ≠ 0)
    (hsame : ∀ k < m, 0 < det2D (u 0) (u 1) * det2D (u k) (u (k + 1)))
    (hsep : ∀ k, 1 ≤ k → k ≤ m - 2 →
      ∃ g : E2, 0 < ⟪u 0, g⟫ ∧ ⟪u k, g⟫ ≤ 0 ∧ ⟪u (k + 1), g⟫ ≤ 0) :
    ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) = 2 * Real.pi := by
  rcases lt_or_gt_of_ne hdet0 with hneg | hpos
  · let u' : ℕ → E2 := fun k ↦ conjE2 (u k)
    have hEq : ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) =
        ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u' k) (u' (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ (angle_conjE2 (u k) (u (k + 1))).symm
    rw [hEq]
    refine sum_angle_eq_two_pi_of_det2D_pos_and_separated hm u' (congrArg conjE2 hper)
      (fun k hk ↦ ?_) (fun k hk1 hk2 ↦ ?_)
    · dsimp only [u']
      rw [det2D_conjE2, neg_pos]
      exact neg_of_mul_pos_right (hsame k hk) hneg.le
    · obtain ⟨g, hg0, hgk, hgk1⟩ := hsep k hk1 hk2
      refine ⟨conjE2 g, ?_, ?_, ?_⟩ <;> simpa [u']
  · refine sum_angle_eq_two_pi_of_det2D_pos_and_separated hm u hper (fun k hk ↦ ?_) hsep
    exact pos_of_mul_pos_right (hsame k hk) hpos.le

/-! ### 4. Strict Positivity of Vertex Curvature (Euclid Book XI Proposition 21) -/

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- Around any vertex `x = M.vertOf d₀` with `m = M.degree x`, for `1 ≤ k ≤ m - 2`, the incoming
neighbor `prevCornerVert M d₀` is not incident to face `M.faceOf ((M.rot ^ k) d₀)`. -/
theorem not_incident_prevCornerVert_rot_pow_of_lt {d₀ : D} {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ M.degree (M.vertOf d₀) - 2) :
    ¬ M.Incident (prevCornerVert M d₀) (M.faceOf ((M.rot ^ k) d₀)) := by
  set x := M.vertOf d₀
  set m := M.degree x
  have hm3 : 3 ≤ m := M.three_le_degree x
  set dk := (M.rot ^ k) d₀
  have hdk_vert : M.vertOf dk = x :=
    M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp [dk]⟩)
  intro hinc
  have hy_ne : M.faceOf d₀ ≠ M.faceOf dk := fun hEq ↦ by
    have hd_eq : d₀ = dk := M.same_vert_same_face_eq hdk_vert.symm hEq
    have hinj := injOn_rot_pow_range_degree M d₀
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 0 < m)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k < m)))
      (by simpa [dk] using hd_eq)
    omega
  obtain ⟨e, he1, he2, hef⟩ := M.exists_shared_edge_of_two_common_verts hy_ne
    (prevCornerVert_ne_vertOf M d₀).symm
    (M.incident_vertOf_faceOf d₀) ⟨dk, hdk_vert, rfl⟩
    (incident_prevCornerVert_faceOf M d₀) hinc
  have he_eq : e = d₀ := M.no_parallel e d₀
    (M.vertOf_eq_iff.mp he1) (M.vertOf_eq_iff.mp he2)
  rw [he_eq] at hef
  rcases hef with ⟨_, h2⟩ | ⟨h1, _⟩
  · have hrot_m1 : M.faceOf ((M.rot ^ (m - 1)) d₀) = M.faceOf (M.inv d₀) := by
      have hlen : (permCycleList M.rot d₀).length = m := by
        dsimp only [m, x]
        rw [permCycleList_length, M.degree_def]
        congr 1; ext d'; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
        exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
      have hpow_m : (M.rot ^ m) d₀ = d₀ := hlen ▸ permCycleList_pow_length M.rot d₀
      calc M.faceOf ((M.rot ^ (m - 1)) d₀)
          = M.faceOf (M.faceRot ((M.rot ^ (m - 1)) d₀)) := (M.faceOf_faceRot _).symm
        _ = M.faceOf (M.inv ((M.rot ^ (m - 1 + 1)) d₀)) := by
          rw [pow_succ', Perm.mul_apply]; rfl
        _ = M.faceOf (M.inv d₀) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hpow_m]
    have hm1_vert : M.vertOf ((M.rot ^ (m - 1)) d₀) = x :=
      M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨(m - 1 : ℕ), by rw [zpow_natCast]⟩)
    have hdk_eq : dk = (M.rot ^ (m - 1)) d₀ :=
      M.same_vert_same_face_eq (hdk_vert.trans hm1_vert.symm) (h2.symm.trans hrot_m1.symm)
    have hinj := injOn_rot_pow_range_degree M d₀
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k < m)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : m - 1 < m)))
      hdk_eq
    omega
  · exact hy_ne h1

/-- At any dart `d`, `prevCornerVert M d` is not incident to the adjacent face
`M.faceOf (M.rot d)`. -/
theorem not_incident_prevCornerVert_faceOf_rot (d : D) :
    ¬ M.Incident (prevCornerVert M d) (M.faceOf (M.rot d)) := by
  have h := not_incident_prevCornerVert_rot_pow_of_lt (M := M) (d₀ := d) (k := 1) le_rfl
    (by have := M.three_le_degree (M.vertOf d); omega)
  simpa using h

/-- At any dart `d`, `nextCornerVert M (M.rot d)` is not incident to `M.faceOf d`. -/
theorem not_incident_nextCornerVert_rot_faceOf (d : D) :
    ¬ M.Incident (nextCornerVert M (M.rot d)) (M.faceOf d) := by
  set x := M.vertOf d
  set m := M.degree x
  have hm3 : 3 ≤ m := M.three_le_degree x
  have hlen : (permCycleList M.rot d).length = m := by
    dsimp only [m, x]
    rw [permCycleList_length, M.degree_def]
    congr 1; ext d'; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hpow_m : (M.rot ^ m) d = d := hlen ▸ permCycleList_pow_length M.rot d
  let d2 := (M.rot ^ 2) d
  have hprev_d2 : prevCornerVert M d2 = nextCornerVert M (M.rot d) := by
    change prevCornerVert M (M.rot (M.rot d)) = nextCornerVert M (M.rot d)
    exact prevCornerVert_rot M (M.rot d)
  have hd2_vert : M.vertOf d2 = x :=
    M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨2, by simp [d2]⟩)
  have hpow_m2 : (M.rot ^ (m - 2)) d2 = d := by
    dsimp only [d2]
    rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ m), hpow_m]
  have hdeg_d2 : M.degree (M.vertOf d2) = m := congrArg M.degree hd2_vert
  have h := not_incident_prevCornerVert_rot_pow_of_lt (M := M) (d₀ := d2) (k := m - 2)
    (by omega) (by rw [hdeg_d2])
  rwa [hprev_d2, hpow_m2] at h

/-- **Euclid Book XI Proposition 21 — Strict Positivity of Vertex Curvature**:
for every metric convex polyhedral realization `R : PolyhedralRealization M` and every vertex
`x : M.Vert`, the sum of the incident interior face corner angles around `x` is strictly less than
$2\pi$, so `0 < R.vertexCurvature x`. -/
theorem vertexCurvature_pos (x : M.Vert) : 0 < R.vertexCurvature x := by
  classical
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  obtain ⟨d₀, hd₀_x⟩ := Quotient.exists_rep x
  -- Align `-N_x = -∑ y ∈ Fx, R.f y` with the positive z-axis via `alignToE3`.
  let Fx : Finset M.Face := Finset.univ.filter fun y : M.Face ↦ M.Incident x y
  let Nx : E3 := ∑ y ∈ Fx, R.f y
  have hNx_x : ⟪R.v x, Nx⟫ = (Fx.card : ℝ) := by
    dsimp only [Nx]
    rw [inner_sum,
      Finset.sum_congr rfl fun y hy ↦ R.incident_inner x y (Finset.mem_filter.mp hy).2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hNx_lt_dart : ∀ e : D, M.vertOf e = x → ⟪R.v (prevCornerVert M e) - R.v x, Nx⟫ < 0 :=
    fun e he ↦ by
      let y₀ := M.faceOf (M.rot e)
      have hy₀x : M.Incident x y₀ := ⟨M.rot e, by rw [M.vertOf_rot, he], rfl⟩
      have hy₀z : ¬ M.Incident (prevCornerVert M e) y₀ :=
        not_incident_prevCornerVert_faceOf_rot e
      have hy₀_mem : y₀ ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀x⟩
      rw [inner_sub_left, hNx_x]
      dsimp only [Nx]
      rw [inner_sum]
      have hlt : ∑ y ∈ Fx, ⟪R.v (prevCornerVert M e), R.f y⟫ < ∑ _y ∈ Fx, (1 : ℝ) :=
        Finset.sum_lt_sum (fun y _ ↦ R.inner_v_f_le_one (prevCornerVert M e) y)
          ⟨y₀, hy₀_mem, R.not_incident_inner (prevCornerVert M e) y₀ hy₀z⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
      linarith
  have hFx_pos : 0 < Fx.card :=
    Finset.card_pos.mpr ⟨M.faceOf d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₀, hd₀_x, rfl⟩⟩
  have hnegNx_ne : -Nx ≠ 0 := by
    intro h0
    have h1 := hNx_x
    rw [neg_eq_zero.mp h0, inner_zero_right] at h1
    have : (0 : ℝ) < (Fx.card : ℝ) := Nat.cast_pos.mpr hFx_pos
    linarith
  let R' := R.alignToE3 (-Nx)
  have hcurv_eq : R.vertexCurvature x = R'.vertexCurvature x :=
    (R.mapOrthogonalInvolution_vertexCurvature (householderToE3 (-Nx))
      (householderToE3_involutive (-Nx)) (inner_householderToE3 (-Nx)) x).symm
  rw [hcurv_eq, R'.vertexCurvature_eq_sub_sum_range hd₀_x]
  set m := M.degree x
  have hm3 : 3 ≤ m := M.three_le_degree x
  have hd₀_vert : M.vertOf d₀ = x := hd₀_x
  have hlen : (permCycleList M.rot d₀).length = m := by
    dsimp only [m]
    rw [← hd₀_vert, permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hpow_m : (M.rot ^ m) d₀ = d₀ := hlen ▸ permCycleList_pow_length M.rot d₀
  let d : ℕ → D := fun k ↦ (M.rot ^ k) d₀
  have hd_per : ∀ k, d (k + m) = d k := fun k ↦ by
    dsimp only [d]; rw [pow_add, Perm.mul_apply, hpow_m]
  have hd_vert : ∀ k, M.vertOf (d k) = x := fun k ↦ by
    rw [← hd₀_vert]; exact M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp [d]⟩)
  let w : ℕ → E3 := fun k ↦ R'.prevCornerVec (d k)
  have hw_next : ∀ k, R'.nextCornerVec (d k) = w (k + 1) := fun k ↦ by
    dsimp only [w, d]; rw [pow_succ', Perm.mul_apply, R'.prevCornerVec_rot]
  have hw_z_pos : ∀ k, 0 < (w k).ofLp 2 := fun k ↦ by
    have hw_eq : w k = householderToE3 (-Nx) (R.prevCornerVec (d k)) := by
      dsimp only [w, R', alignToE3]
      exact R.mapOrthogonalInvolution_prevCornerVec _ _ _ (d k)
    rw [hw_eq, householderToE3_ofLp_two hnegNx_ne, prevCornerVec_def, hd_vert k, inner_neg_right]
    have hlt := hNx_lt_dart (d k) (hd_vert k)
    exact div_pos (neg_pos.mpr hlt) (norm_pos_iff.mpr hnegNx_ne)
  -- Slice each ray `w k` at height `z = 1`: `A k = ((w k).ofLp 2)⁻¹ • w k`.
  let A : ℕ → E3 := fun k ↦ ((w k).ofLp 2)⁻¹ • w k
  have hA_per : ∀ k, A (k + m) = A k := fun k ↦ by
    have hw_per : w (k + m) = w k := by dsimp only [w]; rw [hd_per]
    dsimp only [A]; rw [hw_per]
  have hA_two : ∀ k, (A k).ofLp 2 = 1 := fun k ↦ by
    dsimp only [A]
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ (hw_z_pos k).ne']
  have hangle_A : ∀ k, R'.cornerAngle (d k) = InnerProductGeometry.angle (A k) (A (k + 1)) :=
    fun k ↦ by
      rw [cornerAngle_def, hw_next k]
      dsimp only [A]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (hw_z_pos k)),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (hw_z_pos (k + 1)))]
  -- 2D projection `p k = proj2D (A k)` and centroid-shifted `u k = p k - b₀`.
  let p : ℕ → E2 := fun k ↦ proj2D (A k)
  let b₀ : E2 := (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, p j
  let u : ℕ → E2 := fun k ↦ p k - b₀
  have hu_per : ∀ k, u (k + m) = u k := fun k ↦ by dsimp only [u, p]; rw [hA_per]
  have hu_sub : ∀ j k, u j - u k = p j - p k := fun j k ↦ sub_sub_sub_cancel_right (p j) (p k) b₀
  have hA_sub_two : ∀ j k, (A j - A k).ofLp 2 = 0 := fun j k ↦ by
    rw [PiLp.sub_apply, hA_two j, hA_two k, sub_self]
  -- Face normal projections `g k = proj2D (R'.f (M.faceOf (d k)))`.
  let y : ℕ → M.Face := fun k ↦ M.faceOf (d k)
  let g : ℕ → E2 := fun k ↦ proj2D (R'.f (y k))
  have hA_inner_f : ∀ j k, ⟪A j, R'.f (y k)⟫ =
      ((w j).ofLp 2)⁻¹ * (⟪R'.v (prevCornerVert M (d j)), R'.f (y k)⟫ - 1) := fun j k ↦ by
    dsimp only [A, w]
    rw [real_inner_smul_left]
    congr 1
    rw [prevCornerVec_def, inner_sub_left, hd_vert j,
      R'.incident_inner x (y k) ⟨d k, hd_vert k, rfl⟩]
  have hA_inner_f_self : ∀ k, ⟪A k, R'.f (y k)⟫ = 0 := fun k ↦ by
    rw [hA_inner_f, R'.incident_inner _ _ (incident_prevCornerVert_faceOf M (d k)), sub_self,
      mul_zero]
  have hA_inner_f_succ : ∀ k, ⟪A (k + 1), R'.f (y k)⟫ = 0 := fun k ↦ by
    have hprev : prevCornerVert M (d (k + 1)) = nextCornerVert M (d k) := by
      dsimp only [d]; rw [pow_succ', Perm.mul_apply, prevCornerVert_rot]
    rw [hA_inner_f, hprev, R'.incident_inner _ _ (incident_nextCornerVert_faceOf M (d k)), sub_self,
      mul_zero]
  have hA_inner_f_le : ∀ j k, ⟪A j, R'.f (y k)⟫ ≤ 0 := fun j k ↦ by
    rw [hA_inner_f]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hw_z_pos j).le)
      (sub_nonpos.mpr (R'.inner_v_f_le_one _ _))
  have hA_inner_f_neg_of_not_inc : ∀ j k, ¬ M.Incident (prevCornerVert M (d j)) (y k) →
      ⟪A j, R'.f (y k)⟫ < 0 := fun j k hnot ↦ by
    rw [hA_inner_f]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hw_z_pos j))
      (sub_neg.mpr (R'.not_incident_inner _ _ hnot))
  have hu_sub_inner_g : ∀ j k, ⟪u j - u k, g k⟫ = ⟪A j, R'.f (y k)⟫ := fun j k ↦ by
    rw [hu_sub]
    have h1 := inner_eq_inner_proj2D_add (A j - A k) (R'.f (y k))
    rw [hA_sub_two j k, zero_mul, add_zero, map_sub] at h1
    rw [← h1, inner_sub_left, hA_inner_f_self k, sub_zero]
  have hu_edge_orth : ∀ k, ⟪u (k + 1) - u k, g k⟫ = 0 := fun k ↦ by
    rw [hu_sub_inner_g, hA_inner_f_succ]
  have hu_inner_g_eq_succ : ∀ k, ⟪u (k + 1), g k⟫ = ⟪u k, g k⟫ := fun k ↦
    sub_eq_zero.mp (by rw [← inner_sub_left, hu_edge_orth])
  have hu_inner_g_pos : ∀ k, 0 < ⟪u k, g k⟫ := fun k ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : ⟪u k, g k⟫ = (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ⟪u k - u j, g k⟫ := by
      simp_rw [hu_sub]
      dsimp only [u, b₀]
      rw [inner_sub_left, real_inner_smul_left, sum_inner]
      have hsum : ∑ j ∈ Finset.range m, ⟪p k - p j, g k⟫ =
          (m : ℝ) * ⟪p k, g k⟫ - ∑ j ∈ Finset.range m, ⟪p j, g k⟫ := by
        simp_rw [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      rw [hsum]; field_simp [hm_pos.ne']
    rw [h1]
    refine mul_pos (inv_pos.mpr hm_pos) ?_
    have hle : ∀ j ∈ Finset.range m, 0 ≤ ⟪u k - u j, g k⟫ := fun j _ ↦ by
      rw [ ← neg_sub, inner_neg_left, hu_sub_inner_g, neg_nonneg]; exact hA_inner_f_le j k
    let j₂ := (k + 2) % m
    have hj₂_mem : j₂ ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hj₂_eq : u j₂ = u (k + 2) := by
      have hdiv := (Nat.div_add_mod (k + 2) m).symm
      have hper_iter : ∀ q n, u (n + m * q) = u n := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => intro n; rw [Nat.mul_succ, ← add_assoc, hu_per, ih]
      conv_rhs => rw [hdiv, add_comm (m * _), hper_iter]
    have hlt_k2 : 0 < ⟪u k - u j₂, g k⟫ := by
      rw [hj₂_eq, ← neg_sub, inner_neg_left, hu_sub_inner_g, neg_pos]
      apply hA_inner_f_neg_of_not_inc
      have hd2 : prevCornerVert M (d (k + 2)) = nextCornerVert M (M.rot (d k)) := by
        dsimp only [d]
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, prevCornerVert_rot]
      rw [hd2]
      exact not_incident_nextCornerVert_rot_faceOf (d k)
    exact Finset.sum_pos' hle ⟨j₂, hj₂_mem, hlt_k2⟩
  -- Non-collinearity of `(u k, u (k + 1))` and same-sign consecutive determinants.
  have hdet_ne : ∀ k, det2D (u k) (u (k + 1)) ≠ 0 := fun k h0 ↦ by
    have hcramer := det2D_cramer (u k) (u (k + 2)) (u (k + 1))
    rw [h0, zero_smul] at hcramer
    have hinner := congrArg (fun v : E2 ↦ ⟪v, g k⟫) hcramer
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, hu_inner_g_eq_succ k]
      at hinner
    have hsum_det : det2D (u (k + 2)) (u (k + 1)) + det2D (u k) (u (k + 2)) =
        det2D (u (k + 2) - u k) (u (k + 1) - u k) := by
      rw [det2D_sub_left (u (k + 2)) (u k) (u (k + 1) - u k),
        det2D_sub_right (u (k + 2)) (u (k + 1)) (u k),
        det2D_sub_right (u k) (u (k + 1)) (u k),
        det2D_self, det2D_swap (u (k + 2)) (u k), h0]
      ring
    have hdet_diff0 : det2D (u (k + 2) - u k) (u (k + 1) - u k) = 0 := by
      have hfactor : (det2D (u (k + 2)) (u (k + 1)) + det2D (u k) (u (k + 2))) * ⟪u k, g k⟫ = 0 :=
        by linarith
      rw [hsum_det] at hfactor
      exact (mul_eq_zero.mp hfactor).resolve_right (hu_inner_g_pos k).ne'
    have horth := det2D_mul_inner_add_det2D_mul_inner (u (k + 2) - u k) (u (k + 1) - u k)
      (mkE2 (-(u (k + 1) - u k).ofLp 1) ((u (k + 1) - u k).ofLp 0)) (g k)
    rw [hdet_diff0, zero_mul, zero_add, hu_edge_orth k, mul_zero] at horth
    have hself : det2D (u (k + 1) - u k)
        (mkE2 (-(u (k + 1) - u k).ofLp 1) ((u (k + 1) - u k).ofLp 0)) =
        ‖u (k + 1) - u k‖ ^ 2 := by
      set v := u (k + 1) - u k
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, det2D_def, mkE2_zero, mkE2_one]
      ring
    rw [hself] at horth
    have hnorm_ne : ‖u (k + 1) - u k‖ ^ 2 ≠ 0 := by
      have hne_A : A (k + 1) ≠ A k := fun hEq ↦ by
        have h1 : ⟪A (k + 1), R'.f (y (k + 1))⟫ = 0 := hA_inner_f_self (k + 1)
        have h2 : ⟪A k, R'.f (y (k + 1))⟫ < 0 :=
          hA_inner_f_neg_of_not_inc k (k + 1) (by
            have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
              dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
            rw [hrot]; exact not_incident_prevCornerVert_faceOf_rot (d k))
        rw [hEq] at h1; linarith
      have hnormA : ‖A (k + 1) - A k‖ ^ 2 = ‖u (k + 1) - u k‖ ^ 2 := by
        rw [norm_sq_eq_norm_sq_proj2D_add, hA_sub_two, zero_pow two_ne_zero, add_zero, map_sub,
          hu_sub]
      rw [← hnormA]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_A))
    have hlt_k2 : ⟪u (k + 2) - u k, g k⟫ < 0 := by
      rw [hu_sub_inner_g]
      apply hA_inner_f_neg_of_not_inc
      have hd2 : prevCornerVert M (d (k + 2)) = nextCornerVert M (M.rot (d k)) := by
        dsimp only [d]
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, prevCornerVert_rot]
      rw [hd2]; exact not_incident_nextCornerVert_rot_faceOf (d k)
    exact (mul_eq_zero.mp horth).elim hnorm_ne hlt_k2.ne
  have hdet_step : ∀ k, 0 < det2D (u k) (u (k + 1)) * det2D (u (k + 1)) (u (k + 2)) := fun k ↦ by
    let gk : E2 := ⟪u (k + 1), g (k + 1)⟫ • g k - ⟪u (k + 1), g k⟫ • g (k + 1)
    have hgk_mid : ⟪u (k + 1), gk⟫ = 0 := by
      dsimp only [gk]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
    have hgk_left : 0 < ⟪u k, gk⟫ := by
      dsimp only [gk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪u (k + 1), g (k + 1)⟫ * ⟪u k, g k⟫ -
          ⟪u (k + 1), g k⟫ * ⟪u k, g (k + 1)⟫ =
          ⟪u k, g k⟫ * (-⟪u k - u (k + 1), g (k + 1)⟫) := by
        rw [inner_sub_left (u k) (u (k + 1)) (g (k + 1)), hu_inner_g_eq_succ k]; ring
      rw [h1, hu_sub_inner_g]
      refine mul_pos (hu_inner_g_pos k) (neg_pos.mpr (hA_inner_f_neg_of_not_inc k (k + 1) ?_))
      have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
        dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
      rw [hrot]; exact not_incident_prevCornerVert_faceOf_rot (d k)
    have hgk_right : ⟪u (k + 2), gk⟫ < 0 := by
      dsimp only [gk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        hu_inner_g_eq_succ (k + 1)]
      have h1 : ⟪u (k + 1), g (k + 1)⟫ * ⟪u (k + 2), g k⟫ -
          ⟪u (k + 1), g k⟫ * ⟪u (k + 1), g (k + 1)⟫ =
          ⟪u (k + 1), g (k + 1)⟫ * ⟪u (k + 2) - u k, g k⟫ := by
        rw [inner_sub_left (u (k + 2)) (u k) (g k), hu_inner_g_eq_succ k]; ring
      rw [h1, hu_sub_inner_g]
      refine mul_neg_of_pos_of_neg (hu_inner_g_pos (k + 1))
        (hA_inner_f_neg_of_not_inc (k + 2) k ?_)
      have hd2 : prevCornerVert M (d (k + 2)) = nextCornerVert M (M.rot (d k)) := by
        dsimp only [d]
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, prevCornerVert_rot]
      rw [hd2]; exact not_incident_nextCornerVert_rot_faceOf (d k)
    have hid := det2D_mul_inner_add_det2D_mul_inner (u k) (u (k + 1)) (u (k + 2)) gk
    rw [hgk_mid, mul_zero] at hid
    have hrel : det2D (u k) (u (k + 1)) * (-⟪u (k + 2), gk⟫) =
        det2D (u (k + 1)) (u (k + 2)) * ⟪u k, gk⟫ := by linarith
    have hpos_r : 0 < -⟪u (k + 2), gk⟫ := neg_pos.mpr hgk_right
    have hmul := congrArg (det2D (u k) (u (k + 1)) * ·) hrel
    have hsq_pos : 0 < det2D (u k) (u (k + 1)) ^ 2 * (-⟪u (k + 2), gk⟫) :=
      mul_pos (sq_pos_of_ne_zero (hdet_ne k)) hpos_r
    have hrew : det2D (u k) (u (k + 1)) * (det2D (u k) (u (k + 1)) * -⟪u (k + 2), gk⟫) =
        det2D (u k) (u (k + 1)) ^ 2 * (-⟪u (k + 2), gk⟫) := by ring
    rw [hrew] at hmul
    have hprod_pos : 0 < (det2D (u k) (u (k + 1)) * det2D (u (k + 1)) (u (k + 2))) * ⟪u k, gk⟫ :=
      by linarith
    exact pos_of_mul_pos_left hprod_pos hgk_left.le
  have hdet_same : ∀ k < m, 0 < det2D (u 0) (u 1) * det2D (u k) (u (k + 1)) := by
    intro k hk
    induction k with
    | zero => exact mul_self_pos.mpr (hdet_ne 0)
    | succ k ih =>
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hstep := hdet_step k
      have hsq : 0 < det2D (u k) (u (k + 1)) ^ 2 := sq_pos_of_ne_zero (hdet_ne k)
      nlinarith
  have hsum_u_2pi : ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) =
      2 * Real.pi := by
    refine sum_angle_eq_two_pi_of_det2D_same_sign_and_separated hm3 u
      (by simpa using hu_per 0) (hdet_ne 0) hdet_same (fun k hk1 hk2 ↦ ?_)
    let gk : E2 := ⟪u k, g k⟫ • g 0 - ⟪u 0, g 0⟫ • g k
    refine ⟨gk, ?_, ?_, ?_⟩
    · dsimp only [gk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪u k, g k⟫ * ⟪u 0, g 0⟫ - ⟪u 0, g 0⟫ * ⟪u 0, g k⟫ =
          ⟪u 0, g 0⟫ * (-⟪u 0 - u k, g k⟫) := by
        rw [inner_sub_left (u 0) (u k) (g k)]; ring
      rw [h1, hu_sub_inner_g]
      refine mul_pos (hu_inner_g_pos 0) (neg_pos.mpr (hA_inner_f_neg_of_not_inc 0 k ?_))
      exact not_incident_prevCornerVert_rot_pow_of_lt hk1 (by rw [hd_vert 0]; exact hk2)
    · dsimp only [gk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪u k, g k⟫ * ⟪u k, g 0⟫ - ⟪u 0, g 0⟫ * ⟪u k, g k⟫ =
          ⟪u k, g k⟫ * ⟪u k - u 0, g 0⟫ := by
        rw [inner_sub_left (u k) (u 0) (g 0)]; ring
      rw [h1, hu_sub_inner_g]
      exact mul_nonpos_of_nonneg_of_nonpos (hu_inner_g_pos k).le (hA_inner_f_le k 0)
    · dsimp only [gk]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hu_inner_g_eq_succ k]
      have h1 : ⟪u k, g k⟫ * ⟪u (k + 1), g 0⟫ - ⟪u 0, g 0⟫ * ⟪u k, g k⟫ =
          ⟪u k, g k⟫ * ⟪u (k + 1) - u 0, g 0⟫ := by
        rw [inner_sub_left (u (k + 1)) (u 0) (g 0)]; ring
      rw [h1, hu_sub_inner_g]
      exact mul_nonpos_of_nonneg_of_nonpos (hu_inner_g_pos k).le (hA_inner_f_le (k + 1) 0)
  -- Compare 3D triangle angle sums of `0, A k, A (k + 1)` with 2D triangles `0, u k, u (k + 1)`.
  have hnorm_sub : ∀ j l, ‖A j - A l‖ = ‖u j - u l‖ := fun j l ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (A j - A l)), ← Real.sqrt_sq (norm_nonneg (u j - u l)),
      norm_sq_eq_norm_sq_proj2D_add, hA_sub_two, zero_pow two_ne_zero, add_zero, map_sub, hu_sub]
  have hinner_sub : ∀ j₁ j₂ l, ⟪A j₁ - A l, A j₂ - A l⟫ = ⟪u j₁ - u l, u j₂ - u l⟫ :=
    fun j₁ j₂ l ↦ by
      rw [inner_eq_inner_proj2D_add, hA_sub_two, zero_mul, add_zero, map_sub, map_sub,
        hu_sub, hu_sub]
  have hproj_angle_eq : ∀ k,
      InnerProductGeometry.angle (A k - A (k + 1)) (A (k + 2) - A (k + 1)) =
        InnerProductGeometry.angle (u k - u (k + 1)) (u (k + 2) - u (k + 1)) := fun k ↦ by
    simp only [InnerProductGeometry.angle, hinner_sub, hnorm_sub]
  have hlt_each : ∀ k,
      InnerProductGeometry.angle (A k - A (k + 1)) (A (k + 2) - A (k + 1)) <
        InnerProductGeometry.angle (A k - A (k + 1)) (-A (k + 1)) +
          InnerProductGeometry.angle (-A (k + 1)) (A (k + 2) - A (k + 1)) := fun k ↦ by
    have hle := InnerProductGeometry.angle_le_angle_add_angle
      (A k - A (k + 1)) (-A (k + 1)) (A (k + 2) - A (k + 1))
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hA1_ne : -A (k + 1) ≠ 0 := fun h0 ↦ by
      have h := hA_two (k + 1); rw [neg_eq_zero.mp h0] at h; exact zero_ne_one h
    rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff hA1_ne).mp hEq with hpi | hspan
    · rw [hproj_angle_eq k] at hpi
      have hsin0 : Real.sin
          (InnerProductGeometry.angle (u k - u (k + 1)) (u (k + 2) - u (k + 1))) = 0 := by
        rw [hpi, Real.sin_pi]
      have hdet0 := sin_angle_mul_norm_mul_norm_eq_abs_det2D
        (u k - u (k + 1)) (u (k + 2) - u (k + 1))
      rw [hsin0, zero_mul] at hdet0
      have hdet_sub : det2D (u k - u (k + 1)) (u (k + 2) - u (k + 1)) = 0 :=
        abs_eq_zero.mp hdet0.symm
      have hcramer := det2D_cramer_sub (u k) (u (k + 1)) (u (k + 2))
      rw [det2D_swap (u k - u (k + 1)) (u (k + 2) - u (k + 1)), hdet_sub, neg_zero,
        zero_smul] at hcramer
      have hinner := congrArg (fun v : E2 ↦ ⟪v, g (k + 1)⟫) hcramer
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
        hu_edge_orth (k + 1), mul_zero, add_zero, hu_sub_inner_g] at hinner
      have hneg := hA_inner_f_neg_of_not_inc k (k + 1) (by
        have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
          dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
        rw [hrot]; exact not_incident_prevCornerVert_faceOf_rot (d k))
      exact (mul_eq_zero.mp hinner.symm).elim (hdet_ne (k + 1)) hneg.ne
    · rw [Submodule.mem_span_pair] at hspan
      obtain ⟨c₁, c₂, hc⟩ := hspan
      have htwo := congrArg (fun v : E3 ↦ v.ofLp 2) hc
      simp only [PiLp.add_apply, PiLp.neg_apply, NNReal.smul_def, PiLp.smul_apply, smul_eq_mul,
        hA_sub_two, mul_zero, add_zero, hA_two] at htwo
      linarith
  have heq_each_2D : ∀ k,
      InnerProductGeometry.angle (u k - u (k + 1)) (u (k + 2) - u (k + 1)) =
        InnerProductGeometry.angle (u k - u (k + 1)) (-u (k + 1)) +
          InnerProductGeometry.angle (-u (k + 1)) (u (k + 2) - u (k + 1)) := fun k ↦ by
    have hcramer := det2D_cramer_sub (u k) (u (k + 1)) (u (k + 2))
    have hinner := congrArg (fun v : E2 ↦ ⟪v, g (k + 1)⟫) hcramer
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
      hu_edge_orth (k + 1), mul_zero, add_zero, hu_sub_inner_g] at hinner
    have hpos_g : 0 < ⟪u (k + 1), g (k + 1)⟫ := hu_inner_g_pos (k + 1)
    have hneg_A : ⟪A k, R'.f (y (k + 1))⟫ < 0 :=
      hA_inner_f_neg_of_not_inc k (k + 1) (by
        have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
          dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
        rw [hrot]; exact not_incident_prevCornerVert_faceOf_rot (d k))
    have hsame_sign : 0 <
        det2D (u (k + 2) - u (k + 1)) (u k - u (k + 1)) * det2D (u (k + 1)) (u (k + 2)) := by
      have h1 : det2D (u (k + 2) - u (k + 1)) (u k - u (k + 1)) * ⟪u (k + 1), g (k + 1)⟫ =
          det2D (u (k + 1)) (u (k + 2)) * (-⟪A k, R'.f (y (k + 1))⟫) := by linarith
      have h2 := congrArg (det2D (u (k + 1)) (u (k + 2)) * ·) h1
      have h3 : det2D (u (k + 1)) (u (k + 2)) *
          (det2D (u (k + 1)) (u (k + 2)) * -⟪A k, R'.f (y (k + 1))⟫) =
          det2D (u (k + 1)) (u (k + 2)) ^ 2 * (-⟪A k, R'.f (y (k + 1))⟫) := by ring
      rw [h3] at h2
      have h4 : 0 < det2D (u (k + 1)) (u (k + 2)) ^ 2 * (-⟪A k, R'.f (y (k + 1))⟫) :=
        mul_pos (sq_pos_of_ne_zero (hdet_ne (k + 1))) (neg_pos.mpr hneg_A)
      have h5 : 0 < (det2D (u (k + 2) - u (k + 1)) (u k - u (k + 1)) *
          det2D (u (k + 1)) (u (k + 2))) * ⟪u (k + 1), g (k + 1)⟫ := by linarith
      exact pos_of_mul_pos_left h5 hpos_g.le
    set D0 := det2D (u (k + 2) - u (k + 1)) (u k - u (k + 1))
    set D1 := det2D (u (k + 1)) (u (k + 2))
    set D2 := det2D (u k) (u (k + 1))
    have hD0_ne : D0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hsame_sign; exact lt_irrefl 0 hsame_sign
    have hc1_pos : 0 < D1 / D0 := div_pos_iff.mpr
      (mul_pos_iff.mp (mul_comm D0 D1 ▸ hsame_sign))
    have hc2_pos : 0 < D2 / D0 := by
      have hstep := hdet_step k
      change 0 < D2 * D1 at hstep
      have hprod : 0 < D0 * D2 := by
        have hsq : 0 < D1 ^ 2 := sq_pos_of_ne_zero (hdet_ne (k + 1))
        nlinarith
      exact div_pos_iff.mpr (mul_pos_iff.mp (mul_comm D0 D2 ▸ hprod))
    have hcomb :
        -u (k + 1) = (D1 / D0) • (u k - u (k + 1)) + (D2 / D0) • (u (k + 2) - u (k + 1)) := by
      have h := congrArg (D0⁻¹ • ·) hcramer
      rw [smul_smul, inv_mul_cancel₀ hD0_ne, one_smul, smul_add, smul_smul, smul_smul,
        ← div_eq_inv_mul, ← div_eq_inv_mul] at h
      exact h
    have hu1_ne : -u (k + 1) ≠ 0 := neg_ne_zero.mpr fun h0 ↦
      hdet_ne (k + 1) (by rw [h0, det2D_zero_left])
    refine InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hu1_ne ?_
    rw [Submodule.mem_span_pair]
    exact ⟨⟨D1 / D0, hc1_pos.le⟩, ⟨D2 / D0, hc2_pos.le⟩, hcomb.symm⟩
  -- Triangle angle sum in each 3D triangle `0, A k, A (k + 1)` and 2D triangle `0, u k, u (k + 1)`.
  have htri_3D : ∀ k,
      InnerProductGeometry.angle (A k) (A (k + 1)) +
        InnerProductGeometry.angle (-A k) (A (k + 1) - A k) +
        InnerProductGeometry.angle (A k - A (k + 1)) (-A (k + 1)) = Real.pi := fun k ↦ by
    have hA_ne : A k ≠ 0 := fun h0 ↦ by have h := hA_two k; rw [h0] at h; exact zero_ne_one h
    have h := angle_sum_eq_pi_of_ne (p₁ := A k) (p₂ := 0) (A (k + 1)) hA_ne.symm
    simp only [sub_zero, zero_sub] at h
    linarith [InnerProductGeometry.angle_comm (-A (k + 1)) (A k - A (k + 1)),
      InnerProductGeometry.angle_comm (A (k + 1) - A k) (-A k)]
  have htri_2D : ∀ k,
      InnerProductGeometry.angle (u k) (u (k + 1)) +
        InnerProductGeometry.angle (-u k) (u (k + 1) - u k) +
        InnerProductGeometry.angle (u k - u (k + 1)) (-u (k + 1)) = Real.pi := fun k ↦ by
    have hu_ne : u k ≠ 0 := fun h0 ↦ hdet_ne k (by rw [h0, det2D_zero_left])
    have h := angle_sum_eq_pi_of_ne (p₁ := u k) (p₂ := 0) (u (k + 1)) hu_ne.symm
    simp only [sub_zero, zero_sub] at h
    linarith [InnerProductGeometry.angle_comm (-u (k + 1)) (u k - u (k + 1)),
      InnerProductGeometry.angle_comm (u (k + 1) - u k) (-u k)]
  have hshift_sum : ∀ f : ℕ → ℝ, (∀ k, f (k + m) = f k) →
      ∑ k ∈ Finset.range m, f (k + 1) = ∑ k ∈ Finset.range m, f k := fun f hf ↦ by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one] at hn
    rw [hn, Finset.sum_range_succ' f n, Finset.sum_range_succ (fun k ↦ f (k + 1)) n,
      ← zero_add (n + 1), ← hn, hf 0]
  have hsum_3D_lt :
      ∑ k ∈ Finset.range m, InnerProductGeometry.angle (A k) (A (k + 1)) <
        ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) := by
    have hsum_corner_lt :
        ∑ k ∈ Finset.range m,
          (InnerProductGeometry.angle (u k - u (k + 1)) (-u (k + 1)) +
            InnerProductGeometry.angle (-u (k + 1)) (u (k + 2) - u (k + 1))) <
        ∑ k ∈ Finset.range m,
          (InnerProductGeometry.angle (A k - A (k + 1)) (-A (k + 1)) +
            InnerProductGeometry.angle (-A (k + 1)) (A (k + 2) - A (k + 1))) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        fun k _ ↦ ?_
      rw [← heq_each_2D k, ← hproj_angle_eq k]
      exact hlt_each k
    have hsum_shift_3D :
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (-A (k + 1)) (A (k + 2) - A (k + 1)) =
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (-A k) (A (k + 1) - A k) :=
      hshift_sum (fun k ↦ InnerProductGeometry.angle (-A k) (A (k + 1) - A k)) fun k ↦ by
        simp only [hA_per (k + 1), show k + m + 1 = k + 1 + m by omega, hA_per k]
    have hsum_shift_2D :
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (-u (k + 1)) (u (k + 2) - u (k + 1)) =
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (-u k) (u (k + 1) - u k) :=
      hshift_sum (fun k ↦ InnerProductGeometry.angle (-u k) (u (k + 1) - u k)) fun k ↦ by
        simp only [hu_per (k + 1), show k + m + 1 = k + 1 + m by omega, hu_per k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_shift_2D, hsum_shift_3D]
      at hsum_corner_lt
    have hsum_tri_3D :
        ∑ k ∈ Finset.range m, InnerProductGeometry.angle (A k) (A (k + 1)) +
          (∑ k ∈ Finset.range m, InnerProductGeometry.angle (A k - A (k + 1)) (-A (k + 1)) +
            ∑ k ∈ Finset.range m, InnerProductGeometry.angle (-A k) (A (k + 1) - A k)) =
          ∑ _k ∈ Finset.range m, Real.pi := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by linarith [htri_3D k]
    have hsum_tri_2D :
        ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) +
          (∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k - u (k + 1)) (-u (k + 1)) +
            ∑ k ∈ Finset.range m, InnerProductGeometry.angle (-u k) (u (k + 1) - u k)) =
          ∑ _k ∈ Finset.range m, Real.pi := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by linarith [htri_2D k]
    linarith
  have hsum_eq : ∑ k ∈ Finset.range m, R'.cornerAngle ((M.rot ^ k) d₀) =
      ∑ k ∈ Finset.range m, InnerProductGeometry.angle (A k) (A (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ hangle_A k
  linarith

end PolyhedralRealization

end PolyhedralScaling

end Papers.arxiv_2212_14721
