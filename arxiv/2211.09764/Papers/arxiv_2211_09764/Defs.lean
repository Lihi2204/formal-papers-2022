module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Core Definitions for Planar Conics, Tangency, and Quadrilaterals

Foundational definitions on `EuclideanSpace ℝ (Fin 2)` and `Polygon (EuclideanSpace ℝ (Fin 2)) 4`
for the formalization of `arXiv:2211.09764v1`:

* Planar lines (`IsLine`, `AreParallelLines`), parallel vectors (`AreMultiples`), the 90-degree
  counterclockwise rotation matrix `rot90`, and quadratic forms `quadEval`.
* Reflectional centers (`IsCenter`), nonempty quadratic curves (`IsConic`), affine-standard
  `unitCircle`, `unitHyperbola`, `unitParabola`, and affine-invariant conic classes
  (`IsEllipse`, `IsHyperbola`, `IsParabola`).
* Hyperbola asymptotes (`IsAsymptote`), parabola axes of symmetry (`IsAxisOfSymmetry`),
  direction along a conic (`IsDirectedAlong`), and line-conic tangency (`IsTangent`).
* Quadrilateral predicates and loci on `Polygon (EuclideanSpace ℝ (Fin 2)) 4`:
  `NoThreeCollinear`, `extSide`, `IsTrapezoid`, `IsParallelogram`, `HasParallelDiagonals`,
  `IsStrictlyConvexQuad`, `VerticesInConvexPosition`, `IsTangentToQuad`, `PassesThroughQuad`,
  `IsHiddenVertex02`, `IsHiddenVertex13`, `IsThirdDiagMidpoint`, and the standard angle
  quadrilateral `stdQuad`.

## Main declarations

* `Papers.arxiv_2211_09764.quadEval`, `Papers.arxiv_2211_09764.rot90`,
  `Papers.arxiv_2211_09764.IsLine`, `Papers.arxiv_2211_09764.AreParallelLines`,
  `Papers.arxiv_2211_09764.AreMultiples`, `Papers.arxiv_2211_09764.IsCenter`.
* `Papers.arxiv_2211_09764.unitCircle`, `Papers.arxiv_2211_09764.unitHyperbola`,
  `Papers.arxiv_2211_09764.unitParabola`, `Papers.arxiv_2211_09764.IsConic`,
  `Papers.arxiv_2211_09764.IsEllipse`, `Papers.arxiv_2211_09764.IsHyperbola`,
  `Papers.arxiv_2211_09764.IsParabola`.
* `Papers.arxiv_2211_09764.IsAsymptote`, `Papers.arxiv_2211_09764.IsAxisOfSymmetry`,
  `Papers.arxiv_2211_09764.IsDirectedAlong`, `Papers.arxiv_2211_09764.IsTangent`.
* `Papers.arxiv_2211_09764.NoThreeCollinear`, `Papers.arxiv_2211_09764.extSide`,
  `Papers.arxiv_2211_09764.IsTrapezoid`, `Papers.arxiv_2211_09764.IsParallelogram`,
  `Papers.arxiv_2211_09764.HasParallelDiagonals`,
  `Papers.arxiv_2211_09764.IsStrictlyConvexQuad`,
  `Papers.arxiv_2211_09764.VerticesInConvexPosition`,
  `Papers.arxiv_2211_09764.IsTangentToQuad`, `Papers.arxiv_2211_09764.PassesThroughQuad`,
  `Papers.arxiv_2211_09764.IsHiddenVertex02`, `Papers.arxiv_2211_09764.IsHiddenVertex13`,
  `Papers.arxiv_2211_09764.IsThirdDiagMidpoint`, `Papers.arxiv_2211_09764.stdQuad`.

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{defn:affine trans}`: `EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)` (with
  matrix-vector equivalence proved in `ConicCenters.lean`).
* `\label{defn:center}`: `IsCenter`.
* `\label{defn:directed along}`: `IsDirectedAlong`.
* `\label{defn:tangency}`: `IsTangent`.
* `\label{defn:two hidden vertices, third diag midpoint}`: `IsHiddenVertex02`, `IsHiddenVertex13`,
  `IsThirdDiagMidpoint`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace EuclideanGeometry Affine

namespace Papers.arxiv_2211_09764

/-! ### Planar Quadratic Forms, Rotation, Lines, and Centers -/

/-- The quadratic polynomial $f(x) = x^\top A x + v^\top x + s$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadEval (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪v, x⟫_ℝ + s

/-- Definitional expansion of `quadEval`. -/
theorem quadEval_def (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quadEval A v s x = ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪v, x⟫_ℝ + s := by rfl

/-- Coordinate expansion of `quadEval` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem quadEval_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quadEval A v s x =
      A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2 +
        v 0 * x 0 + v 1 * x 1 + s := by
  rw [quadEval_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.toLpLin_apply,
    Matrix.mulVec, WithLp.ofLp_toLp]
  ring

/-- The counterclockwise $90^\circ$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.
-/
def rot90 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional expansion of `rot90`. -/
theorem rot90_def :
    rot90 = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (0 : ℝ)
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

@[simp] theorem rot90_zero_zero : rot90 0 0 = 0 := by rfl
@[simp] theorem rot90_zero_one : rot90 0 1 = -1 := by rfl
@[simp] theorem rot90_one_zero : rot90 1 0 = 1 := by rfl
@[simp] theorem rot90_one_one : rot90 1 1 = 0 := by rfl

/-- Coordinate formula for `rot90.toEuclideanLin x`. -/
@[simp] theorem rot90_toEuclideanLin_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90.toEuclideanLin x) 0 = -x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate formula for `rot90.toEuclideanLin x`. -/
@[simp] theorem rot90_toEuclideanLin_one (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90.toEuclideanLin x) 1 = x 0 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two vectors in the plane are multiples of each other if one is a real scalar multiple of the
other. -/
def AreMultiples (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ r : ℝ, x = r • y) ∨ (∃ r : ℝ, y = r • x)

/-- Definitional expansion of `AreMultiples`. -/
theorem areMultiples_def (x y : EuclideanSpace ℝ (Fin 2)) :
    AreMultiples x y = ((∃ r : ℝ, x = r • y) ∨ (∃ r : ℝ, y = r • x)) := by rfl

@[simp] theorem areMultiples_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    AreMultiples x y ↔ (∃ r : ℝ, x = r • y) ∨ (∃ r : ℝ, y = r • x) := by exact Iff.rfl

/-- A subset of `EuclideanSpace ℝ (Fin 2)` is a line if it is the carrier of a $1$-dimensional
affine subspace. -/
def IsLine (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L

/-- Definitional expansion of `IsLine`. -/
theorem isLine_def (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLine L = (∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L) := by rfl

@[simp] theorem isLine_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    IsLine L ↔ ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L := by
  exact Iff.rfl

/-- Two subsets of `EuclideanSpace ℝ (Fin 2)` are parallel lines if they are carriers of parallel
$1$-dimensional affine subspaces. -/
def AreParallelLines (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ S₁ S₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    Module.finrank ℝ S₁.direction = 1 ∧ Module.finrank ℝ S₂.direction = 1 ∧
      (S₁ : Set (EuclideanSpace ℝ (Fin 2))) = L₁ ∧
      (S₂ : Set (EuclideanSpace ℝ (Fin 2))) = L₂ ∧
      S₁ ∥ S₂

/-- Definitional expansion of `AreParallelLines`. -/
theorem areParallelLines_def (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    AreParallelLines L₁ L₂ = (∃ S₁ S₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ S₁.direction = 1 ∧ Module.finrank ℝ S₂.direction = 1 ∧
        (S₁ : Set (EuclideanSpace ℝ (Fin 2))) = L₁ ∧
        (S₂ : Set (EuclideanSpace ℝ (Fin 2))) = L₂ ∧
        S₁ ∥ S₂) := by rfl

@[simp] theorem areParallelLines_iff {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))} :
    AreParallelLines L₁ L₂ ↔ ∃ S₁ S₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ S₁.direction = 1 ∧ Module.finrank ℝ S₂.direction = 1 ∧
        (S₁ : Set (EuclideanSpace ℝ (Fin 2))) = L₁ ∧
        (S₂ : Set (EuclideanSpace ℝ (Fin 2))) = L₂ ∧
        S₁ ∥ S₂ := by exact Iff.rfl

/-- A point $c \in \mathbb{R}^2$ is a center of a subset $U \subseteq \mathbb{R}^2$ if $U$ is
invariant under point reflection $x \mapsto 2c - x$ through $c$. -/
def IsCenter (U : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ U, (2 : ℝ) • c - x ∈ U

/-- Definitional expansion of `IsCenter`. -/
theorem isCenter_def (U : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) :
    IsCenter U c = (∀ x ∈ U, (2 : ℝ) • c - x ∈ U) := by rfl

@[simp] theorem isCenter_iff {U : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} :
    IsCenter U c ↔ ∀ x ∈ U, (2 : ℝ) • c - x ∈ U := by exact Iff.rfl

/-! ### Conic Sections, Asymptotes, Symmetry Axes, and Tangency -/

/-- The standard unit circle $\{x \in \mathbb{R}^2 : x_0^2 + x_1^2 = 1\}$. -/
def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- Definitional expansion of `unitCircle`. -/
theorem unitCircle_def :
    unitCircle = {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + x 1 ^ 2 = 1} := by rfl

@[simp] theorem mem_unitCircle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCircle ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by exact Iff.rfl

/-- The standard unit hyperbola $\{x \in \mathbb{R}^2 : x_0^2 - x_1^2 = 1\}$. -/
def unitHyperbola : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 - x 1 ^ 2 = 1}

/-- Definitional expansion of `unitHyperbola`. -/
theorem unitHyperbola_def :
    unitHyperbola = {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 - x 1 ^ 2 = 1} := by rfl

@[simp] theorem mem_unitHyperbola_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitHyperbola ↔ x 0 ^ 2 - x 1 ^ 2 = 1 := by exact Iff.rfl

/-- The standard unit parabola $\{x \in \mathbb{R}^2 : x_1 = x_0^2\}$. -/
def unitParabola : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = x 0 ^ 2}

/-- Definitional expansion of `unitParabola`. -/
theorem unitParabola_def :
    unitParabola = {x : EuclideanSpace ℝ (Fin 2) | x 1 = x 0 ^ 2} := by rfl

@[simp] theorem mem_unitParabola_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitParabola ↔ x 1 = x 0 ^ 2 := by exact Iff.rfl

/-- A subset $H \subseteq \mathbb{R}^2$ is a conic section if it is nonempty and equal to the zero
locus of a quadratic polynomial $x^\top A x + v^\top x + s$ with a nonzero symmetric $2 \times 2$
matrix $A$. -/
def IsConic (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  H.Nonempty ∧ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
    A.IsSymm ∧ A ≠ 0 ∧ H = {x | quadEval A v s x = 0}

/-- Definitional expansion of `IsConic`. -/
theorem isConic_def (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConic H = (H.Nonempty ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
        A.IsSymm ∧ A ≠ 0 ∧ H = {x | quadEval A v s x = 0}) := by rfl

@[simp] theorem isConic_iff {H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConic H ↔ H.Nonempty ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
        A.IsSymm ∧ A ≠ 0 ∧ H = {x | quadEval A v s x = 0} := by exact Iff.rfl

/-- A subset $H \subseteq \mathbb{R}^2$ is an ellipse if it is the image of the unit circle under
an invertible affine transformation. -/
def IsEllipse (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), H = φ '' unitCircle

/-- Definitional expansion of `IsEllipse`. -/
theorem isEllipse_def (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEllipse H = (∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitCircle) := by rfl

@[simp] theorem isEllipse_iff {H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsEllipse H ↔ ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitCircle := by exact Iff.rfl

/-- A subset $H \subseteq \mathbb{R}^2$ is a hyperbola if it is the image of the unit hyperbola
under an invertible affine transformation. -/
def IsHyperbola (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), H = φ '' unitHyperbola

/-- Definitional expansion of `IsHyperbola`. -/
theorem isHyperbola_def (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHyperbola H = (∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitHyperbola) := by rfl

@[simp] theorem isHyperbola_iff {H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsHyperbola H ↔ ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitHyperbola := by exact Iff.rfl

/-- A subset $H \subseteq \mathbb{R}^2$ is a parabola if it is the image of the standard parabola
under an invertible affine transformation. -/
def IsParabola (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), H = φ '' unitParabola

/-- Definitional expansion of `IsParabola`. -/
theorem isParabola_def (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsParabola H = (∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitParabola) := by rfl

@[simp] theorem isParabola_iff {H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsParabola H ↔ ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      H = φ '' unitParabola := by exact Iff.rfl

/-- A line $L$ is an asymptote of $H$ if $H$ approaches $L$ arbitrarily closely at arbitrarily large
norm. -/
def IsAsymptote (H L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsLine L ∧ ∀ R > 0, ∀ ε > 0, ∃ x ∈ H, R < ‖x‖ ∧ ∃ y ∈ L, dist x y < ε

/-- Definitional expansion of `IsAsymptote`. -/
theorem isAsymptote_def (H L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAsymptote H L =
      (IsLine L ∧ ∀ R > 0, ∀ ε > 0, ∃ x ∈ H, R < ‖x‖ ∧ ∃ y ∈ L, dist x y < ε) := by rfl

@[simp] theorem isAsymptote_iff {H L : Set (EuclideanSpace ℝ (Fin 2))} :
    IsAsymptote H L ↔
      IsLine L ∧ ∀ R > 0, ∀ ε > 0, ∃ x ∈ H, R < ‖x‖ ∧ ∃ y ∈ L, dist x y < ε := by exact Iff.rfl

/-- A line $L$ is an axis of symmetry of $H$ if orthogonal reflection across $L$ preserves $H$. -/
def IsAxisOfSymmetry (H L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Nonempty S),
    Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L ∧
      ∀ x ∈ H, EuclideanGeometry.reflection S x ∈ H

/-- Definitional expansion of `IsAxisOfSymmetry`. -/
theorem isAxisOfSymmetry_def (H L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAxisOfSymmetry H L =
      (∃ (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Nonempty S),
        Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L ∧
          ∀ x ∈ H, EuclideanGeometry.reflection S x ∈ H) := by rfl

@[simp] theorem isAxisOfSymmetry_iff {H L : Set (EuclideanSpace ℝ (Fin 2))} :
    IsAxisOfSymmetry H L ↔
      ∃ (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Nonempty S),
        Module.finrank ℝ S.direction = 1 ∧ (S : Set (EuclideanSpace ℝ (Fin 2))) = L ∧
          ∀ x ∈ H, EuclideanGeometry.reflection S x ∈ H := by exact Iff.rfl

/-- A line $L$ is directed along a conic $H$ if $H$ is a hyperbola and $L$ is parallel to an
asymptote of $H$, or if $H$ is a parabola and $L$ is parallel to an axis of symmetry of $H$. -/
def IsDirectedAlong (L H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (IsHyperbola H ∧ ∃ L', IsAsymptote H L' ∧ AreParallelLines L L') ∨
  (IsParabola H ∧ ∃ L', IsAxisOfSymmetry H L' ∧ AreParallelLines L L')

/-- Definitional expansion of `IsDirectedAlong`. -/
theorem isDirectedAlong_def (L H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsDirectedAlong L H =
      ((IsHyperbola H ∧ ∃ L', IsAsymptote H L' ∧ AreParallelLines L L') ∨
        (IsParabola H ∧ ∃ L', IsAxisOfSymmetry H L' ∧ AreParallelLines L L')) := by rfl

@[simp] theorem isDirectedAlong_iff {L H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsDirectedAlong L H ↔
      (IsHyperbola H ∧ ∃ L', IsAsymptote H L' ∧ AreParallelLines L L') ∨
        (IsParabola H ∧ ∃ L', IsAxisOfSymmetry H L' ∧ AreParallelLines L L') := by exact Iff.rfl

/-- A line $L$ is tangent to a conic $H$ if either (1) $L$ intersects $H$ at a unique point and is
not directed along $H$, or (2) $H$ is a hyperbola and $L$ is one of its asymptotes. -/
def IsTangent (L H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ((∃! x, x ∈ L ∩ H) ∧ ¬ IsDirectedAlong L H) ∨ (IsHyperbola H ∧ IsAsymptote H L)

/-- Definitional expansion of `IsTangent`. -/
theorem isTangent_def (L H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTangent L H =
      (((∃! x, x ∈ L ∩ H) ∧ ¬ IsDirectedAlong L H) ∨
        (IsHyperbola H ∧ IsAsymptote H L)) := by rfl

@[simp] theorem isTangent_iff {L H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsTangent L H ↔
      ((∃! x, x ∈ L ∩ H) ∧ ¬ IsDirectedAlong L H) ∨
        (IsHyperbola H ∧ IsAsymptote H L) := by exact Iff.rfl

/-! ### Quadrilaterals on `Polygon (EuclideanSpace ℝ (Fin 2)) 4` -/

/-- No three vertices of the quadrilateral $Q$ are collinear. -/
def NoThreeCollinear (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    ¬ Collinear ℝ ({Q i, Q j, Q k} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional expansion of `NoThreeCollinear`. -/
theorem noThreeCollinear_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    NoThreeCollinear Q = (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({Q i, Q j, Q k} : Set (EuclideanSpace ℝ (Fin 2)))) := by rfl

@[simp] theorem noThreeCollinear_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    NoThreeCollinear Q ↔ ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({Q i, Q j, Q k} : Set (EuclideanSpace ℝ (Fin 2))) := by exact Iff.rfl

/-- The $i$-th extended side of a quadrilateral $Q$, as the affine span of $Q_i$ and
$Q_{i+1 \pmod 4}$. -/
noncomputable def extSide (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (affineSpan ℝ ({Q i, Q (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional expansion of `extSide`. -/
theorem extSide_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    extSide Q i =
      (affineSpan ℝ ({Q i, Q (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp] theorem mem_extSide_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {i : Fin 4}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ extSide Q i ↔
      x ∈ affineSpan ℝ ({Q i, Q (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact Iff.rfl

/-- A quadrilateral $Q$ is a trapezoid (inclusive sense) if at least one pair of opposite extended
sides is parallel. -/
def IsTrapezoid (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  AreParallelLines (extSide Q 0) (extSide Q 2) ∨ AreParallelLines (extSide Q 1) (extSide Q 3)

/-- Definitional expansion of `IsTrapezoid`. -/
theorem isTrapezoid_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsTrapezoid Q =
      (AreParallelLines (extSide Q 0) (extSide Q 2) ∨
        AreParallelLines (extSide Q 1) (extSide Q 3)) := by rfl

@[simp] theorem isTrapezoid_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsTrapezoid Q ↔
      AreParallelLines (extSide Q 0) (extSide Q 2) ∨
        AreParallelLines (extSide Q 1) (extSide Q 3) := by exact Iff.rfl

/-- A quadrilateral $Q$ is a parallelogram if both pairs of opposite extended sides are parallel. -/
def IsParallelogram (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  AreParallelLines (extSide Q 0) (extSide Q 2) ∧ AreParallelLines (extSide Q 1) (extSide Q 3)

/-- Definitional expansion of `IsParallelogram`. -/
theorem isParallelogram_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsParallelogram Q =
      (AreParallelLines (extSide Q 0) (extSide Q 2) ∧
        AreParallelLines (extSide Q 1) (extSide Q 3)) := by rfl

@[simp] theorem isParallelogram_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsParallelogram Q ↔
      AreParallelLines (extSide Q 0) (extSide Q 2) ∧
        AreParallelLines (extSide Q 1) (extSide Q 3) := by exact Iff.rfl

/-- The two extended diagonals of $Q$ are parallel. -/
def HasParallelDiagonals (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  AreParallelLines
    (affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
    (affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional expansion of `HasParallelDiagonals`. -/
theorem hasParallelDiagonals_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    HasParallelDiagonals Q =
      AreParallelLines
        (affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))
        (affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp] theorem hasParallelDiagonals_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    HasParallelDiagonals Q ↔
      AreParallelLines
        (affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))
        (affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by exact Iff.rfl

/-- A quadrilateral $Q$ is strictly convex (with either counterclockwise or clockwise orientation)
if it is strictly positively convex with respect to `stdPlaneOrientation` or its opposite. -/
def IsStrictlyConvexQuad (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
    Q.IsStrictlyPosConvex (-EuclideanGeometry.stdPlaneOrientation)

/-- Definitional expansion of `IsStrictlyConvexQuad`. -/
theorem isStrictlyConvexQuad_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsStrictlyConvexQuad Q =
      (Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
        Q.IsStrictlyPosConvex (-EuclideanGeometry.stdPlaneOrientation)) := by rfl

@[simp] theorem isStrictlyConvexQuad_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsStrictlyConvexQuad Q ↔
      Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
        Q.IsStrictlyPosConvex (-EuclideanGeometry.stdPlaneOrientation) := by exact Iff.rfl

/-- The four vertices of $Q$ are in convex position if no vertex lies in the convex hull of the
remaining three vertices. -/
def VerticesInConvexPosition (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  ∀ i : Fin 4, Q i ∉ convexHull ℝ (Q '' {j : Fin 4 | j ≠ i})

/-- Definitional expansion of `VerticesInConvexPosition`. -/
theorem verticesInConvexPosition_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    VerticesInConvexPosition Q =
      (∀ i : Fin 4, Q i ∉ convexHull ℝ (Q '' {j : Fin 4 | j ≠ i})) := by rfl

@[simp] theorem verticesInConvexPosition_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    VerticesInConvexPosition Q ↔
      ∀ i : Fin 4, Q i ∉ convexHull ℝ (Q '' {j : Fin 4 | j ≠ i}) := by exact Iff.rfl

/-- A conic $H$ is tangent to a quadrilateral $Q$ if it is tangent to all four extended sides of
$Q$. -/
def IsTangentToQuad (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin 4, IsTangent (extSide Q i) H

/-- Definitional expansion of `IsTangentToQuad`. -/
theorem isTangentToQuad_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTangentToQuad Q H = (∀ i : Fin 4, IsTangent (extSide Q i) H) := by rfl

@[simp] theorem isTangentToQuad_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {H : Set (EuclideanSpace ℝ (Fin 2))} :
    IsTangentToQuad Q H ↔ ∀ i : Fin 4, IsTangent (extSide Q i) H := by exact Iff.rfl

/-- A conic $H$ passes through the four vertices of a quadrilateral $Q$. -/
def PassesThroughQuad (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (H : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin 4, Q i ∈ H

/-- Definitional expansion of `PassesThroughQuad`. -/
theorem passesThroughQuad_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (H : Set (EuclideanSpace ℝ (Fin 2))) :
    PassesThroughQuad Q H = (∀ i : Fin 4, Q i ∈ H) := by rfl

@[simp] theorem passesThroughQuad_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {H : Set (EuclideanSpace ℝ (Fin 2))} :
    PassesThroughQuad Q H ↔ ∀ i : Fin 4, Q i ∈ H := by exact Iff.rfl

/-- The first hidden vertex of a non-trapezoid quadrilateral $Q$: the intersection of extended
sides $0$ and $2$. -/
def IsHiddenVertex02 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ IsTrapezoid Q ∧ p ∈ extSide Q 0 ∧ p ∈ extSide Q 2

/-- Definitional expansion of `IsHiddenVertex02`. -/
theorem isHiddenVertex02_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex02 Q p = (¬ IsTrapezoid Q ∧ p ∈ extSide Q 0 ∧ p ∈ extSide Q 2) := by rfl

@[simp] theorem isHiddenVertex02_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsHiddenVertex02 Q p ↔ ¬ IsTrapezoid Q ∧ p ∈ extSide Q 0 ∧ p ∈ extSide Q 2 := by exact Iff.rfl

/-- The second hidden vertex of a non-trapezoid quadrilateral $Q$: the intersection of extended
sides $1$ and $3$. -/
def IsHiddenVertex13 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ IsTrapezoid Q ∧ q ∈ extSide Q 1 ∧ q ∈ extSide Q 3

/-- Definitional expansion of `IsHiddenVertex13`. -/
theorem isHiddenVertex13_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsHiddenVertex13 Q q = (¬ IsTrapezoid Q ∧ q ∈ extSide Q 1 ∧ q ∈ extSide Q 3) := by rfl

@[simp] theorem isHiddenVertex13_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {q : EuclideanSpace ℝ (Fin 2)} :
    IsHiddenVertex13 Q q ↔ ¬ IsTrapezoid Q ∧ q ∈ extSide Q 1 ∧ q ∈ extSide Q 3 := by exact Iff.rfl

/-- The third diagonal midpoint of a non-trapezoid quadrilateral $Q$: the midpoint of its two
hidden vertices. -/
def IsThirdDiagMidpoint (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (τ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ p q, IsHiddenVertex02 Q p ∧ IsHiddenVertex13 Q q ∧ τ = midpoint ℝ p q

/-- Definitional expansion of `IsThirdDiagMidpoint`. -/
theorem isThirdDiagMidpoint_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    IsThirdDiagMidpoint Q τ =
      (∃ p q, IsHiddenVertex02 Q p ∧ IsHiddenVertex13 Q q ∧ τ = midpoint ℝ p q) := by rfl

@[simp] theorem isThirdDiagMidpoint_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {τ : EuclideanSpace ℝ (Fin 2)} :
    IsThirdDiagMidpoint Q τ ↔
      ∃ p q, IsHiddenVertex02 Q p ∧ IsHiddenVertex13 Q q ∧ τ = midpoint ℝ p q := by exact Iff.rfl

/-- The normalized quadrilateral with vertices $(0,0)$, $(1,0)$, $p$, $(0,1)$ in cyclic order. -/
noncomputable def stdQuad (p : EuclideanSpace ℝ (Fin 2)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], p, !₂[(0 : ℝ), 1]]⟩

/-- Definitional expansion of `stdQuad`. -/
theorem stdQuad_def (p : EuclideanSpace ℝ (Fin 2)) :
    stdQuad p = ⟨![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], p, !₂[(0 : ℝ), 1]]⟩ := by rfl

@[simp] theorem stdQuad_zero (p : EuclideanSpace ℝ (Fin 2)) :
    stdQuad p 0 = !₂[(0 : ℝ), 0] := by rfl
@[simp] theorem stdQuad_one (p : EuclideanSpace ℝ (Fin 2)) :
    stdQuad p 1 = !₂[(1 : ℝ), 0] := by rfl
@[simp] theorem stdQuad_two (p : EuclideanSpace ℝ (Fin 2)) :
    stdQuad p 2 = p := by rfl
@[simp] theorem stdQuad_three (p : EuclideanSpace ℝ (Fin 2)) :
    stdQuad p 3 = !₂[(0 : ℝ), 1] := by rfl

end Papers.arxiv_2211_09764
