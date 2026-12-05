module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristobal Arratia, "A geometric
   decomposition of real diagonalizable matrices with complex eigenvalues", arXiv:2208.12746
   (v1), https://arxiv.org/abs/2208.12746v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Geometric $\sqrt{-1}$ and the Matrix Exterior (Outer) Product

This module formalizes the geometric algebra and exterior-product constructions from Section
"Geometric $\sqrt{-1}$" of Cristobal Arratia, *A geometric decomposition of real diagonalizable
matrices with complex eigenvalues* (`arXiv:2208.12746v1`).

## Main declarations

- `Papers.arxiv_2208_12746.clifford_twoBlade_sq`: in `CliffordAlgebra Q` over `ℝ`, the product
  `ι Q e₁ * ι Q e₂` of two orthogonal unit vectors squares to `-1`.
- `Papers.arxiv_2208_12746.clifford_mul_eq_scalar_add_bivector`: decomposition of the geometric
  product `ι Q u * ι Q v` into its scalar dot-product part and skew-symmetric bivector part.
- `Papers.arxiv_2208_12746.outerWedge`: the matrix 2-blade `u vᵀ - v uᵀ` for `u v : n → ℝ`.
- `Papers.arxiv_2208_12746.dotProduct_outerWedge_mulVec`: orthogonality
  `x ⬝ᵥ ((outerWedge u v) *ᵥ x) = 0`.
- `Papers.arxiv_2208_12746.outerWedge_mulVec_mem_span`: range containment
  `(outerWedge u v) *ᵥ x ∈ span ℝ {u, v}`.
- `Papers.arxiv_2208_12746.outerWedge_mulVec_eq_zero_of_ortho`: annihilation of vectors orthogonal
  to both `u` and `v`.
- `Papers.arxiv_2208_12746.outerWedge_cube` and
  `Papers.arxiv_2208_12746.outerWedge_sq_mulVec_of_orthonormal`: $\pi/2$-rotation behavior on
  `span ℝ {u, v}`.
- `Papers.arxiv_2208_12746.outerWedge_mulVec_right_direction`: orientation of rotation from `v`
  towards `u`.

## Source correspondence

- `draftArXiv1.tex` (Section "Geometric $\sqrt{-1}$", lines 97–161):
  - Eq. (7) (`eq:geomProduct`, line 106): `clifford_mul_eq_scalar_add_bivector`.
  - Eq. (8) (`eq:wedgeDef`, line 111): `outerWedge`.
  - Eq. (9) (lines 125–129): `clifford_twoBlade_sq`.
  - Eq. (10) (`eq:bladeAction`, line 143): `dotProduct_outerWedge_mulVec`.
  - Lines 146–149: `outerWedge_mulVec_mem_span`, `outerWedge_mulVec_eq_zero_of_ortho`,
    `outerWedge_sq_mulVec_of_orthonormal`, and `outerWedge_mulVec_right_direction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_12746

open scoped Matrix

section CliffordBlade

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- In `CliffordAlgebra Q` over `ℝ`, the geometric product `ι Q u * ι Q v` splits into a scalar
part `(1 / 2) * QuadraticMap.polar Q u v` and a skew-symmetric bivector part
`(1 / 2) • (ι Q u * ι Q v - ι Q v * ι Q u)`. -/
theorem clifford_mul_eq_scalar_add_bivector (u v : V) :
    CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v =
      algebraMap ℝ (CliffordAlgebra Q) ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) +
        (1 / 2 : ℝ) •
          (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
            CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) := by
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) u v
  rw [map_mul, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one, Algebra.smul_def,
    ← mul_add, ← hsum]
  have htwo : (2 : CliffordAlgebra Q) * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v) =
      (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) +
      (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) := by
    rw [two_mul]
    abel
  calc
    CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v
      = algebraMap ℝ (CliffordAlgebra Q) ((1 / 2 : ℝ) * 2) *
          (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v) := by
        norm_num
    _ = algebraMap ℝ (CliffordAlgebra Q) (1 / 2 : ℝ) *
          ((2 : CliffordAlgebra Q) * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v)) := by
        rw [map_mul, map_ofNat, mul_assoc]
    _ = algebraMap ℝ (CliffordAlgebra Q) (1 / 2 : ℝ) *
          ((CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
            CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) +
          (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
            CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u)) := by
        rw [htwo]

/-- For orthogonal unit vectors `e₁, e₂` (`Q e₁ = 1`, `Q e₂ = 1`, `Q.IsOrtho e₁ e₂`), the
Clifford 2-blade `ι Q e₁ * ι Q e₂` squares to `-1`. -/
theorem clifford_twoBlade_sq {e₁ e₂ : V} (h₁ : Q e₁ = 1) (h₂ : Q e₂ = 1)
    (hortho : Q.IsOrtho e₁ e₂) :
    (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₂) *
      (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₂) = -1 := by
  calc
    (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₂) *
        (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₂)
      = (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₂) *
          (-(CliffordAlgebra.ι Q e₂ * CliffordAlgebra.ι Q e₁)) := by
        rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho]
    _ = -(CliffordAlgebra.ι Q e₁ * (CliffordAlgebra.ι Q e₂ * CliffordAlgebra.ι Q e₂) *
          CliffordAlgebra.ι Q e₁) := by
        simp only [mul_neg, mul_assoc]
    _ = -(CliffordAlgebra.ι Q e₁ * algebraMap ℝ (CliffordAlgebra Q) (Q e₂) *
          CliffordAlgebra.ι Q e₁) := by
        rw [CliffordAlgebra.ι_sq_scalar]
    _ = -(CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₁) := by
        rw [h₂, map_one, mul_one]
    _ = -1 := by
        rw [CliffordAlgebra.ι_sq_scalar, h₁, map_one]

end CliffordBlade

section OuterWedgeBasic

variable {n : Type*}

/-- The matrix exterior (outer) product `u ∧ v = u vᵀ - v uᵀ` of two vectors `u, v : n → ℝ`. -/
def outerWedge (u v : n → ℝ) : Matrix n n ℝ :=
  Matrix.vecMulVec u v - Matrix.vecMulVec v u

/-- Defining formula `outerWedge u v = Matrix.vecMulVec u v - Matrix.vecMulVec v u`. -/
theorem outerWedge_def (u v : n → ℝ) :
    outerWedge u v = Matrix.vecMulVec u v - Matrix.vecMulVec v u := by
  unfold outerWedge
  rfl

/-- Entrywise evaluation `(outerWedge u v) i j = u i * v j - v i * u j`. -/
@[simp, grind =]
theorem outerWedge_apply (u v : n → ℝ) (i j : n) :
    outerWedge u v i j = u i * v j - v i * u j := by
  simp [outerWedge_def, Matrix.vecMulVec_apply]

/-- The outer wedge of a vector with itself is zero. -/
@[simp]
theorem outerWedge_self (u : n → ℝ) : outerWedge u u = 0 := by
  simp [outerWedge_def]

/-- Skew-symmetry of the matrix outer wedge: `outerWedge v u = -outerWedge u v`. -/
theorem outerWedge_swap (u v : n → ℝ) : outerWedge v u = -outerWedge u v := by
  ext i j
  simp [sub_eq_add_neg]

/-- Transposing `outerWedge u v` negates it. -/
@[simp]
theorem outerWedge_transpose (u v : n → ℝ) : (outerWedge u v)ᵀ = -outerWedge u v := by
  ext i j
  simp [mul_comm]

/-- Scalar multiplication on the left of `outerWedge`. -/
@[simp]
theorem outerWedge_smul_left (c : ℝ) (u v : n → ℝ) :
    outerWedge (c • u) v = c • outerWedge u v := by
  ext i j
  simp only [outerWedge_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- Scalar multiplication on the right of `outerWedge`. -/
@[simp]
theorem outerWedge_smul_right (c : ℝ) (u v : n → ℝ) :
    outerWedge u (c • v) = c • outerWedge u v := by
  ext i j
  simp only [outerWedge_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- Left additivity of `outerWedge`. -/
theorem outerWedge_add_left (u₁ u₂ v : n → ℝ) :
    outerWedge (u₁ + u₂) v = outerWedge u₁ v + outerWedge u₂ v := by
  ext i j
  simp only [outerWedge_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Right additivity of `outerWedge`. -/
theorem outerWedge_add_right (u v₁ v₂ : n → ℝ) :
    outerWedge u (v₁ + v₂) = outerWedge u v₁ + outerWedge u v₂ := by
  ext i j
  simp only [outerWedge_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Invariance of `outerWedge b p` under a real 2D rotation `(cos θ, sin θ)` of `(b, p)`. -/
theorem outerWedge_rotate (b p : n → ℝ) (θ : ℝ) :
    outerWedge (Real.cos θ • b - Real.sin θ • p) (Real.sin θ • b + Real.cos θ • p) =
      outerWedge b p := by
  ext i j
  simp only [outerWedge_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * b i - Real.sin θ * p i) * (Real.sin θ * b j + Real.cos θ * p j) -
        (Real.sin θ * b i + Real.cos θ * p i) * (Real.cos θ * b j - Real.sin θ * p j)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (b i * p j - p i * b j) := by ring
    _ = b i * p j - p i * b j := by rw [htrig, one_mul]

end OuterWedgeBasic

section OuterWedgeAction

variable {n : Type*} [Fintype n]

private lemma vecMulVec_mulVec_apply (u v x : n → ℝ) (i : n) :
    (Matrix.vecMulVec u v *ᵥ x) i = (v ⬝ᵥ x) * u i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Right action of `outerWedge u v` on a column vector `x`:
`(outerWedge u v) *ᵥ x = (v ⬝ᵥ x) • u - (u ⬝ᵥ x) • v`. -/
@[simp]
theorem outerWedge_mulVec (u v x : n → ℝ) :
    outerWedge u v *ᵥ x = (v ⬝ᵥ x) • u - (u ⬝ᵥ x) • v := by
  ext i
  simp [outerWedge_def, Matrix.sub_mulVec, vecMulVec_mulVec_apply]

/-- Left action of `outerWedge u v` on a row vector `x`:
`x ᵥ* outerWedge u v = (x ⬝ᵥ u) • v - (x ⬝ᵥ v) • u`. -/
@[simp]
theorem vecMul_outerWedge (x u v : n → ℝ) :
    x ᵥ* outerWedge u v = (x ⬝ᵥ u) • v - (x ⬝ᵥ v) • u := by
  ext j
  simp [outerWedge_def, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec]

/-- The image vector `(outerWedge u v) *ᵥ x` lies in `Submodule.span ℝ {u, v}`. -/
theorem outerWedge_mulVec_mem_span (u v x : n → ℝ) :
    outerWedge u v *ᵥ x ∈ Submodule.span ℝ ({u, v} : Set (n → ℝ)) := by
  rw [outerWedge_mulVec]
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Any vector `x` orthogonal to both `u` and `v` is annihilated by `outerWedge u v`. -/
theorem outerWedge_mulVec_eq_zero_of_ortho {u v x : n → ℝ}
    (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    outerWedge u v *ᵥ x = 0 := by
  simp [outerWedge_mulVec, hu, hv]

/-- For every vector `x` and every pair `u, v`, `(outerWedge u v) *ᵥ x` is orthogonal to `x`. -/
theorem dotProduct_outerWedge_mulVec (u v x : n → ℝ) :
    x ⬝ᵥ (outerWedge u v *ᵥ x) = 0 := by
  rw [outerWedge_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x u, dotProduct_comm x v]
  ring

/-- Twice applying `outerWedge u v` to a vector `x`. -/
theorem outerWedge_sq_mulVec (u v x : n → ℝ) :
    outerWedge u v *ᵥ (outerWedge u v *ᵥ x) =
      ((v ⬝ᵥ u) * (v ⬝ᵥ x) - (v ⬝ᵥ v) * (u ⬝ᵥ x)) • u +
        ((u ⬝ᵥ v) * (u ⬝ᵥ x) - (u ⬝ᵥ u) * (v ⬝ᵥ x)) • v := by
  rw [outerWedge_mulVec, outerWedge_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cubic identity
`(u ∧ v) * (u ∧ v) * (u ∧ v) = -((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) • (u ∧ v)`. -/
theorem outerWedge_cube (u v : n → ℝ) :
    outerWedge u v * outerWedge u v * outerWedge u v =
      -((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) • outerWedge u v := by
  classical
  ext i j
  have hcol :
      (outerWedge u v * outerWedge u v * outerWedge u v) *ᵥ Pi.single j (1 : ℝ) =
        (-((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) • outerWedge u v) *ᵥ Pi.single j (1 : ℝ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set x : n → ℝ := Pi.single j (1 : ℝ)
    rw [outerWedge_sq_mulVec, outerWedge_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, Matrix.smul_mulVec, outerWedge_mulVec]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have huv : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm v u
    rw [huv]
    ring
  have h1 := congr_fun hcol i
  simpa [Matrix.mulVec_single] using h1

/-- On `Submodule.span ℝ {u, v}`, for orthonormal `u` and `v`, applying `outerWedge u v` twice
negates the vector (a $\pi/2$ rotation in the plane). -/
theorem outerWedge_sq_mulVec_of_orthonormal {u v x : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hx : x ∈ Submodule.span ℝ ({u, v} : Set (n → ℝ))) :
    outerWedge u v *ᵥ (outerWedge u v *ᵥ x) = -x := by
  rw [Submodule.mem_span_pair] at hx
  rcases hx with ⟨a, b, rfl⟩
  rw [outerWedge_sq_mulVec]
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hux : u ⬝ᵥ (a • u + b • v) = a := by
    simp [dotProduct_add, dotProduct_smul, hu, huv]
  have hvx : v ⬝ᵥ (a • u + b • v) = b := by
    simp [dotProduct_add, dotProduct_smul, hvu, hv]
  rw [hvu, huv, hu, hv, hux, hvx]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Action of `outerWedge u v` on `v` and `u`: `(outerWedge u v) *ᵥ v` is orthogonal to `v` and
has non-negative inner product `(u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2` with `u`, rotating `v`
towards `u` by $\pi/2$. -/
theorem outerWedge_mulVec_right_direction (u v : n → ℝ) :
    outerWedge u v *ᵥ v = (v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v ∧
      v ⬝ᵥ (outerWedge u v *ᵥ v) = 0 ∧
      u ⬝ᵥ (outerWedge u v *ᵥ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  refine ⟨outerWedge_mulVec u v v, dotProduct_outerWedge_mulVec u v v, ?_⟩
  rw [outerWedge_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

end OuterWedgeAction

end Papers.arxiv_2208_12746
