module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06725.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Vector-Valued $d$-Matrices and Boundary Gradient Operators

Algebraic operations, row-wise Euclidean inner-product evaluation `H(A, V)`, multilinear
determinant differentiation with respect to normal coordinates, and geometric boundary-gradient
$d$-matrices for RBF-FD Neumann discretizations.

## Main declarations

- $d$-matrix algebra and calculus: `DMatrix`, `DVec`, `dmatMul`, `rowInnerOp`, `updateBasisVec`,
  `rowInnerOp_add`, `rowInnerOp_sub`, `rowInnerOp_smul`, `rowInnerOp_mul`, `rowInnerOp_update`,
  `hasDerivAt_det_rowInnerOp`, `deriv_det_rowInnerOp`, `sum_coord_mul_det_updateBasisVec`.
- Geometric RBF gradient $d$-matrices: `radialGradVec`, `geomDMatrixBB`, `geomDMatrixBI`,
  `boundaryGradDiffDMatrix`, `geomDMatrixBB_diag`, `geomDMatrixBB_transpose_eq_neg`,
  `rbfBoundaryBlock_eq_rowInnerOp`, `rbfBoundaryInternalBlock_eq_rowInnerOp`,
  `rbfSchurComplement_eq_rowInnerOp`, `det_rbfSchurComplement_eq_det_rowInnerOp`.

## Source correspondence

From `arXiv:2207.06725v1`:
- `sections/Appendix1.tex`: `\label{App1_matrix_of_v}` (`DMatrix`, `DVec`),
  `\label{App1_dmat_prod}` and `\label{App1_dmat_sum}` (`Module` and `AddCommGroup` instances),
  `\label{App1_dmat_matprod}` (`dmatMul`), `\label{App1_opH}` (`rowInnerOp`),
  `\label{App1_prop_sum}` (`rowInnerOp_add`), `\label{App1_prop_prod}` (`rowInnerOp_mul`),
  `\label{App1_prop_det}` (`hasDerivAt_det_rowInnerOp`, `deriv_det_rowInnerOp`).
- `sections/Neumann.tex`: `\label{eq:dik}` (`radialGradVec`),
  `\label{eq:normal_phi_d}` (`normalDeriv_radialBasis_eq_inner_radialGradVec`),
  `\label{eq:Schur_Multiple_node_cardinal_dmat}` (`rbfBoundaryBlock_eq_rowInnerOp`,
  `rbfBoundaryInternalBlock_eq_rowInnerOp`), `\label{eq:Schur_Multiple_DBB}` (`geomDMatrixBB`,
  `geomDMatrixBI`, `geomDMatrixBB_diag`, `geomDMatrixBB_transpose_eq_neg`),
  `\label{eq:Schur_Multiple_node_cardinal_H}` (`boundaryGradDiffDMatrix`,
  `rbfSchurComplement_eq_rowInnerOp`), `\label{eq:Schur_Multiple_node_cardinal_det_Gbb}`
  (`det_rbfSchurComplement_eq_det_rowInnerOp`).

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2207_06725

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Appendix A: Vector-Valued $d$-Matrices and Determinant Calculus -/

section DMatrixAlgebra

/-- An `m × n` $d$-matrix `ℝ^{m × n, d}` is a matrix with entries in `EuclideanSpace ℝ (Fin d)`. -/
abbrev DMatrix (m n : Type*) (d : ℕ) :=
  Matrix m n (EuclideanSpace ℝ (Fin d))

/-- A column $d$-vector `ℝ^{m, d}` is a family of vectors in `EuclideanSpace ℝ (Fin d)`. -/
abbrev DVec (m : Type*) (d : ℕ) :=
  m → EuclideanSpace ℝ (Fin d)

/-- Right multiplication `A Q` of an `m × n` $d$-matrix `A` by a real `n × p` matrix `Q`:
`(dmatMul A Q)_{i, j} = ∑ k, Q_{k, j} • A_{i, k}`. -/
def dmatMul {m n p : Type*} [Fintype n] {d : ℕ}
    (A : DMatrix m n d) (Q : Matrix n p ℝ) : DMatrix m p d :=
  Matrix.of fun i j ↦ ∑ k : n, Q k j • A i k

theorem dmatMul_def {m n p : Type*} [Fintype n] {d : ℕ}
    (A : DMatrix m n d) (Q : Matrix n p ℝ) :
    dmatMul A Q = Matrix.of fun i j ↦ ∑ k : n, Q k j • A i k := by rfl

@[simp, grind =]
theorem dmatMul_apply {m n p : Type*} [Fintype n] {d : ℕ}
    (A : DMatrix m n d) (Q : Matrix n p ℝ) (i : m) (j : p) :
    dmatMul A Q i j = ∑ k : n, Q k j • A i k := by rfl

/-- Row-wise Euclidean inner-product operator `H(A, V)_{i, j} = ⟪A_{i, j}, V_i⟫_ℝ`. -/
def rowInnerOp {m n : Type*} {d : ℕ}
    (A : DMatrix m n d) (V : DVec m d) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ⟪A i j, V i⟫_ℝ

theorem rowInnerOp_def {m n : Type*} {d : ℕ}
    (A : DMatrix m n d) (V : DVec m d) :
    rowInnerOp A V = Matrix.of fun i j ↦ ⟪A i j, V i⟫_ℝ := by rfl

@[simp, grind =]
theorem rowInnerOp_apply {m n : Type*} {d : ℕ}
    (A : DMatrix m n d) (V : DVec m d) (i : m) (j : n) :
    rowInnerOp A V i j = ⟪A i j, V i⟫_ℝ := by rfl

/-- Replacement $d$-vector `V_{i, η}` obtained from `V` by replacing `V i` with the canonical
basis vector `EuclideanSpace.single η 1`. -/
def updateBasisVec {m : Type*} [DecidableEq m] {d : ℕ}
    (V : DVec m d) (i : m) (η : Fin d) : DVec m d :=
  Function.update V i (EuclideanSpace.single η (1 : ℝ))

theorem updateBasisVec_def {m : Type*} [DecidableEq m] {d : ℕ}
    (V : DVec m d) (i : m) (η : Fin d) :
    updateBasisVec V i η = Function.update V i (EuclideanSpace.single η (1 : ℝ)) := by rfl

@[simp, grind =]
theorem updateBasisVec_same {m : Type*} [DecidableEq m] {d : ℕ}
    (V : DVec m d) (i : m) (η : Fin d) :
    updateBasisVec V i η i = EuclideanSpace.single η (1 : ℝ) := by
  simp [updateBasisVec_def]

@[simp, grind =]
theorem updateBasisVec_ne {m : Type*} [DecidableEq m] {d : ℕ}
    (V : DVec m d) {i j : m} (h : j ≠ i) (η : Fin d) :
    updateBasisVec V i η j = V j := by
  simp [updateBasisVec_def, h]

/-- Additivity `H(A, V) + H(B, V) = H(A + B, V)` in the $d$-matrix argument. -/
theorem rowInnerOp_add {m n : Type*} {d : ℕ}
    (A B : DMatrix m n d) (V : DVec m d) :
    rowInnerOp A V + rowInnerOp B V = rowInnerOp (A + B) V := by
  ext i j
  simp [rowInnerOp_apply, inner_add_left]

/-- Subtraction `H(A, V) - H(B, V) = H(A - B, V)` in the $d$-matrix argument. -/
theorem rowInnerOp_sub {m n : Type*} {d : ℕ}
    (A B : DMatrix m n d) (V : DVec m d) :
    rowInnerOp A V - rowInnerOp B V = rowInnerOp (A - B) V := by
  ext i j
  simp [rowInnerOp_apply, inner_sub_left]

/-- Scalar homogeneity `c • H(A, V) = H(c • A, V)` in the $d$-matrix argument. -/
theorem rowInnerOp_smul {m n : Type*} {d : ℕ}
    (c : ℝ) (A : DMatrix m n d) (V : DVec m d) :
    c • rowInnerOp A V = rowInnerOp (c • A) V := by
  ext i j
  simp [rowInnerOp_apply, inner_smul_left]

/-- Right matrix associativity `H(A, V) * Q = H(dmatMul A Q, V)`. -/
theorem rowInnerOp_mul {m n p : Type*} [Fintype n] {d : ℕ}
    (A : DMatrix m n d) (V : DVec m d) (Q : Matrix n p ℝ) :
    rowInnerOp A V * Q = rowInnerOp (dmatMul A Q) V := by
  ext i j
  simp only [Matrix.mul_apply, rowInnerOp_apply, dmatMul_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Updating row `i` of `V` updates row `i` of `H(A, V)`. -/
theorem rowInnerOp_update {m n : Type*} [DecidableEq m] {d : ℕ}
    (A : DMatrix m n d) (V : DVec m d) (i : m) (w : EuclideanSpace ℝ (Fin d)) :
    rowInnerOp A (Function.update V i w) =
      (rowInnerOp A V).updateRow i (fun j ↦ ⟪A i j, w⟫_ℝ) := by
  ext r j
  by_cases hr : r = i
  · subst hr
    simp [rowInnerOp_apply]
  · simp [rowInnerOp_apply, hr]

private lemma det_updateRow_finset_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (i : m) (s : Finset ι) (f : ι → m → ℝ) :
    (M.updateRow i (∑ k ∈ s, f k)).det = ∑ k ∈ s, (M.updateRow i (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (0 : m → ℝ) = (0 : ℝ) • 0 := by simp
      rw [Finset.sum_empty, h0, Matrix.det_updateRow_smul, zero_mul, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

/-- Coordinate partial derivative of `det (H(A, V))` with respect to `v_{i, η}` equals
`det (H(A, V_{i, η}))`. -/
theorem hasDerivAt_det_rowInnerOp {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (A : DMatrix m m d) (V : DVec m d) (i : m) (η : Fin d) :
    HasDerivAt
      (fun t : ℝ ↦
        (rowInnerOp A
          (Function.update V i (V i + (t - V i η) • EuclideanSpace.single η (1 : ℝ)))).det)
      (rowInnerOp A (updateBasisVec V i η)).det (V i η) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single η (1 : ℝ)
  let c0 : ℝ := (rowInnerOp A (Function.update V i (V i - V i η • e))).det
  let c1 : ℝ := (rowInnerOp A (updateBasisVec V i η)).det
  have hlin : ∀ t : ℝ,
      (rowInnerOp A (Function.update V i (V i + (t - V i η) • e))).det = c0 + t * c1 := by
    intro t
    have hsplit : V i + (t - V i η) • e = (V i - V i η • e) + t • e := by
      rw [sub_smul]
      abel
    rw [hsplit, rowInnerOp_update]
    have hrow : (fun j : m ↦ ⟪A i j, (V i - V i η • e) + t • e⟫_ℝ) =
        (fun j : m ↦ ⟪A i j, V i - V i η • e⟫_ℝ) + t • (fun j : m ↦ ⟪A i j, e⟫_ℝ) := by
      ext j
      simp [inner_add_right, inner_smul_right]
    rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    simp only [c0, c1, updateBasisVec_def, e, rowInnerOp_update]
  have hfun : (fun t : ℝ ↦
      (rowInnerOp A
        (Function.update V i (V i + (t - V i η) • EuclideanSpace.single η (1 : ℝ)))).det) =
      fun t : ℝ ↦ c0 + t * c1 := funext hlin
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ c0 + t * c1) (0 + 1 * c1) (V i η) :=
    (hasDerivAt_const (V i η) c0).add ((hasDerivAt_id (V i η)).mul_const c1)
  simpa using hd

/-- Functional `deriv` form of `(∂ / ∂v_{i, η}) det(H(A, V)) = det(H(A, V_{i, η}))`. -/
theorem deriv_det_rowInnerOp {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (A : DMatrix m m d) (V : DVec m d) (i : m) (η : Fin d) :
    deriv
      (fun t : ℝ ↦
        (rowInnerOp A
          (Function.update V i (V i + (t - V i η) • EuclideanSpace.single η (1 : ℝ)))).det)
      (V i η) = (rowInnerOp A (updateBasisVec V i η)).det := by
  exact (hasDerivAt_det_rowInnerOp A V i η).deriv

/-- Euler multilinear identity `∑ η, V_i(η) * det(H(A, V_{i, η})) = det(H(A, V))`. -/
theorem sum_coord_mul_det_updateBasisVec {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (A : DMatrix m m d) (V : DVec m d) (i : m) :
    ∑ η : Fin d, V i η * (rowInnerOp A (updateBasisVec V i η)).det =
      (rowInnerOp A V).det := by
  have hv : V i = ∑ η : Fin d, V i η • EuclideanSpace.single η (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (V i)).symm
  have hupd : Function.update V i (V i) = V := Function.update_eq_self i V
  conv_rhs => rw [← hupd, hv, rowInnerOp_update]
  have hrow : (fun j : m ↦ ⟪A i j, ∑ η : Fin d, V i η • EuclideanSpace.single η (1 : ℝ)⟫_ℝ) =
      ∑ η : Fin d, V i η • (fun j : m ↦ ⟪A i j, EuclideanSpace.single η (1 : ℝ)⟫_ℝ) := by
    ext j
    simp [inner_sum, inner_smul_right]
  rw [hrow, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Matrix.det_updateRow_smul, ← rowInnerOp_update, ← updateBasisVec_def]

end DMatrixAlgebra

/-! ### 2. Geometric Boundary-Gradient $d$-Matrices -/

section GeometricDMatrices

variable {d : ℕ} {ιI ιB : Type*}

/-- Radial gradient vector `d_{i, k} = deriv Φ ‖x_k - x_i‖ • unitDir x_i x_k`. -/
def radialGradVec (Φ : ℝ → ℝ)
    (xi xk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  deriv Φ ‖xk - xi‖ • unitDir xi xk

theorem radialGradVec_def (Φ : ℝ → ℝ)
    (xi xk : EuclideanSpace ℝ (Fin d)) :
    radialGradVec Φ xi xk = deriv Φ ‖xk - xi‖ • unitDir xi xk := by rfl

@[simp, grind =]
theorem radialGradVec_self (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialGradVec Φ x x = 0 := by
  simp [radialGradVec_def]

/-- Antisymmetry `d_{k, i} = -d_{i, k}` of `radialGradVec`. -/
theorem radialGradVec_symm (Φ : ℝ → ℝ)
    (xi xk : EuclideanSpace ℝ (Fin d)) :
    radialGradVec Φ xk xi = -radialGradVec Φ xi xk := by
  rw [radialGradVec_def, radialGradVec_def, norm_sub_rev, unitDir_symm, smul_neg]

/-- Dot-product representation `∂φ_i(x_k) = ⟪d_{i, k}, n_k⟫_ℝ` of RBF normal derivatives. -/
theorem normalDeriv_radialBasis_eq_inner_radialGradVec {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xi xk nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (radialBasis Φ xi) xk nk = ⟪radialGradVec Φ xi xk, nk⟫_ℝ := by
  rw [normalDeriv_radialBasis_eq hΦ0 hΦ, radialGradVec_def, inner_smul_left, RCLike.conj_to_real]

/-- Boundary-boundary geometric $d$-matrix `D_BB` with `(k, l)`-entry `d_{xB_l, xB_k}`. -/
def geomDMatrixBB (Φ : ℝ → ℝ)
    (xB : ιB → EuclideanSpace ℝ (Fin d)) : DMatrix ιB ιB d :=
  Matrix.of fun k l ↦ radialGradVec Φ (xB l) (xB k)

theorem geomDMatrixBB_def (Φ : ℝ → ℝ)
    (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    geomDMatrixBB Φ xB = Matrix.of fun k l ↦ radialGradVec Φ (xB l) (xB k) := by rfl

@[simp, grind =]
theorem geomDMatrixBB_apply (Φ : ℝ → ℝ)
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (k l : ιB) :
    geomDMatrixBB Φ xB k l = radialGradVec Φ (xB l) (xB k) := by rfl

/-- Zero diagonal of `D_BB`. -/
theorem geomDMatrixBB_diag (Φ : ℝ → ℝ)
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) :
    geomDMatrixBB Φ xB k k = 0 := by
  simp [geomDMatrixBB_apply]

/-- Skew-symmetry `(D_BB)^T = -D_BB` of the boundary-boundary geometric $d$-matrix. -/
theorem geomDMatrixBB_transpose_eq_neg (Φ : ℝ → ℝ)
    (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    (geomDMatrixBB Φ xB)ᵀ = -geomDMatrixBB Φ xB := by
  refine Matrix.ext fun k l ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.neg_apply, geomDMatrixBB_apply]
  exact radialGradVec_symm Φ (xB l) (xB k)

/-- Boundary-internal geometric $d$-matrix `D_BI` with `(k, j)`-entry `d_{xI_j, xB_k}`. -/
def geomDMatrixBI (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) : DMatrix ιB ιI d :=
  Matrix.of fun k j ↦ radialGradVec Φ (xI j) (xB k)

theorem geomDMatrixBI_def (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    geomDMatrixBI Φ xI xB = Matrix.of fun k j ↦ radialGradVec Φ (xI j) (xB k) := by rfl

@[simp, grind =]
theorem geomDMatrixBI_apply (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) (j : ιI) :
    geomDMatrixBI Φ xI xB k j = radialGradVec Φ (xI j) (xB k) := by rfl

/-- Extrapolation-residual gradient $d$-matrix `G_BB = D_BB - D_BI * ψ̄`. -/
def boundaryGradDiffDMatrix [Fintype ιI] [DecidableEq ιI]
    (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) : DMatrix ιB ιB d :=
  geomDMatrixBB Φ xB - dmatMul (geomDMatrixBI Φ xI xB) (internalCardinalMatrix Φ xI xB)

theorem boundaryGradDiffDMatrix_def [Fintype ιI] [DecidableEq ιI]
    (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    boundaryGradDiffDMatrix Φ xI xB =
      geomDMatrixBB Φ xB - dmatMul (geomDMatrixBI Φ xI xB) (internalCardinalMatrix Φ xI xB) := by
  rfl

/-- Representation `∂φ_BB = H(D_BB, nB)`. -/
theorem rbfBoundaryBlock_eq_rowInnerOp {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfBoundaryBlock Φ xB nB = rowInnerOp (geomDMatrixBB Φ xB) nB := by
  ext k l
  simp [rbfBoundaryBlock_apply, rowInnerOp_apply, geomDMatrixBB_apply,
    normalDeriv_radialBasis_eq_inner_radialGradVec hΦ0 hΦ]

/-- Representation `∂φ_BI = H(D_BI, nB)`. -/
theorem rbfBoundaryInternalBlock_eq_rowInnerOp {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfBoundaryInternalBlock Φ xI xB nB = rowInnerOp (geomDMatrixBI Φ xI xB) nB := by
  ext k j
  simp [rbfBoundaryInternalBlock_apply, rowInnerOp_apply, geomDMatrixBI_apply,
    normalDeriv_radialBasis_eq_inner_radialGradVec hΦ0 hΦ]

/-- Representation `S_BB = H(G_BB, nB)` of the boundary Schur complement via `rowInnerOp`. -/
theorem rbfSchurComplement_eq_rowInnerOp [Fintype ιI] [DecidableEq ιI] {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfSchurComplement Φ xI xB nB = rowInnerOp (boundaryGradDiffDMatrix Φ xI xB) nB := by
  rw [rbfSchurComplement_def, Matrix.mul_assoc, ← internalCardinalMatrix_def,
    rbfBoundaryBlock_eq_rowInnerOp hΦ0 hΦ, rbfBoundaryInternalBlock_eq_rowInnerOp hΦ0 hΦ,
    rowInnerOp_mul, rowInnerOp_sub, ← boundaryGradDiffDMatrix_def]

/-- Determinant identity `det(S_BB) = det(H(G_BB, nB))`. -/
theorem det_rbfSchurComplement_eq_det_rowInnerOp [Fintype ιI] [DecidableEq ιI]
    [Fintype ιB] [DecidableEq ιB] {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    (rbfSchurComplement Φ xI xB nB).det =
      (rowInnerOp (boundaryGradDiffDMatrix Φ xI xB) nB).det := by
  rw [rbfSchurComplement_eq_rowInnerOp hΦ0 hΦ]

end GeometricDMatrices

end Papers.arxiv_2207_06725
