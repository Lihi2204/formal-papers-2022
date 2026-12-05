module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura De Carli, Pierluigi Vellucci,
   "Applications of Lax-Milgram theorem to problems in frame theory", arXiv:2212.01102,
   https://arxiv.org/abs/2212.01102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2212_01102.FramePreliminaries

/-!
# Matrix Inversion and Gram–Schmidt Frame Inversion

Formalization in Lean with standard axioms of Sections 5.1 and 5.2 of Laura De Carli and
Pierluigi Vellucci, "Applications of Lax-Milgram theorem to problems in frame theory"
(`arXiv:2212.01102v1`, `main.tex`, lines 891–1005):

- **Section 5.1 (`\eqref{mil}`)**: Factored Sherman–Morrison rank-one inverse
  `shermanMorrison_inv_factored`, negative-rank-one specialization
  `shermanMorrison_sub_rankOne_inv`, symmetric bordered block matrix inverse
  `symmBorderedMatrix_inv`, and leading-principal-submatrix recurrence `symmSuccMatrix_inv`.
- **Section 5.2**: Linear change-of-basis identities `frameMatrix_map_matrix` and
  `frameMatrix_eq_mul_transpose_of_orthonormal` (`S = A S_A Aᵀ` and `S⁻¹ = (A⁻¹)ᵀ A⁻¹`),
  linear independence `linearIndependent_of_isHilbertFrame_fin` of an `n`-element frame in `ℝⁿ`,
  Gram–Schmidt orthonormalization `gsVec` and `gsUnit`, upper-triangular factor
  `gsUpperFactor` (`R = D (I + N)`), nilpotency `gsStrictUpper_pow_eq_zero` (`Nⁿ = 0`),
  Neumann-series inverse `one_add_gsStrictUpper_inv`, and the full frame-matrix inverse
  factorization `frameMatrix_inv_eq_gsUnit_mul_gsUpperFactor`.

## Main declarations

- Sherman–Morrison and bordered matrix inversion: `shermanMorrison_inv_factored`,
  `isUnit_sub_inv_smul_vecMulVec`, `shermanMorrison_sub_rankOne_inv`,
  `isSymm_symmBorderedMatrix`, `isUnit_symmBorderedMatrix`,
  `symmBorderedMatrix_schur_ne_zero`, `symmBorderedMatrix_inv`,
  `symmBorderedMatrix_inv_topLeft_eq_mul`, `finSumUnitEquiv`, `symmSuccMatrix_inv`,
  `symmSuccMatrix_inv_castSucc_castSucc`, `symmSuccMatrix_inv_castSucc_last`,
  `symmSuccMatrix_inv_last_castSucc`, `symmSuccMatrix_inv_last_last`.
- Change-of-basis frame operator identities: `isBesselFamily_map_matrix`,
  `frameMatrix_map_matrix`, `frameMatrix_eq_one_of_orthonormal`,
  `frameMatrix_eq_mul_transpose_of_orthonormal`.
- Gram–Schmidt upper-triangular decomposition and frame inversion:
  `linearIndependent_of_isHilbertFrame_fin`, `gsVec`, `gsUnit`, `orthonormal_gsUnit`,
  `gsVec_ne_zero`, `norm_gsVec_pos`, `gsVec_eq_norm_smul_gsUnit`, `gsUpperFactor`,
  `eq_sum_gsUpperFactor_smul_gsUnit`, `gsDiagMatrix`, `gsStrictUpper`,
  `gsUpperFactor_eq_diag_mul_one_add`, `gsStrictUpper_pow_eq_zero`,
  `one_add_gsStrictUpper_inv`, `isUnit_gsDiagMatrix`, `gsDiagMatrix_inv`,
  `isUnit_gsUpperFactor`, `gsUpperFactor_inv_eq`, `orthogonal_synthesisMatrix_gsUnit`,
  `synthesisMatrix_eq_gsUnit_mul_gsUpperFactor`, `frameMatrix_eq_gsUnit_mul_gsUpperFactor`,
  `frameMatrix_inv_eq_gsUnit_mul_gsUpperFactor`.
- Source erratum witness: `erratumWitnessFrame`, `isHilbertFrame_erratumWitnessFrame`,
  `exists_frameMatrix_ne_gsUpperFactor`.

## Source correspondence

From `main.tex` (Sections 5.1–5.2, lines 891–1005):

- Lemma 5.2 (`\eqref{mil}`, lines 908–913): `shermanMorrison_inv_factored`.
- Theorem 5.1 (`\label{SM}`, lines 898–931): `shermanMorrison_sub_rankOne_inv`,
  `symmBorderedMatrix_inv`, `symmBorderedMatrix_inv_topLeft_eq_mul`, `symmSuccMatrix_inv`.
- Change-of-basis equations (lines 939–946): `frameMatrix_map_matrix`,
  `frameMatrix_eq_mul_transpose_of_orthonormal`.
- Gram–Schmidt factorization `V = E R`, `R = D Q = D (I + N)`, `Nⁿ = 0`,
  `Q⁻¹ = ∑_{k < n} (-1)^k N^k`, `R⁻¹ = Q⁻¹ D⁻¹` (lines 948–1005):
  `gsVec`, `gsUnit`, `gsUpperFactor`, `eq_sum_gsUpperFactor_smul_gsUnit`,
  `gsUpperFactor_eq_diag_mul_one_add`, `gsStrictUpper_pow_eq_zero`, `one_add_gsStrictUpper_inv`,
  `gsUpperFactor_inv_eq`, `synthesisMatrix_eq_gsUnit_mul_gsUpperFactor`,
  `frameMatrix_eq_gsUnit_mul_gsUpperFactor`, `frameMatrix_inv_eq_gsUnit_mul_gsUpperFactor`.

## Formalization Notes

- **Typographical label slip (`S` vs. `R` in lines 982–990)**: In Section 5.2 (`arXiv:2212.01102v1`,
  lines 982–990), after constructing the upper-triangular change-of-basis matrix `A` from
  `{v_1, …, v_n}` to the Gram–Schmidt orthonormal basis `{e_1, …, e_n}`, the paper writes `S`
  (the symbol used for the symmetric frame operator `S = A Aᵀ` in line 946) on the left-hand
  side of the upper-triangular matrix display `S = D Q` instead of the upper-triangular factor `R`
  (where `V = E R` and `S = E R Rᵀ Eᵀ`). Witnessed by `exists_frameMatrix_ne_gsUpperFactor`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_01102

/-! ### Section 5.1: Sherman–Morrison Formula and Symmetric Bordered Matrix Inversion -/

section ShermanMorrisonAndBordered

private lemma vecMulVec_mulVec_rowVec_mul {m K : Type*} [CommRing K] [Fintype m]
    (A B : Matrix m m K) (u v : m → K) :
    Matrix.vecMulVec (A *ᵥ u) (v ᵥ* B) = A * Matrix.vecMulVec u v * B := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Lemma 5.2 (`\eqref{mil}`, Factored Sherman–Morrison formula)**: over any field `K`, if `A`
and `A + u vᵀ` are invertible, then `1 + vᵀ A⁻¹ u ≠ 0` and
`(A + u vᵀ)⁻¹ = A⁻¹ (I - (1 + vᵀ A⁻¹ u)⁻¹ u vᵀ A⁻¹)`. -/
theorem shermanMorrison_inv_factored {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {A : Matrix m m K} (hA : IsUnit A) {u v : m → K} (hM : IsUnit (A + Matrix.vecMulVec u v)) :
    1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 ∧
      (A + Matrix.vecMulVec u v)⁻¹ =
        A⁻¹ * (1 - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • (Matrix.vecMulVec u v * A⁻¹)) := by
  refine ⟨(Matrix.sherman_morrison_isUnit_iff hA u v).mp hM, ?_⟩
  rw [Matrix.sherman_morrison_inv_of_isUnit hA hM, vecMulVec_mulVec_rowVec_mul A⁻¹ A⁻¹ u v,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]

/-- Invertibility of the rank-one downdate `M - d⁻¹ • (b bᵀ)` over any field `K` when `d ≠ 0`,
`IsUnit M`, and `d - bᵀ M⁻¹ b ≠ 0`. -/
theorem isUnit_sub_inv_smul_vecMulVec {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hM : IsUnit M) (b : m → K) {d : K} (hd : d ≠ 0)
    (hk : d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0) :
    IsUnit (M - d⁻¹ • Matrix.vecMulVec b b) := by
  have hsub : M - d⁻¹ • Matrix.vecMulVec b b = M + (-d⁻¹) • Matrix.vecMulVec b b := by
    rw [sub_eq_add_neg, neg_smul]
  rw [hsub, Matrix.sherman_morrison_isUnit_add_smul_iff hM (-d⁻¹) b b]
  have hid : 1 + -d⁻¹ * (b ⬝ᵥ (M⁻¹ *ᵥ b)) = (d - b ⬝ᵥ (M⁻¹ *ᵥ b)) / d := by
    field_simp [hd]
    ring
  rw [hid]
  exact div_ne_zero hk hd

/-- **Negative rank-one Sherman–Morrison formula (lines 924–927)**: over any field `K`, if
`d ≠ 0`, `IsUnit M`, and `k := d - bᵀ M⁻¹ b ≠ 0`, then
`(M - d⁻¹ • (b bᵀ))⁻¹ = M⁻¹ (I + k⁻¹ • (b bᵀ M⁻¹))`. -/
theorem shermanMorrison_sub_rankOne_inv {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hM : IsUnit M) (b : m → K) {d : K} (hd : d ≠ 0)
    (hk : d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0) :
    (M - d⁻¹ • Matrix.vecMulVec b b)⁻¹ =
      M⁻¹ * (1 + (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • (Matrix.vecMulVec b b * M⁻¹)) := by
  have hsub : M - d⁻¹ • Matrix.vecMulVec b b = M + (-d⁻¹) • Matrix.vecMulVec b b := by
    rw [sub_eq_add_neg, neg_smul]
  have hid : 1 + -d⁻¹ * (b ⬝ᵥ (M⁻¹ *ᵥ b)) = (d - b ⬝ᵥ (M⁻¹ *ᵥ b)) / d := by
    field_simp [hd]
    ring
  have hden : 1 + -d⁻¹ * (b ⬝ᵥ (M⁻¹ *ᵥ b)) ≠ 0 := by
    rw [hid]
    exact div_ne_zero hk hd
  have hcoeff : -(-d⁻¹ / (1 + -d⁻¹ * (b ⬝ᵥ (M⁻¹ *ᵥ b)))) = (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ := by
    rw [hid]
    field_simp [hd, hk]
  rw [hsub, Matrix.sherman_morrison_inv_add_smul_vecMulVec hM (-d⁻¹) hden,
    vecMulVec_mulVec_rowVec_mul M⁻¹ M⁻¹ b b, sub_eq_add_neg, ← neg_smul, hcoeff,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]

private lemma rowVec_mul_matrix_mul_colVec {m K : Type*} [CommRing K] [Fintype m]
    (A : Matrix m m K) (b : m → K) :
    Matrix.replicateRow Unit b * A * Matrix.replicateCol Unit b =
      Matrix.of fun _ _ : Unit ↦ b ⬝ᵥ (A *ᵥ b) := by
  ext i j
  cases i; cases j
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma matrix_mul_colVec_eq_replicateCol {m K : Type*} [CommRing K] [Fintype m]
    (A : Matrix m m K) (b : m → K) :
    A * Matrix.replicateCol Unit b = Matrix.replicateCol Unit (A *ᵥ b) := by
  ext i j
  cases j
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct]

private lemma rowVec_mul_symmMatrix_eq_replicateRow {m K : Type*} [CommRing K] [Fintype m]
    {A : Matrix m m K} (hA : A.IsSymm) (b : m → K) :
    Matrix.replicateRow Unit b * A = Matrix.replicateRow Unit (A *ᵥ b) := by
  ext i j
  cases i
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjk : A k j = A j k := by
    simpa using congrFun (congrFun hA j) k
  rw [hjk, mul_comm]

private lemma replicateCol_mul_unit_mul_replicateRow {m K : Type*} [CommRing K]
    (u v : m → K) (c : K) :
    Matrix.replicateCol Unit u * (Matrix.of fun _ _ : Unit ↦ c) * Matrix.replicateRow Unit v =
      c • Matrix.vecMulVec u v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply, mul_comm, mul_left_comm]

private lemma isUnit_unitMatrix_iff {K : Type*} [Field K] (c : K) :
    IsUnit (Matrix.of fun _ _ : Unit ↦ c) ↔ c ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, Matrix.of_apply, isUnit_iff_ne_zero]

private lemma inv_unitMatrix {K : Type*} [Field K] (c : K) :
    (Matrix.of fun _ _ : Unit ↦ c)⁻¹ = Matrix.of fun _ _ : Unit ↦ c⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    ext i j
    simp
  · refine Matrix.inv_eq_right_inv ?_
    ext i j
    cases i; cases j
    simp [Matrix.mul_apply, hc]

/-- Symmetry of a symmetric bordered `(m ⊕ Unit) × (m ⊕ Unit)` matrix. -/
theorem isSymm_symmBorderedMatrix {m K : Type*} {M : Matrix m m K}
    (hMsymm : M.IsSymm) (b : m → K) (d : K) :
    (Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
      (Matrix.of fun _ _ : Unit ↦ d)).IsSymm := by
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · simpa using congrFun (congrFun hMsymm i) j
  · simp
  · simp
  · simp

/-- Invertibility of a symmetric bordered matrix when `IsUnit M` and the Schur complement
`d - bᵀ M⁻¹ b` is nonzero. -/
theorem isUnit_symmBorderedMatrix {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hM : IsUnit M) (b : m → K) {d : K} (hk : d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0) :
    IsUnit (Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
      (Matrix.of fun _ _ : Unit ↦ d)) := by
  have hS : IsUnit ((Matrix.of fun _ _ : Unit ↦ d) -
      Matrix.replicateRow Unit b * M⁻¹ * Matrix.replicateCol Unit b) := by
    rw [rowVec_mul_matrix_mul_colVec]
    have hsub : (Matrix.of fun _ _ : Unit ↦ d) -
        (Matrix.of fun _ _ : Unit ↦ b ⬝ᵥ (M⁻¹ *ᵥ b)) =
        Matrix.of fun _ _ : Unit ↦ d - b ⬝ᵥ (M⁻¹ *ᵥ b) := by
      ext i j; simp
    rw [hsub, isUnit_unitMatrix_iff]
    exact hk
  cases hM.nonempty_invertible
  have hinvM : ⅟M = M⁻¹ := Matrix.invOf_eq_nonsing_inv M
  rw [← hinvM] at hS
  cases hS.nonempty_invertible
  let _ := Matrix.fromBlocks₁₁Invertible M (Matrix.replicateCol Unit b)
    (Matrix.replicateRow Unit b) (Matrix.of fun _ _ : Unit ↦ d)
  exact isUnit_of_invertible _

/-- If `M` and the bordered matrix `M_n` are both invertible, then the Schur complement
`k = d - bᵀ M⁻¹ b` is nonzero. -/
theorem symmBorderedMatrix_schur_ne_zero {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hM : IsUnit M) (b : m → K) {d : K}
    (hMn : IsUnit (Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
      (Matrix.of fun _ _ : Unit ↦ d))) :
    d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0 := by
  cases hM.nonempty_invertible
  have hdet := Matrix.det_fromBlocks₁₁ M (Matrix.replicateCol Unit b)
    (Matrix.replicateRow Unit b) (Matrix.of fun _ _ : Unit ↦ d)
  rw [Matrix.invOf_eq_nonsing_inv, rowVec_mul_matrix_mul_colVec] at hdet
  have hsub : (Matrix.of fun _ _ : Unit ↦ d) -
      (Matrix.of fun _ _ : Unit ↦ b ⬝ᵥ (M⁻¹ *ᵥ b)) =
      Matrix.of fun _ _ : Unit ↦ d - b ⬝ᵥ (M⁻¹ *ᵥ b) := by
    ext i j; simp
  rw [hsub] at hdet
  conv_rhs at hdet => arg 2; rw [Matrix.det_unique, Matrix.of_apply]
  have hMn_det : (Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
      (Matrix.of fun _ _ : Unit ↦ d)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hMn)
  rw [hdet] at hMn_det
  exact right_ne_zero_of_mul hMn_det

/-- **Theorem 5.1 (`\label{SM}`, Symmetric bordered matrix inverse)**: for a symmetric invertible
matrix `M` and scalar Schur complement `k = d - bᵀ M⁻¹ b ≠ 0`, the inverse of the bordered
matrix `[[M, b], [bᵀ, d]]` is
`[[M⁻¹ + k⁻¹ (M⁻¹ b)(M⁻¹ b)ᵀ, -k⁻¹ M⁻¹ b], [-k⁻¹ (M⁻¹ b)ᵀ, k⁻¹]]`. -/
theorem symmBorderedMatrix_inv {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hMsymm : M.IsSymm) (hM : IsUnit M) (b : m → K) {d : K}
    (hk : d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0) :
    (Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
      (Matrix.of fun _ _ : Unit ↦ d))⁻¹ =
      Matrix.fromBlocks
        (M⁻¹ + (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ b) (M⁻¹ *ᵥ b))
        (Matrix.replicateCol Unit (-((d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • (M⁻¹ *ᵥ b))))
        (Matrix.replicateRow Unit (-((d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • (M⁻¹ *ᵥ b))))
        (Matrix.of fun _ _ : Unit ↦ (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹) := by
  set k : K := d - b ⬝ᵥ (M⁻¹ *ᵥ b)
  have hS_eq : (Matrix.of fun _ _ : Unit ↦ d) -
      Matrix.replicateRow Unit b * M⁻¹ * Matrix.replicateCol Unit b =
      Matrix.of fun _ _ : Unit ↦ k := by
    rw [rowVec_mul_matrix_mul_colVec]
    ext i j
    simp [k]
  have hS_unit : IsUnit ((Matrix.of fun _ _ : Unit ↦ d) -
      Matrix.replicateRow Unit b * M⁻¹ * Matrix.replicateCol Unit b) := by
    rw [hS_eq, isUnit_unitMatrix_iff]
    exact hk
  have hS_inv : ((Matrix.of fun _ _ : Unit ↦ d) -
      Matrix.replicateRow Unit b * M⁻¹ * Matrix.replicateCol Unit b)⁻¹ =
      Matrix.of fun _ _ : Unit ↦ k⁻¹ := by
    rw [hS_eq, inv_unitMatrix]
  have hMB : M⁻¹ * Matrix.replicateCol Unit b = Matrix.replicateCol Unit (M⁻¹ *ᵥ b) :=
    matrix_mul_colVec_eq_replicateCol M⁻¹ b
  have hCM : Matrix.replicateRow Unit b * M⁻¹ = Matrix.replicateRow Unit (M⁻¹ *ᵥ b) :=
    rowVec_mul_symmMatrix_eq_replicateRow (Matrix.IsSymm.inv hMsymm) b
  rw [Matrix.inv_fromBlocks₁₁_eq hM hS_unit, hS_inv]
  congr 1
  · rw [hMB, Matrix.mul_assoc, hCM, replicateCol_mul_unit_mul_replicateRow]
  · rw [hMB]
    ext i j
    cases j
    simp [Matrix.mul_apply, mul_comm]
  · rw [Matrix.mul_assoc, hCM]
    ext i j
    cases i
    simp [Matrix.mul_apply]

/-- Equivalence between the two top-left expressions in lines 902 and 929 of Theorem 5.1 when
`d ≠ 0`: `M⁻¹ + k⁻¹ (M⁻¹ b)(M⁻¹ b)ᵀ = M⁻¹ (I + k⁻¹ b bᵀ M⁻¹) = (M - d⁻¹ b bᵀ)⁻¹`. -/
theorem symmBorderedMatrix_inv_topLeft_eq_mul {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {M : Matrix m m K} (hMsymm : M.IsSymm) (hM : IsUnit M) (b : m → K) {d : K} (hd : d ≠ 0)
    (hk : d - b ⬝ᵥ (M⁻¹ *ᵥ b) ≠ 0) :
    M⁻¹ + (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ b) (M⁻¹ *ᵥ b) =
      M⁻¹ * (1 + (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • (Matrix.vecMulVec b b * M⁻¹)) ∧
    M⁻¹ * (1 + (d - b ⬝ᵥ (M⁻¹ *ᵥ b))⁻¹ • (Matrix.vecMulVec b b * M⁻¹)) =
      (M - d⁻¹ • Matrix.vecMulVec b b)⁻¹ := by
  have hrow : b ᵥ* M⁻¹ = M⁻¹ *ᵥ b := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : M⁻¹ i j = M⁻¹ j i := by
      simpa using congrFun (congrFun (Matrix.IsSymm.inv hMsymm) j) i
    rw [hij, mul_comm]
  have hvec : Matrix.vecMulVec (M⁻¹ *ᵥ b) (M⁻¹ *ᵥ b) = M⁻¹ * (Matrix.vecMulVec b b * M⁻¹) := by
    calc Matrix.vecMulVec (M⁻¹ *ᵥ b) (M⁻¹ *ᵥ b)
        = Matrix.vecMulVec (M⁻¹ *ᵥ b) (b ᵥ* M⁻¹) := by rw [hrow]
      _ = M⁻¹ * (Matrix.vecMulVec b b * M⁻¹) := by
          rw [vecMulVec_mulVec_rowVec_mul M⁻¹ M⁻¹ b b, Matrix.mul_assoc]
  refine ⟨?_, (shermanMorrison_sub_rankOne_inv hM b hd hk).symm⟩
  rw [hvec, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

/-- Canonical index equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)` derived from `finSumFinEquiv`,
splitting off the final index `Fin.last n`. -/
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

@[simp, grind =]
theorem finSumUnitEquiv_inl (n : ℕ) (i : Fin n) :
    finSumUnitEquiv n (Sum.inl i) = i.castSucc := by
  ext
  simp [finSumUnitEquiv, finSumFinEquiv_apply_left]

@[simp, grind =]
theorem finSumUnitEquiv_inr (n : ℕ) (u : Unit) :
    finSumUnitEquiv n (Sum.inr u) = Fin.last n := by
  ext
  simp [finSumUnitEquiv, finSumFinEquiv_apply_right]

@[simp, grind =]
theorem finSumUnitEquiv_symm_castSucc (n : ℕ) (i : Fin n) :
    (finSumUnitEquiv n).symm i.castSucc = Sum.inl i := by
  apply (finSumUnitEquiv n).injective
  simp

@[simp, grind =]
theorem finSumUnitEquiv_symm_last (n : ℕ) :
    (finSumUnitEquiv n).symm (Fin.last n) = Sum.inr () := by
  apply (finSumUnitEquiv n).injective
  simp

private lemma submatrix_finSumUnitEquiv_eq_fromBlocks {n : ℕ} {K : Type*}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm) :
    M.submatrix (finSumUnitEquiv n) (finSumUnitEquiv n) =
      Matrix.fromBlocks (M.submatrix Fin.castSucc Fin.castSucc)
        (Matrix.replicateCol Unit fun i : Fin n ↦ M i.castSucc (Fin.last n))
        (Matrix.replicateRow Unit fun i : Fin n ↦ M i.castSucc (Fin.last n))
        (Matrix.of fun _ _ : Unit ↦ M (Fin.last n) (Fin.last n)) := by
  ext a b
  rcases a with i | u <;> rcases b with j | v
  · simp
  · simp
  · simp only [Matrix.submatrix_apply, finSumUnitEquiv_inr, finSumUnitEquiv_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply]
    simpa using congrFun (congrFun hSymm j.castSucc) (Fin.last n)
  · simp

/-- **Recursive leading-principal-submatrix inverse on `Fin (n + 1)`**: expresses `M_{n+1}⁻¹` in
terms of the inverse of its `n × n` leading principal submatrix `M_n` and its last row/column. -/
theorem symmSuccMatrix_inv {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm)
    (hPrev : IsUnit (M.submatrix Fin.castSucc Fin.castSucc))
    (hk : M (Fin.last n) (Fin.last n) -
      (fun i : Fin n ↦ M i.castSucc (Fin.last n)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n ↦ M i.castSucc (Fin.last n)) ≠ 0) :
    let M_prev := M.submatrix Fin.castSucc Fin.castSucc
    let b : Fin n → K := fun i ↦ M i.castSucc (Fin.last n)
    let k := M (Fin.last n) (Fin.last n) - b ⬝ᵥ (M_prev⁻¹ *ᵥ b)
    M⁻¹ = (Matrix.fromBlocks
      (M_prev⁻¹ + k⁻¹ • Matrix.vecMulVec (M_prev⁻¹ *ᵥ b) (M_prev⁻¹ *ᵥ b))
      (Matrix.replicateCol Unit (-(k⁻¹ • (M_prev⁻¹ *ᵥ b))))
      (Matrix.replicateRow Unit (-(k⁻¹ • (M_prev⁻¹ *ᵥ b))))
      (Matrix.of fun _ _ : Unit ↦ k⁻¹)).submatrix
        (finSumUnitEquiv n).symm (finSumUnitEquiv n).symm := by
  intro M_prev b k
  have hPrevSymm : M_prev.IsSymm := by
    ext i j
    simpa [M_prev] using congrFun (congrFun hSymm i.castSucc) j.castSucc
  have hblock := symmBorderedMatrix_inv hPrevSymm hPrev b hk
  have hsub := submatrix_finSumUnitEquiv_eq_fromBlocks hSymm
  have hinv_sub : (M.submatrix (finSumUnitEquiv n) (finSumUnitEquiv n))⁻¹ =
      M⁻¹.submatrix (finSumUnitEquiv n) (finSumUnitEquiv n) := by
    simp
  ext p q
  have hpq := congrFun (congrFun (hinv_sub.symm.trans (hsub ▸ hblock))
    ((finSumUnitEquiv n).symm p)) ((finSumUnitEquiv n).symm q)
  simpa [M_prev, b, k] using hpq

/-- Top-left `(i.castSucc, j.castSucc)` block entry of `M⁻¹` from `symmSuccMatrix_inv`. -/
theorem symmSuccMatrix_inv_castSucc_castSucc {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm)
    (hPrev : IsUnit (M.submatrix Fin.castSucc Fin.castSucc))
    (hk : M (Fin.last n) (Fin.last n) -
      (fun i : Fin n ↦ M i.castSucc (Fin.last n)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n ↦ M i.castSucc (Fin.last n)) ≠ 0)
    (i j : Fin n) :
    let M_prev := M.submatrix Fin.castSucc Fin.castSucc
    let b : Fin n → K := fun r ↦ M r.castSucc (Fin.last n)
    let k := M (Fin.last n) (Fin.last n) - b ⬝ᵥ (M_prev⁻¹ *ᵥ b)
    M⁻¹ i.castSucc j.castSucc =
      M_prev⁻¹ i j + k⁻¹ * ((M_prev⁻¹ *ᵥ b) i * (M_prev⁻¹ *ᵥ b) j) := by
  rw [symmSuccMatrix_inv hSymm hPrev hk]
  simp [Matrix.vecMulVec_apply]

/-- Top-right `(i.castSucc, Fin.last n)` border entry of `M⁻¹` from `symmSuccMatrix_inv`. -/
theorem symmSuccMatrix_inv_castSucc_last {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm)
    (hPrev : IsUnit (M.submatrix Fin.castSucc Fin.castSucc))
    (hk : M (Fin.last n) (Fin.last n) -
      (fun i : Fin n ↦ M i.castSucc (Fin.last n)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n ↦ M i.castSucc (Fin.last n)) ≠ 0)
    (i : Fin n) :
    let M_prev := M.submatrix Fin.castSucc Fin.castSucc
    let b : Fin n → K := fun r ↦ M r.castSucc (Fin.last n)
    let k := M (Fin.last n) (Fin.last n) - b ⬝ᵥ (M_prev⁻¹ *ᵥ b)
    M⁻¹ i.castSucc (Fin.last n) = -(k⁻¹ * (M_prev⁻¹ *ᵥ b) i) := by
  rw [symmSuccMatrix_inv hSymm hPrev hk]
  simp

/-- Bottom-left `(Fin.last n, j.castSucc)` border entry of `M⁻¹` from `symmSuccMatrix_inv`. -/
theorem symmSuccMatrix_inv_last_castSucc {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm)
    (hPrev : IsUnit (M.submatrix Fin.castSucc Fin.castSucc))
    (hk : M (Fin.last n) (Fin.last n) -
      (fun i : Fin n ↦ M i.castSucc (Fin.last n)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n ↦ M i.castSucc (Fin.last n)) ≠ 0)
    (j : Fin n) :
    let M_prev := M.submatrix Fin.castSucc Fin.castSucc
    let b : Fin n → K := fun r ↦ M r.castSucc (Fin.last n)
    let k := M (Fin.last n) (Fin.last n) - b ⬝ᵥ (M_prev⁻¹ *ᵥ b)
    M⁻¹ (Fin.last n) j.castSucc = -(k⁻¹ * (M_prev⁻¹ *ᵥ b) j) := by
  rw [symmSuccMatrix_inv hSymm hPrev hk]
  simp

/-- Bottom-right `(Fin.last n, Fin.last n)` corner entry of `M⁻¹` from `symmSuccMatrix_inv`. -/
theorem symmSuccMatrix_inv_last_last {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hSymm : M.IsSymm)
    (hPrev : IsUnit (M.submatrix Fin.castSucc Fin.castSucc))
    (hk : M (Fin.last n) (Fin.last n) -
      (fun i : Fin n ↦ M i.castSucc (Fin.last n)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n ↦ M i.castSucc (Fin.last n)) ≠ 0) :
    let M_prev := M.submatrix Fin.castSucc Fin.castSucc
    let b : Fin n → K := fun r ↦ M r.castSucc (Fin.last n)
    let k := M (Fin.last n) (Fin.last n) - b ⬝ᵥ (M_prev⁻¹ *ᵥ b)
    M⁻¹ (Fin.last n) (Fin.last n) = k⁻¹ := by
  rw [symmSuccMatrix_inv hSymm hPrev hk]
  simp

end ShermanMorrisonAndBordered

/-! ### Section 5.2: Change-of-Basis Frame Operator Identity -/

section ChangeOfBasisFrame

private lemma mul_eq_one_symm {n : ℕ} {K : Type*} [Field K] {A B : Matrix (Fin n) (Fin n) K}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hAdet]

/-- Transforming a `B`-Bessel family in `EuclideanSpace ℝ (Fin n)` by `Matrix.toEuclideanLin A`
yields a Bessel family. -/
theorem isBesselFamily_map_matrix {J : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    IsBesselFamily ℝ (fun j ↦ Matrix.toEuclideanLin A (v j))
      (B * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ^ 2) :=
  isBesselFamily_comp_clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) hv

/-- **Frame matrix under a linear transformation (lines 939–946)**: if `v` is a Bessel family in
`EuclideanSpace ℝ (Fin n)` and `A : Matrix (Fin n) (Fin n) ℝ`, then the frame matrix of
`j ↦ Matrix.toEuclideanLin A (v j)` is `A * frameMatrix hv * Aᵀ`. -/
theorem frameMatrix_map_matrix {J : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : J → EuclideanSpace ℝ (Fin n)} {B B' : ℝ} (hv : IsBesselFamily ℝ v B)
    (hvA : IsBesselFamily ℝ (fun j ↦ Matrix.toEuclideanLin A (v j)) B') :
    frameMatrix hvA = A * frameMatrix hv * Aᵀ := by
  ext i k
  simp only [frameMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  have hsum : ∀ j : J, (∑ q : Fin n, A k q * v j q) * (∑ p : Fin n, A i p * v j p) =
      ∑ q : Fin n, ∑ p : Fin n, A i p * (v j q * v j p) * A k q := fun j ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  simp_rw [hsum]
  rw [Summable.tsum_finsetSum fun q _ ↦
    summable_sum fun p _ ↦
      ((summable_coord_mul_of_isBesselFamily hv p q).mul_left (A i p)).mul_right (A k q)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Summable.tsum_finsetSum fun p _ ↦
    ((summable_coord_mul_of_isBesselFamily hv p q).mul_left (A i p)).mul_right (A k q),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tsum_mul_right, tsum_mul_left]

/-- An orthonormal family of `n` vectors in `EuclideanSpace ℝ (Fin n)` has frame matrix `1`. -/
theorem frameMatrix_eq_one_of_orthonormal {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hy : IsBesselFamily ℝ y B) (horth : Orthonormal ℝ y) :
    frameMatrix hy = 1 := by
  rw [frameMatrix_eq_synthesisMatrix_mul_transpose hy]
  refine mul_eq_one_symm ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp horth i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply, synthesisMatrix_apply, mul_comm]

/-- **Change-of-basis frame operator inversion (line 946)**: if `IsUnit A` and
`j ↦ Matrix.toEuclideanLin A⁻¹ (v j)` is an orthonormal family of `n` vectors in
`EuclideanSpace ℝ (Fin n)`, then `frameMatrix hv = A * Aᵀ` and
`(frameMatrix hv)⁻¹ = (A⁻¹)ᵀ * A⁻¹`. -/
theorem frameMatrix_eq_mul_transpose_of_orthonormal {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (horth : Orthonormal ℝ (fun j : Fin n ↦ Matrix.toEuclideanLin A⁻¹ (v j))) :
    frameMatrix hv = A * Aᵀ ∧
      IsUnit (frameMatrix hv) ∧
      (frameMatrix hv)⁻¹ = (A⁻¹)ᵀ * A⁻¹ := by
  let y : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ Matrix.toEuclideanLin A⁻¹ (v j)
  have hy : IsBesselFamily ℝ y
      (B * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A⁻¹)‖ ^ 2) :=
    isBesselFamily_map_matrix A⁻¹ hv
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hv_eq : v = fun j ↦ Matrix.toEuclideanLin A (y j) := by
    ext j i
    simp only [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet,
      Matrix.one_mulVec]
  have hv' : IsBesselFamily ℝ (fun j ↦ Matrix.toEuclideanLin A (y j)) B := by
    simpa only [← hv_eq] using hv
  have hframe_eq : frameMatrix hv = frameMatrix hv' := by
    ext i k
    simp only [frameMatrix_apply]
    congr 1
    ext j
    rw [congrFun hv_eq j]
  have hS : frameMatrix hv = A * Aᵀ := by
    rw [hframe_eq, frameMatrix_map_matrix A hy hv',
      frameMatrix_eq_one_of_orthonormal hy horth, Matrix.mul_one]
  have hAT : IsUnit Aᵀ :=
    (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by rw [Matrix.det_transpose]; exact hAdet)
  have hS_unit : IsUnit (frameMatrix hv) := by
    rw [hS]
    exact hA.mul hAT
  refine ⟨hS, hS_unit, ?_⟩
  rw [hS, Matrix.mul_inv_rev A Aᵀ, ← Matrix.transpose_nonsing_inv]

end ChangeOfBasisFrame

/-! ### Section 5.2: Gram–Schmidt Upper-Triangular Decomposition and Frame Inversion -/

section GramSchmidtFrameInversion

/-- Every `n`-element Hilbert frame in `EuclideanSpace ℝ (Fin n)` is linearly independent. -/
theorem linearIndependent_of_isHilbertFrame_fin {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) :
    LinearIndependent ℝ v := by
  have hpos := posDef_frameMatrix hf
  have hdet_ne : (synthesisMatrix v * (synthesisMatrix v)ᵀ).det ≠ 0 := by
    rw [← frameMatrix_eq_synthesisMatrix_mul_transpose hf.isBesselFamily]
    exact hpos.det_pos.ne'
  have hdetT : ((synthesisMatrix v)ᵀ * synthesisMatrix v).det ≠ 0 := by
    rwa [Matrix.det_mul, mul_comm, ← Matrix.det_mul]
  have hunitT : IsUnit ((synthesisMatrix v)ᵀ * synthesisMatrix v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetT)
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hmul : synthesisMatrix v *ᵥ c = 0 := by
    ext r
    have hr := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp r) hc
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hr
    simpa [Matrix.mulVec, dotProduct, synthesisMatrix_apply, mul_comm] using hr
  have hmul2 : ((synthesisMatrix v)ᵀ * synthesisMatrix v) *ᵥ c = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  have hc0 : c = 0 := by
    calc c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (((synthesisMatrix v)ᵀ * synthesisMatrix v)⁻¹ *
            ((synthesisMatrix v)ᵀ * synthesisMatrix v)) *ᵥ c := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitT)]
      _ = ((synthesisMatrix v)ᵀ * synthesisMatrix v)⁻¹ *ᵥ
            (((synthesisMatrix v)ᵀ * synthesisMatrix v) *ᵥ c) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul2, Matrix.mulVec_zero]
  exact congrFun hc0 i

/-- Unnormalized Gram–Schmidt vector `w_k` of `v : Fin n → EuclideanSpace ℝ (Fin n)`. -/
def gsVec {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidt ℝ v k

/-- Definitional equation for `gsVec`. -/
theorem gsVec_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsVec v = InnerProductSpace.gramSchmidt ℝ v := by
  rfl

/-- Evaluation of `gsVec v k`. -/
@[simp, grind =]
theorem gsVec_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    gsVec v k = InnerProductSpace.gramSchmidt ℝ v k := by
  rfl

/-- Normalized Gram–Schmidt vector `e_k = ‖w_k‖⁻¹ • w_k` of
`v : Fin n → EuclideanSpace ℝ (Fin n)`. -/
def gsUnit {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidtNormed ℝ v k

/-- Definitional equation for `gsUnit`. -/
theorem gsUnit_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsUnit v = InnerProductSpace.gramSchmidtNormed ℝ v := by
  rfl

/-- Evaluation of `gsUnit v k`. -/
@[simp, grind =]
theorem gsUnit_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    gsUnit v k = InnerProductSpace.gramSchmidtNormed ℝ v k := by
  rfl

/-- `gsUnit v` is orthonormal whenever `v` is linearly independent. -/
theorem orthonormal_gsUnit {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    Orthonormal ℝ (gsUnit v) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal hv

/-- Every unnormalized Gram–Schmidt vector `gsVec v k` is nonzero when `v` is linearly
independent. -/
theorem gsVec_ne_zero {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) (k : Fin n) :
    gsVec v k ≠ 0 :=
  InnerProductSpace.gramSchmidt_ne_zero k hv

/-- Strict positivity `0 < ‖gsVec v k‖` when `v` is linearly independent. -/
theorem norm_gsVec_pos {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) (k : Fin n) :
    0 < ‖gsVec v k‖ :=
  norm_pos_iff.mpr (gsVec_ne_zero hv k)

/-- Relation `gsVec v k = ‖gsVec v k‖ • gsUnit v k`. -/
theorem gsVec_eq_norm_smul_gsUnit {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    gsVec v k = ‖gsVec v k‖ • gsUnit v k := by
  by_cases hk : gsVec v k = 0
  · rw [hk, norm_zero, zero_smul]
  · rw [gsUnit_apply, InnerProductSpace.gramSchmidtNormed, ← gsVec_apply, smul_smul,
      RCLike.ofReal_real_eq_id, id_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]

/-- Upper-triangular Gram–Schmidt change-of-basis factor `R` (denoted `A` in lines 948–980 of the
paper) with entries `⟪gsUnit v i, v j⟫_ℝ` for `i < j`, `‖gsVec v j‖` for `i = j`, and `0` for
`j < i`. -/
def gsUpperFactor {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i < j then ⟪gsUnit v i, v j⟫_ℝ else if i = j then ‖gsVec v j‖ else 0

/-- Definitional equation for `gsUpperFactor`. -/
theorem gsUpperFactor_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsUpperFactor v = Matrix.of fun i j : Fin n ↦
      if i < j then ⟪gsUnit v i, v j⟫_ℝ else if i = j then ‖gsVec v j‖ else 0 := by
  rfl

/-- Entry `(i, j)` of `gsUpperFactor v`. -/
@[simp, grind =]
theorem gsUpperFactor_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    gsUpperFactor v i j =
      if i < j then ⟪gsUnit v i, v j⟫_ℝ else if i = j then ‖gsVec v j‖ else 0 := by
  rfl

/-- Strictly upper entry `gsUpperFactor v i j = ⟪gsUnit v i, v j⟫_ℝ` for `i < j`. -/
theorem gsUpperFactor_apply_of_lt {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i < j) :
    gsUpperFactor v i j = ⟪gsUnit v i, v j⟫_ℝ := by
  simp [hij]

/-- Diagonal entry `gsUpperFactor v j j = ‖gsVec v j‖`. -/
theorem gsUpperFactor_apply_diag {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gsUpperFactor v j j = ‖gsVec v j‖ := by
  simp

/-- Strictly lower entry `gsUpperFactor v i j = 0` for `j < i`. -/
theorem gsUpperFactor_apply_of_gt {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hji : j < i) :
    gsUpperFactor v i j = 0 := by
  simp [not_lt_of_gt hji, ne_of_gt hji]

/-- **Upper-triangular Gram–Schmidt expansion (line 968)**:
`v j = ∑ i : Fin n, gsUpperFactor v i j • gsUnit v i`. -/
theorem eq_sum_gsUpperFactor_smul_gsUnit {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    v j = ∑ i : Fin n, gsUpperFactor v i j • gsUnit v i := by
  have hgs := InnerProductSpace.gramSchmidt_def'' ℝ v j
  have hsum_split : (∑ i : Fin n, gsUpperFactor v i j • gsUnit v i) =
      gsUpperFactor v j j • gsUnit v j +
        ∑ i ∈ Finset.Iio j, gsUpperFactor v i j • gsUnit v i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    symm
    refine Finset.sum_subset ?_ fun i hi hi₂ ↦ ?_
    · intro i hi
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ i⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      rw [Finset.mem_Iio, not_lt] at hi₂
      rw [gsUpperFactor_apply_of_gt v (lt_of_le_of_ne hi₂ hi.symm), zero_smul]
  rw [hsum_split, gsUpperFactor_apply_diag, ← gsVec_eq_norm_smul_gsUnit, hgs]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [gsUpperFactor_apply_of_lt v (Finset.mem_Iio.mp hi), gsUnit_apply,
    InnerProductSpace.gramSchmidtNormed, ← gsVec_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 1
  field_simp

/-- Diagonal factor `D = Diag(‖w_0‖, …, ‖w_{n-1}‖)` in `R = D Q` (line 990). -/
def gsDiagMatrix {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ ‖gsVec v i‖

/-- Definitional equation for `gsDiagMatrix`. -/
theorem gsDiagMatrix_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsDiagMatrix v = Matrix.diagonal fun i : Fin n ↦ ‖gsVec v i‖ := by
  rfl

/-- Entry `(i, j)` of `gsDiagMatrix v`. -/
@[simp, grind =]
theorem gsDiagMatrix_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    gsDiagMatrix v i j = if i = j then ‖gsVec v i‖ else 0 := by
  simp [gsDiagMatrix, Matrix.diagonal_apply]

/-- Strictly upper triangular nilpotent matrix `N` in `Q = I + N` (lines 991–996), with
`(i, j)`-entry `⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖` for `i < j` and `0` otherwise. -/
def gsStrictUpper {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if i < j then ⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖ else 0

/-- Definitional equation for `gsStrictUpper`. -/
theorem gsStrictUpper_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsStrictUpper v =
      Matrix.of fun i j : Fin n ↦ if i < j then ⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖ else 0 := by
  rfl

/-- Entry `(i, j)` of `gsStrictUpper v`. -/
@[simp, grind =]
theorem gsStrictUpper_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    gsStrictUpper v i j = if i < j then ⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖ else 0 := by
  rfl

/-- Strictly upper entry `gsStrictUpper v i j = ⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖` for `i < j`. -/
theorem gsStrictUpper_apply_of_lt {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i < j) :
    gsStrictUpper v i j = ⟪gsUnit v i, v j⟫_ℝ / ‖gsVec v i‖ := by
  simp [hij]

/-- Lower-triangular or diagonal entry `gsStrictUpper v i j = 0` for `j ≤ i`. -/
theorem gsStrictUpper_apply_of_ge {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hji : j ≤ i) :
    gsStrictUpper v i j = 0 := by
  simp [not_lt_of_ge hji]

/-- **Factorization `R = D (I + N)` (lines 990–996)** for a linearly independent family `v`. -/
theorem gsUpperFactor_eq_diag_mul_one_add {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    gsUpperFactor v = gsDiagMatrix v * (1 + gsStrictUpper v) := by
  ext i j
  rw [gsUpperFactor_apply, gsDiagMatrix, Matrix.diagonal_mul, Matrix.add_apply,
    Matrix.one_apply, gsStrictUpper_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := ne_of_lt hij
    have hnorm : ‖gsVec v i‖ ≠ 0 := ne_of_gt (norm_gsVec_pos hv i)
    simp only [hij, hne, ↓reduceIte, zero_add, mul_div_cancel₀ _ hnorm]
  · simp
  · have hnotlt : ¬ i < j := not_lt_of_gt hji
    have hne : i ≠ j := ne_of_gt hji
    simp only [hnotlt, hne, ↓reduceIte, add_zero, mul_zero]

private lemma strictUpper_pow_support {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ i j : Fin n, N i j ≠ 0 → i < j) :
    ∀ (k : ℕ) (i j : Fin n), (N ^ k) i j ≠ 0 → i.1 + k ≤ j.1
  | 0, i, j, hij => by
      simp only [pow_zero, Matrix.one_apply] at hij
      split_ifs at hij with heq
      · subst heq; simp
      · exact absurd rfl hij
  | k + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have h1 : (N ^ k) i m ≠ 0 := left_ne_zero_of_mul hm
      have h2 : N m j ≠ 0 := right_ne_zero_of_mul hm
      have ih := strictUpper_pow_support hN k i m h1
      have hmj : m.1 + 1 ≤ j.1 := Nat.succ_le_of_lt (hN m j h2)
      omega

/-- **Nilpotency `Nⁿ = 0` (line 997)** of the strictly upper triangular Gram–Schmidt matrix `N`. -/
theorem gsStrictUpper_pow_eq_zero {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsStrictUpper v ^ n = 0 := by
  have hN : ∀ i j : Fin n, gsStrictUpper v i j ≠ 0 → i < j := by
    intro i j hij
    by_contra hnot
    exact hij (gsStrictUpper_apply_of_ge v (not_lt.mp hnot))
  ext i j
  by_contra hij
  have hle := strictUpper_pow_support hN n i j hij
  exact absurd (hle.trans_lt j.2) (by omega)

/-- **Neumann-series inverse `(I + N)⁻¹ = ∑_{k < n} (-1)^k N^k` (line 999)** of `Q = I + N`. -/
theorem one_add_gsStrictUpper_inv {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsUnit (1 + gsStrictUpper v) ∧
      (1 + gsStrictUpper v)⁻¹ =
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k • gsStrictUpper v ^ k := by
  set N := gsStrictUpper v
  set P := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k • N ^ k
  have hP_eq : P = ∑ k ∈ Finset.range n, (-N) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_one_smul ℝ N, smul_pow]
  have hpow : (-N) ^ n = 0 := by
    rw [← neg_one_smul ℝ N, smul_pow, gsStrictUpper_pow_eq_zero v, smul_zero]
  have hmul_left : (1 + N) * P = 1 := by
    have h1 : 1 - (-N) = 1 + N := sub_neg_eq_add 1 N
    rw [← h1, hP_eq, mul_neg_geom_sum (-N) n, hpow, sub_zero]
  have hmul_right : P * (1 + N) = 1 := by
    have h1 : 1 - (-N) = 1 + N := sub_neg_eq_add 1 N
    rw [← h1, hP_eq, geom_sum_mul_neg (-N) n, hpow, sub_zero]
  have hunit : IsUnit (1 + N) :=
    ⟨⟨1 + N, P, hmul_left, hmul_right⟩, rfl⟩
  exact ⟨hunit, Matrix.inv_eq_right_inv hmul_left⟩

/-- Invertibility of `gsDiagMatrix v` when `v` is linearly independent. -/
theorem isUnit_gsDiagMatrix {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    IsUnit (gsDiagMatrix v) :=
  Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (ne_of_gt (norm_gsVec_pos hv i)))

/-- Inverse `(gsDiagMatrix v)⁻¹ = Diag(‖w_0‖⁻¹, …, ‖w_{n-1}‖⁻¹)` (line 1003). -/
theorem gsDiagMatrix_inv {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    (gsDiagMatrix v)⁻¹ = Matrix.diagonal fun i : Fin n ↦ ‖gsVec v i‖⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [gsDiagMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact mul_inv_cancel₀ (ne_of_gt (norm_gsVec_pos hv i))
  · rfl

/-- Invertibility of `gsUpperFactor v` when `v` is linearly independent. -/
theorem isUnit_gsUpperFactor {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    IsUnit (gsUpperFactor v) := by
  rw [gsUpperFactor_eq_diag_mul_one_add hv]
  exact (isUnit_gsDiagMatrix hv).mul (one_add_gsStrictUpper_inv v).1

/-- **Inverse of the upper-triangular factor `R⁻¹ = (I + N)⁻¹ D⁻¹` (line 1003)**. -/
theorem gsUpperFactor_inv_eq {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    (gsUpperFactor v)⁻¹ = (1 + gsStrictUpper v)⁻¹ * (gsDiagMatrix v)⁻¹ := by
  rw [gsUpperFactor_eq_diag_mul_one_add hv, Matrix.mul_inv_rev]

/-- Orthogonality `Eᵀ E = I`, `E Eᵀ = I`, `IsUnit E`, and `E⁻¹ = Eᵀ` of the Gram–Schmidt
orthonormal synthesis matrix `E = synthesisMatrix (gsUnit v)` when `v` is linearly independent. -/
theorem orthogonal_synthesisMatrix_gsUnit {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    (synthesisMatrix (gsUnit v))ᵀ * synthesisMatrix (gsUnit v) = 1 ∧
      synthesisMatrix (gsUnit v) * (synthesisMatrix (gsUnit v))ᵀ = 1 ∧
      IsUnit (synthesisMatrix (gsUnit v)) ∧
      (synthesisMatrix (gsUnit v))⁻¹ = (synthesisMatrix (gsUnit v))ᵀ := by
  have hET_E : (synthesisMatrix (gsUnit v))ᵀ * synthesisMatrix (gsUnit v) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp (orthonormal_gsUnit hv) i j,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.transpose_apply, synthesisMatrix_apply, mul_comm]
  have hE_ET : synthesisMatrix (gsUnit v) * (synthesisMatrix (gsUnit v))ᵀ = 1 :=
    mul_eq_one_symm hET_E
  have hunit : IsUnit (synthesisMatrix (gsUnit v)) :=
    ⟨⟨synthesisMatrix (gsUnit v), (synthesisMatrix (gsUnit v))ᵀ, hE_ET, hET_E⟩, rfl⟩
  exact ⟨hET_E, hE_ET, hunit, Matrix.inv_eq_right_inv hE_ET⟩

/-- **QR / Gram–Schmidt synthesis factorization `V = E R`**: the synthesis matrix of `v` factors
as `synthesisMatrix (gsUnit v) * gsUpperFactor v`. -/
theorem synthesisMatrix_eq_gsUnit_mul_gsUpperFactor {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    synthesisMatrix v = synthesisMatrix (gsUnit v) * gsUpperFactor v := by
  ext i j
  rw [synthesisMatrix_apply, eq_sum_gsUpperFactor_smul_gsUnit v j, Matrix.mul_apply]
  change (∑ k : Fin n, gsUpperFactor v k j • gsUnit v k).ofLp i =
    ∑ k : Fin n, synthesisMatrix (gsUnit v) i k * gsUpperFactor v k j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, synthesisMatrix_apply, mul_comm]

/-- **Gram–Schmidt factorization of the frame matrix `M_S = E (R Rᵀ) Eᵀ`**. -/
theorem frameMatrix_eq_gsUnit_mul_gsUpperFactor {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    frameMatrix hv =
      synthesisMatrix (gsUnit v) * (gsUpperFactor v * (gsUpperFactor v)ᵀ) *
        (synthesisMatrix (gsUnit v))ᵀ := by
  rw [frameMatrix_eq_synthesisMatrix_mul_transpose hv,
    synthesisMatrix_eq_gsUnit_mul_gsUpperFactor v, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Gram–Schmidt inversion of the frame matrix `M_S⁻¹ = E ((R⁻¹)ᵀ R⁻¹) Eᵀ`** for an
`n`-element frame `v` in `EuclideanSpace ℝ (Fin n)`. -/
theorem frameMatrix_inv_eq_gsUnit_mul_gsUpperFactor {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) :
    (frameMatrix hf.isBesselFamily)⁻¹ =
      synthesisMatrix (gsUnit v) * (((gsUpperFactor v)⁻¹)ᵀ * (gsUpperFactor v)⁻¹) *
        (synthesisMatrix (gsUnit v))ᵀ := by
  have hli := linearIndependent_of_isHilbertFrame_fin hf
  obtain ⟨_, _, _, hE_inv⟩ := orthogonal_synthesisMatrix_gsUnit hli
  have hET_inv : ((synthesisMatrix (gsUnit v))ᵀ)⁻¹ = synthesisMatrix (gsUnit v) := by
    rw [← Matrix.transpose_nonsing_inv, hE_inv, Matrix.transpose_transpose]
  have hRT_inv : ((gsUpperFactor v)ᵀ)⁻¹ = ((gsUpperFactor v)⁻¹)ᵀ :=
    (Matrix.transpose_nonsing_inv (gsUpperFactor v)).symm
  rw [frameMatrix_eq_gsUnit_mul_gsUpperFactor hf.isBesselFamily,
    Matrix.mul_inv_rev (synthesisMatrix (gsUnit v) * _) _,
    Matrix.mul_inv_rev (synthesisMatrix (gsUnit v)) _,
    Matrix.mul_inv_rev (gsUpperFactor v) _,
    hRT_inv, hET_inv, hE_inv]
  simp only [Matrix.mul_assoc]

end GramSchmidtFrameInversion

/-! ### Source Erratum Witness (`S` vs. `R` in Lines 982–990) -/

section ErratumWitness

/-- Concrete 2-element frame `v 0 = (1, 0)`, `v 1 = (1, 1)` on `EuclideanSpace ℝ (Fin 2)`
witnessing that the frame matrix `M_S` is symmetric whereas the Gram–Schmidt upper-triangular
factor `R` (mislabeled `S` in lines 982–990 of `arXiv:2212.01102v1`) is non-symmetric. -/
def erratumWitnessFrame : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

/-- `erratumWitnessFrame` is a `(1 / 3, 3)`-Hilbert frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isHilbertFrame_erratumWitnessFrame :
    IsHilbertFrame ℝ erratumWitnessFrame (1 / 3) 3 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [erratumWitnessFrame, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, RCLike.conj_to_real,
    Real.norm_eq_abs, sq_abs]
  constructor <;> nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 1),
    sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]

private lemma erratumWitnessFrame_gsUpperFactor_entries :
    gsUpperFactor erratumWitnessFrame 0 1 = 1 ∧
      gsUpperFactor erratumWitnessFrame 1 0 = 0 := by
  have hgs0 : gsVec erratumWitnessFrame 0 = erratumWitnessFrame 0 := by
    rw [gsVec_apply, InnerProductSpace.gramSchmidt_def]
    have hIio : Finset.Iio (0 : Fin 2) = ∅ := rfl
    rw [hIio, Finset.sum_empty, sub_zero]
  have hnorm0 : ‖gsVec erratumWitnessFrame 0‖ = 1 := by
    have hsq : ‖gsVec erratumWitnessFrame 0‖ ^ 2 = 1 ^ 2 := by
      rw [hgs0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [erratumWitnessFrame]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hunit0 : gsUnit erratumWitnessFrame 0 = erratumWitnessFrame 0 := by
    rw [gsUnit_apply, InnerProductSpace.gramSchmidtNormed, ← gsVec_apply, hnorm0,
      RCLike.ofReal_one, inv_one, one_smul, hgs0]
  refine ⟨?_, gsUpperFactor_apply_of_gt _ (by decide : (0 : Fin 2) < 1)⟩
  rw [gsUpperFactor_apply_of_lt _ (by decide : (0 : Fin 2) < 1), hunit0, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp [erratumWitnessFrame]

/-- **Erratum witness (lines 982–990)**: there exists a 2-element frame `v` in
`EuclideanSpace ℝ (Fin 2)` whose frame matrix `frameMatrix hf.isBesselFamily` is symmetric,
while `gsUpperFactor v` is not symmetric (`gsUpperFactor v 0 1 = 1 ≠ 0 = gsUpperFactor v 1 0`),
so `frameMatrix hf.isBesselFamily ≠ gsUpperFactor v`. -/
theorem exists_frameMatrix_ne_gsUpperFactor :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (A B : ℝ) (hf : IsHilbertFrame ℝ v A B),
      (frameMatrix hf.isBesselFamily).IsSymm ∧
        ¬ (gsUpperFactor v).IsSymm ∧
        frameMatrix hf.isBesselFamily ≠ gsUpperFactor v := by
  obtain ⟨h01, h10⟩ := erratumWitnessFrame_gsUpperFactor_entries
  refine ⟨erratumWitnessFrame, 1 / 3, 3, isHilbertFrame_erratumWitnessFrame,
    isSymm_frameMatrix isHilbertFrame_erratumWitnessFrame.isBesselFamily, ?_, ?_⟩
  · intro hsymm
    have heq : gsUpperFactor erratumWitnessFrame 0 1 = gsUpperFactor erratumWitnessFrame 1 0 := by
      simpa using congrFun (congrFun hsymm 1) 0
    linarith
  · intro heq
    have hsymmR : (gsUpperFactor erratumWitnessFrame).IsSymm := by
      rw [← heq]
      exact isSymm_frameMatrix isHilbertFrame_erratumWitnessFrame.isBesselFamily
    have h01_eq_10 : gsUpperFactor erratumWitnessFrame 0 1 =
        gsUpperFactor erratumWitnessFrame 1 0 := by
      simpa using congrFun (congrFun hsymmR 1) 0
    linarith

end ErratumWitness

end Papers.arxiv_2212_01102
