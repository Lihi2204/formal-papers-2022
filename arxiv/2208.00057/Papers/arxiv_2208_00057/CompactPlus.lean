module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, Zichao (Wendy) Di,
   Sven Leyffer, Cosmin G. Petra, "Compact representations of structured BFGS matrices",
   arXiv:2208.00057 (v1), https://arxiv.org/abs/2208.00057, DOI:
   https://doi.org/10.1007/s10589-021-00297-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00057.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact S-BFGS-P Representation and Large-Scale Woodbury Inversion

This module formalizes under standard Lean axioms the compact representation of the structured
Broyden–Fletcher–Goldfarb–Shanno Plus (S-BFGS-P) Hessian approximation $A_k^{\mathrm{P}}$, its
block-bordering inductive proof and determinant product formula, its reduction under constant known
Hessians, and the Sherman–Morrison–Woodbury inverse representation of $K_k + A_k^{\mathrm{P}}$ for
large-scale optimization.

## Main declarations

* **General window compact S-BFGS-P representation**:
  `Papers.«arxiv-2208.00057».csbfgspQ`, `Papers.«arxiv-2208.00057».csbfgspFactors`,
  `Papers.«arxiv-2208.00057».csbfgspMiddle`, `Papers.«arxiv-2208.00057».csbfgspMatrix`,
  `Papers.«arxiv-2208.00057».sbfgspHessColSeq`, and `Papers.«arxiv-2208.00057».csbfgspSeq`,
  together with symmetry preservation (`isSymm_csbfgspMiddle`, `isSymm_csbfgspMatrix`,
  `isSymm_csbfgspSeq`), empty-window base cases (`csbfgspMatrix_zero`, `det_csbfgspMiddle_zero`,
  `isUnit_csbfgspMiddle_zero`), and growing limited-memory window consistency
  (`csbfgspMatrix_lmColSeq_eq_csbfgspSeq_of_le`).
* **One-step block-bordering theory and compact S-BFGS-P theorem**:
  `Papers.«arxiv-2208.00057».csbfgspBorderEquiv`,
  `Papers.«arxiv-2208.00057».csbfgspHat_mulVec`,
  `Papers.«arxiv-2208.00057».dotProduct_csbfgspHat_mulVec`,
  `Papers.«arxiv-2208.00057».csbfgspMiddle_appendCol_submatrix`,
  `Papers.«arxiv-2208.00057».det_csbfgspMiddle_appendCol`,
  `Papers.«arxiv-2208.00057».isUnit_csbfgspMiddle_appendCol`,
  `Papers.«arxiv-2208.00057».sbfgspStep_csbfgspMatrix_eq`,
  `Papers.«arxiv-2208.00057».thrm_comp_csbfgsp`,
  `Papers.«arxiv-2208.00057».isUnit_csbfgspMiddle_seq`,
  `Papers.«arxiv-2208.00057».det_csbfgspMiddle_seq`, and
  `Papers.«arxiv-2208.00057».thrm_comp_csbfgsp_of_posDef`.
* **Constant known-Hessian block reduction**:
  `Papers.«arxiv-2208.00057».csbfgspQ_mul_eq`,
  `Papers.«arxiv-2208.00057».csbfgspFactors_mul_eq`,
  `Papers.«arxiv-2208.00057».csbfgspMiddle_mul_eq`, and
  `Papers.«arxiv-2208.00057».csbfgspMiddle_seq_of_const`.
* **Unified compact form and large-scale S-BFGS-P Woodbury inverse**:
  `Papers.«arxiv-2208.00057».compactFormHessian`,
  `Papers.«arxiv-2208.00057».isUnit_compactFormHessian_iff`,
  `Papers.«arxiv-2208.00057».inv_compactFormHessian`,
  `Papers.«arxiv-2208.00057».add_csbfgspMatrix_eq_compactFormHessian`,
  `Papers.«arxiv-2208.00057».csbfgspQHat`, `Papers.«arxiv-2208.00057».csbfgspUHat`,
  `Papers.«arxiv-2208.00057».transpose_csbfgspFactors_mul_inv_mul`,
  `Papers.«arxiv-2208.00057».isUnit_add_csbfgspMatrix_iff`,
  `Papers.«arxiv-2208.00057».inv_add_csbfgspMatrix`, and
  `Papers.«arxiv-2208.00057».inv_add_csbfgspMatrix_fromCols_qHat_uHat`.

## Source correspondence

Anchored to `main_coap.tex` (`arXiv:2208.00057v1`):
* Section 2.2, Theorem 2 (`\label{thrm:comp_csbfgsp}`, `\label{eq:comp_csbfgsp}`, lines 569–810):
  `csbfgspQ`, `csbfgspFactors`, `csbfgspMiddle`, `csbfgspMatrix`, `sbfgspHessColSeq`,
  `csbfgspSeq`, `csbfgspHat_mulVec`, `dotProduct_csbfgspHat_mulVec`, `csbfgspBorderEquiv`,
  `csbfgspMiddle_appendCol_submatrix`, `det_csbfgspMiddle_appendCol`,
  `isUnit_csbfgspMiddle_appendCol`, `sbfgspStep_csbfgspMatrix_eq`, `thrm_comp_csbfgsp`,
  `isUnit_csbfgspMiddle_seq`, and `det_csbfgspMiddle_seq`.
* Section 3.4 (`\label{subsec:large_comp}`, `\label{eq:compform}`, lines 1250–1282):
  `compactFormHessian`, `isUnit_compactFormHessian_iff`, `inv_compactFormHessian`,
  `add_csbfgspMatrix_eq_compactFormHessian`, and `sbfgspFullSeq_eq_compactFormHessian`.
* Section 3.4.2 (`\label{subsec:large_comp_p}`, lines 1299–1332):
  `csbfgspQHat`, `csbfgspUHat`, `transpose_csbfgspFactors_mul_inv_mul`,
  `isUnit_add_csbfgspMatrix_iff`, `inv_add_csbfgspMatrix`,
  `inv_add_csbfgspMatrix_fromCols_qHat_uHat`, `csbfgspQ_mul_eq`, and `csbfgspMiddle_mul_eq`.

## Formalization notes

Theorem 2 in the source implicitly uses the standard
nonvanishing-denominator conditions $s_i^T (A_i^{\mathrm{P}} + K_{i+1}) s_i \neq 0$ and
$s_i^T u_i \neq 0$ required by the S-BFGS-P recurrence and middle-matrix invertibility, together
with symmetry of $A_0^{\mathrm{P}}$ and $K_{i+1}$; these routine standing conditions are stated
explicitly in `thrm_comp_csbfgsp` and discharged automatically under positive definiteness in
`thrm_comp_csbfgsp_of_posDef`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2208_00057

/-! ### General Window Compact S-BFGS-P Representation -/

section CompactPlusRepresentation

variable {ι : Type*} [Fintype ι]

/-- Auxiliary S-BFGS-P factor matrix $Q = V + A_0 S$ combining the known-Hessian action columns $V$
with the initial unknown-Hessian action $A_0 S$. -/
def csbfgspQ {m : ℕ} (A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ) : Matrix ι (Fin m) ℝ :=
  V + A₀ * S

/-- Definitional unfolding of `csbfgspQ`. -/
theorem csbfgspQ_def {m : ℕ} (A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ) :
    csbfgspQ A₀ S V = V + A₀ * S := rfl

/-- Entrywise evaluation of `csbfgspQ`. -/
@[simp, grind =]
theorem csbfgspQ_apply {m : ℕ} (A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ)
    (i : ι) (j : Fin m) :
    csbfgspQ A₀ S V i j = V i j + (A₀ * S) i j := rfl

/-- Over an empty window `m = 0`, `csbfgspQ A₀ S V` is the zero `ι × Fin 0` matrix. -/
theorem csbfgspQ_zero (A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin 0) ℝ) :
    csbfgspQ A₀ S V = 0 := by
  ext _ j
  exact Fin.elim0 j

/-- Outer `ι × (Fin m ⊕ Fin m)` factor matrix $\Xi = [\, Q \;\; U \,]$ of the compact S-BFGS-P
representation, where $Q = V + A_0 S$. -/
def csbfgspFactors {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    Matrix ι (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromCols (csbfgspQ A₀ S V) U

/-- Definitional unfolding of `csbfgspFactors`. -/
theorem csbfgspFactors_def {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    csbfgspFactors A₀ S U V = Matrix.fromCols (csbfgspQ A₀ S V) U := rfl

/-- Transposing `csbfgspFactors A₀ S U V` yields the two-block row matrix
`Matrix.fromRows (csbfgspQ A₀ S V)ᵀ Uᵀ`. -/
theorem transpose_csbfgspFactors {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    (csbfgspFactors A₀ S U V)ᵀ = Matrix.fromRows (csbfgspQ A₀ S V)ᵀ Uᵀ :=
  Matrix.transpose_fromCols (csbfgspQ A₀ S V) U

/-- Action of `(csbfgspFactors A₀ S U V)ᵀ` on a vector `s : ι → ℝ`, stacking `(csbfgspQ A₀ S V)ᵀ s`
above `Uᵀ s`. -/
theorem transpose_csbfgspFactors_mulVec {m : ℕ} (A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) (s : ι → ℝ) :
    (csbfgspFactors A₀ S U V)ᵀ *ᵥ s = Sum.elim ((csbfgspQ A₀ S V)ᵀ *ᵥ s) (Uᵀ *ᵥ s) := by
  rw [transpose_csbfgspFactors, Matrix.fromRows_mulVec]

/-- Over an empty window `m = 0`, `csbfgspFactors A₀ S U V` is zero. -/
theorem csbfgspFactors_zero (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin 0) ℝ) :
    csbfgspFactors A₀ S U V = 0 := by
  ext _ (j | j) <;> exact Fin.elim0 j

/-- Symmetric `(Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)` middle matrix
$$M = \begin{bmatrix} D^V + L^V + (L^V)^T + S^T A_0 S & L^U \\ (L^U)^T & -D^U \end{bmatrix}$$
of the compact S-BFGS-P representation, where $G^V = S^T V$ and $G^U = S^T U$. -/
def csbfgspMiddle {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let GV := Sᵀ * V
  let GU := Sᵀ * U
  Matrix.fromBlocks
    (diagPart GV + strictLowerPart GV + (strictLowerPart GV)ᵀ + Sᵀ * A₀ * S)
    (strictLowerPart GU)
    (strictLowerPart GU)ᵀ
    (-diagPart GU)

/-- Definitional unfolding of `csbfgspMiddle`. -/
theorem csbfgspMiddle_def {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    csbfgspMiddle A₀ S U V =
      let GV := Sᵀ * V
      let GU := Sᵀ * U
      Matrix.fromBlocks
        (diagPart GV + strictLowerPart GV + (strictLowerPart GV)ᵀ + Sᵀ * A₀ * S)
        (strictLowerPart GU)
        (strictLowerPart GU)ᵀ
        (-diagPart GU) := rfl

/-- When `A₀` is symmetric, the compact S-BFGS-P middle matrix `csbfgspMiddle A₀ S U V` is
symmetric for arbitrary window matrices `S, U, V`. -/
theorem isSymm_csbfgspMiddle {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (S U V : Matrix ι (Fin m) ℝ) :
    (csbfgspMiddle A₀ S U V).IsSymm := by
  have hSAS : (Sᵀ * A₀ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA₀.eq, Matrix.mul_assoc]
  have h11 :
      (diagPart (Sᵀ * V) + strictLowerPart (Sᵀ * V) + (strictLowerPart (Sᵀ * V))ᵀ +
        Sᵀ * A₀ * S).IsSymm :=
    (isSymm_diagPart_add_strictLowerPart_add_transpose (Sᵀ * V)).add hSAS
  have h22 : (-diagPart (Sᵀ * U)).IsSymm := (isSymm_diagPart (Sᵀ * U)).neg
  rw [Matrix.IsSymm, csbfgspMiddle_def, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    h11.eq, h22.eq]

/-- Over an empty window `m = 0`, `csbfgspMiddle A₀ S U V` is the unique `(Fin 0 ⊕ Fin 0)` square
matrix (equal to `1`). -/
theorem csbfgspMiddle_zero (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin 0) ℝ) :
    csbfgspMiddle A₀ S U V = 1 := by
  ext (i | i) _ <;> exact Fin.elim0 i

/-- Over an empty window `m = 0`, `csbfgspMiddle A₀ S U V` has determinant `1`. -/
theorem det_csbfgspMiddle_zero (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin 0) ℝ) :
    (csbfgspMiddle A₀ S U V).det = 1 := by
  rw [csbfgspMiddle_zero, Matrix.det_one]

/-- Over an empty window `m = 0`, `csbfgspMiddle A₀ S U V` is a unit. -/
theorem isUnit_csbfgspMiddle_zero (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin 0) ℝ) :
    IsUnit (csbfgspMiddle A₀ S U V) := by
  rw [csbfgspMiddle_zero]
  exact isUnit_one

/-- Compact S-BFGS-P unknown-Hessian approximation
$$A^{\mathrm{P}} = A_0 - [\, Q \;\; U \,] M^{-1} \begin{bmatrix} Q^T \\ U^T \end{bmatrix}$$
for an arbitrary window size `m` and column matrices `S, U, V : Matrix ι (Fin m) ℝ`. -/
noncomputable def csbfgspMatrix {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    Matrix ι ι ℝ :=
  let Q := csbfgspQ A₀ S V
  A₀ - Matrix.fromCols Q U * (csbfgspMiddle A₀ S U V)⁻¹ * Matrix.fromRows Qᵀ Uᵀ

/-- Definitional unfolding of `csbfgspMatrix`. -/
theorem csbfgspMatrix_def {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    csbfgspMatrix A₀ S U V =
      let Q := csbfgspQ A₀ S V
      A₀ - Matrix.fromCols Q U * (csbfgspMiddle A₀ S U V)⁻¹ * Matrix.fromRows Qᵀ Uᵀ := rfl

/-- Expresses `csbfgspMatrix` directly in terms of `csbfgspFactors` and its transpose:
`csbfgspMatrix A₀ S U V = A₀ - Ξ * M⁻¹ * Ξᵀ`. -/
theorem csbfgspMatrix_eq_sub_factors {m : ℕ} (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ) :
    csbfgspMatrix A₀ S U V =
      A₀ - csbfgspFactors A₀ S U V * (csbfgspMiddle A₀ S U V)⁻¹ * (csbfgspFactors A₀ S U V)ᵀ := by
  rw [csbfgspMatrix_def, csbfgspFactors_def, Matrix.transpose_fromCols]

/-- When `A₀` is symmetric, `csbfgspMatrix A₀ S U V` is symmetric for any window matrices
`S, U, V`. -/
theorem isSymm_csbfgspMatrix {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (S U V : Matrix ι (Fin m) ℝ) :
    (csbfgspMatrix A₀ S U V).IsSymm := by
  rw [csbfgspMatrix_eq_sub_factors]
  refine hA₀.sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_csbfgspMiddle hA₀ S U V).eq, Matrix.mul_assoc]

/-- Over an empty window `m = 0`, `csbfgspMatrix A₀ S U V` reduces identically to `A₀`. -/
@[simp, grind =]
theorem csbfgspMatrix_zero (A₀ : Matrix ι ι ℝ) (S U V : Matrix ι (Fin 0) ℝ) :
    csbfgspMatrix A₀ S U V = A₀ := by
  rw [csbfgspMatrix_eq_sub_factors, csbfgspFactors_zero, Matrix.zero_mul, Matrix.zero_mul,
    sub_zero]

/-- Known-Hessian action vector sequence $v_i = K_{i+1} s_i$ paired with step sequence $s_i$ in
S-BFGS-P. -/
def sbfgspHessColSeq (K : ℕ → Matrix ι ι ℝ) (s : ℕ → ι → ℝ) (i : ℕ) : ι → ℝ :=
  sbfgsHessVec (K (i + 1)) (s i)

/-- Definitional unfolding of `sbfgspHessColSeq`. -/
theorem sbfgspHessColSeq_def (K : ℕ → Matrix ι ι ℝ) (s : ℕ → ι → ℝ) (i : ℕ) :
    sbfgspHessColSeq K s i = sbfgsHessVec (K (i + 1)) (s i) := rfl

/-- Componentwise evaluation of `sbfgspHessColSeq`. -/
@[simp, grind =]
theorem sbfgspHessColSeq_apply (K : ℕ → Matrix ι ι ℝ) (s : ℕ → ι → ℝ) (i : ℕ) (a : ι) :
    sbfgspHessColSeq K s i a = (K (i + 1) *ᵥ s i) a := by
  rw [sbfgspHessColSeq_def, sbfgsHessVec_apply]

/-- Vector identity `sbfgspHessColSeq K s i = K (i + 1) *ᵥ s i`. -/
theorem sbfgspHessColSeq_eq_mulVec (K : ℕ → Matrix ι ι ℝ) (s : ℕ → ι → ℝ) (i : ℕ) :
    sbfgspHessColSeq K s i = K (i + 1) *ᵥ s i :=
  sbfgsHessVec_def (K (i + 1)) (s i)

/-- Full-history compact S-BFGS-P sequence at iteration `k`, formed from the first `k` columns of
`s`, `u`, and `v_i = K_{i+1} s_i`. -/
noncomputable def csbfgspSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) : Matrix ι ι ℝ :=
  csbfgspMatrix A₀ (colMatrix s k) (colMatrix u k) (colMatrix (sbfgspHessColSeq K s) k)

/-- Definitional unfolding of `csbfgspSeq`. -/
theorem csbfgspSeq_def (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    csbfgspSeq A₀ K s u k =
      csbfgspMatrix A₀ (colMatrix s k) (colMatrix u k) (colMatrix (sbfgspHessColSeq K s) k) := rfl

/-- At `k = 0`, `csbfgspSeq A₀ K s u 0` equals `A₀`. -/
@[simp, grind =]
theorem csbfgspSeq_zero (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    csbfgspSeq A₀ K s u 0 = A₀ :=
  csbfgspMatrix_zero A₀ _ _ _

/-- Symmetry of every compact S-BFGS-P iterate `csbfgspSeq A₀ K s u k` when `A₀` is symmetric. -/
theorem isSymm_csbfgspSeq {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    (csbfgspSeq A₀ K s u k).IsSymm :=
  isSymm_csbfgspMatrix hA₀ _ _ _

private theorem inv_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  by_cases hM : IsUnit M
  · have hmul : (M.submatrix e e) * (M⁻¹.submatrix e e) = 1 := by
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)]
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    exact Matrix.inv_eq_right_inv hmul
  · have hMe : ¬ IsUnit (M.submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self, ← Matrix.isUnit_iff_isUnit_det]
      exact hM
    have hM' : ¬ IsUnit M.det := by
      rwa [← Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hMe, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    rfl

private theorem csbfgspMatrix_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A₀ : Matrix ι ι ℝ)
    (S : Matrix ι (Fin m₂) ℝ) (U : Matrix ι (Fin m₂) ℝ) (V : Matrix ι (Fin m₂) ℝ) :
    csbfgspMatrix A₀ (S.submatrix id (Fin.cast hm)) (U.submatrix id (Fin.cast hm))
        (V.submatrix id (Fin.cast hm)) =
      csbfgspMatrix A₀ S U V := by
  subst hm
  rfl

/-- Whenever `k ≤ m`, evaluating `csbfgspMatrix` on the limited-memory window matrices
`lmColSeq m s k`, `lmColSeq m u k`, and `lmColSeq m (sbfgspHessColSeq K s) k` coincides with the
full-history compact approximation `csbfgspSeq A₀ K s u k`. -/
theorem csbfgspMatrix_lmColSeq_eq_csbfgspSeq_of_le {m k : ℕ} (hk : k ≤ m)
    (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    csbfgspMatrix A₀ (lmColSeq m s k) (lmColSeq m u k)
        (lmColSeq m (sbfgspHessColSeq K s) k) =
      csbfgspSeq A₀ K s u k := by
  rw [lmColSeq_eq_colMatrix_of_le hk s, lmColSeq_eq_colMatrix_of_le hk u,
    lmColSeq_eq_colMatrix_of_le hk (sbfgspHessColSeq K s), csbfgspSeq_def]
  exact csbfgspMatrix_cast (Nat.min_eq_left hk) A₀ _ _ _

end CompactPlusRepresentation

/-! ### One-Step Block-Bordering Induction and Compact S-BFGS-P Theorem -/

section BlockBorderingAndTheorem2

variable {ι : Type*} [Fintype ι]

/-- Matrix-vector action of the shifted compact Hessian `csbfgspMatrix A₀ S U V + KNext` on `s`:
`(A + KNext) s = (KNext s + A₀ s) - Ξ (M⁻¹ (Ξᵀ s))`. -/
theorem csbfgspHat_mulVec {m : ℕ} (A₀ KNext : Matrix ι ι ℝ) (S U V : Matrix ι (Fin m) ℝ)
    (s : ι → ℝ) :
    (csbfgspMatrix A₀ S U V + KNext) *ᵥ s =
      (KNext *ᵥ s + A₀ *ᵥ s) -
        csbfgspFactors A₀ S U V *ᵥ
          ((csbfgspMiddle A₀ S U V)⁻¹ *ᵥ ((csbfgspFactors A₀ S U V)ᵀ *ᵥ s)) := by
  rw [csbfgspMatrix_eq_sub_factors, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  abel

/-- Quadratic form `s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s)` equals the scalar Schur
complement `s ⬝ᵥ (KNext *ᵥ s + A₀ *ᵥ s) - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ)` where `ξ = Ξᵀ *ᵥ s`. -/
theorem dotProduct_csbfgspHat_mulVec {m : ℕ} (A₀ KNext : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) (s : ι → ℝ) :
    s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s) =
      s ⬝ᵥ (KNext *ᵥ s + A₀ *ᵥ s) -
        ((csbfgspFactors A₀ S U V)ᵀ *ᵥ s) ⬝ᵥ
          ((csbfgspMiddle A₀ S U V)⁻¹ *ᵥ ((csbfgspFactors A₀ S U V)ᵀ *ᵥ s)) := by
  rw [csbfgspHat_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Column-appending identity for `csbfgspQ`: appending `s` to `S` and `v` to `V` appends
`v + A₀ *ᵥ s` to `csbfgspQ A₀ S V`. -/
theorem csbfgspQ_appendCol {m : ℕ} (A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ)
    (s v : ι → ℝ) :
    csbfgspQ A₀ (appendCol S s) (appendCol V v) = appendCol (csbfgspQ A₀ S V) (v + A₀ *ᵥ s) := by
  rw [csbfgspQ_def, mul_appendCol, add_appendCol, ← csbfgspQ_def]

/-- Block-bordered decomposition of `csbfgspMiddle` when appending `(s, u, v)` to `(S, U, V)` under
symmetry of `A₀`. -/
theorem csbfgspMiddle_appendCol {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (S U V : Matrix ι (Fin m) ℝ) (s u v : ι → ℝ) :
    let Q := csbfgspQ A₀ S V
    let q := v + A₀ *ᵥ s
    let GV := Sᵀ * V
    let GU := Sᵀ * U
    csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v) =
      Matrix.fromBlocks
        (borderMatrix (diagPart GV + strictLowerPart GV + (strictLowerPart GV)ᵀ + Sᵀ * A₀ * S)
          (Qᵀ *ᵥ s) (Qᵀ *ᵥ s) (s ⬝ᵥ q))
        (borderMatrix (strictLowerPart GU) 0 (Uᵀ *ᵥ s) 0)
        (borderMatrix (strictLowerPart GU)ᵀ (Uᵀ *ᵥ s) 0 0)
        (borderMatrix (-diagPart GU) 0 0 (-(s ⬝ᵥ u))) := by
  intro Q q GV GU
  have hQts : Vᵀ *ᵥ s + Sᵀ *ᵥ (A₀ *ᵥ s) = Qᵀ *ᵥ s := by
    dsimp only [Q]
    rw [csbfgspQ_def, Matrix.transpose_add, Matrix.transpose_mul, hA₀.eq, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
  have hsq : s ⬝ᵥ v + s ⬝ᵥ (A₀ *ᵥ s) = s ⬝ᵥ q := (dotProduct_add s v (A₀ *ᵥ s)).symm
  rw [csbfgspMiddle_def]
  dsimp only
  congr 1
  · rw [symmPart_transpose_appendCol_mul_appendCol, transpose_appendCol_mul_mat_mul_appendCol,
      hA₀.eq, add_borderMatrix, hQts, hsq]
  · exact strictLowerPart_transpose_appendCol_mul_appendCol S U s u
  · rw [strictLowerPart_transpose_appendCol_mul_appendCol, transpose_borderMatrix]
  · rw [diagPart_transpose_appendCol_mul_appendCol, neg_borderMatrix, neg_zero]

/-- Canonical permutation equivalence `(Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit) ≃ Fin (m + 1) ⊕ Fin (m + 1)`
grouping the existing `2m` compact indices `Fin m ⊕ Fin m` ahead of the two newly appended indices
`(Fin.last m` in the `Q`-block and `Fin.last m` in the `U`-block`)`. -/
def csbfgspBorderEquiv (m : ℕ) : (Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit) ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i.castSucc
    | Sum.inl (Sum.inr j) => Sum.inr j.castSucc
    | Sum.inr (Sum.inl _) => Sum.inl (Fin.last m)
    | Sum.inr (Sum.inr _) => Sum.inr (Fin.last m)
  invFun
    | Sum.inl i => Fin.lastCases (Sum.inr (Sum.inl ())) (fun i' ↦ Sum.inl (Sum.inl i')) i
    | Sum.inr j => Fin.lastCases (Sum.inr (Sum.inr ())) (fun j' ↦ Sum.inl (Sum.inr j')) j
  left_inv x := by rcases x with ((i | j) | (⟨⟩ | ⟨⟩)) <;> simp
  right_inv y := by
    rcases y with (i | j)
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp

/-- Definitional unfolding of `csbfgspBorderEquiv` on left-left indices `i : Fin m`. -/
@[simp, grind =]
theorem csbfgspBorderEquiv_inl_inl (m : ℕ) (i : Fin m) :
    csbfgspBorderEquiv m (Sum.inl (Sum.inl i)) = Sum.inl i.castSucc := rfl

/-- Evaluation of `csbfgspBorderEquiv` on left-right indices `j : Fin m`. -/
@[simp, grind =]
theorem csbfgspBorderEquiv_inl_inr (m : ℕ) (j : Fin m) :
    csbfgspBorderEquiv m (Sum.inl (Sum.inr j)) = Sum.inr j.castSucc := rfl

/-- Evaluation of `csbfgspBorderEquiv` on the newly appended `Q`-column index `Sum.inr (Sum.inl u)`.
-/
@[simp, grind =]
theorem csbfgspBorderEquiv_inr_inl (m : ℕ) (u : Unit) :
    csbfgspBorderEquiv m (Sum.inr (Sum.inl u)) = Sum.inl (Fin.last m) := rfl

/-- Evaluation of `csbfgspBorderEquiv` on the newly appended `U`-column index `Sum.inr (Sum.inr u)`.
-/
@[simp, grind =]
theorem csbfgspBorderEquiv_inr_inr (m : ℕ) (u : Unit) :
    csbfgspBorderEquiv m (Sum.inr (Sum.inr u)) = Sum.inr (Fin.last m) := rfl

/-- Reindexing `csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)` along
`csbfgspBorderEquiv m` places the two new columns `[q, u]` to the right of `csbfgspFactors A₀ S U V`
as `[Ξ, [q, u]]`. -/
theorem csbfgspFactors_appendCol_submatrix (m : ℕ) (A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) (s u v : ι → ℝ) :
    (csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
        id (csbfgspBorderEquiv m) =
      Matrix.fromCols (csbfgspFactors A₀ S U V)
        (Matrix.fromCols (Matrix.replicateCol Unit (v + A₀ *ᵥ s))
          (Matrix.replicateCol Unit u)) := by
  rw [csbfgspFactors_def, csbfgspQ_appendCol]
  ext i (x | x) <;> cases x <;> simp [csbfgspFactors_def]

/-- Symmetric row-and-column reindexing of
`csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)` along `csbfgspBorderEquiv m`
exhibits it as the block-diagonal extension of `[M, ξ ; ξᵀ, s ⬝ᵥ q]` with `-(s ⬝ᵥ u)`. -/
theorem csbfgspMiddle_appendCol_submatrix {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (S U V : Matrix ι (Fin m) ℝ) (s u v : ι → ℝ) :
    let ξ := (csbfgspFactors A₀ S U V)ᵀ *ᵥ s
    let q := v + A₀ *ᵥ s
    (csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
        (csbfgspBorderEquiv m) (csbfgspBorderEquiv m) =
      Matrix.fromBlocks
        (csbfgspMiddle A₀ S U V)
        (Matrix.fromCols (Matrix.replicateCol Unit ξ) 0)
        (Matrix.fromRows (Matrix.replicateRow Unit ξ) 0)
        (Matrix.fromBlocks
          (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q) 0
          0 (Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ u))) := by
  intro ξ q
  have hξ : ξ = Sum.elim ((csbfgspQ A₀ S V)ᵀ *ᵥ s) (Uᵀ *ᵥ s) :=
    transpose_csbfgspFactors_mulVec A₀ S U V s
  rw [csbfgspMiddle_appendCol hA₀ S U V s u v, hξ]
  ext (i | i) (j | j) <;> cases i <;> cases j <;> simp [csbfgspMiddle_def, q]

private def csbfgspAugEquiv (m : ℕ) :
    ((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Unit ≃ Fin (m + 1) ⊕ Fin (m + 1) :=
  (Equiv.sumAssoc (Fin m ⊕ Fin m) Unit Unit).trans (csbfgspBorderEquiv m)

private theorem csbfgspMiddle_appendCol_submatrix_aug {m : ℕ} {A₀ : Matrix ι ι ℝ}
    (hA₀ : A₀.IsSymm) (S U V : Matrix ι (Fin m) ℝ) (s u v : ι → ℝ) :
    let ξ := (csbfgspFactors A₀ S U V)ᵀ *ᵥ s
    let q := v + A₀ *ᵥ s
    (csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
        (csbfgspAugEquiv m) (csbfgspAugEquiv m) =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (csbfgspMiddle A₀ S U V)
          (Matrix.replicateCol Unit ξ)
          (Matrix.replicateRow Unit ξ)
          (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q))
        0
        0
        (Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ u)) := by
  intro ξ q
  have hbase := csbfgspMiddle_appendCol_submatrix hA₀ S U V s u v
  dsimp only at hbase
  have hcomp :
      (csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
          (csbfgspAugEquiv m) (csbfgspAugEquiv m) =
        ((csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
          (csbfgspBorderEquiv m) (csbfgspBorderEquiv m)).submatrix
            (Equiv.sumAssoc (Fin m ⊕ Fin m) Unit Unit)
            (Equiv.sumAssoc (Fin m ⊕ Fin m) Unit Unit) := rfl
  rw [hcomp, hbase]
  ext ((x | u₁) | u₂) ((y | v₁) | v₂) <;> rfl

private theorem csbfgspFactors_appendCol_submatrix_aug {m : ℕ} (A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) (s u v : ι → ℝ) :
    (csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
        id (csbfgspAugEquiv m) =
      Matrix.fromCols
        (Matrix.fromCols (csbfgspFactors A₀ S U V) (Matrix.replicateCol Unit (v + A₀ *ᵥ s)))
        (Matrix.replicateCol Unit u) := by
  have hbase := csbfgspFactors_appendCol_submatrix m A₀ S U V s u v
  have hcomp :
      (csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
          id (csbfgspAugEquiv m) =
        ((csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)).submatrix
          id (csbfgspBorderEquiv m)).submatrix
            id (Equiv.sumAssoc (Fin m ⊕ Fin m) Unit Unit) := rfl
  rw [hcomp, hbase]
  ext i ((x | u₁) | u₂) <;> rfl

private theorem replicateRow_mul_inv_mul_replicateCol {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (ξ : α → ℝ) :
    Matrix.replicateRow Unit ξ * M⁻¹ * Matrix.replicateCol Unit ξ =
      Matrix.diagonal fun _ : Unit ↦ ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol_apply,
    Matrix.diagonal_apply_eq]

/-- Exact determinant bordering formula for `csbfgspMiddle`: when `A₀` is symmetric and
`csbfgspMiddle A₀ S U V` is invertible, appending `(s, u, KNext *ᵥ s)` multiplies the determinant
by `(s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s)) * (-(s ⬝ᵥ u))`. -/
theorem det_csbfgspMiddle_appendCol {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (KNext : Matrix ι ι ℝ) {S U V : Matrix ι (Fin m) ℝ}
    (hM : IsUnit (csbfgspMiddle A₀ S U V)) (s u : ι → ℝ) :
    (csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V (KNext *ᵥ s))).det =
      (csbfgspMiddle A₀ S U V).det *
        (s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s)) * (-(s ⬝ᵥ u)) := by
  obtain ⟨_⟩ := hM.nonempty_invertible
  rw [← Matrix.det_submatrix_equiv_self (csbfgspAugEquiv m),
    csbfgspMiddle_appendCol_submatrix_aug hA₀ S U V s u (KNext *ᵥ s),
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    replicateRow_mul_inv_mul_replicateCol,
    Matrix.det_unique (Matrix.diagonal (fun _ : Unit ↦ s ⬝ᵥ (KNext *ᵥ s + A₀ *ᵥ s)) - _),
    Matrix.det_unique (Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ u))]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
  rw [dotProduct_csbfgspHat_mulVec]

/-- One-step middle-matrix nonsingularity: if `A₀` is symmetric, `csbfgspMiddle A₀ S U V` is a
unit, `s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s) ≠ 0`, and `s ⬝ᵥ u ≠ 0`, then the bordered
middle matrix `csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V (KNext *ᵥ s))` is a
unit. -/
theorem isUnit_csbfgspMiddle_appendCol {m : ℕ} {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.IsSymm)
    (KNext : Matrix ι ι ℝ) {S U V : Matrix ι (Fin m) ℝ}
    (hM : IsUnit (csbfgspMiddle A₀ S U V)) {s u : ι → ℝ}
    (hs : s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s) ≠ 0) (hsu : s ⬝ᵥ u ≠ 0) :
    IsUnit (csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V (KNext *ᵥ s))) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_csbfgspMiddle_appendCol hA₀ KNext hM s u]
  have hMdet : (csbfgspMiddle A₀ S U V).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  exact mul_ne_zero (mul_ne_zero hMdet hs) (neg_ne_zero.mpr hsu)

private theorem inv_augmented_block {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) (ξ : α → ℝ) {α₀ : ℝ}
    (hd : α₀ - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) ≠ 0) :
    let B := Matrix.replicateCol Unit ξ
    let C := Matrix.replicateRow Unit ξ
    let D := Matrix.diagonal fun _ : Unit ↦ α₀
    let Sinv := Matrix.diagonal fun _ : Unit ↦ (α₀ - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ))⁻¹
    let I₁ : Matrix Unit Unit ℝ := 1
    (Matrix.fromBlocks M B C D)⁻¹ =
      Matrix.fromBlocks M⁻¹ 0 0 0 +
        Matrix.fromRows (-(M⁻¹ * B)) I₁ * Sinv * Matrix.fromCols (-(C * M⁻¹)) I₁ := by
  intro B C D Sinv I₁
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hDS : (D - C * M⁻¹ * B) * Sinv = I₁ := by
    dsimp only [D, C, B, Sinv, I₁]
    rw [replicateRow_mul_inv_mul_replicateCol]
    ext ⟨⟩ ⟨⟩
    simp [mul_inv_cancel₀ hd]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_add]
  have h1 : Matrix.fromBlocks M B C D * Matrix.fromBlocks M⁻¹ 0 0 0 =
      Matrix.fromBlocks 1 0 (C * M⁻¹) 0 := by
    simp [Matrix.fromBlocks_multiply, hMM]
  set L := Matrix.fromRows (-(M⁻¹ * B)) I₁
  set R := Matrix.fromCols (-(C * M⁻¹)) I₁
  have h2 : Matrix.fromBlocks M B C D * (L * Sinv * R) = Matrix.fromBlocks 0 0 (-(C * M⁻¹)) I₁ := by
    have hassoc :
        Matrix.fromBlocks M B C D * (L * Sinv * R) =
          ((Matrix.fromBlocks M B C D * L) * Sinv) * R := by
      rw [← Matrix.mul_assoc _ (L * Sinv) R, ← Matrix.mul_assoc _ L Sinv]
    have hXL : Matrix.fromBlocks M B C D * L = Matrix.fromRows 0 (D - C * M⁻¹ * B) := by
      dsimp only [L]
      rw [Matrix.fromBlocks_mul_fromRows]
      have htop : M * (-(M⁻¹ * B)) + B * I₁ = 0 := by
        dsimp only [I₁]
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, hMM, Matrix.one_mul, Matrix.mul_one,
          neg_add_cancel]
      have hbot : C * (-(M⁻¹ * B)) + D * I₁ = D - C * M⁻¹ * B := by
        dsimp only [I₁]
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_one, sub_eq_add_neg, add_comm]
      rw [htop, hbot]
    rw [hassoc, hXL, Matrix.fromRows_mul, Matrix.zero_mul, hDS]
    dsimp only [R]
    rw [Matrix.fromRows_mul_fromCols]
    simp [I₁]
  rw [h1, h2, Matrix.fromBlocks_add]
  simp [I₁, Matrix.fromBlocks_one]

/-- **General one-step compact S-BFGS-P update identity**: applying one `sbfgspStep` to
`csbfgspMatrix A₀ S U V` with symmetric `A₀` and `KNext` produces the column-appended compact
matrix `csbfgspMatrix A₀ (appendCol S s) (appendCol U u) (appendCol V (KNext *ᵥ s))` whenever the
prior middle matrix is nonsingular and both curvature denominators are nonzero. -/
theorem sbfgspStep_csbfgspMatrix_eq {m : ℕ} {A₀ KNext : Matrix ι ι ℝ}
    (hA₀ : A₀.IsSymm) (hKNext : KNext.IsSymm) {S U V : Matrix ι (Fin m) ℝ}
    (hM : IsUnit (csbfgspMiddle A₀ S U V)) {s u : ι → ℝ}
    (hs : s ⬝ᵥ ((csbfgspMatrix A₀ S U V + KNext) *ᵥ s) ≠ 0) (hsu : s ⬝ᵥ u ≠ 0) :
    sbfgspStep (csbfgspMatrix A₀ S U V) KNext s u =
      csbfgspMatrix A₀ (appendCol S s) (appendCol U u) (appendCol V (KNext *ᵥ s)) := by
  set M := csbfgspMiddle A₀ S U V
  set Ξ := csbfgspFactors A₀ S U V
  set A := csbfgspMatrix A₀ S U V
  set BHat := A + KNext
  set v := KNext *ᵥ s
  set q := v + A₀ *ᵥ s
  set ξ := Ξᵀ *ᵥ s
  set d := s ⬝ᵥ (BHat *ᵥ s)
  have hd_eq : d = s ⬝ᵥ q - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) := dotProduct_csbfgspHat_mulVec A₀ KNext S U V s
  have hd' : s ⬝ᵥ q - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) ≠ 0 := hd_eq ▸ hs
  have hBHatSymm : BHat.IsSymm := (isSymm_csbfgspMatrix hA₀ S U V).add hKNext
  have hMinvSymm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_csbfgspMiddle hA₀ S U V).eq]
  set e := csbfgspAugEquiv m
  set M' := csbfgspMiddle A₀ (appendCol S s) (appendCol U u) (appendCol V v)
  set Ξ' := csbfgspFactors A₀ (appendCol S s) (appendCol U u) (appendCol V v)
  set B := Matrix.replicateCol Unit ξ
  set C := Matrix.replicateRow Unit ξ
  set D := Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q
  set M_aug := Matrix.fromBlocks M B C D
  set D_u := Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ u)
  set Φ₁ := Matrix.fromCols Ξ (Matrix.replicateCol Unit q)
  set Φ := Matrix.fromCols Φ₁ (Matrix.replicateCol Unit u)
  have hM'_sub : M'.submatrix e e = Matrix.fromBlocks M_aug 0 0 D_u :=
    csbfgspMiddle_appendCol_submatrix_aug hA₀ S U V s u v
  have hΞ'_sub : Ξ'.submatrix id e = Φ :=
    csbfgspFactors_appendCol_submatrix_aug A₀ S U V s u v
  have hM'_eq : M' = (Matrix.fromBlocks M_aug 0 0 D_u).submatrix e.symm e.symm := by
    rw [← hM'_sub, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hΞ'_eq : Ξ' = Φ.submatrix id e.symm := by
    rw [← hΞ'_sub, Matrix.submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  have hquad_cancel : Ξ' * M'⁻¹ * Ξ'ᵀ = Φ * (Matrix.fromBlocks M_aug 0 0 D_u)⁻¹ * Φᵀ := by
    rw [hΞ'_eq, hM'_eq, inv_submatrix_equiv e.symm, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hM_aug_unit : IsUnit M_aug := by
    obtain ⟨_⟩ := hM.nonempty_invertible
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, replicateRow_mul_inv_mul_replicateCol,
      Matrix.det_unique (D - _)]
    simp only [D, Matrix.sub_apply, Matrix.diagonal_apply_eq]
    have hMdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    exact mul_ne_zero hMdet hd'
  have hDu_unit : IsUnit D_u := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_unique]
    simpa [D_u] using neg_ne_zero.mpr hsu
  have hblk_inv :
      (Matrix.fromBlocks M_aug 0 0 D_u)⁻¹ = Matrix.fromBlocks M_aug⁻¹ 0 0 D_u⁻¹ := by
    rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff M_aug 0 D_u
      (iff_of_true hM_aug_unit hDu_unit)]
    simp
  have hΦ_expand :
      Φ * (Matrix.fromBlocks M_aug 0 0 D_u)⁻¹ * Φᵀ =
        Φ₁ * M_aug⁻¹ * Φ₁ᵀ +
          Matrix.replicateCol Unit u * D_u⁻¹ * (Matrix.replicateCol Unit u)ᵀ := by
    rw [hblk_inv]
    dsimp only [Φ]
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp
  have hp_col :
      Matrix.replicateCol Unit q - Ξ * (M⁻¹ * B) = Matrix.replicateCol Unit (BHat *ᵥ s) := by
    ext i ⟨⟩
    have hvec := congr_fun (csbfgspHat_mulVec A₀ KNext S U V s) i
    simp only [B, Matrix.sub_apply, Matrix.replicateCol_apply, ← Matrix.replicateCol_mulVec,
      Pi.sub_apply] at hvec ⊢
    exact hvec.symm
  have hp_row :
      (Matrix.replicateCol Unit q)ᵀ - C * M⁻¹ * Ξᵀ = Matrix.replicateRow Unit (s ᵥ* BHat) := by
    have htr : (Matrix.replicateCol Unit q - Ξ * (M⁻¹ * B))ᵀ =
        (Matrix.replicateCol Unit (BHat *ᵥ s))ᵀ := congr_arg Matrix.transpose hp_col
    have hMB : (Ξ * (M⁻¹ * B))ᵀ = C * M⁻¹ * Ξᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hMinvSymm]
      rfl
    have hsB : s ᵥ* BHat = BHat *ᵥ s := by
      rw [← Matrix.mulVec_transpose, hBHatSymm.eq]
    rw [Matrix.transpose_sub, hMB] at htr
    rw [htr, hsB, Matrix.transpose_replicateCol]
  set Sinv := Matrix.diagonal fun _ : Unit ↦ (s ⬝ᵥ q - ξ ⬝ᵥ (M⁻¹ *ᵥ ξ))⁻¹
  have hΦ₁_expand :
      Φ₁ * M_aug⁻¹ * Φ₁ᵀ =
        Ξ * M⁻¹ * Ξᵀ + (1 / d) • Matrix.vecMulVec (BHat *ᵥ s) (s ᵥ* BHat) := by
    rw [inv_augmented_block hM ξ hd', Matrix.mul_add, Matrix.add_mul]
    have hlead : Φ₁ * Matrix.fromBlocks M⁻¹ 0 0 0 * Φ₁ᵀ = Ξ * M⁻¹ * Ξᵀ := by
      dsimp only [Φ₁]
      rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
      simp
    have hleft :
        Φ₁ * Matrix.fromRows (-(M⁻¹ * B)) (1 : Matrix Unit Unit ℝ) =
          Matrix.replicateCol Unit (BHat *ᵥ s) := by
      dsimp only [Φ₁]
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one, add_comm,
        ← sub_eq_add_neg, hp_col]
    have hright :
        Matrix.fromCols (-(C * M⁻¹)) (1 : Matrix Unit Unit ℝ) * Φ₁ᵀ =
          Matrix.replicateRow Unit (s ᵥ* BHat) := by
      dsimp only [Φ₁]
      rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.one_mul,
        add_comm, ← sub_eq_add_neg, hp_row]
    have hrank1 :
        Φ₁ * (Matrix.fromRows (-(M⁻¹ * B)) (1 : Matrix Unit Unit ℝ) * Sinv *
            Matrix.fromCols (-(C * M⁻¹)) (1 : Matrix Unit Unit ℝ)) * Φ₁ᵀ =
          (1 / d) • Matrix.vecMulVec (BHat *ᵥ s) (s ᵥ* BHat) := by
      have hassoc :
          Φ₁ * (Matrix.fromRows (-(M⁻¹ * B)) (1 : Matrix Unit Unit ℝ) * Sinv *
              Matrix.fromCols (-(C * M⁻¹)) (1 : Matrix Unit Unit ℝ)) * Φ₁ᵀ =
            (Φ₁ * Matrix.fromRows (-(M⁻¹ * B)) (1 : Matrix Unit Unit ℝ)) * Sinv *
              (Matrix.fromCols (-(C * M⁻¹)) (1 : Matrix Unit Unit ℝ) * Φ₁ᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hleft, hright]
      ext i j
      simp [Sinv, ← hd_eq, Matrix.mul_apply, Matrix.vecMulVec_apply, one_div, mul_assoc,
        mul_left_comm]
    rw [hlead, hrank1]
  have hDu_term :
      Matrix.replicateCol Unit u * D_u⁻¹ * (Matrix.replicateCol Unit u)ᵀ =
        -((1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u) := by
    have hDu_inv : D_u⁻¹ = Matrix.diagonal fun _ : Unit ↦ (-(s ⬝ᵥ u))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨⟩ ⟨⟩
      simp [D_u, mul_inv_cancel₀ hsu]
    rw [hDu_inv, Matrix.transpose_replicateCol]
    ext i j
    simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.replicateCol_apply, Matrix.diagonal_apply_eq, Matrix.replicateRow_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, one_div, inv_neg]
    ring
  have hstep :
      sbfgspStep A KNext s u =
        A - (1 / d) • Matrix.vecMulVec (BHat *ᵥ s) (s ᵥ* BHat) +
          (1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u := rfl
  have hA_def : A = A₀ - Ξ * M⁻¹ * Ξᵀ := csbfgspMatrix_eq_sub_factors A₀ S U V
  rw [hstep, hA_def, csbfgspMatrix_eq_sub_factors A₀ (appendCol S s) _ _, hquad_cancel, hΦ_expand,
    hΦ₁_expand, hDu_term]
  abel

private theorem csbfgspSeq_ind (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    sbfgspSeq A₀ K s u k = csbfgspSeq A₀ K s u k ∧
      IsUnit (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
        (colMatrix (sbfgspHessColSeq K s) k)) ∧
      (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
          (colMatrix (sbfgspHessColSeq K s) k)).det =
        (-1 : ℝ) ^ k *
          ∏ i : Fin k, (s i.val ⬝ᵥ (sbfgspHatSeq A₀ K s u i.val *ᵥ s i.val)) *
            (s i.val ⬝ᵥ u i.val) := by
  induction k with
  | zero =>
    refine ⟨?_, isUnit_csbfgspMiddle_zero A₀ _ _ _, ?_⟩
    · rw [sbfgspSeq_zero, csbfgspSeq_zero]
    · simp [det_csbfgspMiddle_zero]
  | succ k ih =>
    obtain ⟨heq, hunit, hdet⟩ := ih
      (fun i hi ↦ hK i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hs i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hsu i (Nat.lt_succ_of_lt hi))
    have hKk : (K (k + 1)).IsSymm := hK k (Nat.lt_succ_self k)
    have hsk_hat : s k ⬝ᵥ (sbfgspHatSeq A₀ K s u k *ᵥ s k) ≠ 0 := hs k (Nat.lt_succ_self k)
    have hsuk : s k ⬝ᵥ u k ≠ 0 := hsu k (Nat.lt_succ_self k)
    have hHat_eq :
        csbfgspMatrix A₀ (colMatrix s k) (colMatrix u k)
            (colMatrix (sbfgspHessColSeq K s) k) + K (k + 1) =
          sbfgspHatSeq A₀ K s u k := by
      rw [sbfgspHatSeq_def, heq, csbfgspSeq_def]
    have hsk :
        s k ⬝ᵥ ((csbfgspMatrix A₀ (colMatrix s k) (colMatrix u k)
          (colMatrix (sbfgspHessColSeq K s) k) + K (k + 1)) *ᵥ s k) ≠ 0 := by
      rwa [hHat_eq]
    have hcolV :
        colMatrix (sbfgspHessColSeq K s) (k + 1) =
          appendCol (colMatrix (sbfgspHessColSeq K s) k) (K (k + 1) *ᵥ s k) := by
      rw [colMatrix_succ, sbfgspHessColSeq_eq_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · rw [sbfgspSeq_succ, heq, csbfgspSeq_def,
        sbfgspStep_csbfgspMatrix_eq hA₀ hKk hunit hsk hsuk,
        csbfgspSeq_def, colMatrix_succ s k, colMatrix_succ u k, hcolV]
    · rw [colMatrix_succ s k, colMatrix_succ u k, hcolV]
      exact isUnit_csbfgspMiddle_appendCol hA₀ (K (k + 1)) hunit hsk hsuk
    · rw [colMatrix_succ s k, colMatrix_succ u k, hcolV,
        det_csbfgspMiddle_appendCol hA₀ (K (k + 1)) hunit (s k) (u k),
        hHat_eq, hdet, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      ring

/-- **Compact S-BFGS-P Representation**: after `k` iterations with symmetric `A₀` and symmetric
`K (i + 1)` and nonvanishing curvature denominators `s_iᵀ (A_i^P + K_{i+1}) s_i ≠ 0` and
`s_iᵀ u_i ≠ 0` for all `i < k`, the recursive S-BFGS-P approximation `sbfgspSeq A₀ K s u k` equals
the compact representation `csbfgspSeq A₀ K s u k`. -/
theorem thrm_comp_csbfgsp {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    sbfgspSeq A₀ K s u k = csbfgspSeq A₀ K s u k :=
  (csbfgspSeq_ind A₀ K s u k hA₀ hK hs hsu).1

/-- Nonsingularity of the compact S-BFGS-P middle matrix at iteration `k` under symmetric `A₀` and
`K (i + 1)` and nonvanishing curvature denominators for `i < k`. -/
theorem isUnit_csbfgspMiddle_seq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ}
    {k : ℕ} (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    IsUnit (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
      (colMatrix (sbfgspHessColSeq K s) k)) :=
  (csbfgspSeq_ind A₀ K s u k hA₀ hK hs hsu).2.1

/-- Closed-form determinant product for the `2k × 2k` S-BFGS-P middle matrix:
$$\det M_k = (-1)^k \prod_{i=0}^{k-1} (s_i^T \widehat{B}_i^{\mathrm{P}} s_i)(s_i^T u_i).$$ -/
theorem det_csbfgspMiddle_seq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ}
    {k : ℕ} (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
        (colMatrix (sbfgspHessColSeq K s) k)).det =
      (-1 : ℝ) ^ k *
        ∏ i : Fin k, (s i.val ⬝ᵥ (sbfgspHatSeq A₀ K s u i.val *ᵥ s i.val)) *
          (s i.val ⬝ᵥ u i.val) :=
  (csbfgspSeq_ind A₀ K s u k hA₀ hK hs hsu).2.2

/-- Full S-BFGS-P Hessian `sbfgspFullSeq A₀ K s u k` equals `csbfgspSeq A₀ K s u k + K k` under
the hypotheses of `thrm_comp_csbfgsp`. -/
theorem sbfgspFullSeq_eq_add_csbfgspSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ} (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    sbfgspFullSeq A₀ K s u k = csbfgspSeq A₀ K s u k + K k := by
  rw [sbfgspFullSeq_def, thrm_comp_csbfgsp hA₀ hK hs hsu]

private theorem isSymm_K_succ_of_posDef_hat {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} (hA₀ : A₀.IsSymm) :
    ∀ k, (∀ i < k, (sbfgspHatSeq A₀ K s u i).PosDef) → ∀ i < k, (K (i + 1)).IsSymm
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, hHat, i, hi => by
    have ih := isSymm_K_succ_of_posDef_hat hA₀ k (fun j hj ↦ hHat j (Nat.lt_succ_of_lt hj))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hik
    · exact ih i hlt
    · subst hik
      have hAk : (sbfgspSeq A₀ K s u i).IsSymm := isSymm_sbfgspSeq hA₀ ih s u
      have hHatSymm : (sbfgspHatSeq A₀ K s u i).IsSymm :=
        (hHat i (Nat.lt_succ_self i)).isHermitian.isSymm
      have hKeq : K (i + 1) = sbfgspHatSeq A₀ K s u i - sbfgspSeq A₀ K s u i := by
        rw [sbfgspHatSeq_def, add_sub_cancel_left]
      rw [hKeq]
      exact hHatSymm.sub hAk

private theorem hat_quad_ne_zero_of_posDef {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {i : ℕ} (hHat : (sbfgspHatSeq A₀ K s u i).PosDef)
    (hcurv : 0 < s i ⬝ᵥ u i) :
    s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0 := by
  have hsi_ne : s i ≠ 0 := fun h0 ↦ by simp [h0] at hcurv
  have hpos : 0 < s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) := by
    simpa only [star_trivial] using hHat.dotProduct_mulVec_pos hsi_ne
  exact hpos.ne'

/-- Positive-definite specialization of `thrm_comp_csbfgsp`: when `A₀` is symmetric and every
shifted Hessian $\widehat{B}_i^{\mathrm{P}} = A_i^{\mathrm{P}} + K_{i+1}$ is positive definite with
positive curvature $0 < s_i^T u_i$ for $i < k$, all denominator and symmetry requirements hold
automatically and `sbfgspSeq A₀ K s u k = csbfgspSeq A₀ K s u k`. -/
theorem thrm_comp_csbfgsp_of_posDef {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ} (hA₀ : A₀.IsSymm)
    (hHat : ∀ i < k, (sbfgspHatSeq A₀ K s u i).PosDef)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    sbfgspSeq A₀ K s u k = csbfgspSeq A₀ K s u k :=
  thrm_comp_csbfgsp hA₀ (isSymm_K_succ_of_posDef_hat hA₀ k hHat)
    (fun i hi ↦ hat_quad_ne_zero_of_posDef (hHat i hi) (hcurv i hi))
    (fun i hi ↦ (hcurv i hi).ne')

/-- Positive-definite specialization of `isUnit_csbfgspMiddle_seq`. -/
theorem isUnit_csbfgspMiddle_seq_of_posDef {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ} (hA₀ : A₀.IsSymm)
    (hHat : ∀ i < k, (sbfgspHatSeq A₀ K s u i).PosDef)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    IsUnit (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
      (colMatrix (sbfgspHessColSeq K s) k)) :=
  isUnit_csbfgspMiddle_seq hA₀ (isSymm_K_succ_of_posDef_hat hA₀ k hHat)
    (fun i hi ↦ hat_quad_ne_zero_of_posDef (hHat i hi) (hcurv i hi))
    (fun i hi ↦ (hcurv i hi).ne')

end BlockBorderingAndTheorem2

/-! ### Constant Known-Hessian Block Reduction -/

section ConstantHessianReduction

variable {ι : Type*} [Fintype ι]

/-- When `V = K₀ * S`, the auxiliary factor `csbfgspQ A₀ S (K₀ * S)` simplifies to
`(A₀ + K₀) * S`. -/
theorem csbfgspQ_mul_eq {m : ℕ} (A₀ K₀ : Matrix ι ι ℝ) (S : Matrix ι (Fin m) ℝ) :
    csbfgspQ A₀ S (K₀ * S) = (A₀ + K₀) * S := by
  rw [csbfgspQ_def, Matrix.add_mul, add_comm]

/-- When `V = K₀ * S`, `csbfgspFactors A₀ S U (K₀ * S)` reduces to
`Matrix.fromCols ((A₀ + K₀) * S) U`. -/
theorem csbfgspFactors_mul_eq {m : ℕ} (A₀ K₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    csbfgspFactors A₀ S U (K₀ * S) = Matrix.fromCols ((A₀ + K₀) * S) U := by
  rw [csbfgspFactors_def, csbfgspQ_mul_eq]

/-- **Constant-Hessian middle-matrix reduction**: when `V = K₀ * S` for a symmetric matrix `K₀`,
`Sᵀ * V = Sᵀ * K₀ * S` is symmetric so `D^V + L^V + (L^V)ᵀ = Sᵀ * K₀ * S`, collapsing the `(1, 1)`
block of `csbfgspMiddle A₀ S U (K₀ * S)` to `Sᵀ * (A₀ + K₀) * S`. -/
theorem csbfgspMiddle_mul_eq {m : ℕ} (A₀ : Matrix ι ι ℝ) {K₀ : Matrix ι ι ℝ}
    (hK₀ : K₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) :
    csbfgspMiddle A₀ S U (K₀ * S) =
      Matrix.fromBlocks
        (Sᵀ * (A₀ + K₀) * S)
        (strictLowerPart (Sᵀ * U))
        (strictLowerPart (Sᵀ * U))ᵀ
        (-diagPart (Sᵀ * U)) := by
  have hSKS : (Sᵀ * (K₀ * S)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hK₀.eq, Matrix.mul_assoc]
  rw [csbfgspMiddle_def]
  dsimp only
  rw [diagPart_add_strictLowerPart_add_transpose_of_isSymm hSKS]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, add_comm]

/-- When `K (i + 1) = K₀` for all `i < k`, the history matrix `colMatrix (sbfgspHessColSeq K s) k`
equals `K₀ * colMatrix s k`. -/
theorem colMatrix_sbfgspHessColSeq_of_const {K : ℕ → Matrix ι ι ℝ} {K₀ : Matrix ι ι ℝ}
    {k : ℕ} (hK : ∀ i < k, K (i + 1) = K₀) (s : ℕ → ι → ℝ) :
    colMatrix (sbfgspHessColSeq K s) k = K₀ * colMatrix s k := by
  ext a j
  rw [colMatrix_apply, sbfgspHessColSeq_apply, hK j.val j.isLt]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Sequence-level constant-Hessian middle-matrix reduction when `K (i + 1) = K₀` (`i < k`) for
symmetric `K₀`. -/
theorem csbfgspMiddle_seq_of_const (A₀ : Matrix ι ι ℝ) {K : ℕ → Matrix ι ι ℝ}
    {K₀ : Matrix ι ι ℝ} {k : ℕ} (hK₀ : K₀.IsSymm) (hK : ∀ i < k, K (i + 1) = K₀)
    (s u : ℕ → ι → ℝ) :
    csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k) (colMatrix (sbfgspHessColSeq K s) k) =
      Matrix.fromBlocks
        ((colMatrix s k)ᵀ * (A₀ + K₀) * colMatrix s k)
        (strictLowerPart ((colMatrix s k)ᵀ * colMatrix u k))
        (strictLowerPart ((colMatrix s k)ᵀ * colMatrix u k))ᵀ
        (-diagPart ((colMatrix s k)ᵀ * colMatrix u k)) := by
  rw [colMatrix_sbfgspHessColSeq_of_const hK s, csbfgspMiddle_mul_eq A₀ hK₀]

end ConstantHessianReduction

/-! ### Unified Compact Form and Large-Scale S-BFGS-P Woodbury Inverse -/

section LargeScaleWoodbury

/-- Unified compact full-Hessian representation $\widehat{K}_0 - \Xi M^{-1} \Xi^T$ common to
structured BFGS compact forms. -/
noncomputable def compactFormHessian {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K₀Hat : Matrix ι ι ℝ) (Ξ : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  K₀Hat - Ξ * M⁻¹ * Ξᵀ

/-- Definitional unfolding of `compactFormHessian`. -/
theorem compactFormHessian_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K₀Hat : Matrix ι ι ℝ) (Ξ : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) :
    compactFormHessian K₀Hat Ξ M = K₀Hat - Ξ * M⁻¹ * Ξᵀ := rfl

/-- Symmetry of `compactFormHessian K₀Hat Ξ M` when `K₀Hat` and `M` are symmetric. -/
theorem isSymm_compactFormHessian {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {K₀Hat : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (hK₀ : K₀Hat.IsSymm) (hM : M.IsSymm)
    (Ξ : Matrix ι κ ℝ) :
    (compactFormHessian K₀Hat Ξ M).IsSymm := by
  rw [compactFormHessian_def]
  refine hK₀.sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hM.eq, Matrix.mul_assoc]

/-- Bidirectional Woodbury invertibility equivalence for `compactFormHessian K₀Hat Ξ M`: when
`K₀Hat` and `M` are invertible, `K₀Hat - Ξ * M⁻¹ * Ξᵀ` is invertible if and only if the reduced
capacitance matrix `M - Ξᵀ * K₀Hat⁻¹ * Ξ` is invertible. -/
theorem isUnit_compactFormHessian_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K₀Hat : Matrix ι ι ℝ} (Ξ : Matrix ι κ ℝ) {M : Matrix κ κ ℝ}
    (hK₀ : IsUnit K₀Hat) (hM : IsUnit M) :
    IsUnit (compactFormHessian K₀Hat Ξ M) ↔ IsUnit (M - Ξᵀ * K₀Hat⁻¹ * Ξ) := by
  have hK₀det := (Matrix.isUnit_iff_isUnit_det K₀Hat).mp hK₀
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hKR : K₀Hat * K₀Hat⁻¹ = 1 := Matrix.mul_nonsing_inv K₀Hat hK₀det
  have hKL : K₀Hat⁻¹ * K₀Hat = 1 := Matrix.nonsing_inv_mul K₀Hat hK₀det
  have hMR : (-M⁻¹) * (-M) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M hMdet]
  have hML : (-M) * (-M⁻¹) = 1 := by
    rw [neg_mul_neg, Matrix.mul_nonsing_inv M hMdet]
  have hrw : compactFormHessian K₀Hat Ξ M = K₀Hat + Ξ * (-M⁻¹) * Ξᵀ := by
    rw [compactFormHessian_def, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  have hcap : -M + Ξᵀ * K₀Hat⁻¹ * Ξ = -(M - Ξᵀ * K₀Hat⁻¹ * Ξ) := by abel
  rw [hrw, Matrix.isUnit_add_mul_mul_iff_of_mul_eq_one Ξ Ξᵀ hKR hKL hMR hML, hcap, IsUnit.neg_iff]

/-- Sherman–Morrison–Woodbury inverse of `compactFormHessian K₀Hat Ξ M` assuming invertibility of
the reduced capacitance matrix `M - Ξᵀ * K₀Hat⁻¹ * Ξ`. -/
theorem inv_compactFormHessian_of_isUnit_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K₀Hat : Matrix ι ι ℝ} {Ξ : Matrix ι κ ℝ} {M : Matrix κ κ ℝ}
    (hK₀ : IsUnit K₀Hat) (hM : IsUnit M) (hC : IsUnit (M - Ξᵀ * K₀Hat⁻¹ * Ξ)) :
    (compactFormHessian K₀Hat Ξ M)⁻¹ =
      K₀Hat⁻¹ * (1 + Ξ * (M - Ξᵀ * K₀Hat⁻¹ * Ξ)⁻¹ * Ξᵀ * K₀Hat⁻¹) := by
  set C := M - Ξᵀ * K₀Hat⁻¹ * Ξ
  have hK₀det := (Matrix.isUnit_iff_isUnit_det K₀Hat).mp hK₀
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hKR : K₀Hat * K₀Hat⁻¹ = 1 := Matrix.mul_nonsing_inv K₀Hat hK₀det
  have hMR : (-M⁻¹) * (-M) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M hMdet]
  have hCR : (-M + Ξᵀ * K₀Hat⁻¹ * Ξ) * (-C⁻¹) = 1 := by
    have hcap : -M + Ξᵀ * K₀Hat⁻¹ * Ξ = -C := by
      dsimp only [C]
      abel
    rw [hcap, neg_mul_neg, Matrix.mul_nonsing_inv C hCdet]
  have hright := Matrix.add_mul_mul_mul_woodbury_eq_one Ξ Ξᵀ hKR hMR hCR
  have hrw : K₀Hat + Ξ * (-M⁻¹) * Ξᵀ = compactFormHessian K₀Hat Ξ M := by
    rw [compactFormHessian_def, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  have hrhs :
      K₀Hat⁻¹ - K₀Hat⁻¹ * Ξ * (-C⁻¹) * Ξᵀ * K₀Hat⁻¹ =
        K₀Hat⁻¹ * (1 + Ξ * C⁻¹ * Ξᵀ * K₀Hat⁻¹) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_add,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hrw, hrhs] at hright
  exact Matrix.inv_eq_right_inv hright

/-- Sherman–Morrison–Woodbury inverse of `compactFormHessian K₀Hat Ξ M` assuming invertibility of
`compactFormHessian K₀Hat Ξ M`. -/
theorem inv_compactFormHessian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K₀Hat : Matrix ι ι ℝ} {Ξ : Matrix ι κ ℝ} {M : Matrix κ κ ℝ}
    (hK₀ : IsUnit K₀Hat) (hM : IsUnit M) (hH : IsUnit (compactFormHessian K₀Hat Ξ M)) :
    (compactFormHessian K₀Hat Ξ M)⁻¹ =
      K₀Hat⁻¹ * (1 + Ξ * (M - Ξᵀ * K₀Hat⁻¹ * Ξ)⁻¹ * Ξᵀ * K₀Hat⁻¹) :=
  inv_compactFormHessian_of_isUnit_sub hK₀ hM
    ((isUnit_compactFormHessian_iff Ξ hK₀ hM).mp hH)

variable {ι : Type*} [Fintype ι]

/-- Adding the current known Hessian `Kk` to `csbfgspMatrix A₀ S U V` places
$K_k + A_k^{\mathrm{P}}$ in unified compact form with $\widehat{K}_0 = K_k + A_0$. -/
theorem add_csbfgspMatrix_eq_compactFormHessian {m : ℕ} (Kk A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) :
    Kk + csbfgspMatrix A₀ S U V =
      compactFormHessian (Kk + A₀) (csbfgspFactors A₀ S U V) (csbfgspMiddle A₀ S U V) := by
  rw [csbfgspMatrix_eq_sub_factors, compactFormHessian_def, add_sub_assoc]

/-- Under the hypotheses of `thrm_comp_csbfgsp`, the full S-BFGS-P Hessian
`sbfgspFullSeq A₀ K s u k` equals `compactFormHessian (K k + A₀) Ξ_k M_k`. -/
theorem sbfgspFullSeq_eq_compactFormHessian {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ} (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    sbfgspFullSeq A₀ K s u k =
      compactFormHessian (K k + A₀)
        (csbfgspFactors A₀ (colMatrix s k) (colMatrix u k)
          (colMatrix (sbfgspHessColSeq K s) k))
        (csbfgspMiddle A₀ (colMatrix s k) (colMatrix u k)
          (colMatrix (sbfgspHessColSeq K s) k)) := by
  rw [sbfgspFullSeq_eq_add_csbfgspSeq hA₀ hK hs hsu, add_comm, csbfgspSeq_def,
    add_csbfgspMatrix_eq_compactFormHessian]

variable [DecidableEq ι]

/-- Pre-solved large-scale S-BFGS-P factor $\widehat{Q} = (K_k + A_0)^{-1} Q$ obtained by solving
linear systems with $\widehat{K}_0 = K_k + A_0$. -/
noncomputable def csbfgspQHat {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ) :
    Matrix ι (Fin m) ℝ :=
  (Kk + A₀)⁻¹ * csbfgspQ A₀ S V

/-- Definitional unfolding of `csbfgspQHat`. -/
theorem csbfgspQHat_def {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ) :
    csbfgspQHat Kk A₀ S V = (Kk + A₀)⁻¹ * csbfgspQ A₀ S V := rfl

/-- Entrywise evaluation of `csbfgspQHat`. -/
@[simp, grind =]
theorem csbfgspQHat_apply {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (S V : Matrix ι (Fin m) ℝ)
    (i : ι) (j : Fin m) :
    csbfgspQHat Kk A₀ S V i j = ((Kk + A₀)⁻¹ * csbfgspQ A₀ S V) i j := rfl

/-- Pre-solved large-scale S-BFGS-P factor $\widehat{U} = (K_k + A_0)^{-1} U$ obtained by solving
linear systems with $\widehat{K}_0 = K_k + A_0$. -/
noncomputable def csbfgspUHat {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (U : Matrix ι (Fin m) ℝ) :
    Matrix ι (Fin m) ℝ :=
  (Kk + A₀)⁻¹ * U

/-- Definitional unfolding of `csbfgspUHat`. -/
theorem csbfgspUHat_def {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (U : Matrix ι (Fin m) ℝ) :
    csbfgspUHat Kk A₀ U = (Kk + A₀)⁻¹ * U := rfl

/-- Entrywise evaluation of `csbfgspUHat`. -/
@[simp, grind =]
theorem csbfgspUHat_apply {m : ℕ} (Kk A₀ : Matrix ι ι ℝ) (U : Matrix ι (Fin m) ℝ)
    (i : ι) (j : Fin m) :
    csbfgspUHat Kk A₀ U i j = ((Kk + A₀)⁻¹ * U) i j := rfl

/-- Left-multiplying `csbfgspFactors A₀ S U V` by `(Kk + A₀)⁻¹` concatenates `csbfgspQHat` and
`csbfgspUHat`: `(Kk + A₀)⁻¹ Ξ = [Q̂, Û]`. -/
theorem inv_add_mul_csbfgspFactors {m : ℕ} (Kk A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) :
    (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V =
      Matrix.fromCols (csbfgspQHat Kk A₀ S V) (csbfgspUHat Kk A₀ U) := by
  rw [csbfgspFactors_def, Matrix.mul_fromCols, csbfgspQHat_def, csbfgspUHat_def]

/-- `2 × 2` block decomposition of the `2m × 2m` weighted Gram matrix
$\Xi^T (K_k + A_0)^{-1} \Xi = \begin{bmatrix} Q^T \widehat{Q} & Q^T \widehat{U} \\
U^T \widehat{Q} & U^T \widehat{U} \end{bmatrix}$. -/
theorem transpose_csbfgspFactors_mul_inv_mul {m : ℕ} (Kk A₀ : Matrix ι ι ℝ)
    (S U V : Matrix ι (Fin m) ℝ) :
    (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V =
      Matrix.fromBlocks
        ((csbfgspQ A₀ S V)ᵀ * csbfgspQHat Kk A₀ S V)
        ((csbfgspQ A₀ S V)ᵀ * csbfgspUHat Kk A₀ U)
        (Uᵀ * csbfgspQHat Kk A₀ S V)
        (Uᵀ * csbfgspUHat Kk A₀ U) := by
  rw [Matrix.mul_assoc, inv_add_mul_csbfgspFactors, transpose_csbfgspFactors,
    Matrix.fromRows_mul_fromCols]

/-- Bidirectional invertibility equivalence for the full compact S-BFGS-P Hessian
`Kk + csbfgspMatrix A₀ S U V`: given invertibility of `Kk + A₀` and `csbfgspMiddle A₀ S U V`,
`Kk + csbfgspMatrix A₀ S U V` is a unit if and only if
`csbfgspMiddle A₀ S U V - Ξᵀ * (Kk + A₀)⁻¹ * Ξ` is a unit. -/
theorem isUnit_add_csbfgspMatrix_iff {m : ℕ} {Kk A₀ : Matrix ι ι ℝ}
    {S U V : Matrix ι (Fin m) ℝ} (hK₀ : IsUnit (Kk + A₀))
    (hM : IsUnit (csbfgspMiddle A₀ S U V)) :
    IsUnit (Kk + csbfgspMatrix A₀ S U V) ↔
      IsUnit (csbfgspMiddle A₀ S U V -
        (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V) := by
  rw [add_csbfgspMatrix_eq_compactFormHessian]
  exact isUnit_compactFormHessian_iff (csbfgspFactors A₀ S U V) hK₀ hM

/-- **Large-Scale S-BFGS-P Woodbury Inverse Formula** (assuming invertibility of
`Kk + csbfgspMatrix A₀ S U V`):
$$(K_k + A_k^{\mathrm{P}})^{-1} =
\widehat{K}_0^{-1}\!\left(I + \Xi\left(M - \Xi^T \widehat{K}_0^{-1}\Xi\right)^{-1}
\Xi^T \widehat{K}_0^{-1}\right)$$
where $\widehat{K}_0 = K_k + A_0$. -/
theorem inv_add_csbfgspMatrix {m : ℕ} {Kk A₀ : Matrix ι ι ℝ} {S U V : Matrix ι (Fin m) ℝ}
    (hK₀ : IsUnit (Kk + A₀)) (hM : IsUnit (csbfgspMiddle A₀ S U V))
    (hB : IsUnit (Kk + csbfgspMatrix A₀ S U V)) :
    (Kk + csbfgspMatrix A₀ S U V)⁻¹ =
      (Kk + A₀)⁻¹ *
        (1 + csbfgspFactors A₀ S U V *
          (csbfgspMiddle A₀ S U V -
            (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V)⁻¹ *
          (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹) := by
  rw [add_csbfgspMatrix_eq_compactFormHessian] at hB ⊢
  exact inv_compactFormHessian hK₀ hM hB

/-- **Large-Scale S-BFGS-P Woodbury Inverse Formula** assuming invertibility of the `2m × 2m`
capacitance matrix `csbfgspMiddle A₀ S U V - Ξᵀ * (Kk + A₀)⁻¹ * Ξ`. -/
theorem inv_add_csbfgspMatrix_of_isUnit_sub {m : ℕ} {Kk A₀ : Matrix ι ι ℝ}
    {S U V : Matrix ι (Fin m) ℝ} (hK₀ : IsUnit (Kk + A₀))
    (hM : IsUnit (csbfgspMiddle A₀ S U V))
    (hC : IsUnit (csbfgspMiddle A₀ S U V -
      (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V)) :
    (Kk + csbfgspMatrix A₀ S U V)⁻¹ =
      (Kk + A₀)⁻¹ *
        (1 + csbfgspFactors A₀ S U V *
          (csbfgspMiddle A₀ S U V -
            (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V)⁻¹ *
          (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹) :=
  inv_add_csbfgspMatrix hK₀ hM ((isUnit_add_csbfgspMatrix_iff hK₀ hM).mpr hC)

/-- Factored pre-solved form of `(Kk + csbfgspMatrix A₀ S U V)⁻¹` when `Kk + A₀` is symmetric,
expressed entirely in terms of `(Kk + A₀)⁻¹`, `QHat = csbfgspQHat Kk A₀ S V`, and
`UHat = csbfgspUHat Kk A₀ U`. -/
theorem inv_add_csbfgspMatrix_fromCols_qHat_uHat {m : ℕ} {Kk A₀ : Matrix ι ι ℝ}
    {S U V : Matrix ι (Fin m) ℝ} (hSymm : (Kk + A₀).IsSymm)
    (hK₀ : IsUnit (Kk + A₀)) (hM : IsUnit (csbfgspMiddle A₀ S U V))
    (hB : IsUnit (Kk + csbfgspMatrix A₀ S U V)) :
    let QHat := csbfgspQHat Kk A₀ S V
    let UHat := csbfgspUHat Kk A₀ U
    (Kk + csbfgspMatrix A₀ S U V)⁻¹ =
      (Kk + A₀)⁻¹ +
        Matrix.fromCols QHat UHat *
          (csbfgspMiddle A₀ S U V -
            Matrix.fromBlocks
              ((csbfgspQ A₀ S V)ᵀ * QHat) ((csbfgspQ A₀ S V)ᵀ * UHat)
              (Uᵀ * QHat) (Uᵀ * UHat))⁻¹ *
          (Matrix.fromCols QHat UHat)ᵀ := by
  intro QHat UHat
  have hinvSymm : ((Kk + A₀)⁻¹)ᵀ = (Kk + A₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  have hright :
      (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹ = (Matrix.fromCols QHat UHat)ᵀ := by
    rw [← inv_add_mul_csbfgspFactors, Matrix.transpose_mul, hinvSymm]
  rw [inv_add_csbfgspMatrix hK₀ hM hB, Matrix.mul_add, Matrix.mul_one,
    transpose_csbfgspFactors_mul_inv_mul]
  congr 1
  calc
    (Kk + A₀)⁻¹ *
        (csbfgspFactors A₀ S U V *
          (csbfgspMiddle A₀ S U V -
            Matrix.fromBlocks
              ((csbfgspQ A₀ S V)ᵀ * QHat) ((csbfgspQ A₀ S V)ᵀ * UHat)
              (Uᵀ * QHat) (Uᵀ * UHat))⁻¹ *
          (csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹)
      = ((Kk + A₀)⁻¹ * csbfgspFactors A₀ S U V) *
          (csbfgspMiddle A₀ S U V -
            Matrix.fromBlocks
              ((csbfgspQ A₀ S V)ᵀ * QHat) ((csbfgspQ A₀ S V)ᵀ * UHat)
              (Uᵀ * QHat) (Uᵀ * UHat))⁻¹ *
          ((csbfgspFactors A₀ S U V)ᵀ * (Kk + A₀)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.fromCols QHat UHat *
          (csbfgspMiddle A₀ S U V -
            Matrix.fromBlocks
              ((csbfgspQ A₀ S V)ᵀ * QHat) ((csbfgspQ A₀ S V)ᵀ * UHat)
              (Uᵀ * QHat) (Uᵀ * UHat))⁻¹ *
          (Matrix.fromCols QHat UHat)ᵀ := by
        rw [inv_add_mul_csbfgspFactors, hright]

end LargeScaleWoodbury

/-! ### Non-Degenerate Two-Step Time-Varying Witness -/

section NonVacuityWitness

/-- Non-vacuity witness on `Fin 2` at horizon `k = 2` with genuinely time-varying known Hessians
(`K 1 ≠ K 2`), confirming that all hypotheses of `thrm_comp_csbfgsp`, `isUnit_csbfgspMiddle_seq`,
and `inv_add_csbfgspMatrix` are simultaneously inhabited and non-degenerate. -/
theorem exists_csbfgsp_two_step_witness :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (s u : ℕ → Fin 2 → ℝ),
      K 1 ≠ K 2 ∧
      A₀.IsSymm ∧
      (∀ i < 2, (K (i + 1)).IsSymm) ∧
      (∀ i < 2, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0) ∧
      (∀ i < 2, s i ⬝ᵥ u i ≠ 0) ∧
      sbfgspSeq A₀ K s u 2 = csbfgspSeq A₀ K s u 2 ∧
      IsUnit (csbfgspMiddle A₀ (colMatrix s 2) (colMatrix u 2)
        (colMatrix (sbfgspHessColSeq K s) 2)) ∧
      IsUnit (K 2 + csbfgspSeq A₀ K s u 2) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => 1
    | 1 => Matrix.diagonal ![2, 1]
    | _ + 2 => Matrix.diagonal ![1, 3]
  let s : ℕ → Fin 2 → ℝ
    | 0 => ![1, 0]
    | _ + 1 => ![0, 1]
  let u : ℕ → Fin 2 → ℝ
    | 0 => ![4, 0]
    | _ + 1 => ![0, 5]
  have hK12 : K 1 ≠ K 2 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [K] at h00
  have hA₀ : A₀.IsSymm := Matrix.isSymm_one
  have hK : ∀ i < 2, (K (i + 1)).IsSymm := by
    intro i hi
    interval_cases i <;> exact Matrix.isSymm_diagonal _
  have hs0 : s 0 ⬝ᵥ (sbfgspHatSeq A₀ K s u 0 *ᵥ s 0) ≠ 0 := by
    norm_num [A₀, K, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs1 : s 1 ⬝ᵥ (sbfgspHatSeq A₀ K s u 1 *ᵥ s 1) ≠ 0 := by
    norm_num [sbfgspSeq_succ, sbfgspSeq_zero, sbfgspStep_apply, A₀, K, s, u,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hs : ∀ i < 2, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0 := by
    intro i hi
    interval_cases i
    · exact hs0
    · exact hs1
  have hsu : ∀ i < 2, s i ⬝ᵥ u i ≠ 0 := by
    intro i hi
    interval_cases i <;> norm_num [s, u, dotProduct, Fin.sum_univ_two]
  have hB2 : IsUnit (K 2 + csbfgspSeq A₀ K s u 2) := by
    rw [← thrm_comp_csbfgsp hA₀ hK hs hsu, add_comm, ← sbfgspFullSeq_def]
    have hHat1 : (sbfgspHatSeq A₀ K s u 1).PosDef := by
      have hdiag : sbfgspHatSeq A₀ K s u 1 = Matrix.diagonal ![3, 4] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [sbfgspSeq_succ, sbfgspSeq_zero, sbfgspStep_apply, A₀, K, s, u,
            Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hdiag, Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have hsu1 : 0 < s 1 ⬝ᵥ u 1 := by
      norm_num [s, u, dotProduct, Fin.sum_univ_two]
    exact (posDef_sbfgspFullSeq_succ hHat1 hsu1).isUnit
  exact ⟨A₀, K, s, u, hK12, hA₀, hK, hs, hsu,
    thrm_comp_csbfgsp hA₀ hK hs hsu, isUnit_csbfgspMiddle_seq hA₀ hK hs hsu, hB2⟩

end NonVacuityWitness

end Papers.arxiv_2208_00057
