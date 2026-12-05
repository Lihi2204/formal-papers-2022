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

public import PaperLib.Optimization.FirstOrder.LBFGS
public import Papers.arxiv_2208_00057.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Compact Representations of Primal BFGS, S-BFGS-M, and Inverse S-BFGS-M Matrices

This module formalizes under standard Lean axioms the Byrd–Nocedal–Schnabel compact
representation of primal Broyden–Fletcher–Goldfarb–Shanno (BFGS) Hessian approximations together
with the compact primal and inverse representations of the structured BFGS-Minus (S-BFGS-M)
quasi-Newton update over arbitrary finite index types and arbitrary limited-memory or full-history
windows.

## Main declarations

* **General-window compact BFGS matrices and middle-matrix nonsingularity**:
  `Papers.«arxiv-2208.00057».cbfgsFactors`, `Papers.«arxiv-2208.00057».cbfgsMiddle`, and
  `Papers.«arxiv-2208.00057».cbfgsMatrix`, together with unconditional positive definiteness of the
  Schur complement (`posDef_cbfgsSchur`) and unconditional nonsingularity of the `2m × 2m` block
  middle matrix (`isUnit_cbfgsMiddle`) under positive curvature `0 < (Sᵀ * Y) j j` without any
  linear-independence assumption on `S`.
* **One-step compact update, general-window positive definiteness, and Byrd–Nocedal–Schnabel
  equivalence**:
  `Papers.«arxiv-2208.00057».cbfgsSeq`, the general-window hereditary positive-definiteness theorem
  (`posDef_cbfgsMatrix`), the exact single-step compact update identity (`bfgsStep_cbfgsMatrix`),
  and the sequence-level Byrd–Nocedal–Schnabel compact BFGS theorem (`bfgsSeq_eq_cbfgsSeq`).
* **Compact representation of structured BFGS-Minus ($A_k^{\mathrm{M}}$)**:
  `Papers.«arxiv-2208.00057».csbfgsmMatrix`, `Papers.«arxiv-2208.00057».csbfgsmSeq`, additive
  recovery of the full structured Hessian (`csbfgsmMatrix_add_eq_cbfgsMatrix`), and the complete
  compact representation, middle-matrix nonsingularity, and full-Hessian positive definiteness
  theorem (`sbfgsmSeq_eq_csbfgsmSeq`, `thrm_comp_csbfgsm`).
* **Compact inverse representation of structured BFGS-Minus ($H_k^{\mathrm{M}}$) and L-BFGS
  two-loop bridge**:
  `Papers.«arxiv-2208.00057».icsbfgsmMiddle`, `Papers.«arxiv-2208.00057».icsbfgsmMatrix`,
  `Papers.«arxiv-2208.00057».icsbfgsmSeq`, the general-window Sherman–Morrison–Woodbury inverse and
  positive-definiteness theorem (`inv_cbfgsMatrix_eq_icsbfgsmMatrix`,
  `inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix`, `posDef_icsbfgsmMatrix`), sequence-level compact
  inversion (`cor_comp_icsbfgsm`), strict search-direction descent
  (`dotProduct_neg_icsbfgsmMatrix_mulVec_lt_zero`), equivalence with `Optimization.lbfgsInvMatrix`
  and `Optimization.lbfgsTwoLoop` (`icsbfgsmMatrix_eq_lbfgsInvMatrix`,
  `icsbfgsmMatrix_colMatrix_eq_foldl_bfgsInvUpdate`,
  `icsbfgsmMatrix_colMatrix_eq_lbfgsInvMatrix`,
  `icsbfgsmMatrix_colMatrix_mulVec_eq_lbfgsTwoLoop`), and a concrete two-step `Fin 2` witness
  (`exists_finTwo_csbfgsm_witness`).

## Source correspondence

Anchored to `main_coap.tex` (`arXiv:2208.00057v1`):
* Section 1.1, equation `\label{eq:intro_cbfgs}` (lines 290–323):
  `cbfgsFactors`, `cbfgsMiddle`, `cbfgsMatrix`, `cbfgsSeq`, `posDef_cbfgsMatrix`,
  `bfgsStep_cbfgsMatrix`, and `bfgsSeq_eq_cbfgsSeq`.
* Section 2.1, Theorem 1 (`\label{thrm:comp_csbfgsm}`, `\label{eq:comp_csbfgsm}`, lines 433–478):
  `csbfgsmMatrix`, `csbfgsmSeq`, `posDef_cbfgsSchur`, `isUnit_cbfgsMiddle`,
  `sbfgsmSeq_eq_csbfgsmSeq`, and `thrm_comp_csbfgsm`.
* Section 2.1, Corollary 1 (`\label{cor:comp_icsbfgsm}`, `\label{eq:comp_icsbfgsm}`, lines
  479–568): `icsbfgsmMiddle`, `icsbfgsmMatrix`, `icsbfgsmSeq`,
  `inv_cbfgsMatrix_eq_icsbfgsmMatrix`, `inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix`,
  `posDef_icsbfgsmMatrix`, and `cor_comp_icsbfgsm`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2208_00057

/-! ### Private Block-Matrix and Reindexing Helpers -/

section PrivateHelpers

private lemma inv_neg_eq_neg_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [neg_mul_neg]
  exact Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isSymm_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

private lemma neg_fromBlocks_eq {α β : Type*} (A : Matrix α α ℝ) (B : Matrix α β ℝ)
    (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    -Matrix.fromBlocks A B C D = Matrix.fromBlocks (-A) (-B) (-C) (-D) := by
  ext (i | i) (j | j) <;> rfl

private lemma submatrix_mul_submatrix_equiv {ι₁ ι₂ α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix ι₁ β ℝ) (B : Matrix β ι₂ ℝ) :
    A.submatrix id e * B.submatrix e id = A * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp (fun k ↦ A i k * B k j)

private lemma submatrix_equiv_inv_eq {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℝ} (hM : IsUnit M) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  apply Matrix.inv_eq_right_inv
  have hmul : M.submatrix e e * M⁻¹.submatrix e e = (M * M⁻¹).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun k ↦ M (e i) k * M⁻¹ k (e j))
  rw [hmul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private lemma mul_inv_mul_submatrix_equiv {ι α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (F : Matrix ι β ℝ) {M : Matrix β β ℝ} (G : Matrix β ι ℝ) (hM : IsUnit M) :
    F * M⁻¹ * G = F.submatrix id e * (M.submatrix e e)⁻¹ * G.submatrix e id := by
  rw [submatrix_equiv_inv_eq e hM]
  have h1 : F.submatrix id e * M⁻¹.submatrix e e = (F * M⁻¹).submatrix id e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp (fun k ↦ F i k * M⁻¹ k (e j))
  rw [h1, submatrix_mul_submatrix_equiv e (F * M⁻¹) G]

/-- Canonical column/row permutation grouping `(Fin (m + 1) ⊕ Fin (m + 1))` into the existing
`2m` block `Fin m ⊕ Fin m`, followed by `Sum.inl (Fin.last m)`, followed by
`Sum.inr (Fin.last m)`. -/
private def compactStepEquiv (m : ℕ) :
    ((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Unit ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i.castSucc
    | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr i.castSucc
    | Sum.inl (Sum.inr ()) => Sum.inl (Fin.last m)
    | Sum.inr () => Sum.inr (Fin.last m)
  invFun
    | Sum.inl j =>
        Fin.lastCases (Sum.inl (Sum.inr ())) (fun i ↦ Sum.inl (Sum.inl (Sum.inl i))) j
    | Sum.inr j =>
        Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (Sum.inl (Sum.inr i))) j
  left_inv x := by
    rcases x with ((i | i) | ⟨⟩) | ⟨⟩ <;> simp
  right_inv y := by
    rcases y with j | j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma appendCol_submatrix_castSucc_last {ι : Type*} {m : ℕ}
    (A : Matrix ι (Fin (m + 1)) ℝ) :
    appendCol (A.submatrix id Fin.castSucc) (fun i ↦ A i (Fin.last m)) = A := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

private lemma list_ofFn_succ_last {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    List.ofFn f = List.ofFn (fun j : Fin m ↦ f j.castSucc) ++ [f (Fin.last m)] := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp only [List.getElem_ofFn]
  have hlt : idx < m + 1 := by simpa using h1
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltm | rfl
  · rw [List.getElem_append_left (by simpa using hltm)]
    simp only [List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    rfl

end PrivateHelpers

/-! ### General-Window Compact BFGS Matrices and Middle-Matrix Nonsingularity -/

section CompactBFGS

variable {ι : Type*} [Fintype ι]

/-- Diagonal entries of `(colMatrix s k)ᵀ * colMatrix y k` equal the step-secant inner products
`s j.val ⬝ᵥ y j.val`. -/
@[simp, grind =]
theorem diag_transpose_colMatrix_mul_colMatrix (s y : ℕ → ι → ℝ) (k : ℕ) (j : Fin k) :
    ((colMatrix s k)ᵀ * colMatrix y k) j j = s j.val ⬝ᵥ y j.val := by
  simp [Matrix.mul_apply, dotProduct]

/-- Diagonal entries of the limited-memory cross-Gram matrix
`(lmColSeq m s k)ᵀ * lmColSeq m y k` equal the corresponding stored curvature inner products. -/
theorem diag_transpose_lmColSeq_mul_lmColSeq (m : ℕ) (s y : ℕ → ι → ℝ) (k : ℕ)
    (j : Fin (min k m)) :
    ((lmColSeq m s k)ᵀ * lmColSeq m y k) j j =
      s (k - min k m + j.val) ⬝ᵥ y (k - min k m + j.val) := by
  simp [Matrix.mul_apply, lmColSeq_apply, dotProduct]

/-- Left outer factor `[ B₀ S, Y ] : Matrix ι (Fin m ⊕ Fin m) ℝ` of the compact BFGS update. -/
def cbfgsFactors {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    Matrix ι (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromCols (B₀ * S) Y

/-- Definitional unfolding of `cbfgsFactors`. -/
theorem cbfgsFactors_def {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    cbfgsFactors B₀ S Y = Matrix.fromCols (B₀ * S) Y := rfl

/-- Left `Fin m` block entry of `cbfgsFactors`. -/
@[simp, grind =]
theorem cbfgsFactors_apply_inl {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i : ι) (j : Fin m) :
    cbfgsFactors B₀ S Y i (Sum.inl j) = (B₀ * S) i j := rfl

/-- Right `Fin m` block entry of `cbfgsFactors`. -/
@[simp, grind =]
theorem cbfgsFactors_apply_inr {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i : ι) (j : Fin m) :
    cbfgsFactors B₀ S Y i (Sum.inr j) = Y i j := rfl

/-- Transpose of `cbfgsFactors B₀ S Y` equals `Matrix.fromRows (Sᵀ * B₀ᵀ) Yᵀ`. -/
theorem transpose_cbfgsFactors {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    (cbfgsFactors B₀ S Y)ᵀ = Matrix.fromRows (Sᵀ * B₀ᵀ) Yᵀ := by
  rw [cbfgsFactors_def, Matrix.transpose_fromCols, Matrix.transpose_mul]

/-- The `2m × 2m` block middle matrix `[ Sᵀ B₀ S, L ; Lᵀ, -D ]` of the compact BFGS and
S-BFGS-M representations, where `L = strictLowerPart (Sᵀ * Y)` and `D = diagPart (Sᵀ * Y)`. -/
def cbfgsMiddle {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let G := Sᵀ * Y
  Matrix.fromBlocks (Sᵀ * B₀ * S) (strictLowerPart G) (strictLowerPart G)ᵀ (-diagPart G)

/-- Definitional unfolding of `cbfgsMiddle`. -/
theorem cbfgsMiddle_def {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    cbfgsMiddle B₀ S Y =
      let G := Sᵀ * Y
      Matrix.fromBlocks (Sᵀ * B₀ * S) (strictLowerPart G) (strictLowerPart G)ᵀ (-diagPart G) :=
  rfl

/-- Top-left `(inl, inl)` block entry of `cbfgsMiddle`. -/
@[simp, grind =]
theorem cbfgsMiddle_apply_inl_inl {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i j : Fin m) :
    cbfgsMiddle B₀ S Y (Sum.inl i) (Sum.inl j) = (Sᵀ * B₀ * S) i j := rfl

/-- Top-right `(inl, inr)` block entry of `cbfgsMiddle`. -/
@[simp, grind =]
theorem cbfgsMiddle_apply_inl_inr {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i j : Fin m) :
    cbfgsMiddle B₀ S Y (Sum.inl i) (Sum.inr j) = strictLowerPart (Sᵀ * Y) i j := rfl

/-- Bottom-left `(inr, inl)` block entry of `cbfgsMiddle`. -/
@[simp, grind =]
theorem cbfgsMiddle_apply_inr_inl {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i j : Fin m) :
    cbfgsMiddle B₀ S Y (Sum.inr i) (Sum.inl j) = (strictLowerPart (Sᵀ * Y))ᵀ i j := rfl

/-- Bottom-right `(inr, inr)` block entry of `cbfgsMiddle`. -/
@[simp, grind =]
theorem cbfgsMiddle_apply_inr_inr {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ)
    (i j : Fin m) :
    cbfgsMiddle B₀ S Y (Sum.inr i) (Sum.inr j) = -diagPart (Sᵀ * Y) i j := rfl

/-- Symmetry of `cbfgsMiddle B₀ S Y` when `B₀` is symmetric. -/
theorem isSymm_cbfgsMiddle {m : ℕ} {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm)
    (S Y : Matrix ι (Fin m) ℝ) :
    (cbfgsMiddle B₀ S Y).IsSymm := by
  rw [Matrix.IsSymm, cbfgsMiddle_def, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    Matrix.transpose_neg, transpose_diagPart]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB₀.eq,
    Matrix.mul_assoc]

/-- General-window compact BFGS matrix
`B₀ - [ B₀ S, Y ] (cbfgsMiddle B₀ S Y)⁻¹ [ B₀ S, Y ]ᵀ`. -/
noncomputable def cbfgsMatrix {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    Matrix ι ι ℝ :=
  B₀ - cbfgsFactors B₀ S Y * (cbfgsMiddle B₀ S Y)⁻¹ * Matrix.fromRows (Sᵀ * B₀ᵀ) Yᵀ

/-- Definitional unfolding of `cbfgsMatrix`. -/
theorem cbfgsMatrix_def {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    cbfgsMatrix B₀ S Y =
      B₀ - cbfgsFactors B₀ S Y * (cbfgsMiddle B₀ S Y)⁻¹ * Matrix.fromRows (Sᵀ * B₀ᵀ) Yᵀ :=
  rfl

/-- `cbfgsMatrix` written symmetrically with `(cbfgsFactors B₀ S Y)ᵀ` on the right. -/
theorem cbfgsMatrix_eq_sub_mul_transpose {m : ℕ} (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin m) ℝ) :
    cbfgsMatrix B₀ S Y =
      B₀ - cbfgsFactors B₀ S Y * (cbfgsMiddle B₀ S Y)⁻¹ * (cbfgsFactors B₀ S Y)ᵀ := by
  rw [cbfgsMatrix_def, transpose_cbfgsFactors]

/-- When `B₀` is symmetric, the right outer factor simplifies to `Matrix.fromRows (Sᵀ * B₀) Yᵀ`. -/
theorem cbfgsMatrix_of_isSymm {m : ℕ} {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm)
    (S Y : Matrix ι (Fin m) ℝ) :
    cbfgsMatrix B₀ S Y =
      B₀ - cbfgsFactors B₀ S Y * (cbfgsMiddle B₀ S Y)⁻¹ * Matrix.fromRows (Sᵀ * B₀) Yᵀ := by
  rw [cbfgsMatrix_def, hB₀.eq]

/-- Symmetry of `cbfgsMatrix B₀ S Y` when `B₀` is symmetric. -/
theorem isSymm_cbfgsMatrix {m : ℕ} {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm)
    (S Y : Matrix ι (Fin m) ℝ) :
    (cbfgsMatrix B₀ S Y).IsSymm := by
  rw [cbfgsMatrix_eq_sub_mul_transpose]
  refine hB₀.sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_nonsing_inv (isSymm_cbfgsMiddle hB₀ S Y)).eq, Matrix.mul_assoc]

/-- On an empty window `m = 0`, `cbfgsMatrix B₀ S Y` equals `B₀`. -/
@[simp, grind =]
theorem cbfgsMatrix_fin_zero (B₀ : Matrix ι ι ℝ) (S Y : Matrix ι (Fin 0) ℝ) :
    cbfgsMatrix B₀ S Y = B₀ := by
  rw [cbfgsMatrix_def]
  have hzero :
      cbfgsFactors B₀ S Y * (cbfgsMiddle B₀ S Y)⁻¹ * Matrix.fromRows (Sᵀ * B₀ᵀ) Yᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ x.elim Fin.elim0 Fin.elim0
  rw [hzero, sub_zero]

/-- Positive definiteness of `diagPart (Sᵀ * Y)` when all diagonal curvature entries are positive.
-/
theorem posDef_diagPart_gram {m : ℕ} {S Y : Matrix ι (Fin m) ℝ}
    (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) :
    (diagPart (Sᵀ * Y)).PosDef :=
  posDef_diagPart_iff.mpr hcurv

/-- Nonsingularity of `-diagPart (Sᵀ * Y)` when all diagonal curvature entries are positive. -/
theorem isUnit_neg_diagPart_gram {m : ℕ} {S Y : Matrix ι (Fin m) ℝ}
    (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) :
    IsUnit (-diagPart (Sᵀ * Y)) :=
  (isUnit_diagPart_iff.mpr fun j ↦ (hcurv j).ne').neg

/-- Strict positive definiteness of the Schur complement
`Sᵀ * B₀ * S + L * D⁻¹ * Lᵀ` of `-D` in `cbfgsMiddle B₀ S Y`, holding unconditionally for any
positive definite `B₀` and any pair of `ι × Fin m` matrices `S, Y` with positive diagonal
curvatures `0 < (Sᵀ * Y) j j` (without requiring column linear independence of `S`). -/
theorem posDef_cbfgsSchur {m : ℕ} {B₀ : Matrix ι ι ℝ} {S Y : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) :
    (Sᵀ * B₀ * S +
      strictLowerPart (Sᵀ * Y) * (diagPart (Sᵀ * Y))⁻¹ *
        (strictLowerPart (Sᵀ * Y))ᵀ).PosDef := by
  set G : Matrix (Fin m) (Fin m) ℝ := Sᵀ * Y
  set L : Matrix (Fin m) (Fin m) ℝ := strictLowerPart G
  set R : Matrix (Fin m) (Fin m) ℝ := upperTriPart G
  set D : Matrix (Fin m) (Fin m) ℝ := diagPart G
  have hD : D.PosDef := posDef_diagPart_iff.mpr hcurv
  have hDinv : D⁻¹.PosDef := hD.inv
  have hB₀_symm : B₀.IsSymm := hB₀.isHermitian.isSymm
  have hDinv_symm : D⁻¹.IsSymm := hDinv.isHermitian.isSymm
  have hHerm : (Sᵀ * B₀ * S + L * D⁻¹ * Lᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.IsSymm.add ?_ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hB₀_symm.eq, Matrix.mul_assoc]
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hDinv_symm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hq1 : z ⬝ᵥ ((Sᵀ * B₀ * S) *ᵥ z) = (S *ᵥ z) ⬝ᵥ (B₀ *ᵥ (S *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hq2 : z ⬝ᵥ ((L * D⁻¹ * Lᵀ) *ᵥ z) = (Lᵀ *ᵥ z) ⬝ᵥ (D⁻¹ *ᵥ (Lᵀ *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hq1, hq2]
  have hnn1 : 0 ≤ (S *ᵥ z) ⬝ᵥ (B₀ *ᵥ (S *ᵥ z)) := by
    simpa only [star_trivial] using hB₀.posSemidef.dotProduct_mulVec_nonneg (S *ᵥ z)
  have hnn2 : 0 ≤ (Lᵀ *ᵥ z) ⬝ᵥ (D⁻¹ *ᵥ (Lᵀ *ᵥ z)) := by
    simpa only [star_trivial] using hDinv.posSemidef.dotProduct_mulVec_nonneg (Lᵀ *ᵥ z)
  by_cases hSz : S *ᵥ z = 0
  · by_cases hLz : Lᵀ *ᵥ z = 0
    · exfalso
      have hR_eq : R = G - L := (sub_strictLowerPart_eq_upperTriPart G).symm
      have hRTz : Rᵀ *ᵥ z = 0 := by
        rw [hR_eq, Matrix.transpose_sub, Matrix.sub_mulVec, hLz, sub_zero]
        dsimp only [G]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hSz,
          Matrix.mulVec_zero]
      have hR_unit : IsUnit R := isUnit_upperTriPart_iff.mpr fun j ↦ (hcurv j).ne'
      have hRT_det : IsUnit Rᵀ.det := by
        rw [Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
      have hz0 : z = 0 := by
        calc z = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
          _ = ((Rᵀ)⁻¹ * Rᵀ) *ᵥ z := by rw [Matrix.nonsing_inv_mul Rᵀ hRT_det]
          _ = (Rᵀ)⁻¹ *ᵥ (Rᵀ *ᵥ z) := (Matrix.mulVec_mulVec z (Rᵀ)⁻¹ Rᵀ).symm
          _ = 0 := by rw [hRTz, Matrix.mulVec_zero]
      exact hz hz0
    · have hp2 : 0 < (Lᵀ *ᵥ z) ⬝ᵥ (D⁻¹ *ᵥ (Lᵀ *ᵥ z)) := by
        simpa only [star_trivial] using hDinv.dotProduct_mulVec_pos hLz
      linarith
  · have hp1 : 0 < (S *ᵥ z) ⬝ᵥ (B₀ *ᵥ (S *ᵥ z)) := by
      simpa only [star_trivial] using hB₀.dotProduct_mulVec_pos hSz
    linarith

/-- Unconditional nonsingularity of `cbfgsMiddle B₀ S Y` whenever `B₀` is positive definite and
all diagonal curvature entries `(Sᵀ * Y) j j` are strictly positive. -/
theorem isUnit_cbfgsMiddle {m : ℕ} {B₀ : Matrix ι ι ℝ} {S Y : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) :
    IsUnit (cbfgsMiddle B₀ S Y) := by
  have hD : (diagPart (Sᵀ * Y)).PosDef := posDef_diagPart_gram hcurv
  have hD_unit : IsUnit (diagPart (Sᵀ * Y)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  have hnegD_unit : IsUnit (-diagPart (Sᵀ * Y)) := hD_unit.neg
  rcases hnegD_unit.nonempty_invertible with ⟨_⟩
  rw [cbfgsMiddle_def, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂,
    Matrix.invOf_eq_nonsing_inv, inv_neg_eq_neg_inv hD_unit, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add]
  have hSchur := posDef_cbfgsSchur hB₀ hcurv
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hSchur.det_pos.ne')

/-! ### Single-Step Compact Update, General-Window Positivity, and Byrd–Nocedal–Schnabel Theorem -/

private lemma cbfgsFactors_appendCol_submatrix {m : ℕ} (B₀ : Matrix ι ι ℝ)
    (S Y : Matrix ι (Fin m) ℝ) (s y : ι → ℝ) :
    (cbfgsFactors B₀ (appendCol S s) (appendCol Y y)).submatrix id (compactStepEquiv m) =
      Matrix.fromCols
        (Matrix.fromCols (cbfgsFactors B₀ S Y) (Matrix.replicateCol Unit (B₀ *ᵥ s)))
        (Matrix.replicateCol Unit y) := by
  ext i x
  rcases x with ((j | j) | ⟨⟩) | ⟨⟩
  · simp [compactStepEquiv, cbfgsFactors_def, mul_appendCol]
  · simp [compactStepEquiv, cbfgsFactors_def]
  · simp [compactStepEquiv, cbfgsFactors_def, mul_appendCol]
  · simp [compactStepEquiv, cbfgsFactors_def]

private lemma cbfgsMiddle_appendCol_submatrix {m : ℕ} {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm)
    (S Y : Matrix ι (Fin m) ℝ) (s y : ι → ℝ) :
    let F := cbfgsFactors B₀ S Y
    let M := cbfgsMiddle B₀ S Y
    let ξ := Fᵀ *ᵥ s
    let q := B₀ *ᵥ s
    let N := Matrix.fromBlocks M (Matrix.replicateCol Unit ξ) (Matrix.replicateRow Unit ξ)
      (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q)
    (cbfgsMiddle B₀ (appendCol S s) (appendCol Y y)).submatrix
        (compactStepEquiv m) (compactStepEquiv m) =
      Matrix.fromBlocks N 0 0 (Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ y)) := by
  intro F M ξ q N
  have h11 := transpose_appendCol_mul_mat_mul_appendCol S s B₀ S s
  rw [hB₀.eq] at h11
  have h12 := strictLowerPart_transpose_appendCol_mul_appendCol S Y s y
  have h22 := diagPart_transpose_appendCol_mul_appendCol S Y s y
  ext x x'
  rcases x with ((i | i) | ⟨⟩) | ⟨⟩ <;> rcases x' with ((j | j) | ⟨⟩) | ⟨⟩ <;>
    simp [compactStepEquiv, N, M, ξ, F, q, cbfgsMiddle_def, transpose_cbfgsFactors,
      Matrix.fromRows_mulVec, hB₀.eq, ← Matrix.mulVec_mulVec, h11, h12, h22]

private lemma bfgsStep_cbfgsMatrix_of_posDef {m : ℕ} {B₀ : Matrix ι ι ℝ}
    {S Y : Matrix ι (Fin m) ℝ} {s y : ι → ℝ}
    (hB₀ : B₀.PosDef) (hB : (cbfgsMatrix B₀ S Y).PosDef)
    (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) (hsy : 0 < s ⬝ᵥ y) :
    bfgsStep (cbfgsMatrix B₀ S Y) s y = cbfgsMatrix B₀ (appendCol S s) (appendCol Y y) := by
  have hB₀_symm : B₀.IsSymm := hB₀.isHermitian.isSymm
  have hB_symm : (cbfgsMatrix B₀ S Y).IsSymm := hB.isHermitian.isSymm
  set F := cbfgsFactors B₀ S Y
  set M := cbfgsMiddle B₀ S Y
  set B := cbfgsMatrix B₀ S Y
  set q := B₀ *ᵥ s
  set ξ := Fᵀ *ᵥ s
  have hM_unit : IsUnit M := isUnit_cbfgsMiddle hB₀ hcurv
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hM_symm : M.IsSymm := isSymm_cbfgsMiddle hB₀_symm S Y
  have hMinv_symm : M⁻¹.IsSymm := isSymm_nonsing_inv hM_symm
  have hcurv' : ∀ j : Fin (m + 1), 0 < ((appendCol S s)ᵀ * appendCol Y y) j j := by
    intro j
    rw [transpose_appendCol_mul_appendCol]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa using hsy
    · simpa using hcurv j'
  have hM'_unit : IsUnit (cbfgsMiddle B₀ (appendCol S s) (appendCol Y y)) :=
    isUnit_cbfgsMiddle hB₀ hcurv'
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hsy
  set δ : ℝ := s ⬝ᵥ (B *ᵥ s)
  have hδ_pos : 0 < δ := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs_ne
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hsy_ne : s ⬝ᵥ y ≠ 0 := hsy.ne'
  -- Express `B *ᵥ s` and `δ` via `q`, `F`, `M⁻¹`, and `ξ`.
  have hBs : B *ᵥ s = q - F *ᵥ (M⁻¹ *ᵥ ξ) := by
    dsimp only [B]
    rw [cbfgsMatrix_eq_sub_mul_transpose, Matrix.sub_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set v : Matrix (Fin m ⊕ Fin m) Unit ℝ := M⁻¹ * Matrix.replicateCol Unit ξ
  have hv_apply : ∀ x, v x () = (M⁻¹ *ᵥ ξ) x := fun x ↦ by
    simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv_tr : vᵀ = Matrix.replicateRow Unit ξ * M⁻¹ := by
    dsimp only [v]
    rw [Matrix.transpose_mul, Matrix.transpose_replicateCol, hMinv_symm.eq]
  have hMv : M * v = Matrix.replicateCol Unit ξ := by
    dsimp only [v]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mul]
  have hξv : (Matrix.replicateRow Unit ξ * v) () () = ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) := by
    simp [Matrix.mul_apply, hv_apply, dotProduct]
  have hδ_eq : s ⬝ᵥ q - (Matrix.replicateRow Unit ξ * v) () () = δ := by
    have hsF : s ⬝ᵥ (F *ᵥ (M⁻¹ *ᵥ ξ)) = ξ ⬝ᵥ (M⁻¹ *ᵥ ξ) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hξv]
    dsimp only [δ]
    rw [hBs, dotProduct_sub, hsF]
  -- Invert the bordered `N` block and the decoupled `4 × 4` block matrix explicitly.
  set N : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℝ :=
    Matrix.fromBlocks M (Matrix.replicateCol Unit ξ) (Matrix.replicateRow Unit ξ)
      (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q)
  set S_inv : Matrix Unit Unit ℝ := (1 / δ) • 1
  set L_fac : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) Unit ℝ := Matrix.fromRows v (-1)
  set R_fac : Matrix Unit ((Fin m ⊕ Fin m) ⊕ Unit) ℝ := Matrix.fromCols vᵀ (-1)
  set N_inv : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℝ :=
    Matrix.fromBlocks M⁻¹ 0 0 0 + L_fac * S_inv * R_fac
  have hSchur_mul :
      (Matrix.diagonal (fun _ : Unit ↦ s ⬝ᵥ q) - Matrix.replicateRow Unit ξ * v) * S_inv = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, hδ_eq]
    simp [S_inv, one_div, mul_inv_cancel₀ hδ_ne]
  have hLSR :
      L_fac * S_inv * R_fac =
        Matrix.fromBlocks (v * S_inv * vᵀ) (-(v * S_inv)) (-(S_inv * vᵀ)) S_inv := by
    have hLS : L_fac * S_inv = Matrix.fromRows (v * S_inv) (-S_inv) := by
      dsimp only [L_fac]
      rw [Matrix.fromRows_mul, Matrix.neg_mul, Matrix.one_mul]
    rw [hLS]
    dsimp only [R_fac]
    simp only [Matrix.fromRows_mul_fromCols, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_one]
  have hN_mul : N * N_inv = 1 := by
    dsimp only [N, N_inv]
    rw [hLSR, Matrix.fromBlocks_add]
    simp only [zero_add, Matrix.fromBlocks_multiply]
    have h11 : M * (M⁻¹ + v * S_inv * vᵀ) + Matrix.replicateCol Unit ξ * -(S_inv * vᵀ) = 1 := by
      rw [Matrix.mul_add, Matrix.mul_nonsing_inv M hM_det, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hMv, Matrix.mul_neg, Matrix.mul_assoc,
        add_assoc, add_neg_cancel, add_zero]
    have h12 : M * -(v * S_inv) + Matrix.replicateCol Unit ξ * S_inv = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, hMv, neg_add_cancel]
    have h21' :
        Matrix.replicateRow Unit ξ * (M⁻¹ + v * S_inv * vᵀ) +
            (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q) * -(S_inv * vᵀ) = 0 := by
      have hsub :
          (Matrix.replicateRow Unit ξ * v) * S_inv * vᵀ -
              ((Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q) * S_inv) * vᵀ = -vᵀ := by
        rw [← Matrix.sub_mul, ← Matrix.sub_mul, ← neg_sub, Matrix.neg_mul, hSchur_mul,
          Matrix.neg_mul, Matrix.one_mul]
      rw [Matrix.mul_add, ← hv_tr, Matrix.mul_neg,
        ← Matrix.mul_assoc (Matrix.replicateRow Unit ξ) (v * S_inv) vᵀ,
        ← Matrix.mul_assoc (Matrix.replicateRow Unit ξ) v S_inv,
        ← Matrix.mul_assoc (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q) S_inv vᵀ,
        add_assoc, ← sub_eq_add_neg, hsub, add_neg_cancel]
    have h22 :
        Matrix.replicateRow Unit ξ * -(v * S_inv) +
            (Matrix.diagonal fun _ : Unit ↦ s ⬝ᵥ q) * S_inv = 1 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_eq_sub, ← Matrix.sub_mul, hSchur_mul]
    rw [h11, h12, h21', h22, Matrix.fromBlocks_one]
  set D₄ : Matrix Unit Unit ℝ := Matrix.diagonal fun _ : Unit ↦ -(s ⬝ᵥ y)
  set D₄_inv : Matrix Unit Unit ℝ := -(1 / (s ⬝ᵥ y)) • 1
  have hD₄_mul : D₄ * D₄_inv = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [D₄, D₄_inv, one_div, mul_inv_cancel₀ hsy_ne]
  have hBlk_inv : (Matrix.fromBlocks N 0 0 D₄)⁻¹ = Matrix.fromBlocks N_inv 0 0 D₄_inv := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.fromBlocks_multiply, hN_mul, hD₄_mul]
  -- Evaluate the quadratic outer product on the reindexed factors.
  have hReidx :=
    mul_inv_mul_submatrix_equiv (compactStepEquiv m)
      (cbfgsFactors B₀ (appendCol S s) (appendCol Y y))
      (cbfgsFactors B₀ (appendCol S s) (appendCol Y y))ᵀ
      hM'_unit
  have hTrSub :
      (cbfgsFactors B₀ (appendCol S s) (appendCol Y y))ᵀ.submatrix (compactStepEquiv m) id =
        ((cbfgsFactors B₀ (appendCol S s) (appendCol Y y)).submatrix id (compactStepEquiv m))ᵀ :=
    rfl
  rw [cbfgsMatrix_eq_sub_mul_transpose B₀ (appendCol S s) (appendCol Y y), hReidx, hTrSub,
    cbfgsFactors_appendCol_submatrix, cbfgsMiddle_appendCol_submatrix hB₀_symm, hBlk_inv]
  set F₁ := Matrix.fromCols F (Matrix.replicateCol Unit q)
  have hOuter :
      Matrix.fromCols F₁ (Matrix.replicateCol Unit y) * Matrix.fromBlocks N_inv 0 0 D₄_inv *
          (Matrix.fromCols F₁ (Matrix.replicateCol Unit y))ᵀ =
        F₁ * N_inv * F₁ᵀ +
          Matrix.replicateCol Unit y * D₄_inv * (Matrix.replicateCol Unit y)ᵀ := by
    simp only [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
      add_zero, zero_add, Matrix.fromCols_mul_fromRows]
  have hF₁L : F₁ * L_fac = -Matrix.replicateCol Unit (B *ᵥ s) := by
    dsimp only [F₁, L_fac]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one]
    ext i ⟨⟩
    have hFv : (F * v) i () = (F *ᵥ (M⁻¹ *ᵥ ξ)) i := by
      simp [Matrix.mul_apply, hv_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.add_apply, Matrix.neg_apply, hFv, Matrix.replicateCol_apply, hBs,
      Pi.sub_apply]
    ring
  have hRF₁ : R_fac * F₁ᵀ = -Matrix.replicateRow Unit (B *ᵥ s) := by
    have hRL : R_fac = L_facᵀ := by
      dsimp only [R_fac, L_fac]
      rw [Matrix.transpose_fromRows, Matrix.transpose_neg, Matrix.transpose_one]
    rw [hRL, ← Matrix.transpose_mul, hF₁L, Matrix.transpose_neg, Matrix.transpose_replicateCol]
  have hF₁N :
      F₁ * N_inv * F₁ᵀ =
        F * M⁻¹ * Fᵀ + (1 / δ) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) := by
    dsimp only [N_inv]
    rw [Matrix.mul_add, Matrix.add_mul]
    have hBase : F₁ * Matrix.fromBlocks M⁻¹ 0 0 0 * F₁ᵀ = F * M⁻¹ * Fᵀ := by
      dsimp only [F₁]
      simp only [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
        add_zero, Matrix.fromCols_mul_fromRows, Matrix.zero_mul]
    have hRank1 :
        F₁ * (L_fac * S_inv * R_fac) * F₁ᵀ =
          (1 / δ) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) := by
      calc F₁ * (L_fac * S_inv * R_fac) * F₁ᵀ
          = (F₁ * L_fac) * S_inv * (R_fac * F₁ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (-Matrix.replicateCol Unit (B *ᵥ s)) * S_inv *
              (-Matrix.replicateRow Unit (B *ᵥ s)) := by rw [hF₁L, hRF₁]
        _ = (1 / δ) •
              (Matrix.replicateCol Unit (B *ᵥ s) * Matrix.replicateRow Unit (B *ᵥ s)) := by
              dsimp only [S_inv]
              rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul,
                Matrix.mul_one, Matrix.smul_mul]
        _ = (1 / δ) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) := by
              rw [← Matrix.vecMulVec_eq Unit]
    rw [hBase, hRank1]
  have hyTerm :
      Matrix.replicateCol Unit y * D₄_inv * (Matrix.replicateCol Unit y)ᵀ =
        -((1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y) := by
    dsimp only [D₄_inv]
    rw [Matrix.transpose_replicateCol, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      neg_smul, ← Matrix.vecMulVec_eq Unit]
  have hsB : s ᵥ* B = B *ᵥ s := by rw [← Matrix.mulVec_transpose, hB_symm.eq]
  rw [hOuter, hF₁N, hyTerm, bfgsStep_def, hsB]
  change B - (1 / δ) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) +
      (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y = _
  have hB_def : B = B₀ - F * M⁻¹ * Fᵀ := cbfgsMatrix_eq_sub_mul_transpose B₀ S Y
  rw [hB_def]
  abel

/-- General-window positive definiteness of the compact BFGS matrix: for any positive definite
`B₀ : Matrix ι ι ℝ` and any `S Y : Matrix ι (Fin m) ℝ` with positive diagonal curvatures
`0 < (Sᵀ * Y) j j`, `cbfgsMatrix B₀ S Y` is strictly positive definite. -/
theorem posDef_cbfgsMatrix {m : ℕ} {B₀ : Matrix ι ι ℝ} {S Y : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j) :
    (cbfgsMatrix B₀ S Y).PosDef := by
  induction m with
  | zero =>
    rw [cbfgsMatrix_fin_zero]
    exact hB₀
  | succ m ih =>
    set S₀ : Matrix ι (Fin m) ℝ := S.submatrix id Fin.castSucc
    set Y₀ : Matrix ι (Fin m) ℝ := Y.submatrix id Fin.castSucc
    set s : ι → ℝ := fun i ↦ S i (Fin.last m)
    set y : ι → ℝ := fun i ↦ Y i (Fin.last m)
    have hcurv₀ : ∀ j : Fin m, 0 < (S₀ᵀ * Y₀) j j := fun j ↦ by
      simpa [S₀, Y₀, Matrix.mul_apply] using hcurv j.castSucc
    have hsy : 0 < s ⬝ᵥ y := by
      simpa [s, y, Matrix.mul_apply, dotProduct] using hcurv (Fin.last m)
    have hB_prev : (cbfgsMatrix B₀ S₀ Y₀).PosDef := ih hcurv₀
    have hS : appendCol S₀ s = S := appendCol_submatrix_castSucc_last S
    have hY : appendCol Y₀ y = Y := appendCol_submatrix_castSucc_last Y
    rw [← hS, ← hY, ← bfgsStep_cbfgsMatrix_of_posDef hB₀ hB_prev hcurv₀ hsy]
    exact posDef_bfgsStep hB_prev hsy

/-- Exact single-step compact BFGS update identity: applying `bfgsStep` with pair `(s, y)` to
`cbfgsMatrix B₀ S Y` appends `s` to `S` and `y` to `Y`. -/
theorem bfgsStep_cbfgsMatrix {m : ℕ} {B₀ : Matrix ι ι ℝ} {S Y : Matrix ι (Fin m) ℝ}
    {s y : ι → ℝ} (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * Y) j j)
    (hsy : 0 < s ⬝ᵥ y) :
    bfgsStep (cbfgsMatrix B₀ S Y) s y = cbfgsMatrix B₀ (appendCol S s) (appendCol Y y) :=
  bfgsStep_cbfgsMatrix_of_posDef hB₀ (posDef_cbfgsMatrix hB₀ hcurv) hcurv hsy

/-- Full-history compact BFGS sequence evaluated on `colMatrix s k` and `colMatrix y k`. -/
noncomputable def cbfgsSeq (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  cbfgsMatrix B₀ (colMatrix s k) (colMatrix y k)

/-- Definitional unfolding of `cbfgsSeq`. -/
theorem cbfgsSeq_def (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) (k : ℕ) :
    cbfgsSeq B₀ s y k = cbfgsMatrix B₀ (colMatrix s k) (colMatrix y k) := rfl

/-- Initial iterate `k = 0` of `cbfgsSeq`. -/
@[simp, grind =]
theorem cbfgsSeq_zero (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) :
    cbfgsSeq B₀ s y 0 = B₀ :=
  cbfgsMatrix_fin_zero B₀ (colMatrix s 0) (colMatrix y 0)

/-- One-step recurrence of `cbfgsSeq` under positive definiteness of `B₀` and positive curvature.
-/
theorem cbfgsSeq_succ {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i ≤ k, 0 < s i ⬝ᵥ y i) :
    cbfgsSeq B₀ s y (k + 1) = bfgsStep (cbfgsSeq B₀ s y k) (s k) (y k) := by
  rw [cbfgsSeq_def, cbfgsSeq_def, colMatrix_succ s k, colMatrix_succ y k]
  refine (bfgsStep_cbfgsMatrix hB₀ ?_ (hcurv k le_rfl)).symm
  intro j
  rw [diag_transpose_colMatrix_mul_colMatrix]
  exact hcurv j.val j.isLt.le

/-- **Byrd–Nocedal–Schnabel Compact BFGS Theorem**: for any positive definite `B₀` and step-secant
sequences satisfying `0 < s i ⬝ᵥ y i` for `i < k`, the recursively updated BFGS matrix
`bfgsSeq B₀ s y k` equals the compact representation `cbfgsSeq B₀ s y k`. -/
theorem bfgsSeq_eq_cbfgsSeq {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ y i) :
    bfgsSeq B₀ s y k = cbfgsSeq B₀ s y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bfgsSeq_succ, ih fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi),
      cbfgsSeq_succ hB₀ fun i hi ↦ hcurv i (Nat.lt_succ_of_le hi)]

/-- Positive definiteness of `cbfgsSeq B₀ s y k` under positive curvature. -/
theorem posDef_cbfgsSeq {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ y i) :
    (cbfgsSeq B₀ s y k).PosDef := by
  rw [← bfgsSeq_eq_cbfgsSeq hB₀ hcurv]
  exact posDef_bfgsSeq hB₀ hcurv

end CompactBFGS

/-! ### Compact Representation of Structured BFGS-Minus ($A_k^{\mathrm{M}}$) -/

section CompactSBFGSM

variable {ι : Type*} [Fintype ι]

/-- General-window compact representation of the unknown-Hessian S-BFGS-M approximation
`B₀ - Kk - [ B₀ S, U ] (cbfgsMiddle B₀ S U)⁻¹ [ Sᵀ B₀ᵀ ; Uᵀ ]`. -/
noncomputable def csbfgsmMatrix {m : ℕ} (B₀ Kk : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    Matrix ι ι ℝ :=
  B₀ - Kk - cbfgsFactors B₀ S U * (cbfgsMiddle B₀ S U)⁻¹ * Matrix.fromRows (Sᵀ * B₀ᵀ) Uᵀ

/-- Definitional unfolding of `csbfgsmMatrix`. -/
theorem csbfgsmMatrix_def {m : ℕ} (B₀ Kk : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    csbfgsmMatrix B₀ Kk S U =
      B₀ - Kk - cbfgsFactors B₀ S U * (cbfgsMiddle B₀ S U)⁻¹ * Matrix.fromRows (Sᵀ * B₀ᵀ) Uᵀ :=
  rfl

/-- `csbfgsmMatrix B₀ Kk S U` equals `cbfgsMatrix B₀ S U - Kk`. -/
theorem csbfgsmMatrix_eq_cbfgsMatrix_sub {m : ℕ} (B₀ Kk : Matrix ι ι ℝ)
    (S U : Matrix ι (Fin m) ℝ) :
    csbfgsmMatrix B₀ Kk S U = cbfgsMatrix B₀ S U - Kk := by
  rw [csbfgsmMatrix_def, cbfgsMatrix_def]
  abel

/-- Adding `Kk` on the left of `csbfgsmMatrix B₀ Kk S U` recovers the full compact Hessian
`cbfgsMatrix B₀ S U`. -/
@[simp, grind =]
theorem csbfgsmMatrix_add_eq_cbfgsMatrix {m : ℕ} (B₀ Kk : Matrix ι ι ℝ)
    (S U : Matrix ι (Fin m) ℝ) :
    Kk + csbfgsmMatrix B₀ Kk S U = cbfgsMatrix B₀ S U := by
  rw [csbfgsmMatrix_eq_cbfgsMatrix_sub, add_sub_cancel]

/-- Adding `Kk` on the right of `csbfgsmMatrix B₀ Kk S U` recovers `cbfgsMatrix B₀ S U`. -/
@[simp, grind =]
theorem csbfgsmMatrix_add_right_eq_cbfgsMatrix {m : ℕ} (B₀ Kk : Matrix ι ι ℝ)
    (S U : Matrix ι (Fin m) ℝ) :
    csbfgsmMatrix B₀ Kk S U + Kk = cbfgsMatrix B₀ S U := by
  rw [csbfgsmMatrix_eq_cbfgsMatrix_sub, sub_add_cancel]

/-- On an empty window `m = 0`, `csbfgsmMatrix B₀ Kk S U` equals `B₀ - Kk`. -/
@[simp, grind =]
theorem csbfgsmMatrix_fin_zero (B₀ Kk : Matrix ι ι ℝ) (S U : Matrix ι (Fin 0) ℝ) :
    csbfgsmMatrix B₀ Kk S U = B₀ - Kk := by
  rw [csbfgsmMatrix_eq_cbfgsMatrix_sub, cbfgsMatrix_fin_zero]

/-- Symmetry of `csbfgsmMatrix B₀ Kk S U` when `B₀` and `Kk` are symmetric. -/
theorem isSymm_csbfgsmMatrix {m : ℕ} {B₀ Kk : Matrix ι ι ℝ}
    (hB₀ : B₀.IsSymm) (hKk : Kk.IsSymm) (S U : Matrix ι (Fin m) ℝ) :
    (csbfgsmMatrix B₀ Kk S U).IsSymm := by
  rw [csbfgsmMatrix_eq_cbfgsMatrix_sub]
  exact (isSymm_cbfgsMatrix hB₀ S U).sub hKk

/-- Positive definiteness of the full general-window structured Hessian
`Kk + csbfgsmMatrix B₀ Kk S U` when `B₀` is positive definite and `0 < (Sᵀ * U) j j`. -/
theorem posDef_add_csbfgsmMatrix {m : ℕ} {B₀ Kk : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    (Kk + csbfgsmMatrix B₀ Kk S U).PosDef := by
  rw [csbfgsmMatrix_add_eq_cbfgsMatrix]
  exact posDef_cbfgsMatrix hB₀ hcurv

/-- Full-history compact S-BFGS-M sequence $A_k^{\mathrm{M}}$ initialized from $B_0^{\mathrm{M}} =
A_0 + K_0$. -/
noncomputable def csbfgsmSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  csbfgsmMatrix (A₀ + K 0) (K k) (colMatrix s k) (colMatrix u k)

/-- Definitional unfolding of `csbfgsmSeq`. -/
theorem csbfgsmSeq_def (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    csbfgsmSeq A₀ K s u k = csbfgsmMatrix (A₀ + K 0) (K k) (colMatrix s k) (colMatrix u k) :=
  rfl

/-- Initial iterate `k = 0` of `csbfgsmSeq` recovers `A₀`. -/
@[simp, grind =]
theorem csbfgsmSeq_zero (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    csbfgsmSeq A₀ K s u 0 = A₀ := by
  rw [csbfgsmSeq_def, csbfgsmMatrix_fin_zero, add_sub_cancel_right]

/-- Exact equality between the recursively defined S-BFGS-M sequence `sbfgsmSeq` and its compact
representation `csbfgsmSeq` when `A₀ + K 0` is positive definite and `0 < s i ⬝ᵥ u i` for
`i < k`. -/
theorem sbfgsmSeq_eq_csbfgsmSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    sbfgsmSeq A₀ K s u k = csbfgsmSeq A₀ K s u k := by
  rw [sbfgsmSeq_eq_bfgsSeq_sub, bfgsSeq_eq_cbfgsSeq hB₀ hcurv, cbfgsSeq_def, csbfgsmSeq_def,
    csbfgsmMatrix_eq_cbfgsMatrix_sub]

/-- Exact equality between the full S-BFGS-M Hessian sequence `sbfgsmFullSeq` and `cbfgsSeq`
initialized at `A₀ + K 0`. -/
theorem sbfgsmFullSeq_eq_cbfgsSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    sbfgsmFullSeq A₀ K s u k = cbfgsSeq (A₀ + K 0) s u k := by
  rw [sbfgsmFullSeq_eq_bfgsSeq, bfgsSeq_eq_cbfgsSeq hB₀ hcurv]

/-- **Compact Representation of Structured BFGS-Minus ($A_k^{\mathrm{M}}$)**: under positive
definiteness of the initial full Hessian `A₀ + K 0` and positive structured curvature
`0 < s i ⬝ᵥ u i` for all `i < k`,
1. `sbfgsmSeq A₀ K s u k = csbfgsmSeq A₀ K s u k`,
2. the `2k × 2k` middle matrix `cbfgsMiddle (A₀ + K 0) (colMatrix s k) (colMatrix u k)` is
   nonsingular, and
3. the full Hessian `K k + csbfgsmSeq A₀ K s u k` is positive definite. -/
theorem thrm_comp_csbfgsm {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    sbfgsmSeq A₀ K s u k = csbfgsmSeq A₀ K s u k ∧
      IsUnit (cbfgsMiddle (A₀ + K 0) (colMatrix s k) (colMatrix u k)) ∧
      (K k + csbfgsmSeq A₀ K s u k).PosDef := by
  have hcurv_mat : ∀ j : Fin k, 0 < ((colMatrix s k)ᵀ * colMatrix u k) j j := fun j ↦ by
    rw [diag_transpose_colMatrix_mul_colMatrix]
    exact hcurv j.val j.isLt
  exact ⟨sbfgsmSeq_eq_csbfgsmSeq hB₀ hcurv,
    isUnit_cbfgsMiddle hB₀ hcurv_mat,
    posDef_add_csbfgsmMatrix hB₀ hcurv_mat⟩

end CompactSBFGSM

/-! ### Compact Inverse Representation ($H_k^{\mathrm{M}}$) and L-BFGS Bridge -/

section InverseCompactSBFGSM

/-- The `2m × 2m` anti-triangular block middle matrix
`[ (R^U)⁻ᵀ (D^U + Uᵀ H₀ U) (R^U)⁻¹, -(R^U)⁻ᵀ ; -(R^U)⁻¹, 0 ]` of the inverse compact S-BFGS-M
representation. -/
noncomputable def icsbfgsmMiddle {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let G := Sᵀ * U
  let TU := (upperTriPart G)⁻¹
  let DU := diagPart G
  Matrix.fromBlocks (TUᵀ * (DU + Uᵀ * H₀ * U) * TU) (-TUᵀ) (-TU) 0

/-- Definitional unfolding of `icsbfgsmMiddle`. -/
theorem icsbfgsmMiddle_def {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    icsbfgsmMiddle H₀ S U =
      let G := Sᵀ * U
      let TU := (upperTriPart G)⁻¹
      let DU := diagPart G
      Matrix.fromBlocks (TUᵀ * (DU + Uᵀ * H₀ * U) * TU) (-TUᵀ) (-TU) 0 := rfl

/-- Top-left `(inl, inl)` block entry of `icsbfgsmMiddle`. -/
@[simp, grind =]
theorem icsbfgsmMiddle_apply_inl_inl {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) (i j : Fin m) :
    icsbfgsmMiddle H₀ S U (Sum.inl i) (Sum.inl j) =
      ((upperTriPart (Sᵀ * U))⁻¹ᵀ * (diagPart (Sᵀ * U) + Uᵀ * H₀ * U) *
        (upperTriPart (Sᵀ * U))⁻¹) i j := rfl

/-- Top-right `(inl, inr)` block entry of `icsbfgsmMiddle`. -/
@[simp, grind =]
theorem icsbfgsmMiddle_apply_inl_inr {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) (i j : Fin m) :
    icsbfgsmMiddle H₀ S U (Sum.inl i) (Sum.inr j) = -(upperTriPart (Sᵀ * U))⁻¹ᵀ i j := rfl

/-- Bottom-left `(inr, inl)` block entry of `icsbfgsmMiddle`. -/
@[simp, grind =]
theorem icsbfgsmMiddle_apply_inr_inl {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) (i j : Fin m) :
    icsbfgsmMiddle H₀ S U (Sum.inr i) (Sum.inl j) = -(upperTriPart (Sᵀ * U))⁻¹ i j := rfl

/-- Bottom-right `(inr, inr)` block entry of `icsbfgsmMiddle`. -/
@[simp, grind =]
theorem icsbfgsmMiddle_apply_inr_inr {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) (i j : Fin m) :
    icsbfgsmMiddle H₀ S U (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Symmetry of `icsbfgsmMiddle H₀ S U` when `H₀` is symmetric. -/
theorem isSymm_icsbfgsmMiddle {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) :
    (icsbfgsmMiddle H₀ S U).IsSymm := by
  rw [Matrix.IsSymm, icsbfgsmMiddle_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    transpose_diagPart, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hH₀.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- General-window compact inverse representation
`H₀ + [ S, H₀ U ] (icsbfgsmMiddle H₀ S U) [ Sᵀ ; Uᵀ H₀ᵀ ]`. -/
noncomputable def icsbfgsmMatrix {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) : Matrix ι ι ℝ :=
  H₀ + Matrix.fromCols S (H₀ * U) * icsbfgsmMiddle H₀ S U * Matrix.fromRows Sᵀ (Uᵀ * H₀ᵀ)

/-- Definitional unfolding of `icsbfgsmMatrix`. -/
theorem icsbfgsmMatrix_def {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    icsbfgsmMatrix H₀ S U =
      H₀ + Matrix.fromCols S (H₀ * U) * icsbfgsmMiddle H₀ S U * Matrix.fromRows Sᵀ (Uᵀ * H₀ᵀ) :=
  rfl

/-- `icsbfgsmMatrix` written symmetrically with `(Matrix.fromCols S (H₀ * U))ᵀ` on the right. -/
theorem icsbfgsmMatrix_eq_add_mul_transpose {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) :
    icsbfgsmMatrix H₀ S U =
      H₀ + Matrix.fromCols S (H₀ * U) * icsbfgsmMiddle H₀ S U *
        (Matrix.fromCols S (H₀ * U))ᵀ := by
  rw [icsbfgsmMatrix_def, Matrix.transpose_fromCols, Matrix.transpose_mul]

/-- Symmetry of `icsbfgsmMatrix H₀ S U` when `H₀` is symmetric. -/
theorem isSymm_icsbfgsmMatrix {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) :
    (icsbfgsmMatrix H₀ S U).IsSymm := by
  rw [icsbfgsmMatrix_eq_add_mul_transpose]
  refine hH₀.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_icsbfgsmMiddle hH₀ S U).eq, Matrix.mul_assoc]

/-- On an empty window `m = 0`, `icsbfgsmMatrix H₀ S U` equals `H₀`. -/
@[simp, grind =]
theorem icsbfgsmMatrix_fin_zero {ι : Type*} [Fintype ι]
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin 0) ℝ) :
    icsbfgsmMatrix H₀ S U = H₀ := by
  rw [icsbfgsmMatrix_def]
  have hzero :
      Matrix.fromCols S (H₀ * U) * icsbfgsmMiddle H₀ S U * Matrix.fromRows Sᵀ (Uᵀ * H₀ᵀ) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ x.elim Fin.elim0 Fin.elim0
  rw [hzero, add_zero]

/-- Full-history compact inverse S-BFGS-M sequence $H_k^{\mathrm{M}}$ initialized at
$H_0^{\mathrm{M}} = (A_0 + K_0)^{-1}$. -/
noncomputable def icsbfgsmSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  icsbfgsmMatrix (A₀ + K 0)⁻¹ (colMatrix s k) (colMatrix u k)

/-- Definitional unfolding of `icsbfgsmSeq`. -/
theorem icsbfgsmSeq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    icsbfgsmSeq A₀ K s u k = icsbfgsmMatrix (A₀ + K 0)⁻¹ (colMatrix s k) (colMatrix u k) := rfl

/-- Initial iterate `k = 0` of `icsbfgsmSeq` equals `(A₀ + K 0)⁻¹`. -/
@[simp, grind =]
theorem icsbfgsmSeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    icsbfgsmSeq A₀ K s u 0 = (A₀ + K 0)⁻¹ :=
  icsbfgsmMatrix_fin_zero (A₀ + K 0)⁻¹ (colMatrix s 0) (colMatrix u 0)

/-- Exact Sherman–Morrison–Woodbury inverse of `cbfgsMatrix B₀ S U` for any window `S, U` with
positive diagonal curvatures `0 < (Sᵀ * U) j j`. -/
theorem inv_cbfgsMatrix_eq_icsbfgsmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {B₀ : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    (cbfgsMatrix B₀ S U)⁻¹ = icsbfgsmMatrix B₀⁻¹ S U := by
  set H₀ : Matrix ι ι ℝ := B₀⁻¹
  set Ξ : Matrix ι (Fin m ⊕ Fin m) ℝ := cbfgsFactors B₀ S U
  set M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := cbfgsMiddle B₀ S U
  set G : Matrix (Fin m) (Fin m) ℝ := Sᵀ * U
  set R : Matrix (Fin m) (Fin m) ℝ := upperTriPart G
  set D : Matrix (Fin m) (Fin m) ℝ := diagPart G
  have hB₀_symm : B₀.IsSymm := hB₀.isHermitian.isSymm
  have hH₀_symm : H₀.IsSymm := isSymm_nonsing_inv hB₀_symm
  have hB₀_det : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hB₀.det_pos.ne'
  have hB₀_unit : IsUnit B₀ := (Matrix.isUnit_iff_isUnit_det B₀).mpr hB₀_det
  have hM_unit : IsUnit M := isUnit_cbfgsMiddle hB₀ hcurv
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMinv_unit : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hM_det, Matrix.mul_nonsing_inv M hM_det⟩, rfl⟩
  have hnegMinv_unit : IsUnit (-M⁻¹) := hMinv_unit.neg
  have hMinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM_det)
  have hnegMinv_inv : (-M⁻¹)⁻¹ = -M := by rw [inv_neg_eq_neg_inv hMinv_unit, hMinv_inv]
  have hB_pos : (cbfgsMatrix B₀ S U).PosDef := posDef_cbfgsMatrix hB₀ hcurv
  have hB_unit : IsUnit (B₀ + Ξ * (-M⁻¹) * Ξᵀ) := by
    have heq : B₀ + Ξ * (-M⁻¹) * Ξᵀ = cbfgsMatrix B₀ S U := by
      rw [cbfgsMatrix_eq_sub_mul_transpose, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    rw [heq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB_pos.det_pos.ne')
  -- Push `H₀ = B₀⁻¹` through `Ξ = [ B₀ S, U ]`.
  have hH₀Ξ : H₀ * Ξ = Matrix.fromCols S (H₀ * U) := by
    dsimp only [Ξ, H₀]
    rw [cbfgsFactors_def, Matrix.mul_fromCols, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B₀ hB₀_det, Matrix.one_mul]
  have hΞTH₀ : Ξᵀ * H₀ = (Matrix.fromCols S (H₀ * U))ᵀ := by
    rw [← hH₀Ξ, Matrix.transpose_mul, hH₀_symm.eq]
  -- Identify the capacitance matrix `-M + Ξᵀ * H₀ * Ξ`.
  have hCap :
      (-M⁻¹)⁻¹ + Ξᵀ * H₀ * Ξ = Matrix.fromBlocks 0 R Rᵀ (D + Uᵀ * H₀ * U) := by
    rw [hnegMinv_inv, Matrix.mul_assoc, hH₀Ξ]
    dsimp only [Ξ, M]
    rw [transpose_cbfgsFactors, hB₀_symm.eq, Matrix.fromRows_mul_fromCols,
      cbfgsMiddle_def, neg_fromBlocks_eq, Matrix.fromBlocks_add]
    have h11 : -(Sᵀ * B₀ * S) + Sᵀ * B₀ * S = 0 := neg_add_cancel _
    have h12 :
        -strictLowerPart G + Sᵀ * B₀ * (H₀ * U) = R := by
      have hB₀H₀ : Sᵀ * B₀ * (H₀ * U) = G := by
        dsimp only [H₀, G]
        rw [Matrix.mul_assoc Sᵀ B₀ (B₀⁻¹ * U), ← Matrix.mul_assoc B₀ B₀⁻¹ U,
          Matrix.mul_nonsing_inv B₀ hB₀_det, Matrix.one_mul]
      rw [hB₀H₀, neg_add_eq_sub, sub_strictLowerPart_eq_upperTriPart]
    have h21 : -(strictLowerPart G)ᵀ + Uᵀ * S = Rᵀ := by
      have hUS : Uᵀ * S = Gᵀ := by
        dsimp only [G]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hUS, neg_add_eq_sub, ← Matrix.transpose_sub, sub_strictLowerPart_eq_upperTriPart]
    have h22 : - -D + Uᵀ * (H₀ * U) = D + Uᵀ * H₀ * U := by
      rw [neg_neg, Matrix.mul_assoc]
    rw [h11, h12, h21, h22]
  -- Explicitly invert the anti-triangular `2 × 2` block capacitance matrix.
  have hR_unit : IsUnit R := isUnit_upperTriPart_iff.mpr fun j ↦ (hcurv j).ne'
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  set TU : Matrix (Fin m) (Fin m) ℝ := R⁻¹
  have hRTU : R * TU = 1 := Matrix.mul_nonsing_inv R hR_det
  have hRTTUT : Rᵀ * TUᵀ = 1 := by
    have h := congr_arg Matrix.transpose (Matrix.nonsing_inv_mul R hR_det)
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at h
  have hCap_inv :
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) R Rᵀ (D + Uᵀ * H₀ * U))⁻¹ =
        -icsbfgsmMiddle H₀ S U := by
    apply Matrix.inv_eq_right_inv
    rw [icsbfgsmMiddle_def, neg_fromBlocks_eq, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_neg, neg_zero]
    have h21 :
        Rᵀ * -(TUᵀ * (D + Uᵀ * H₀ * U) * TU) + (D + Uᵀ * H₀ * U) * TU = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRTTUT, Matrix.one_mul,
        neg_add_cancel]
    rw [hRTU, h21, hRTTUT, Matrix.fromBlocks_one]
  -- Apply Sherman–Morrison–Woodbury (`Matrix.woodbury_inv_eq_sub_of_isUnit`).
  have hB_rw : cbfgsMatrix B₀ S U = B₀ + Ξ * (-M⁻¹) * Ξᵀ := by
    rw [cbfgsMatrix_eq_sub_mul_transpose, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [hB_rw, Matrix.woodbury_inv_eq_sub_of_isUnit hB₀_unit hnegMinv_unit hB_unit]
  change H₀ - H₀ * Ξ * ((-M⁻¹)⁻¹ + Ξᵀ * H₀ * Ξ)⁻¹ * Ξᵀ * H₀ = icsbfgsmMatrix H₀ S U
  rw [hCap, hCap_inv, hH₀Ξ]
  simp only [Matrix.mul_assoc]
  rw [hΞTH₀]
  simp only [← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
    ← icsbfgsmMatrix_eq_add_mul_transpose]

/-- General-window positive definiteness of `icsbfgsmMatrix H₀ S U` for any positive definite `H₀`
and any window `S, U` with positive diagonal curvatures `0 < (Sᵀ * U) j j`. -/
theorem posDef_icsbfgsmMatrix {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hH₀ : H₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    (icsbfgsmMatrix H₀ S U).PosDef := by
  classical
  have hB₀ : H₀⁻¹.PosDef := hH₀.inv
  have hH₀_det : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hH₀.det_pos.ne'
  have hinv_inv : H₀⁻¹⁻¹ = H₀ := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul H₀ hH₀_det)
  rw [← hinv_inv, ← inv_cbfgsMatrix_eq_icsbfgsmMatrix hB₀ hcurv]
  exact (posDef_cbfgsMatrix hB₀ hcurv).inv

/-- **General-Window Compact Inverse of Structured BFGS-Minus ($H_k^{\mathrm{M}}$)**: for any
positive definite `B₀`, any matrix `Kk`, and any window `S, U` with positive diagonal curvatures
`0 < (Sᵀ * U) j j`, `(Kk + csbfgsmMatrix B₀ Kk S U)⁻¹` equals `icsbfgsmMatrix B₀⁻¹ S U` and is
positive definite. -/
theorem inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {B₀ Kk : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    (Kk + csbfgsmMatrix B₀ Kk S U)⁻¹ = icsbfgsmMatrix B₀⁻¹ S U ∧
      (icsbfgsmMatrix B₀⁻¹ S U).PosDef := by
  rw [csbfgsmMatrix_add_eq_cbfgsMatrix]
  exact ⟨inv_cbfgsMatrix_eq_icsbfgsmMatrix hB₀ hcurv, posDef_icsbfgsmMatrix hB₀.inv hcurv⟩

/-- Two-sided right-inverse identity `(Kk + csbfgsmMatrix B₀ Kk S U) * icsbfgsmMatrix B₀⁻¹ S U =
1`. -/
theorem add_csbfgsmMatrix_mul_icsbfgsmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {B₀ Kk : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    (Kk + csbfgsmMatrix B₀ Kk S U) * icsbfgsmMatrix B₀⁻¹ S U = 1 := by
  rw [← (inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix (Kk := Kk) hB₀ hcurv).1]
  have hpos := posDef_add_csbfgsmMatrix (Kk := Kk) hB₀ hcurv
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')

/-- Two-sided left-inverse identity `icsbfgsmMatrix B₀⁻¹ S U * (Kk + csbfgsmMatrix B₀ Kk S U) =
1`. -/
theorem icsbfgsmMatrix_mul_add_csbfgsmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {B₀ Kk : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    icsbfgsmMatrix B₀⁻¹ S U * (Kk + csbfgsmMatrix B₀ Kk S U) = 1 := by
  rw [← (inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix (Kk := Kk) hB₀ hcurv).1]
  have hpos := posDef_add_csbfgsmMatrix (Kk := Kk) hB₀ hcurv
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')

/-- Strict descent guarantee for the compact inverse S-BFGS-M search direction
`-(icsbfgsmMatrix H₀ S U *ᵥ g)` on any nonzero gradient `g ≠ 0`. -/
theorem dotProduct_neg_icsbfgsmMatrix_mulVec_lt_zero {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ} {g : ι → ℝ}
    (hH₀ : H₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) (hg : g ≠ 0) :
    g ⬝ᵥ (-(icsbfgsmMatrix H₀ S U *ᵥ g)) < 0 := by
  rw [dotProduct_neg]
  have hpos := posDef_icsbfgsmMatrix hH₀ hcurv
  have hgp : 0 < g ⬝ᵥ (icsbfgsmMatrix H₀ S U *ᵥ g) := by
    simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hg
  linarith

/-- **Sequence-Level Compact Inverse of Structured BFGS-Minus ($H_k^{\mathrm{M}}$)**: when
`A₀ + K 0` is positive definite and `0 < s i ⬝ᵥ u i` for all `i < k`, both
`(K k + csbfgsmSeq A₀ K s u k)⁻¹` and `(K k + sbfgsmSeq A₀ K s u k)⁻¹` equal
`icsbfgsmSeq A₀ K s u k`. -/
theorem cor_comp_icsbfgsm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (K k + csbfgsmSeq A₀ K s u k)⁻¹ = icsbfgsmSeq A₀ K s u k ∧
      (K k + sbfgsmSeq A₀ K s u k)⁻¹ = icsbfgsmSeq A₀ K s u k := by
  have hcurv_mat : ∀ j : Fin k, 0 < ((colMatrix s k)ᵀ * colMatrix u k) j j := fun j ↦ by
    rw [diag_transpose_colMatrix_mul_colMatrix]
    exact hcurv j.val j.isLt
  have h1 : (K k + csbfgsmSeq A₀ K s u k)⁻¹ = icsbfgsmSeq A₀ K s u k := by
    rw [csbfgsmSeq_def, icsbfgsmSeq_def]
    exact (inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix hB₀ hcurv_mat).1
  refine ⟨h1, ?_⟩
  rw [sbfgsmSeq_eq_csbfgsmSeq hB₀ hcurv, h1]

/-- Inverse of `sbfgsmFullSeq A₀ K s u k` equals `icsbfgsmSeq A₀ K s u k`. -/
theorem inv_sbfgsmFullSeq_eq_icsbfgsmSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (sbfgsmFullSeq A₀ K s u k)⁻¹ = icsbfgsmSeq A₀ K s u k := by
  rw [sbfgsmFullSeq_def, add_comm]
  exact (cor_comp_icsbfgsm hB₀ hcurv).2

/-- Positive definiteness of `icsbfgsmSeq A₀ K s u k` under positive curvature. -/
theorem posDef_icsbfgsmSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (icsbfgsmSeq A₀ K s u k).PosDef := by
  rw [icsbfgsmSeq_def]
  refine posDef_icsbfgsmMatrix hB₀.inv fun j ↦ ?_
  rw [diag_transpose_colMatrix_mul_colMatrix]
  exact hcurv j.val j.isLt

/-- Single-step inverse BFGS update of `icsbfgsmMatrix H₀ S U` appends `s` to `S` and `u` to `U`.
-/
theorem bfgsInvUpdate_icsbfgsmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ} {s u : ι → ℝ}
    (hH₀ : H₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) (hsu : 0 < s ⬝ᵥ u) :
    Optimization.bfgsInvUpdate (icsbfgsmMatrix H₀ S U) s u =
      icsbfgsmMatrix H₀ (appendCol S s) (appendCol U u) := by
  set B₀ : Matrix ι ι ℝ := H₀⁻¹
  have hB₀ : B₀.PosDef := hH₀.inv
  have hH₀_det : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hH₀.det_pos.ne'
  have hB₀_inv : B₀⁻¹ = H₀ := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul H₀ hH₀_det)
  have hcurv' : ∀ j : Fin (m + 1), 0 < ((appendCol S s)ᵀ * appendCol U u) j j := by
    intro j
    rw [transpose_appendCol_mul_appendCol]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa using hsu
    · simpa using hcurv j'
  have hB_pos : (cbfgsMatrix B₀ S U).PosDef := posDef_cbfgsMatrix hB₀ hcurv
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hsu
  have hus : 0 < u ⬝ᵥ s := dotProduct_comm s u ▸ hsu
  rw [← hB₀_inv, ← inv_cbfgsMatrix_eq_icsbfgsmMatrix hB₀ hcurv,
    ← inv_cbfgsMatrix_eq_icsbfgsmMatrix hB₀ hcurv',
    ← bfgsStep_cbfgsMatrix hB₀ hcurv hsu,
    bfgsStep_eq_bfgsUpdate hB_pos.isHermitian.isSymm s u,
    Optimization.inv_bfgsUpdate hB_pos hs_ne hus]

/-- General-window bridge from `icsbfgsmMatrix H₀ S U` to `Optimization.lbfgsInvMatrix` over the
newest-first list of column pairs of `(S, U)`. -/
theorem icsbfgsmMatrix_eq_lbfgsInvMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} {S U : Matrix ι (Fin m) ℝ}
    (hH₀ : H₀.PosDef) (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) :
    icsbfgsmMatrix H₀ S U =
      Optimization.lbfgsInvMatrix H₀
        ((List.ofFn fun j : Fin m ↦ (fun i ↦ S i j, fun i ↦ U i j)).reverse) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set S₀ : Matrix ι (Fin m) ℝ := S.submatrix id Fin.castSucc
    set U₀ : Matrix ι (Fin m) ℝ := U.submatrix id Fin.castSucc
    set s : ι → ℝ := fun i ↦ S i (Fin.last m)
    set u : ι → ℝ := fun i ↦ U i (Fin.last m)
    have hcurv₀ : ∀ j : Fin m, 0 < (S₀ᵀ * U₀) j j := fun j ↦ by
      simpa [S₀, U₀, Matrix.mul_apply] using hcurv j.castSucc
    have hsu : 0 < s ⬝ᵥ u := by
      simpa [s, u, Matrix.mul_apply, dotProduct] using hcurv (Fin.last m)
    have hS : appendCol S₀ s = S := appendCol_submatrix_castSucc_last S
    have hU : appendCol U₀ u = U := appendCol_submatrix_castSucc_last U
    rw [← hS, ← hU, ← bfgsInvUpdate_icsbfgsmMatrix hH₀ hcurv₀ hsu, ih hcurv₀,
      list_ofFn_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Optimization.lbfgsInvMatrix_cons]
    simp only [appendCol_castSucc, appendCol_last]

/-- Bridge from `icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k)` to
`Optimization.lbfgsInvMatrix` over `((List.range k).map fun i ↦ (s i, u i)).reverse`. -/
theorem icsbfgsmMatrix_colMatrix_eq_lbfgsInvMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₀ : Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k) =
      Optimization.lbfgsInvMatrix B₀⁻¹ (((List.range k).map fun i ↦ (s i, u i)).reverse) := by
  have hcurv_mat : ∀ j : Fin k, 0 < ((colMatrix s k)ᵀ * colMatrix u k) j j := fun j ↦ by
    rw [diag_transpose_colMatrix_mul_colMatrix]
    exact hcurv j.val j.isLt
  rw [icsbfgsmMatrix_eq_lbfgsInvMatrix hB₀.inv hcurv_mat]
  have hlist :
      (List.ofFn fun j : Fin k ↦
          (fun i ↦ colMatrix s k i j, fun i ↦ colMatrix u k i j)) =
        (List.range k).map fun i ↦ (s i, u i) := by
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp
  rw [hlist]

/-- Chronological (`List.foldl`) inverse-BFGS update representation of
`icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k)` starting from `B₀⁻¹`. -/
theorem icsbfgsmMatrix_colMatrix_eq_foldl_bfgsInvUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₀ : Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k) =
      (List.range k).foldl (fun H i ↦ Optimization.bfgsInvUpdate H (s i) (u i)) B₀⁻¹ := by
  rw [icsbfgsmMatrix_colMatrix_eq_lbfgsInvMatrix hB₀ hcurv, Optimization.lbfgsInvMatrix_def,
    List.foldr_reverse, List.foldl_map]

/-- Matrix-vector action of `icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k)` coincides with
Nocedal's matrix-free two-loop recursion `Optimization.lbfgsTwoLoop`. -/
theorem icsbfgsmMatrix_colMatrix_mulVec_eq_lbfgsTwoLoop {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₀ : Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) (q : ι → ℝ) :
    icsbfgsmMatrix B₀⁻¹ (colMatrix s k) (colMatrix u k) *ᵥ q =
      Optimization.lbfgsTwoLoop B₀⁻¹ (((List.range k).map fun i ↦ (s i, u i)).reverse) q := by
  rw [icsbfgsmMatrix_colMatrix_eq_lbfgsInvMatrix hB₀ hcurv,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-! ### Non-Degenerate Two-Step `Fin 2` Witness -/

/-- Concrete two-step (`k = 2`) `Fin 2` witness with non-constant known Hessians `K 0 ≠ K 1 ≠ K 2`
and linearly independent step vectors verifying joint satisfiability of the compact primal and
inverse S-BFGS-M representations. -/
theorem exists_finTwo_csbfgsm_witness :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (s u : ℕ → Fin 2 → ℝ),
      (A₀ + K 0).PosDef ∧
      K 0 ≠ K 1 ∧ K 1 ≠ K 2 ∧
      (∀ i < 2, 0 < s i ⬝ᵥ u i) ∧
      sbfgsmSeq A₀ K s u 2 = csbfgsmSeq A₀ K s u 2 ∧
      (K 2 + csbfgsmSeq A₀ K s u 2)⁻¹ = icsbfgsmSeq A₀ K s u 2 ∧
      (icsbfgsmSeq A₀ K s u 2).PosDef := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) • 1
  let s : ℕ → Fin 2 → ℝ
    | 0 => ![1, 0]
    | _ => ![0, 1]
  let u : ℕ → Fin 2 → ℝ
    | 0 => ![2, 1]
    | _ => ![1, 3]
  have hB₀ : (A₀ + K 0).PosDef := by
    have heq : A₀ + K 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₀, K] <;> norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hK01 : K 0 ≠ K 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [K] at h00
  have hK12 : K 1 ≠ K 2 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [K] at h00
  have hcurv : ∀ i < 2, 0 < s i ⬝ᵥ u i := by
    intro i hi
    interval_cases i <;> simp [s, u, Fin.sum_univ_two, dotProduct]
  refine ⟨A₀, K, s, u, hB₀, hK01, hK12, hcurv,
    (thrm_comp_csbfgsm hB₀ hcurv).1,
    (cor_comp_icsbfgsm hB₀ hcurv).1,
    posDef_icsbfgsmSeq hB₀ hcurv⟩

end InverseCompactSBFGSM

end Papers.arxiv_2208_00057
