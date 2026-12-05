module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.LyapunovPhi
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Block $LDL^T$ Algebra and Lemma 1 (`poly_lyapunovLinearMap_eq_ldlt`)

This module formalizes the block-row and block-diagonal $LDL^T$ matrix algebra and Lemma 1
(`\label{lem1}`, Equation `\label{3.1}`) of Section 3 (`\label{sec:3}`) of `arXiv:2212.02408`.

## Main declarations

- `blockRowFin`, `blockDiagFin`, `blockRowFin_mul_blockDiagFin_mul_transpose`,
  `blockDiagFin_isSymm`: finite block-row and block-diagonal $LDL^T$ algebra.
- `blockRow2`, `blockDiag2`, `blockRow3`, `blockRow3Step`, `blockDiag3Step`,
  `blockRow2_mul_blockDiag2_mul_transpose`, `blockRow3Step_mul_blockDiag3Step_mul_transpose`,
  `blockDiag2_isSymm`, `blockDiag3Step_isSymm`: 2-block and 3-block $LDL^T$ updates
  (`\label{3.7}`).
- `krylovBlockRow`, `hankelBinomGamma`, `hankelBinomGamma_isSymm`,
  `poly_lyapunovLinearMap_eq_ldlt`: Lemma 1 (`\label{lem1}`, Eq. `\label{3.1}`).

## Source correspondence

- `arXiv:2212.02408`, Section 3 (`\label{sec:3}`): Equation `\label{3.0}`, Lemma 1
  (`\label{lem1}`, Equation `\label{3.1}`), and the 3-block identity behind `\label{3.7}`.
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix Kronecker

section BlockLDLT

/-- Horizontal concatenation of `k` matrix blocks `L i : Matrix n (Fin (r i)) R`. -/
def blockRowFin {n : Type*} {k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (L : ∀ i : Fin k, Matrix n (Fin (r i)) R) :
    Matrix n (Σ i : Fin k, Fin (r i)) R :=
  Matrix.of fun row ⟨i, col⟩ ↦ L i row col

/-- Block-diagonal matrix with square blocks `D i : Matrix (Fin (r i)) (Fin (r i)) R`. -/
def blockDiagFin {k : ℕ} {r : Fin k → ℕ} {R : Type*} [Zero R] [DecidableEq (Fin k)]
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R) :
    Matrix (Σ i : Fin k, Fin (r i)) (Σ i : Fin k, Fin (r i)) R :=
  Matrix.blockDiagonal' D

theorem blockRowFin_def {n : Type*} {k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (L : ∀ i : Fin k, Matrix n (Fin (r i)) R) :
    blockRowFin L = Matrix.of fun row ⟨i, col⟩ ↦ L i row col := by rfl

theorem blockDiagFin_def {k : ℕ} {r : Fin k → ℕ} {R : Type*} [Zero R] [DecidableEq (Fin k)]
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R) :
    blockDiagFin D = Matrix.blockDiagonal' D := by rfl

@[simp]
theorem blockRowFin_apply {n : Type*} {k : ℕ} {r : Fin k → ℕ} {R : Type*}
    (L : ∀ i : Fin k, Matrix n (Fin (r i)) R) (row : n) (ic : Σ i : Fin k, Fin (r i)) :
    blockRowFin L row ic = L ic.1 row ic.2 := by rfl

@[simp]
theorem blockDiagFin_apply_same {k : ℕ} {r : Fin k → ℕ} {R : Type*} [Zero R] [DecidableEq (Fin k)]
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R) (i : Fin k) (c d : Fin (r i)) :
    blockDiagFin D ⟨i, c⟩ ⟨i, d⟩ = D i c d := by
  simp [blockDiagFin, Matrix.blockDiagonal'_apply]

theorem blockDiagFin_apply_of_ne {k : ℕ} {r : Fin k → ℕ} {R : Type*} [Zero R]
    [DecidableEq (Fin k)] (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R) {i j : Fin k}
    (hij : i ≠ j) (c : Fin (r i)) (d : Fin (r j)) :
    blockDiagFin D ⟨i, c⟩ ⟨j, d⟩ = 0 := by
  simp [blockDiagFin, Matrix.blockDiagonal'_apply, hij]

/-- Fundamental block-sum identity for finite block-row and block-diagonal $LDL^T$ products. -/
theorem blockRowFin_mul_blockDiagFin_mul_transpose {n : Type*} {k : ℕ} {r : Fin k → ℕ}
    {R : Type*} [Semiring R] [DecidableEq (Fin k)]
    (L : ∀ i : Fin k, Matrix n (Fin (r i)) R)
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R) :
    blockRowFin L * blockDiagFin D * (blockRowFin L)ᵀ =
      ∑ i : Fin k, L i * D i * (L i)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Fintype.sum_sigma,
    blockRowFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [blockDiagFin_apply_same]
  · intro j _ hji
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [blockDiagFin_apply_of_ne D hji, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Symmetry of a finite block-diagonal matrix whose diagonal blocks are symmetric. -/
theorem blockDiagFin_isSymm {k : ℕ} {r : Fin k → ℕ} {R : Type*} [Zero R] [DecidableEq (Fin k)]
    {D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) R}
    (hD : ∀ i, (D i).IsSymm) : (blockDiagFin D).IsSymm := by
  ext ⟨i, c⟩ ⟨j, d⟩
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [blockDiagFin_apply_same, blockDiagFin_apply_same]
    exact congr_fun (congr_fun (hD i).eq c) d
  · rw [blockDiagFin_apply_of_ne D hij, blockDiagFin_apply_of_ne D (Ne.symm hij)]

/-- Horizontal concatenation `[L₁, L₂]` of two matrix blocks with identical row index. -/
def blockRow2 {n r₁ r₂ R : Type*} (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R) :
    Matrix n (r₁ ⊕ r₂) R :=
  Matrix.of fun row ↦ Sum.elim (L₁ row) (L₂ row)

/-- Block-diagonal matrix `diag(D₁, D₂)` built via `Matrix.fromBlocks`. -/
def blockDiag2 {r₁ r₂ R : Type*} [Zero R] (D₁ : Matrix r₁ r₁ R) (D₂ : Matrix r₂ r₂ R) :
    Matrix (r₁ ⊕ r₂) (r₁ ⊕ r₂) R :=
  Matrix.fromBlocks D₁ 0 0 D₂

theorem blockRow2_def {n r₁ r₂ R : Type*} (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R) :
    blockRow2 L₁ L₂ = Matrix.of fun row ↦ Sum.elim (L₁ row) (L₂ row) := by rfl

@[simp]
theorem blockRow2_apply_inl {n r₁ r₂ R : Type*} (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R)
    (row : n) (j : r₁) :
    blockRow2 L₁ L₂ row (Sum.inl j) = L₁ row j := by rfl

@[simp]
theorem blockRow2_apply_inr {n r₁ r₂ R : Type*} (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R)
    (row : n) (j : r₂) :
    blockRow2 L₁ L₂ row (Sum.inr j) = L₂ row j := by rfl

theorem blockDiag2_def {r₁ r₂ R : Type*} [Zero R] (D₁ : Matrix r₁ r₁ R) (D₂ : Matrix r₂ r₂ R) :
    blockDiag2 D₁ D₂ = Matrix.fromBlocks D₁ 0 0 D₂ := by rfl

/-- Two-block $LDL^T$ concatenation identity:
`[L₁, L₂] diag(D₁, D₂) [L₁, L₂]ᵀ = L₁ D₁ L₁ᵀ + L₂ D₂ L₂ᵀ`. -/
theorem blockRow2_mul_blockDiag2_mul_transpose {n r₁ r₂ R : Type*} [Semiring R]
    [Fintype r₁] [Fintype r₂]
    (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R)
    (D₁ : Matrix r₁ r₁ R) (D₂ : Matrix r₂ r₂ R) :
    blockRow2 L₁ L₂ * blockDiag2 D₁ D₂ * (blockRow2 L₁ L₂)ᵀ =
      L₁ * D₁ * L₁ᵀ + L₂ * D₂ * L₂ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, blockRow2_apply_inl, blockRow2_apply_inr, blockDiag2_def,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]

/-- Symmetry of `blockDiag2 D₁ D₂` when `D₁` and `D₂` are symmetric. -/
theorem blockDiag2_isSymm {r₁ r₂ R : Type*} [Zero R]
    {D₁ : Matrix r₁ r₁ R} {D₂ : Matrix r₂ r₂ R}
    (h₁ : D₁.IsSymm) (h₂ : D₂.IsSymm) : (blockDiag2 D₁ D₂).IsSymm := by
  simp only [Matrix.IsSymm, blockDiag2_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    h₁.eq, h₂.eq]

/-- Horizontal concatenation `[L₁, L₂, L₃]` of three matrix blocks. -/
def blockRow3 {n r₁ r₂ r₃ R : Type*}
    (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R) (L₃ : Matrix n r₃ R) :
    Matrix n (r₁ ⊕ (r₂ ⊕ r₃)) R :=
  blockRow2 L₁ (blockRow2 L₂ L₃)

/-- Three-block horizontal factor `[L, L', A * L']` appearing in Equation `\label{3.7}`. -/
def blockRow3Step {n r r' R : Type*} [Semiring R] [Fintype n]
    (L : Matrix n r R) (L' : Matrix n r' R) (A : Matrix n n R) :
    Matrix n (r ⊕ (r' ⊕ r')) R :=
  blockRow3 L L' (A * L')

/-- Three-block middle factor from Equation `\label{3.7}`:
`[[c • D, 0, 0], [0, 0, D'], [0, D', 0]]`. -/
def blockDiag3Step {r r' R : Type*} [Semiring R]
    (c : R) (D : Matrix r r R) (D' : Matrix r' r' R) :
    Matrix (r ⊕ (r' ⊕ r')) (r ⊕ (r' ⊕ r')) R :=
  blockDiag2 (c • D) (Matrix.fromBlocks 0 D' D' 0)

theorem blockRow3_def {n r₁ r₂ r₃ R : Type*}
    (L₁ : Matrix n r₁ R) (L₂ : Matrix n r₂ R) (L₃ : Matrix n r₃ R) :
    blockRow3 L₁ L₂ L₃ = blockRow2 L₁ (blockRow2 L₂ L₃) := by rfl

theorem blockRow3Step_def {n r r' R : Type*} [Semiring R] [Fintype n]
    (L : Matrix n r R) (L' : Matrix n r' R) (A : Matrix n n R) :
    blockRow3Step L L' A = blockRow3 L L' (A * L') := by rfl

theorem blockDiag3Step_def {r r' R : Type*} [Semiring R]
    (c : R) (D : Matrix r r R) (D' : Matrix r' r' R) :
    blockDiag3Step c D D' = blockDiag2 (c • D) (Matrix.fromBlocks 0 D' D' 0) := by rfl

/-- Three-block Lyapunov congruence identity from Equation `\label{3.7}`:
`[L, L', A L'] diag(c D, [[0, D'], [D', 0]]) [L, L', A L']ᵀ =
  c • (L D Lᵀ) + (A (L' D' L'ᵀ) + (L' D' L'ᵀ) Aᵀ)`. -/
theorem blockRow3Step_mul_blockDiag3Step_mul_transpose {n r r' R : Type*} [CommSemiring R]
    [Fintype n] [Fintype r] [Fintype r']
    (L : Matrix n r R) (L' : Matrix n r' R) (A : Matrix n n R)
    (c : R) (D : Matrix r r R) (D' : Matrix r' r' R) :
    blockRow3Step L L' A * blockDiag3Step c D D' * (blockRow3Step L L' A)ᵀ =
      c • (L * D * Lᵀ) + (A * (L' * D' * L'ᵀ) + (L' * D' * L'ᵀ) * Aᵀ) := by
  rw [blockRow3Step_def, blockRow3_def, blockDiag3Step_def, blockRow2_mul_blockDiag2_mul_transpose]
  congr 1
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, blockRow2_apply_inl, blockRow2_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add]
    refine congr_arg₂ (· + ·) ?_ ?_
    · simp only [Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ ?_
      ring
    · conv_lhs =>
        arg 2; ext a₂
        rw [Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      ring

/-- Symmetry of `blockDiag3Step c D D'` when `D` and `D'` are symmetric. -/
theorem blockDiag3Step_isSymm {r r' R : Type*} [CommSemiring R]
    {c : R} {D : Matrix r r R} {D' : Matrix r' r' R}
    (hD : D.IsSymm) (hD' : D'.IsSymm) : (blockDiag3Step c D D').IsSymm := by
  rw [blockDiag3Step_def]
  refine blockDiag2_isSymm ?_ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_smul, hD.eq]
  · simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hD'.eq]

end BlockLDLT

section Lemma1

/-- Krylov block-row matrix `[L, A L, ..., A^m L]` from Lemma 1 (`\label{lem1}`). -/
def krylovBlockRow {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {R : Type*} [Semiring R]
    (m : ℕ) (A : Matrix n n R) (L : Matrix n (Fin r) R) :
    Matrix n (Fin (m + 1) × Fin r) R :=
  Matrix.of fun row ⟨i, col⟩ ↦ (A ^ (i : ℕ) * L) row col

theorem krylovBlockRow_def {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {R : Type*}
    [Semiring R] (m : ℕ) (A : Matrix n n R) (L : Matrix n (Fin r) R) :
    krylovBlockRow m A L = Matrix.of fun row ⟨i, col⟩ ↦ (A ^ (i : ℕ) * L) row col := by rfl

@[simp]
theorem krylovBlockRow_apply {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {R : Type*}
    [Semiring R] (m : ℕ) (A : Matrix n n R) (L : Matrix n (Fin r) R)
    (row : n) (ic : Fin (m + 1) × Fin r) :
    krylovBlockRow m A L row ic = (A ^ (ic.1 : ℕ) * L) row ic.2 := by rfl

/-- Hankel binomial coefficient matrix `\Gamma` from Lemma 1 (`\label{lem1}`):
`\Gamma_{i,j} = a_{i+j} \binom{i+j}{i}` for `i + j ≤ m`, and `0` otherwise. -/
def hankelBinomGamma {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) ≤ m then
      a ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R)
    else 0

theorem hankelBinomGamma_def {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) :
    hankelBinomGamma m a =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if (i : ℕ) + (j : ℕ) ≤ m then
          a ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R)
        else 0 := by rfl

theorem hankelBinomGamma_apply {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R)
    (i j : Fin (m + 1)) :
    hankelBinomGamma m a i j =
      if (i : ℕ) + (j : ℕ) ≤ m then
        a ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R)
      else 0 := by rfl

/-- Symmetry of the Hankel binomial matrix `hankelBinomGamma m a`. -/
theorem hankelBinomGamma_isSymm {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) :
    (hankelBinomGamma m a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hankelBinomGamma_apply]
  have hadd : (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) := Nat.add_comm _ _
  simp only [hadd]
  split_ifs with h
  · have hch : ((i : ℕ) + (j : ℕ)).choose (i : ℕ) = ((i : ℕ) + (j : ℕ)).choose (j : ℕ) := by
      have hs := Nat.choose_symm (Nat.le_add_right (j : ℕ) (i : ℕ))
      rw [Nat.add_sub_cancel_left] at hs
      rw [hadd] at hs
      exact hs
    rw [hch]
  · rfl

private lemma sum_range_triangular {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), f i (k - i) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if i + j ≤ m then f i j else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : ∀ i ∈ Finset.range (m + 2),
        (∑ j ∈ Finset.range (m + 2), if i + j ≤ m + 1 then f i j else 0) =
          (∑ j ∈ Finset.range (m + 2), if i + j ≤ m then f i j else 0) +
            (∑ j ∈ Finset.range (m + 2), if i + j = m + 1 then f i j else 0) := by
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hle : i + j ≤ m
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
      · by_cases heq1 : i + j = m + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1)), zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (heq1 h)), add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      have hlast :
          (∑ j ∈ Finset.range (m + 2), if m + 1 + j ≤ m then f (m + 1) j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Finset.sum_eq_single (m + 1 - i)]
      · split_ifs <;> [rfl; omega]
      · intro j _ hjne
        split_ifs <;> [omega; rfl]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega

private lemma sum_prod_quad {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (f : α → β → R) (g : α → α → β → β → R) (h : α → β → R) :
    (∑ jd : α × β, (∑ ic : α × β, f ic.1 ic.2 * g ic.1 jd.1 ic.2 jd.2) * h jd.1 jd.2) =
      ∑ i : α, ∑ j : α, ∑ c : β, ∑ d : β, f i c * g i j c d * h j d := by
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- **Lemma 1** (`\label{lem1}`, Equation `\label{3.1}`):
$P_m(\mathcal{L}_A)[L D L^T] = \widetilde{L} (\Gamma \otimes D) \widetilde{L}^T$. -/
theorem poly_lyapunovLinearMap_eq_ldlt {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) (A : Matrix n n R)
    (L : Matrix n (Fin r) R) (D : Matrix (Fin r) (Fin r) R) :
    ∑ k ∈ Finset.range (m + 1), a k • ((lyapunovLinearMap A ^ k) (L * D * Lᵀ)) =
      krylovBlockRow m A L * (hankelBinomGamma m a ⊗ₖ D) * (krylovBlockRow m A L)ᵀ := by
  ext row col
  simp only [Matrix.sum_apply, Matrix.smul_apply, lyapunovLinearMap_pow_apply,
    Finset.smul_sum, smul_smul, smul_eq_mul]
  have hterm : ∀ (p q : ℕ),
      (A ^ p * (L * D * Lᵀ) * (A ^ q)ᵀ) row col =
        ((A ^ p * L) * D * (A ^ q * L)ᵀ) row col := by
    intro p q
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hLHS :
      (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1),
        a k * (k.choose i : R) * (A ^ i * (L * D * Lᵀ) * (A ^ (k - i))ᵀ) row col) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if i + j ≤ m then
          (a (i + j) * ((i + j).choose i : R)) * ((A ^ i * L) * D * (A ^ j * L)ᵀ) row col
        else 0 := by
    have h1 := sum_range_triangular m (fun p q ↦
      (a (p + q) * ((p + q).choose p : R)) * ((A ^ p * L) * D * (A ^ q * L)ᵀ) row col)
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_of_le hik, hterm]
  rw [hLHS]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range (m + 1),
    if i + j ≤ m then
      a (i + j) * ((i + j).choose i : R) * ((A ^ i * L) * D * (A ^ j * L)ᵀ) row col
    else 0)]
  have hRHS :
      (krylovBlockRow m A L * (hankelBinomGamma m a ⊗ₖ D) * (krylovBlockRow m A L)ᵀ) row col =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ c : Fin r, ∑ d : Fin r,
          (A ^ (i : ℕ) * L) row c * (hankelBinomGamma m a i j * D c d) *
            (A ^ (j : ℕ) * L) col d := by
    rw [Matrix.mul_apply]
    conv_lhs =>
      arg 2; ext jd
      rw [Matrix.mul_apply]
    simpa only [krylovBlockRow_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply] using
      sum_prod_quad
        (fun (i : Fin (m + 1)) (c : Fin r) ↦ (A ^ (i : ℕ) * L) row c)
        (fun i j c d ↦ hankelBinomGamma m a i j * D c d)
        (fun j d ↦ (A ^ (j : ℕ) * L) col d)
  rw [hRHS]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    if (i : ℕ) + j ≤ m then
      a ((i : ℕ) + j) * (((i : ℕ) + j).choose (i : ℕ) : R) *
        ((A ^ (i : ℕ) * L) * D * (A ^ j * L)ᵀ) row col
    else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hankelBinomGamma_apply, ite_mul, zero_mul]
  split_ifs with hle
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ ?_
    ring
  · simp

end Lemma1

end Papers.arxiv_2212_02408
