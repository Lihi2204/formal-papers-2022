module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2211_10482.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structured Linear Algebra & Matrix Structure Encodings (`arXiv:2211.10482`)

This module formalizes the structured linear algebra background, overview decomposition, and
STUR matrix structure representations of *Compiling Structured Tensor Algebra* (`arXiv:2211.10482`):

- Section 2 (`fig:structla`, `main.tex:176-258`): matrix structure predicates ($\mathcal{S}$,
  $\mathcal{D}$, $\mathcal{R}_r$, $\mathcal{C}_c$, $\mathcal{H}_{r,c}$, $\mathcal{Z}$), all 10
  structure inference rules, and Equations (1)–(2) for Kronecker products of diagonal matrices
  (`kronecker_diagonal_entry`, `main.tex:166-172`).
- Section 3 (`main.tex:264-354`): block decomposition of the polynomial regression degree-2
  covariance matrix $\Sigma(\mathbf{x}) = \mathbf{x} \otimes \mathbf{x}$, generalized symmetry of
  its degree-2/3/4 interaction blocks, and the exact unique-element count ($65$ for $n = 4$
  features in a $20 \times 20$ matrix, `polyReg2_unique_count_n4`).
- Section 4 (`fig:structureIR`, `main.tex:507-514, 572-618`): verified `ReductionSolution`
  constructions for every well-known matrix structure ($\mathcal{Z}$, $\mathcal{G}$,
  $\mathcal{H}_{n_1,n_2}$, $\mathcal{D}$, $\mathcal{R}_r$, $\mathcal{C}_c$, $\mathcal{S}$) and
  for the identical-row matrix example.
-/

public section

namespace Papers.arxiv_2211_10482

open scoped Matrix Kronecker

section StructuredLinearAlgebra

/-- Diagonal matrix structure $\mathcal{D}$ (`fig:structla`, `main.tex:185`): all off-diagonal
entries vanish. -/
@[expose] public def IsDiagonal {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j = 0

public theorem isDiagonal_iff {ι : Type*} (A : Matrix ι ι ℝ) :
    IsDiagonal A ↔ ∀ i j, i ≠ j → A i j = 0 := by rfl

/-- Row-matrix structure $\mathcal{R}_r$ (`fig:structla`, `main.tex:186`): non-zeros occur only in
row `r`. -/
@[expose] public def IsRowOnly {ι κ : Type*} (r : ι) (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, i ≠ r → A i j = 0

public theorem isRowOnly_iff {ι κ : Type*} (r : ι) (A : Matrix ι κ ℝ) :
    IsRowOnly r A ↔ ∀ i j, i ≠ r → A i j = 0 := by rfl

/-- Column-matrix structure $\mathcal{C}_c$ (`fig:structla`, `main.tex:187`): non-zeros occur only
in column `c`. -/
@[expose] public def IsColOnly {ι κ : Type*} (c : κ) (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, j ≠ c → A i j = 0

public theorem isColOnly_iff {ι κ : Type*} (c : κ) (A : Matrix ι κ ℝ) :
    IsColOnly c A ↔ ∀ i j, j ≠ c → A i j = 0 := by rfl

/-- Single-entry matrix structure $\mathcal{H}_{r,c}$ (`fig:structla`, `main.tex:188`): non-zeros
occur only at position `(r, c)`. -/
@[expose] public def IsSingleEntry {ι κ : Type*} (r : ι) (c : κ) (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, (i ≠ r ∨ j ≠ c) → A i j = 0

public theorem isSingleEntry_iff {ι κ : Type*} (r : ι) (c : κ) (A : Matrix ι κ ℝ) :
    IsSingleEntry r c A ↔ ∀ i j, (i ≠ r ∨ j ≠ c) → A i j = 0 := by rfl

/-- All-zeros matrix structure $\mathcal{Z}$ (`fig:structla`, `main.tex:189`). -/
@[expose] public def IsZeroMatrix {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  A = 0

public theorem isZeroMatrix_iff {ι κ : Type*} (A : Matrix ι κ ℝ) :
    IsZeroMatrix A ↔ A = 0 := by rfl

/-- Figure 2 Rule 1 (`main.tex:194-196`): for a column-only matrix `e : C_n`, `e * eᵀ` is
symmetric (`S`) and equals the outer product of column `n` with itself. -/
public theorem mul_transpose_of_colOnly {ι κ : Type*} [Fintype κ] {c : κ}
    {A : Matrix ι κ ℝ} (hA : IsColOnly c A) :
    (A * Aᵀ).IsSymm ∧ ∀ i j, (A * Aᵀ) i j = A i c * A j c := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · simp
    · intro k _ hkc
      simp [hA i k hkc]
    · intro hc
      exact absurd (Finset.mem_univ c) hc

/-- Figure 2 Rule 2 (`main.tex:199-201`): if `e₁ : C_n`, `e₂ : R_m`, and `n ≠ m`, then
`e₁ * e₂ : Z` (all zeros). -/
public theorem mul_isZero_of_colOnly_rowOnly_ne {ι κ μ : Type*} [Fintype κ]
    {n m : κ} {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : IsColOnly n A) (hB : IsRowOnly m B) (hnm : n ≠ m) :
    IsZeroMatrix (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkn : k = n
  · subst hkn
    simp [hB k j hnm]
  · simp [hA i k hkn]

/-- Figure 2 Rule 3 (`main.tex:205-207`): if `e₁ : C_n` and `e₂ : R_n`, then `e₁ * e₂` is the
rank-1 outer product of column `n` of `e₁` with row `n` of `e₂` (general dense structure `G`). -/
public theorem mul_colOnly_rowOnly_eq_outer {ι κ μ : Type*} [Fintype κ]
    {n : κ} {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : IsColOnly n A) (hB : IsRowOnly n B) :
    ∀ i j, (A * B) i j = A i n * B n j := by
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single n]
  · intro k _ hkn
    simp [hA i k hkn, hB k j hkn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Sharpness witness for Figure 2 Rule 3: a `C_0` matrix times an `R_0` matrix can have every
entry nonzero (dense `G`). -/
public theorem mul_colOnly_rowOnly_dense_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      IsColOnly 0 A ∧ IsRowOnly 0 B ∧ ∀ i j, (A * B) i j = 1 := by
  refine ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0,
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i j hj
    simp [hj]
  · intro i j hi
    simp [hi]
  · intro i j
    simp [Matrix.mul_apply]

/-- Figure 2 Rule 4 (`main.tex:210-212`): if `e₁ : R_n` and `e₂ : C_m`, then
`e₁ * e₂ : H_{n, m}`. -/
public theorem mul_isSingleEntry_of_rowOnly_colOnly {ι κ μ : Type*} [Fintype κ]
    {n : ι} {m : μ} {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : IsRowOnly n A) (hB : IsColOnly m B) :
    IsSingleEntry n m (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases hij with hi | hj
  · simp [hA i k hi]
  · simp [hB k j hj]

/-- Figure 2 Rule 5 (`main.tex:216-218`): if `e₁ : R_n` and `e₂ : R_m`, then `e₁ * e₂ : R_n`
with row `n` equal to `A n m * B m j`. -/
public theorem mul_isRowOnly_of_rowOnly_rowOnly {ι κ μ : Type*} [Fintype κ]
    {n : ι} {m : κ} {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : IsRowOnly n A) (hB : IsRowOnly m B) :
    IsRowOnly n (A * B) ∧ ∀ j, (A * B) n j = A n m * B m j := by
  refine ⟨?_, fun j ↦ ?_⟩
  · intro i j hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hA i k hi]
  · rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · intro k _ hkm
      simp [hB k j hkm]
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-- Figure 2 Rule 6 (`main.tex:221-223`): if `e₁ : C_n` and `e₂ : C_m`, then `e₁ * e₂ : C_m`
with column `m` equal to `A i n * B n m`. -/
public theorem mul_isColOnly_of_colOnly_colOnly {ι κ μ : Type*} [Fintype κ]
    {n : κ} {m : μ} {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : IsColOnly n A) (hB : IsColOnly m B) :
    IsColOnly m (A * B) ∧ ∀ i, (A * B) i m = A i n * B n m := by
  refine ⟨?_, fun i ↦ ?_⟩
  · intro i j hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hB k j hj]
  · rw [Matrix.mul_apply, Finset.sum_eq_single n]
    · intro k _ hkn
      simp [hA i k hkn]
    · intro hn
      exact absurd (Finset.mem_univ n) hn

/-- Figure 2 Rule 7 (`main.tex:229-231`): the Hadamard product of a diagonal matrix with any
matrix (in particular another diagonal matrix) is diagonal. -/
public theorem hadamard_isDiagonal {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : IsDiagonal A) :
    IsDiagonal (A ⊙ B) := by
  intro i j hij
  simp [Matrix.hadamard_apply, hA i j hij]

/-- Figure 2 Rule 8 (`main.tex:235-237`) and Equations (1)–(2) (`main.tex:166-172`): the
Kronecker product of two diagonal matrices is diagonal. -/
public theorem kronecker_isDiagonal {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : IsDiagonal A) (hB : IsDiagonal B) :
    IsDiagonal (A ⊗ₖ B) := by
  intro p q hpq
  rw [Matrix.kroneckerMap_apply]
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := by
      intro h2
      exact hpq (Prod.ext h1 h2)
    simp [hB p.2 q.2 h2]
  · simp [hA p.1 q.1 h1]

/-- Equation (2) (`main.tex:171`): diagonal entries of the Kronecker product of two diagonal
matrices satisfy `(A ⊗ₖ B) (r, v) (r, v) = A r r * B v v`. -/
public theorem kronecker_diagonal_entry {ι κ : Type*} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (r : ι) (v : κ) :
    (A ⊗ₖ B) (r, v) (r, v) = A r r * B v v :=
  Matrix.kroneckerMap_apply _ A B (r, v) (r, v)

/-- Figure 2 Rule 9 (`main.tex:244-246`): the matrix product of two diagonal matrices is
diagonal. -/
public theorem mul_isDiagonal {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsDiagonal A) (hB : IsDiagonal B) :
    IsDiagonal (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    simp [hB i j hij]
  · simp [hA i k hik]

/-- Figure 2 Rule 10 (`main.tex:249-251`): the direct sum `fromBlocks A 0 0 B` of two diagonal
matrices is diagonal. -/
public theorem directSum_isDiagonal {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : IsDiagonal A) (hB : IsDiagonal B) :
    IsDiagonal (Matrix.fromBlocks A 0 0 B) := by
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
      simpa using hA i j hij
    | inr j => simp
  | inr i =>
    cases y with
    | inl j => simp
    | inr j =>
      have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inr h)
      simpa using hB i j hij

end StructuredLinearAlgebra

section PolyRegressionDegree2

/-- Augmented feature vector `x = f ⊕ vec(f ⊗ f)` for polynomial regression degree-2
(`main.tex:313`). -/
@[expose] public def polyReg2Feature {n : ℕ} (f : Fin n → ℝ) : Fin n ⊕ (Fin n × Fin n) → ℝ :=
  Sum.elim f (fun p ↦ f p.1 * f p.2)

@[simp]
public theorem polyReg2Feature_inl {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    polyReg2Feature f (Sum.inl i) = f i := by rfl

@[simp]
public theorem polyReg2Feature_inr {n : ℕ} (f : Fin n → ℝ) (p : Fin n × Fin n) :
    polyReg2Feature f (Sum.inr p) = f p.1 * f p.2 := by rfl

/-- Degree-2 interaction block `M1 = f ⊗ f` (`main.tex:345`). -/
@[expose] public def polyReg2M1 {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ f i * f j

public theorem polyReg2M1_apply {n : ℕ} (f : Fin n → ℝ) (i j : Fin n) :
    polyReg2M1 f i j = f i * f j := by rfl

/-- Degree-3 interaction block `M2 = f ⊗ vec(f ⊗ f)` (`main.tex:346`). -/
@[expose] public def polyReg2M2 {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun i p ↦ f i * (f p.1 * f p.2)

public theorem polyReg2M2_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (p : Fin n × Fin n) :
    polyReg2M2 f i p = f i * (f p.1 * f p.2) := by rfl

/-- Degree-4 interaction block `M3 = vec(f ⊗ f) ⊗ vec(f ⊗ f)` (`main.tex:347`). -/
@[expose] public def polyReg2M3 {n : ℕ} (f : Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ (f p.1 * f p.2) * (f q.1 * f q.2)

public theorem polyReg2M3_apply {n : ℕ} (f : Fin n → ℝ) (p q : Fin n × Fin n) :
    polyReg2M3 f p q = (f p.1 * f p.2) * (f q.1 * f q.2) := by rfl

/-- Section 3 covariance decomposition (`main.tex:321-349`): the covariance matrix
`Σ(x) = x ⊗ x` equals the `2 × 2` block matrix with blocks `M1, M2, M2ᵀ, M3`, justifying the
coarse-grained elimination of the redundant degree-3 block `vec(f ⊗ f) ⊗ f = M2ᵀ`. -/
public theorem polyReg2_covariance_block_decomp {n : ℕ} (f : Fin n → ℝ) :
    Matrix.of (fun a b ↦ polyReg2Feature f a * polyReg2Feature f b) =
      Matrix.fromBlocks (polyReg2M1 f) (polyReg2M2 f) (polyReg2M2 f)ᵀ (polyReg2M3 f) := by
  ext a b
  cases a <;> cases b <;>
    simp [polyReg2Feature, polyReg2M1, polyReg2M2, polyReg2M3, mul_comm]

/-- Generalized symmetry of `M1`, `M2`, `M3`: entries are invariant under permuting the feature
indices (`main.tex:272-274`). -/
public theorem polyReg2M2_symm_swap12 {n : ℕ} (f : Fin n → ℝ) (i j k : Fin n) :
    polyReg2M2 f i (j, k) = polyReg2M2 f j (i, k) := by
  simp only [polyReg2M2, Matrix.of_apply]
  ring

public theorem polyReg2M2_symm_swap23 {n : ℕ} (f : Fin n → ℝ) (i j k : Fin n) :
    polyReg2M2 f i (j, k) = polyReg2M2 f i (k, j) := by
  simp only [polyReg2M2, Matrix.of_apply]
  ring

public theorem polyReg2M3_symm_swap13 {n : ℕ} (f : Fin n → ℝ) (i j k l : Fin n) :
    polyReg2M3 f (i, j) (k, l) = polyReg2M3 f (k, j) (i, l) := by
  simp only [polyReg2M3, Matrix.of_apply]
  ring

/-- Unique-element sets of degree-2, degree-3, and degree-4 symmetric interaction tensors
(`main.tex:266, 274`): for `n = 4` features, the `20 × 20` covariance matrix contains exactly
`10 + 20 + 35 = 65` unique sorted interaction tuples. -/
public theorem polyReg2_unique_count_n4 :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≤ p.2).card +
      (Finset.univ.filter fun p : Fin 4 × Fin 4 × Fin 4 ↦ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2).card +
      (Finset.univ.filter fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2).card = 65 := by
  decide

end PolyRegressionDegree2

section MatrixStructureSolutions

/-- Flatten a matrix `A : Matrix ι κ ℝ` into a 2-way tensor `ι × κ → ℝ`. -/
@[expose] public def matrixToTensor {ι κ : Type*} (A : Matrix ι κ ℝ) : ι × κ → ℝ :=
  fun p ↦ A p.1 p.2

public theorem matrixToTensor_apply {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    matrixToTensor A (i, j) = A i j := by
  rfl

private def diagZeroRedSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℝ) (u : ι → ℝ) (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hsupp : ∀ i, T i ≠ 0 → u i = 1) :
    ReductionSolution T where
  R := Matrix.diagonal u
  P := Matrix.diagonal u
  isPartialInj_R := (isCoordProj_diagonal hu).isPartialInjRel
  isCoordProj_P := isCoordProj_diagonal hu
  reconstruct := by
    ext i
    simp only [Matrix.mulVec_diagonal]
    by_cases hT : T i = 0
    · simp [hT]
    · simp [hsupp i hT]
  proj_comp_recon := (isCoordProj_diagonal hu).isOrthogonalProj.1
  recon_comp_proj := (isCoordProj_diagonal hu).isOrthogonalProj.1

/-- Figure 7 (`fig:structureIR`, `main.tex:575-577`): zero matrix $\mathcal{Z}$ with
$T_U = \emptyset$, $T_R = \emptyset$. -/
public def zeroMatrixSolution {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsZeroMatrix A) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A) 0 (fun _ ↦ Or.inl rfl) fun ⟨i, j⟩ hne ↦ by
    exfalso
    rw [matrixToTensor_apply, hA] at hne
    exact hne rfl

/-- Figure 7 (`fig:structureIR`, `main.tex:581-583`): general dense matrix $\mathcal{G}$ with
$T_U = 1$, $T_R = \emptyset$. -/
public def generalMatrixSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A) (fun _ ↦ 1) (fun _ ↦ Or.inr rfl) fun _ _ ↦ rfl

/-- Figure 7 (`fig:structureIR`, `main.tex:587-589`): single-entry matrix $\mathcal{H}_{r, c}$
with $T_U(i, j) = (i = r) * (j = c)$, $T_R = \emptyset$. -/
public def singleEntryMatrixSolution {m n : ℕ} {r : Fin m} {c : Fin n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSingleEntry r c A) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A)
    (fun p ↦ if p.1 = r ∧ p.2 = c then 1 else 0)
    (fun p ↦ by split_ifs <;> simp)
    fun ⟨i, j⟩ hne ↦ by
      rw [matrixToTensor_apply] at hne
      have hi : i = r := by
        by_contra h
        exact hne (hA i j (Or.inl h))
      have hj : j = c := by
        by_contra h
        exact hne (hA i j (Or.inr h))
      simp [hi, hj]

/-- Figure 7 (`fig:structureIR`, `main.tex:593-595`): diagonal matrix $\mathcal{D}$ with
$T_U(i, j) = (i = j)$, $T_R = \emptyset$. -/
public def diagonalMatrixSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDiagonal A) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A)
    (fun p ↦ if p.1 = p.2 then 1 else 0)
    (fun p ↦ by split_ifs <;> simp)
    fun ⟨i, j⟩ hne ↦ by
      rw [matrixToTensor_apply] at hne
      have hij : i = j := by
        by_contra h
        exact hne (hA i j h)
      simp [hij]

/-- Figure 7 (`fig:structureIR`, `main.tex:599-601`): row-only matrix $\mathcal{R}_r$ with
$T_U(i, j) = (i = r)$, $T_R = \emptyset$. -/
public def rowOnlyMatrixSolution {m n : ℕ} {r : Fin m} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsRowOnly r A) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A)
    (fun p ↦ if p.1 = r then 1 else 0)
    (fun p ↦ by split_ifs <;> simp)
    fun ⟨i, j⟩ hne ↦ by
      rw [matrixToTensor_apply] at hne
      have hi : i = r := by
        by_contra h
        exact hne (hA i j h)
      simp [hi]

/-- Figure 7 (`fig:structureIR`, `main.tex:602-604`): column-only matrix $\mathcal{C}_c$ with
$T_U(i, j) = (j = c)$, $T_R = \emptyset$. -/
public def colOnlyMatrixSolution {m n : ℕ} {c : Fin n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsColOnly c A) :
    ReductionSolution (matrixToTensor A) :=
  diagZeroRedSolution (matrixToTensor A)
    (fun p ↦ if p.2 = c then 1 else 0)
    (fun p ↦ by split_ifs <;> simp)
    fun ⟨i, j⟩ hne ↦ by
      rw [matrixToTensor_apply] at hne
      have hj : j = c := by
        by_contra h
        exact hne (hA i j h)
      simp [hj]

/-- Figure 7 (`fig:structureIR`, `main.tex:608-613`): symmetric matrix $\mathcal{S}$ with
$T_U(i, j) = (i \le j)$ and $T_R(i, j, i', j') = (j < i) * (i' = j) * (j' = i)$. -/
public def symmetricMatrixSolution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ReductionSolution (matrixToTensor A) where
  R := Matrix.of fun p q : Fin n × Fin n ↦
    if p.1 ≤ p.2 then (if q = p then 1 else 0)
    else (if q = (p.2, p.1) then 1 else 0)
  P := Matrix.diagonal fun p : Fin n × Fin n ↦ if p.1 ≤ p.2 then 1 else 0
  isPartialInj_R := by
    constructor
    · intro p q
      dsimp only [Matrix.of_apply]
      split_ifs <;> simp
    · intro p
      dsimp only [Matrix.of_apply]
      split_ifs with hle
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [hqp]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      · rw [Finset.sum_eq_single (p.2, p.1)]
        · simp
        · intro q _ hqp
          simp [hqp]
        · intro hp
          exact absurd (Finset.mem_univ _) hp
  isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
  reconstruct := by
    ext ⟨i, j⟩
    rw [matrixToTensor_apply]
    have hdiag : ∀ p : Fin n × Fin n,
        ((Matrix.diagonal fun q : Fin n × Fin n ↦ if q.1 ≤ q.2 then (1 : ℝ) else 0) *ᵥ
          matrixToTensor A) p = (if p.1 ≤ p.2 then 1 else 0) * A p.1 p.2 := fun p ↦ by
      rw [Matrix.mulVec_diagonal, matrixToTensor_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hle : i ≤ j
    · rw [Finset.sum_eq_single (i, j)]
      · have hd := hdiag (i, j)
        simp only [Matrix.mulVec, dotProduct] at hd
        rw [hd]
        simp [hle]
      · intro q _ hq
        simp [hle, hq]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
    · have hji : j ≤ i := le_of_not_ge hle
      rw [Finset.sum_eq_single (j, i)]
      · have hd := hdiag (j, i)
        simp only [Matrix.mulVec, dotProduct] at hd
        rw [hd]
        simp only [hle, ↓reduceIte, hji, one_mul]
        have hsym := congrFun (congrFun hA i) j
        simpa [Matrix.transpose_apply] using hsym
      · intro q _ hq
        simp [hle, hq]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
  proj_comp_recon := by
    ext ⟨i, j⟩ q
    simp only [Matrix.diagonal_mul, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hle : i ≤ j
    · by_cases hq : (i, j) = q
      · subst hq
        simp [hle]
      · simp [hle, hq, Ne.symm hq]
    · simp [hle]
  recon_comp_proj := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hle : i ≤ j
    · by_cases hq : (i', j') = (i, j)
      · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp [hle]
      · simp [hle, hq]
    · have hji : j ≤ i := le_of_not_ge hle
      by_cases hq : (i', j') = (j, i)
      · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp [hle, hji]
      · simp [hle, hq]

/-- Verification that `projImpl (symmetricMatrixSolution hA)` yields the exact unique set and
redundancy map of Figure 7 (`main.tex:610-612`). -/
public theorem symmetricMatrixSolution_projImpl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (i j i' j' : Fin n) :
    (projImpl (symmetricMatrixSolution hA)).U (i, j) = (if i ≤ j then 1 else 0) ∧
    (projImpl (symmetricMatrixSolution hA)).R (i, j) (i', j') =
      (if j < i ∧ i' = j ∧ j' = i then 1 else 0) := by
  constructor
  · simp [projImpl_U, symmetricMatrixSolution]
  · simp only [projImpl_R, symmetricMatrixSolution, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hle : i ≤ j
    · have hlt : ¬ j < i := not_lt.mpr hle
      by_cases hq : (i', j') = (i, j)
      · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp [hle, hlt]
      · have hne : (i, j) ≠ (i', j') := fun h ↦ hq h.symm
        simp [hle, hlt, hq, hne]
    · have hlt : j < i := lt_of_not_ge hle
      by_cases hq : (i', j') = (j, i)
      · have hne : (i, j) ≠ (i', j') := by
          rw [hq]
          intro h
          have hij := (Prod.mk.inj h).1
          exact absurd hij.le hle
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp [hle, hlt, hne]
      · have hne : ¬ (j < i ∧ i' = j ∧ j' = i) := fun ⟨_, h1, h2⟩ ↦ hq (Prod.ext h1 h2)
        by_cases hdiag : (i, j) = (i', j')
        · simp [hle, hq, hne, hdiag]
        · simp [hle, hq, hne, hdiag]

/-- Example — Identical Row Matrix (`main.tex:507-514`): for a matrix with `A i j = A 0 j` for
all `i, j`, `T_U(i, j) = (i = 0)` and `T_R(i, j, i', j') = (0 < i) * (i' = 0) * (j' = j)`. -/
public def identicalRowMatrixSolution {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A 0 j) :
    ReductionSolution (matrixToTensor A) where
  R := Matrix.of fun p q : Fin m × Fin n ↦ if q = (0, p.2) then 1 else 0
  P := Matrix.diagonal fun p : Fin m × Fin n ↦ if p.1 = 0 then 1 else 0
  isPartialInj_R := by
    constructor
    · intro p q
      dsimp only [Matrix.of_apply]
      split_ifs <;> simp
    · intro p
      dsimp only [Matrix.of_apply]
      rw [Finset.sum_eq_single (0, p.2)]
      · simp
      · intro q _ hq
        simp [hq]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
  isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
  reconstruct := by
    ext ⟨i, j⟩
    rw [matrixToTensor_apply]
    have hdiag : ∀ p : Fin m × Fin n,
        ((Matrix.diagonal fun q : Fin m × Fin n ↦ if q.1 = 0 then (1 : ℝ) else 0) *ᵥ
          matrixToTensor A) p = (if p.1 = 0 then 1 else 0) * A p.1 p.2 := fun p ↦ by
      rw [Matrix.mulVec_diagonal, matrixToTensor_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (0, j)]
    · have hd := hdiag (0, j)
      simp only [Matrix.mulVec, dotProduct] at hd
      rw [hd]
      simpa using (hA i j).symm
    · intro q _ hq
      simp [hq]
    · intro hp
      exact absurd (Finset.mem_univ _) hp
  proj_comp_recon := by
    ext ⟨i, j⟩ q
    simp only [Matrix.diagonal_mul, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hq : (0, j) = q
      · subst hq
        simp
      · simp [hq, Ne.symm hq]
    · simp [hi]
  recon_comp_proj := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hq : (i', j') = (0, j)
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      simp
    · simp [hq]

/-- Verification that `projImpl (diagonalMatrixSolution hA)` gives `T_U(i, j) = (i = j)` and
`T_R = 0`. -/
public theorem diagonalMatrixSolution_projImpl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDiagonal A) :
    (∀ i j : Fin n,
      (projImpl (diagonalMatrixSolution hA)).U (i, j) = if i = j then 1 else 0) ∧
    (projImpl (diagonalMatrixSolution hA)).R = 0 := by
  constructor
  · intro i j
    simp [projImpl_U, diagonalMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, diagonalMatrixSolution, diagZeroRedSolution]

/-- Verification that `projImpl (rowOnlyMatrixSolution hA)` gives `T_U(i, j) = (i = r)` and
`T_R = 0`. -/
public theorem rowOnlyMatrixSolution_projImpl {m n : ℕ} {r : Fin m}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsRowOnly r A) :
    (∀ (i : Fin m) (j : Fin n),
      (projImpl (rowOnlyMatrixSolution hA)).U (i, j) = if i = r then 1 else 0) ∧
    (projImpl (rowOnlyMatrixSolution hA)).R = 0 := by
  constructor
  · intro i j
    simp [projImpl_U, rowOnlyMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, rowOnlyMatrixSolution, diagZeroRedSolution]

/-- Verification that `projImpl (identicalRowMatrixSolution hA)` gives `T_U(i, j) = (i = 0)` and
`T_R((i, j), (i', j')) = (i ≠ 0 ∧ i' = 0 ∧ j' = j)`. -/
public theorem identicalRowMatrixSolution_projImpl {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, A i j = A 0 j) (i : Fin m) (j : Fin n)
    (i' : Fin m) (j' : Fin n) :
    (projImpl (identicalRowMatrixSolution hA)).U (i, j) = (if i = 0 then 1 else 0) ∧
    (projImpl (identicalRowMatrixSolution hA)).R (i, j) (i', j') =
      (if i ≠ 0 ∧ i' = 0 ∧ j' = j then 1 else 0) := by
  constructor
  · simp [projImpl_U, identicalRowMatrixSolution]
  · simp only [projImpl_R, identicalRowMatrixSolution, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hq : (i', j') = (0, j)
      · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp
      · have hne : (0, j) ≠ (i', j') := fun h ↦ hq h.symm
        simp [hq, hne]
    · by_cases hq : (i', j') = (0, j)
      · have hne : (i, j) ≠ (i', j') := by
          rw [hq]
          intro h
          exact hi (Prod.mk.inj h).1
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simp [hi, hne]
      · have hcond : ¬ (i ≠ 0 ∧ i' = 0 ∧ j' = j) := fun ⟨_, h1, h2⟩ ↦ hq (Prod.ext h1 h2)
        by_cases hdiag : (i, j) = (i', j')
        · simp only [hi, hq, hdiag, hcond, ↓reduceIte, sub_self]
        · simp only [hq, hdiag, hcond, ↓reduceIte, sub_self]

/-- Verification that `projImpl (zeroMatrixSolution hA)` gives `T_U = 0` and `T_R = 0`. -/
public theorem zeroMatrixSolution_projImpl {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsZeroMatrix A) :
    (projImpl (zeroMatrixSolution hA)).U = 0 ∧
    (projImpl (zeroMatrixSolution hA)).R = 0 := by
  constructor
  · ext p
    simp [projImpl_U, zeroMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, zeroMatrixSolution, diagZeroRedSolution]

/-- Verification that `projImpl (generalMatrixSolution A)` gives `T_U = 1` and `T_R = 0`. -/
public theorem generalMatrixSolution_projImpl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (i : Fin m) (j : Fin n),
      (projImpl (generalMatrixSolution A)).U (i, j) = 1) ∧
    (projImpl (generalMatrixSolution A)).R = 0 := by
  constructor
  · intro i j
    simp [projImpl_U, generalMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, generalMatrixSolution, diagZeroRedSolution]

/-- Verification that `projImpl (singleEntryMatrixSolution hA)` gives
`T_U(i, j) = (i = r ∧ j = c)` and `T_R = 0`. -/
public theorem singleEntryMatrixSolution_projImpl {m n : ℕ} {r : Fin m} {c : Fin n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSingleEntry r c A) :
    (∀ (i : Fin m) (j : Fin n),
      (projImpl (singleEntryMatrixSolution hA)).U (i, j) = if i = r ∧ j = c then 1 else 0) ∧
    (projImpl (singleEntryMatrixSolution hA)).R = 0 := by
  constructor
  · intro i j
    simp [projImpl_U, singleEntryMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, singleEntryMatrixSolution, diagZeroRedSolution]

/-- Verification that `projImpl (colOnlyMatrixSolution hA)` gives `T_U(i, j) = (j = c)` and
`T_R = 0`. -/
public theorem colOnlyMatrixSolution_projImpl {m n : ℕ} {c : Fin n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsColOnly c A) :
    (∀ (i : Fin m) (j : Fin n),
      (projImpl (colOnlyMatrixSolution hA)).U (i, j) = if j = c then 1 else 0) ∧
    (projImpl (colOnlyMatrixSolution hA)).R = 0 := by
  constructor
  · intro i j
    simp [projImpl_U, colOnlyMatrixSolution, diagZeroRedSolution]
  · ext p q
    simp [projImpl_R, colOnlyMatrixSolution, diagZeroRedSolution]

end MatrixStructureSolutions

end Papers.arxiv_2211_10482
