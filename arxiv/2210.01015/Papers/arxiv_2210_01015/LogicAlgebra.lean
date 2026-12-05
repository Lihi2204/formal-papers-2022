module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding

/-!
# Semi-Tensor Product, Khatri--Rao Product, and Vector Representation of Logic

This module formalizes Section 2 of Yuqian Guo and Zhitao Li,
"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"
(`arXiv:2210.01015v1`), building directly on `Matrix.semiTensor`, `Matrix.iteratedSemiTensorVec`,
`Matrix.lexMultiIndexEquiv`, and `Matrix.khatriRao`:

- **Semi-tensor product**: `Matrix.semiTensor` bridged to explicit
  Kronecker products `(A ⊗ I_{α/n})(B ⊗ I_{α/p})` (`semiTensor_eq_kronecker_mul`) and classical
  matrix multiplication when inner dimensions match (`semiTensor_eq_mul_of_eq`).
- **Khatri--Rao product**: `khatriRaoFin` and its column-wise semi-tensor characterization
  `colMat_khatriRaoFin` ($\mathrm{Col}_j(A * B) = \mathrm{Col}_j(A) \ltimes \mathrm{Col}_j(B)$).
- **Vector representation of logic and logic matrices**: standard basis vectors `deltaVec` and
  `deltaCol`, vector logic domain `deltaSet` ($\Delta_n$) and subtype `LogicState` with index
  equivalence `idx`, one-based state constructors `deltaOne` / `idxOne`, logic-value vector form
  `logicVec` ($\boldsymbol\alpha = \boldsymbol\delta_n^{n - \alpha}$), logic matrices
  `IsLogicMatrix` / `LogicMatrix` ($\mathscr L_{n \times m}$), and structural matrix existence and
  uniqueness for multi-variable logical functions (`existsUnique_structuralMatrix`).

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Section 2):
  - `\label{DefinitonSTP}`: `semiTensor_eq_kronecker_mul`, `semiTensor_eq_mul_of_eq`.
  - Khatri--Rao product (Definition 2): `khatriRaoFin`, `colMat_khatriRaoFin`.
  - Vector form of logic, $\Delta_n$, $\mathrm{Idx}$, $\mathscr L_{n \times m}$: `deltaVec`,
    `deltaCol`, `deltaSet`, `LogicState`, `deltaState`, `idx`, `logicVec`, `IsLogicMatrix`,
    `LogicMatrix`, `logicMatrixOfCols`.
  - `\label{TheoremCheng}`: `iteratedColSTP`, `multiLogicVec`, `existsUnique_structuralMatrix`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2210_01015

/-! ### 1. Semi-tensor product and Khatri--Rao product bridges -/

section STPAndKhatriRao

variable {m n p q : ℕ} {R : Type*}

/-- Column `j` of an `m × n` matrix as an `m × 1` column matrix. -/
def colMat (A : Matrix (Fin m) (Fin n) R) (j : Fin n) : Matrix (Fin m) (Fin 1) R :=
  Matrix.stpColMat fun i ↦ A i j

/-- Definitional unfolding of `colMat`. -/
theorem colMat_def (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    colMat A j = Matrix.stpColMat fun i ↦ A i j :=
  rfl

/-- Entrywise evaluation of `colMat`. -/
@[simp, grind =]
theorem colMat_apply (A : Matrix (Fin m) (Fin n) R) (j : Fin n) (i : Fin m) (k : Fin 1) :
    colMat A j i k = A i j := by
  simp [colMat_def]

/-- Row `i` of an `m × n` matrix as a `1 × n` row matrix. -/
def rowMat (A : Matrix (Fin m) (Fin n) R) (i : Fin m) : Matrix (Fin 1) (Fin n) R :=
  Matrix.stpRowMat fun j ↦ A i j

/-- Definitional unfolding of `rowMat`. -/
theorem rowMat_def (A : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    rowMat A i = Matrix.stpRowMat fun j ↦ A i j :=
  rfl

/-- Entrywise evaluation of `rowMat`. -/
@[simp, grind =]
theorem rowMat_apply (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (k : Fin 1) (j : Fin n) :
    rowMat A i k j = A i j := by
  simp [rowMat_def]

/-- Explicit Kronecker-product expansion of the left semi-tensor product
`A ⋉ B = (A ⊗ I_{α/n})(B ⊗ I_{α/p})` with `α = Nat.lcm n p`. -/
theorem semiTensor_eq_kronecker_mul [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix.semiTensor A B =
      (A ⊗ₖ (1 : Matrix (Fin (Nat.lcm n p / n)) (Fin (Nat.lcm n p / n)) R)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm *
        (B ⊗ₖ (1 : Matrix (Fin (Nat.lcm n p / p)) (Fin (Nat.lcm n p / p)) R)).submatrix
          ((finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans
              (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).symm)).trans
            finProdFinEquiv.symm)
          finProdFinEquiv.symm := by
  rw [Matrix.semiTensor_def, Matrix.kroneckerReindex_eq_submatrix_kronecker,
    Matrix.kroneckerReindex_eq_submatrix_kronecker]
  rfl

/-- When `n = p` and `0 < n`, the semi-tensor product reduces to the ordinary matrix product. -/
theorem semiTensor_eq_mul_of_eq [Semiring R] (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    Matrix.reindex
        (finCongr (by rw [Nat.lcm_self, Nat.div_self hn, mul_one]))
        (finCongr (by rw [Nat.lcm_self, Nat.div_self hn, mul_one]))
        (Matrix.semiTensor A B) = A * B :=
  Matrix.semiTensor_eq_mul hn.ne' A B

/-- Reindexed Khatri--Rao product `A * B : Matrix (Fin (m * p)) (Fin n) R` of two matrices
`A : Matrix (Fin m) (Fin n) R` and `B : Matrix (Fin p) (Fin n) R` with equal column counts. -/
def khatriRaoFin [Mul R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin n) R) :
    Matrix (Fin (m * p)) (Fin n) R :=
  (A.khatriRao B).submatrix finProdFinEquiv.symm id

/-- Definitional unfolding of `khatriRaoFin`. -/
theorem khatriRaoFin_def [Mul R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin n) R) :
    khatriRaoFin A B = (A.khatriRao B).submatrix finProdFinEquiv.symm id :=
  rfl

/-- Entrywise evaluation of `khatriRaoFin` at a pair index `finProdFinEquiv (i, r)`. -/
@[simp, grind =]
theorem khatriRaoFin_apply_pair [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin n) R)
    (i : Fin m) (r : Fin p) (j : Fin n) :
    khatriRaoFin A B (finProdFinEquiv (i, r)) j = A i j * B r j := by
  simp [khatriRaoFin_def]

/-- Column-wise characterization of the Khatri--Rao product: for `0 < p`, the `j`-th column of
`khatriRaoFin A B` is the semi-tensor product `colMat A j ⋉ colMat B j`. -/
theorem colMat_khatriRaoFin [Semiring R] (hp : 0 < p)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin n) R) (j : Fin n) :
    Matrix.reindex
        (finCongr (by simp : m * (Nat.lcm 1 p / 1) = m * p))
        (finCongr (by rw [Nat.lcm_one_left, Nat.div_self hp, mul_one]))
        (Matrix.semiTensor (colMat A j) (colMat B j)) =
      colMat (khatriRaoFin A B) j := by
  rw [colMat_def, colMat_def, Matrix.semiTensor_colVec_colVec hp.ne']
  ext row col
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective row
  simp

end STPAndKhatriRao

/-! ### 2. Vector representation of logic and logic matrices -/

section LogicVectors

/-- The `j`-th standard basis vector `δ_n^j : Fin n → ℝ` (`0`-indexed `j : Fin n`). -/
def deltaVec (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  Pi.single j 1

/-- Definitional unfolding of `deltaVec`. -/
theorem deltaVec_def (n : ℕ) (j : Fin n) : deltaVec n j = Pi.single j 1 :=
  rfl

/-- Entrywise evaluation of `deltaVec`. -/
@[simp, grind =]
theorem deltaVec_apply (n : ℕ) (j i : Fin n) :
    deltaVec n j i = if i = j then 1 else 0 := by
  simp [deltaVec_def, Pi.single_apply]

/-- The `j`-th column of the identity matrix `I_n` as an `n × 1` column matrix `δ_n^j`. -/
def deltaCol (n : ℕ) (j : Fin n) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.stpColMat (deltaVec n j)

/-- Definitional unfolding of `deltaCol`. -/
theorem deltaCol_def (n : ℕ) (j : Fin n) : deltaCol n j = Matrix.stpColMat (deltaVec n j) :=
  rfl

/-- Entrywise evaluation of `deltaCol`. -/
@[simp, grind =]
theorem deltaCol_apply (n : ℕ) (j i : Fin n) (k : Fin 1) :
    deltaCol n j i k = if i = j then 1 else 0 := by
  simp [deltaCol_def]

/-- Injectivity of `deltaCol n : Fin n → Matrix (Fin n) (Fin 1) ℝ`. -/
theorem deltaCol_injective (n : ℕ) : Function.Injective (deltaCol n) := by
  intro j₁ j₂ h
  have h1 : deltaCol n j₁ j₁ 0 = deltaCol n j₂ j₁ 0 := congrArg (fun M ↦ M j₁ 0) h
  simpa using h1.symm

/-- The vector-form `n`-valued logic domain `Δ_n = {δ_n^1, ..., δ_n^n} ⊆ ℝ^{n × 1}`. -/
def deltaSet (n : ℕ) : Set (Matrix (Fin n) (Fin 1) ℝ) :=
  Set.range (deltaCol n)

/-- Definitional unfolding of `deltaSet`. -/
theorem deltaSet_def (n : ℕ) : deltaSet n = Set.range (deltaCol n) :=
  rfl

/-- Membership characterization of `deltaSet`. -/
@[simp, grind =]
theorem mem_deltaSet_iff (n : ℕ) (x : Matrix (Fin n) (Fin 1) ℝ) :
    x ∈ deltaSet n ↔ ∃ j : Fin n, x = deltaCol n j := by
  simp [deltaSet_def, eq_comm]

/-- A state in the vector-form `n`-valued logic domain `Δ_n`. -/
@[ext]
structure LogicState (n : ℕ) where
  /-- The underlying `n × 1` column vector in `Δ_n`. -/
  val : Matrix (Fin n) (Fin 1) ℝ
  /-- Proof that `val` is one of the standard basis columns `δ_n^j`. -/
  property : val ∈ deltaSet n

/-- The `j`-th standard basis state `δ_n^j` in `LogicState n`. -/
def deltaState (n : ℕ) (j : Fin n) : LogicState n :=
  ⟨deltaCol n j, ⟨j, rfl⟩⟩

/-- Definitional unfolding of `deltaState`. -/
theorem deltaState_def (n : ℕ) (j : Fin n) : deltaState n j = ⟨deltaCol n j, ⟨j, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem deltaState_val (n : ℕ) (j : Fin n) : (deltaState n j).val = deltaCol n j :=
  rfl

/-- Injectivity of `deltaState n`. -/
theorem deltaState_injective (n : ℕ) : Function.Injective (deltaState n) := by
  intro j₁ j₂ h
  exact deltaCol_injective n (congrArg LogicState.val h)

/-- Surjectivity of `deltaState n`. -/
theorem deltaState_surjective (n : ℕ) : Function.Surjective (deltaState n) := by
  rintro ⟨x, j, rfl⟩
  exact ⟨j, rfl⟩

/-- The canonical index equivalence `idx : LogicState n ≃ Fin n` (`\mathrm{Idx}_n(δ_n^j) = j`). -/
noncomputable def idxEquiv (n : ℕ) : LogicState n ≃ Fin n :=
  (Equiv.ofBijective (deltaState n) ⟨deltaState_injective n, deltaState_surjective n⟩).symm

/-- The `0`-based index `idx x : Fin n` of a state `x : LogicState n`. -/
noncomputable def idx {n : ℕ} (x : LogicState n) : Fin n :=
  idxEquiv n x

/-- Definitional unfolding of `idx`. -/
theorem idx_def {n : ℕ} (x : LogicState n) : idx x = idxEquiv n x :=
  rfl

@[simp, grind =]
theorem idx_deltaState (n : ℕ) (j : Fin n) : idx (deltaState n j) = j := by
  apply deltaState_injective n
  exact (Equiv.ofBijective (deltaState n)
    ⟨deltaState_injective n, deltaState_surjective n⟩).apply_symm_apply (deltaState n j)

@[simp, grind =]
theorem deltaState_idx {n : ℕ} (x : LogicState n) : deltaState n (idx x) = x := by
  exact (Equiv.ofBijective (deltaState n)
    ⟨deltaState_injective n, deltaState_surjective n⟩).apply_symm_apply x

@[simp, grind =]
theorem idxEquiv_symm_apply (n : ℕ) (j : Fin n) : (idxEquiv n).symm j = deltaState n j :=
  rfl

/-- Equivalence between `LogicState n` and `Fin n` via `idx`. -/
theorem idx_injective (n : ℕ) : Function.Injective (@idx n) :=
  (idxEquiv n).injective

@[simp]
theorem idx_inj {n : ℕ} {x y : LogicState n} : idx x = idx y ↔ x = y :=
  (idxEquiv n).apply_eq_iff_eq

/-- Finite-type instance on `LogicState n` via `idxEquiv n`. -/
noncomputable instance instFintypeLogicState (n : ℕ) : Fintype (LogicState n) :=
  Fintype.ofEquiv (Fin n) (idxEquiv n).symm

/-- Decidable equality instance on `LogicState n` via `idx`. -/
noncomputable instance instDecidableEqLogicState (n : ℕ) : DecidableEq (LogicState n) :=
  fun x y ↦ decidable_of_iff (idx x = idx y) idx_inj

/-- Discrete measurable space structure `⊤` on `LogicState n`. -/
instance instMeasurableSpaceLogicState (n : ℕ) : MeasurableSpace (LogicState n) :=
  ⊤

/-- Discrete measurability witness for `LogicState n`. -/
instance instDiscreteMeasurableSpaceLogicState (n : ℕ) :
    DiscreteMeasurableSpace (LogicState n) :=
  ⟨fun _ ↦ trivial⟩

/-- Nonemptiness witness `deltaState n 0` for `LogicState n` when `[NeZero n]`. -/
instance instNeZeroLogicState (n : ℕ) [NeZero n] : Nonempty (LogicState n) :=
  ⟨deltaState n 0⟩

@[simp]
theorem card_logicState (n : ℕ) : Fintype.card (LogicState n) = n := by
  rw [Fintype.card_congr (idxEquiv n), Fintype.card_fin]

/-- One-based state constructor `δ_n^i` for `1 ≤ i ≤ n` (matching paper indices `i ∈ [1:n]`). -/
def deltaOne (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) : LogicState n :=
  deltaState n ⟨i - 1, by omega⟩

/-- One-based index `(idx x).val + 1 ∈ [1:n]` of a state `x : LogicState n`. -/
noncomputable def idxOne {n : ℕ} (x : LogicState n) : ℕ :=
  (idx x).val + 1

@[simp]
theorem idx_deltaOne (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    idx (deltaOne n i hi1 hin) = ⟨i - 1, by omega⟩ := by
  simp [deltaOne]

@[simp]
theorem idxOne_deltaOne (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    idxOne (deltaOne n i hi1 hin) = i := by
  simp [idxOne]
  omega

/-- Vector representation `α ↦ δ_n^{n - α}` of a logic value `α : Fin n` in `mathscr D_n`. -/
def logicVec (n : ℕ) (α : Fin n) : LogicState n :=
  deltaState n α.rev

/-- Definitional unfolding of `logicVec`. -/
theorem logicVec_def (n : ℕ) (α : Fin n) : logicVec n α = deltaState n α.rev :=
  rfl

@[simp, grind =]
theorem idx_logicVec (n : ℕ) (α : Fin n) : idx (logicVec n α) = α.rev := by
  simp [logicVec_def]

@[simp, grind =]
theorem idxOne_logicVec (n : ℕ) (α : Fin n) : idxOne (logicVec n α) = n - α.val := by
  simp only [idxOne, idx_logicVec, Fin.val_rev]
  omega

/-- An `n × m` real matrix `L` is a **logic matrix** (`L ∈ \mathscr L_{n × m}`) if every column
of `L` belongs to `Δ_n`. -/
def IsLogicMatrix {n m : ℕ} (L : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ j : Fin m, colMat L j ∈ deltaSet n

/-- Definitional unfolding of `IsLogicMatrix`. -/
theorem isLogicMatrix_def {n m : ℕ} (L : Matrix (Fin n) (Fin m) ℝ) :
    IsLogicMatrix L ↔ ∀ j : Fin m, colMat L j ∈ deltaSet n :=
  Iff.rfl

/-- An `n × m` logic matrix `L ∈ \mathscr L_{n × m}`. -/
@[ext]
structure LogicMatrix (n m : ℕ) where
  /-- The underlying `n × m` real matrix. -/
  val : Matrix (Fin n) (Fin m) ℝ
  /-- Proof that every column belongs to `Δ_n`. -/
  property : IsLogicMatrix val

/-- Construct a logic matrix `δ_n[i_1, ..., i_m]` from its column index map `f : Fin m → Fin n`. -/
def logicMatrixOfCols {n m : ℕ} (f : Fin m → Fin n) : LogicMatrix n m where
  val := Matrix.of fun i j ↦ if i = f j then 1 else 0
  property j := ⟨f j, by ext i k; simp⟩

/-- Definitional entry evaluation of `logicMatrixOfCols`. -/
@[simp, grind =]
theorem logicMatrixOfCols_val_apply {n m : ℕ} (f : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    (logicMatrixOfCols f).val i j = if i = f j then 1 else 0 :=
  rfl

/-- Construct a logic matrix `δ_n[i_1, ..., i_m]` from `1`-based column indices `c : Fin m → ℕ`
satisfying `∀ j, 1 ≤ c j ∧ c j ≤ n`. -/
def logicMatrixOfOneBased {n m : ℕ} (c : Fin m → ℕ) (hc : ∀ j, 1 ≤ c j ∧ c j ≤ n) :
    LogicMatrix n m :=
  logicMatrixOfCols fun j ↦ ⟨c j - 1, by have := (hc j).1; have := (hc j).2; omega⟩

/-- Column index map `colIdx L : Fin m → Fin n` of a logic matrix `L : LogicMatrix n m`. -/
noncomputable def LogicMatrix.colIdx {n m : ℕ} (L : LogicMatrix n m) (j : Fin m) : Fin n :=
  idx ⟨colMat L.val j, L.property j⟩

@[simp, grind =]
theorem LogicMatrix.colMat_eq_deltaCol {n m : ℕ} (L : LogicMatrix n m) (j : Fin m) :
    colMat L.val j = deltaCol n (L.colIdx j) := by
  have h := congrArg LogicState.val (deltaState_idx ⟨colMat L.val j, L.property j⟩)
  exact h.symm

@[simp, grind =]
theorem LogicMatrix.val_apply {n m : ℕ} (L : LogicMatrix n m) (i : Fin n) (j : Fin m) :
    L.val i j = if i = L.colIdx j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin 1) ℝ ↦ M i 0) (L.colMat_eq_deltaCol j)
  simpa using h

@[simp, grind =]
theorem LogicMatrix.colIdx_logicMatrixOfCols {n m : ℕ} (f : Fin m → Fin n) (j : Fin m) :
    (logicMatrixOfCols f).colIdx j = f j := by
  apply deltaCol_injective n
  ext i k
  have h := congrArg (fun M : Matrix (Fin n) (Fin 1) ℝ ↦ M i k)
    ((logicMatrixOfCols f).colMat_eq_deltaCol j)
  simp only [colMat_apply, logicMatrixOfCols_val_apply, deltaCol_apply] at h
  simpa using h.symm

@[simp]
theorem logicMatrixOfCols_colIdx {n m : ℕ} (L : LogicMatrix n m) :
    logicMatrixOfCols L.colIdx = L := by
  ext i j
  simp

/-- Action of a matrix `A` on `deltaCol m j` extracts the `j`-th column of `A`. -/
theorem mul_deltaCol_eq_colMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    A * deltaCol m j = colMat A j := by
  ext i k
  simp [Matrix.mul_apply]

/-- Action of a logic matrix `L : LogicMatrix n m` on `deltaCol m j` produces
`deltaCol n (L.colIdx j)`. -/
@[simp, grind =]
theorem LogicMatrix.mul_deltaCol {n m : ℕ} (L : LogicMatrix n m) (j : Fin m) :
    L.val * deltaCol m j = deltaCol n (L.colIdx j) := by
  rw [mul_deltaCol_eq_colMat, L.colMat_eq_deltaCol]

/-- Action of a logic matrix `L : LogicMatrix n m` on a `LogicState m` as a `LogicState n`. -/
noncomputable def LogicMatrix.applyState {n m : ℕ} (L : LogicMatrix n m) (x : LogicState m) :
    LogicState n :=
  ⟨L.val * x.val, ⟨L.colIdx (idx x), by
    calc
      deltaCol n (L.colIdx (idx x)) = L.val * deltaCol m (idx x) := (L.mul_deltaCol (idx x)).symm
      _ = L.val * (deltaState m (idx x)).val := rfl
      _ = L.val * x.val := by rw [deltaState_idx]⟩⟩

@[simp, grind =]
theorem LogicMatrix.applyState_val {n m : ℕ} (L : LogicMatrix n m) (x : LogicState m) :
    (L.applyState x).val = L.val * x.val :=
  rfl

@[simp, grind =]
theorem LogicMatrix.idx_applyState {n m : ℕ} (L : LogicMatrix n m) (x : LogicState m) :
    idx (L.applyState x) = L.colIdx (idx x) := by
  have h : (L.applyState x).val = (deltaState n (L.colIdx (idx x))).val := by
    calc
      (L.applyState x).val = L.val * x.val := rfl
      _ = L.val * deltaCol m (idx x) := by rw [← deltaState_val, deltaState_idx]
      _ = deltaCol n (L.colIdx (idx x)) := L.mul_deltaCol (idx x)
  exact (congrArg idx (LogicState.ext h)).trans (idx_deltaState n _)

/-- Action of `logicMatrixOfCols f` on `deltaState m j` gives `deltaState n (f j)`. -/
@[simp, grind =]
theorem applyState_logicMatrixOfCols_deltaState {n m : ℕ} (f : Fin m → Fin n) (j : Fin m) :
    (logicMatrixOfCols f).applyState (deltaState m j) = deltaState n (f j) := by
  apply idx_injective n
  simp

/-- Action of `logicMatrixOfOneBased c hc` on `deltaOne m j` gives `deltaOne n (c (j - 1))`. -/
theorem applyState_logicMatrixOfOneBased_deltaOne {n m : ℕ} (c : Fin m → ℕ)
    (hc : ∀ j, 1 ≤ c j ∧ c j ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (logicMatrixOfOneBased c hc).applyState (deltaOne m j hj1 hjm) =
      deltaOne n (c ⟨j - 1, by omega⟩) (hc _).1 (hc _).2 := by
  apply idx_injective n
  simp [logicMatrixOfOneBased, deltaOne]

end LogicVectors

/-! ### 3. Multi-index vector form and Cheng's structural matrix theorem -/

section StructuralMatrix

/-- Iterated left semi-tensor product `v_0 ⋉ v_1 ⋉ ⋯ ⋉ v_{k-1}` of column vectors
`v s : Matrix (Fin (n s)) (Fin 1) ℝ`, producing a column vector of dimension `∏ s, n s`. -/
def iteratedColSTP :
    {k : ℕ} → {n : Fin k → ℕ} → (∀ s, 0 < n s) →
      ((s : Fin k) → Matrix (Fin (n s)) (Fin 1) ℝ) → Matrix (Fin (∏ s, n s)) (Fin 1) ℝ
  | 0, _, _, _ => Matrix.of fun _ _ ↦ 1
  | k + 1, n, hn, v =>
      let tail := iteratedColSTP (fun s : Fin k ↦ hn s.succ) (fun s : Fin k ↦ v s.succ)
      have htail_pos : 0 < ∏ s : Fin k, n s.succ := Finset.prod_pos fun s _ ↦ hn s.succ
      have hrow : n 0 * (Nat.lcm 1 (∏ s : Fin k, n s.succ) / 1) = ∏ s, n s := by
        simp [Fin.prod_univ_succ]
      have hcol : 1 * (Nat.lcm 1 (∏ s : Fin k, n s.succ) / (∏ s : Fin k, n s.succ)) = 1 := by
        rw [Nat.lcm_one_left, Nat.div_self htail_pos, mul_one]
      Matrix.reindex (finCongr hrow) (finCongr hcol) (Matrix.semiTensor (v 0) tail)

/-- When all dimensions `n s` are positive, `iteratedColSTP hn v` equals
`Matrix.stpColMat (Matrix.iteratedSemiTensorVec fun s i ↦ v s i 0)`. -/
theorem iteratedColSTP_eq_stpColMat_iteratedSemiTensorVec :
    ∀ {k : ℕ} {n : Fin k → ℕ} (hn : ∀ s, 0 < n s)
      (v : (s : Fin k) → Matrix (Fin (n s)) (Fin 1) ℝ),
      iteratedColSTP hn v = Matrix.stpColMat (Matrix.iteratedSemiTensorVec fun s i ↦ v s i 0)
  | 0, n, hn, v => by
      ext i j
      simp [iteratedColSTP, Matrix.iteratedSemiTensorVec_zero_dim]
  | k + 1, n, hn, v => by
      have htail_pos : 0 < ∏ s : Fin k, n s.succ :=
        Finset.prod_pos fun s _ ↦ hn s.succ
      have ih := iteratedColSTP_eq_stpColMat_iteratedSemiTensorVec (fun s ↦ hn s.succ)
        (fun s ↦ v s.succ)
      have hv0 : v 0 = Matrix.stpColMat fun i ↦ v 0 i 0 := by
        ext i j
        have hj0 : j = 0 := Subsingleton.elim _ _
        subst hj0
        simp
      rw [iteratedColSTP, ih]
      have hstp := Matrix.semiTensor_colVec_colVec htail_pos.ne'
        (fun i : Fin (n 0) ↦ v 0 i 0)
        (Matrix.iteratedSemiTensorVec fun (s : Fin k) (i : Fin (n s.succ)) ↦ v s.succ i 0)
      ext row col
      have hcol0 : col = 0 := Subsingleton.elim _ _
      subst hcol0
      obtain ⟨⟨i₀, i_tail⟩, hrow⟩ := finProdFinEquiv.surjective
        ((finCongr (Fin.prod_univ_succ n)) row)
      have hrow_eq : (finCongr (Fin.prod_univ_succ n).symm) (finProdFinEquiv (i₀, i_tail)) =
          row := by
        rw [hrow]
        simp
      rw [← hrow_eq]
      have hrow₁ : n 0 * (Nat.lcm 1 (∏ s : Fin k, n s.succ) / 1) = ∏ s, n s := by
        simp [Fin.prod_univ_succ]
      have hcol₁ : 1 * (Nat.lcm 1 (∏ s : Fin k, n s.succ) / (∏ s : Fin k, n s.succ)) = 1 := by
        rw [Nat.lcm_one_left, Nat.div_self htail_pos, mul_one]
      have hL : (Matrix.reindex (finCongr hrow₁) (finCongr hcol₁)
          (Matrix.semiTensor (v 0)
            (Matrix.stpColMat (Matrix.iteratedSemiTensorVec fun s i ↦ v s.succ i 0))))
          ((finCongr (Fin.prod_univ_succ n).symm) (finProdFinEquiv (i₀, i_tail))) (0 : Fin 1) =
          v 0 i₀ 0 * Matrix.iteratedSemiTensorVec (fun s i ↦ v s.succ i 0) i_tail := by
        have h1 := congrFun (congrFun hstp (finProdFinEquiv (i₀, i_tail))) 0
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.stpColMat_apply,
          Matrix.vecKronecker_finProdFinEquiv] at h1
        conv_lhs => rw [hv0]
        rw [← h1]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        congr 1
      rw [hL]
      obtain ⟨idx_tail, rfl⟩ := (Matrix.lexMultiIndexEquiv (fun s : Fin k ↦ n s.succ)).surjective
        i_tail
      have hlex : (finCongr (Fin.prod_univ_succ n).symm)
          (finProdFinEquiv (i₀, Matrix.lexMultiIndexEquiv (fun s ↦ n s.succ) idx_tail)) =
          Matrix.lexMultiIndexEquiv n (Fin.cons i₀ idx_tail) := by
        ext
        simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk,
          Matrix.lexMultiIndexEquiv_val, Matrix.lexStride_def, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        have hp0 : (∏ t : Fin (k + 1) with 0 < t, n t) = ∏ s : Fin k, n s.succ := by
          rw [Finset.prod_filter, Fin.prod_univ_succ]
          simp [Fin.succ_pos]
        have hpx (x : Fin k) :
            (∏ t : Fin (k + 1) with x.succ < t, n t) = ∏ s : Fin k with x < s, n s.succ := by
          rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
          simp [Fin.succ_lt_succ_iff]
        rw [hp0]
        simp_rw [hpx]
        ring
      rw [hlex, Matrix.stpColMat_apply, Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv,
        Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_succ]
      simp

/-- Iterated semi-tensor product of standard basis columns `deltaCol (n s) (i s)` equals
`deltaCol (∏ s, n s) (Matrix.lexMultiIndexEquiv n i)`. -/
theorem iteratedColSTP_deltaCol {k : ℕ} {n : Fin k → ℕ} (hn : ∀ s, 0 < n s)
    (i : (s : Fin k) → Fin (n s)) :
    iteratedColSTP hn (fun s ↦ deltaCol (n s) (i s)) =
      deltaCol (∏ s, n s) (Matrix.lexMultiIndexEquiv n i) := by
  rw [iteratedColSTP_eq_stpColMat_iteratedSemiTensorVec hn, deltaCol_def]
  congr 1
  ext p
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv n).surjective p
  simp only [Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv, deltaVec_apply,
    (Matrix.lexMultiIndexEquiv n).apply_eq_iff_eq]
  by_cases hij : j = i
  · subst hij
    simp
  · have hex : ∃ s : Fin k, j s ≠ i s := by
      by_contra h
      push Not at h
      exact hij (funext h)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [ite_eq_right (fun heq ↦ hij heq)]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

/-- Vector form `α_1 ⋉ α_2 ⋉ ⋯ ⋉ α_k` of a `k`-dimensional logic vector
`α : (s : Fin k) → Fin (n s)`. -/
def multiLogicVec {k : ℕ} (n : Fin k → ℕ) (hn : ∀ s, 0 < n s)
    (α : (s : Fin k) → Fin (n s)) : LogicState (∏ s, n s) :=
  ⟨iteratedColSTP hn (fun s ↦ (logicVec (n s) (α s)).val),
    ⟨Matrix.lexMultiIndexEquiv n fun s ↦ (α s).rev,
      (iteratedColSTP_deltaCol hn fun s ↦ (α s).rev).symm⟩⟩

@[simp, grind =]
theorem multiLogicVec_val {k : ℕ} (n : Fin k → ℕ) (hn : ∀ s, 0 < n s)
    (α : (s : Fin k) → Fin (n s)) :
    (multiLogicVec n hn α).val = iteratedColSTP hn (fun s ↦ (logicVec (n s) (α s)).val) :=
  rfl

@[simp, grind =]
theorem idx_multiLogicVec {k : ℕ} (n : Fin k → ℕ) (hn : ∀ s, 0 < n s)
    (α : (s : Fin k) → Fin (n s)) :
    idx (multiLogicVec n hn α) = Matrix.lexMultiIndexEquiv n fun s ↦ (α s).rev := by
  have h : (multiLogicVec n hn α).val =
      (deltaState (∏ s, n s) (Matrix.lexMultiIndexEquiv n fun s ↦ (α s).rev)).val :=
    iteratedColSTP_deltaCol hn fun s ↦ (α s).rev
  exact (congrArg idx (LogicState.ext h)).trans (idx_deltaState _ _)

/-- **Cheng's Structural Matrix Theorem**: For any logical function
`f : ((s : Fin k) → Fin (n s)) → Fin m` (`∀ s, 0 < n s`), there exists a unique
logic matrix `L_f ∈ \mathscr L_{m × (n_1 ⋯ n_k)}` such that
`logicVec m (f α) = L_f ⋉ α_1 ⋉ ⋯ ⋉ α_k` for all `α`. -/
theorem existsUnique_structuralMatrix {k m : ℕ} (n : Fin k → ℕ)
    (hn : ∀ s, 0 < n s) (f : ((s : Fin k) → Fin (n s)) → Fin m) :
    ∃! L : LogicMatrix m (∏ s, n s),
      ∀ α : (s : Fin k) → Fin (n s),
        L.val * (multiLogicVec n hn α).val = (logicVec m (f α)).val := by
  let e : ((s : Fin k) → Fin (n s)) ≃ Fin (∏ s, n s) :=
    (Equiv.piCongrRight fun _ ↦ Fin.revPerm).trans (Matrix.lexMultiIndexEquiv n)
  let L₀ : LogicMatrix m (∏ s, n s) :=
    logicMatrixOfCols fun c ↦ (f (e.symm c)).rev
  have hL₀ : ∀ α : (s : Fin k) → Fin (n s),
      L₀.val * (multiLogicVec n hn α).val = (logicVec m (f α)).val := by
    intro α
    have hmvec : (multiLogicVec n hn α).val = deltaCol (∏ s, n s) (e α) :=
      iteratedColSTP_deltaCol hn fun s ↦ (α s).rev
    rw [hmvec, L₀.mul_deltaCol]
    simp [L₀, logicVec_def]
  refine ⟨L₀, hL₀, fun L hL ↦ ?_⟩
  ext i c
  obtain ⟨α, rfl⟩ := e.surjective c
  have hmvec : (multiLogicVec n hn α).val = deltaCol (∏ s, n s) (e α) :=
    iteratedColSTP_deltaCol hn fun s ↦ (α s).rev
  have hcol1 : (L.val * (multiLogicVec n hn α).val) i 0 = L.val i (e α) := by
    rw [hmvec, mul_deltaCol_eq_colMat, colMat_apply]
  have hcol2 : (L₀.val * (multiLogicVec n hn α).val) i 0 = L₀.val i (e α) := by
    rw [hmvec, mul_deltaCol_eq_colMat, colMat_apply]
  rw [← hcol1, ← hcol2, hL α, hL₀ α]

/-- Semi-tensor product form of `existsUnique_structuralMatrix`: the unique structural matrix `L_f`
satisfies `L_f ⋉ (α_1 ⋉ ⋯ ⋉ α_k) = logicVec m (f α)` up to canonical dimension reindexing. -/
theorem structuralMatrix_semiTensor_eq {k m : ℕ} (n : Fin k → ℕ)
    (hn : ∀ s, 0 < n s) (f : ((s : Fin k) → Fin (n s)) → Fin m)
    (L : LogicMatrix m (∏ s, n s))
    (hL : ∀ α : (s : Fin k) → Fin (n s),
      L.val * (multiLogicVec n hn α).val = (logicVec m (f α)).val)
    (α : (s : Fin k) → Fin (n s)) :
    Matrix.reindex
        (finCongr (by
          have hp : 0 < ∏ s : Fin k, n s := Finset.prod_pos fun s _ ↦ hn s
          rw [Nat.lcm_self, Nat.div_self hp, mul_one]))
        (finCongr (by
          have hp : 0 < ∏ s : Fin k, n s := Finset.prod_pos fun s _ ↦ hn s
          rw [Nat.lcm_self, Nat.div_self hp, mul_one]))
        (Matrix.semiTensor L.val (multiLogicVec n hn α).val) =
      (logicVec m (f α)).val := by
  have hp : 0 < ∏ s : Fin k, n s := Finset.prod_pos fun s _ ↦ hn s
  rw [semiTensor_eq_mul_of_eq hp L.val (multiLogicVec n hn α).val, hL α]

end StructuralMatrix

end Papers.arxiv_2210_01015
