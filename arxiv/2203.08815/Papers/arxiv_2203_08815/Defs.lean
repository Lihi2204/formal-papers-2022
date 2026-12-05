module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bauckhage, Thore Gerlach, Nico
   Piatkowski, "QUBOs for Sorting Lists and Building Trees", arXiv:2203.08815,
   https://arxiv.org/abs/2203.08815. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Tree.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBOs for Sorting Lists and Building Trees

Core mathematical definitions for the formalization of Bauckhage, Gerlach, and Piatkowski,
*"QUBOs for Sorting Lists and Building Trees"* (`arXiv:2203.08815`):

* Binary and bipolar decision vectors, QUBO/Ising/Hopfield objectives and global minimizers
  (`main.tex`, Eqs. `eq:QUBO`, `eq:Ising`, `eq:Hopfield`).
* Column-major vectorization `vecMat` and matricization `matVec`, Kronecker constraint and
  objective matrices `matN`, `matCr`, `matCc`, and QUBO parameters `quboMatR`, `quboVecR`
  (`main.tex`, Section 2 and Appendix Lemma 1 `lem:1`).
* `L¹`-normalization `l1Normalize` and default sorting/tree/heap program vectors
  (`main.tex`, Sections 3 and 4).
* Breadth-first tree reconstruction `bfsToTree` targeting `BinaryTree` and
  `Cslib.DataStructure.SearchTree.Ordered`, plus general `b`-ary max-heaps `IsMaxHeap`.
-/

public section

namespace Papers.arxiv_2203_08815

open Matrix
open scoped Kronecker BigOperators

/-! ### Binary, Bipolar, and Matrix Predicates -/

/-- A real vector `z` is binary if every coordinate lies in `{0, 1}` (`main.tex:117`). -/
def IsBinaryVec {ι : Type*} (z : ι → ℝ) : Prop :=
  ∀ i, z i = 0 ∨ z i = 1

/-- Characterization of `IsBinaryVec`. -/
theorem isBinaryVec_iff {ι : Type*} (z : ι → ℝ) :
    IsBinaryVec z ↔ ∀ i, z i = 0 ∨ z i = 1 := by rfl

/-- A real vector `s` is bipolar if every coordinate lies in `{-1, 1}` (`main.tex:383`). -/
def IsBipolarVec {ι : Type*} (s : ι → ℝ) : Prop :=
  ∀ i, s i = -1 ∨ s i = 1

/-- Characterization of `IsBipolarVec`. -/
theorem isBipolarVec_iff {ι : Type*} (s : ι → ℝ) :
    IsBipolarVec s ↔ ∀ i, s i = -1 ∨ s i = 1 := by rfl

/-- A square real matrix `M` is binary if every entry lies in `{0, 1}` (`main.tex:132`). -/
def IsBinaryMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Characterization of `IsBinaryMatrix`. -/
theorem isBinaryMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsBinaryMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Affine bijection sending binary vectors `{0, 1}^N` to bipolar vectors `{-1, 1}^N`,
defined by `s = 2 z - 1` (`main.tex:383`). -/
def binaryToBipolar {ι : Type*} (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ 2 * z i - 1

/-- Inverse affine bijection sending bipolar vectors `{-1, 1}^N` to binary vectors `{0, 1}^N`,
defined by `z = (s + 1) / 2` (`main.tex:383`). -/
noncomputable def bipolarToBinary {ι : Type*} (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ (s i + 1) / 2

/-- Coordinate formula for `binaryToBipolar`. -/
theorem binaryToBipolar_apply {ι : Type*} (z : ι → ℝ) (i : ι) :
    binaryToBipolar z i = 2 * z i - 1 := by rfl

/-- Coordinate formula for `bipolarToBinary`. -/
theorem bipolarToBinary_apply {ι : Type*} (s : ι → ℝ) (i : ι) :
    bipolarToBinary s i = (s i + 1) / 2 := by rfl

/-- `bipolarToBinary` is a left inverse of `binaryToBipolar` (`main.tex:383`). -/
@[simp]
theorem bipolarToBinary_binaryToBipolar {ι : Type*} (z : ι → ℝ) :
    bipolarToBinary (binaryToBipolar z) = z := by
  ext i
  rw [bipolarToBinary_apply, binaryToBipolar_apply]
  ring

/-- `binaryToBipolar` is a left inverse of `bipolarToBinary` (`main.tex:383`). -/
@[simp]
theorem binaryToBipolar_bipolarToBinary {ι : Type*} (s : ι → ℝ) :
    binaryToBipolar (bipolarToBinary s) = s := by
  ext i
  rw [binaryToBipolar_apply, bipolarToBinary_apply]
  ring

/-- `binaryToBipolar` maps binary vectors into bipolar vectors (`main.tex:383`). -/
theorem isBipolar_binaryToBipolar {ι : Type*} {z : ι → ℝ} (hz : IsBinaryVec z) :
    IsBipolarVec (binaryToBipolar z) := by
  intro i
  rw [binaryToBipolar_apply]
  rcases hz i with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

/-- `bipolarToBinary` maps bipolar vectors into binary vectors (`main.tex:383`). -/
theorem isBinary_bipolarToBinary {ι : Type*} {s : ι → ℝ} (hs : IsBipolarVec s) :
    IsBinaryVec (bipolarToBinary s) := by
  intro i
  rw [bipolarToBinary_apply]
  rcases hs i with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

/-! ### QUBO, Ising, and Hopfield Objectives -/

/-- The quadratic-plus-linear QUBO/Ising objective `zᵀ R z + rᵀ z` (`main.tex:117`, `eq:QUBO`). -/
def quboObj {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (R *ᵥ z) + r ⬝ᵥ z

/-- Explicit formula for `quboObj`. -/
theorem quboObj_eq {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) (z : ι → ℝ) :
    quboObj R r z = z ⬝ᵥ (R *ᵥ z) + r ⬝ᵥ z := by rfl

/-- `z` is a global minimizer of the binary QUBO `zᵀ R z + rᵀ z` over `{0, 1}^N`
(`main.tex:117`, `eq:QUBO`). -/
def IsQuboMinimizer {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) (z : ι → ℝ) : Prop :=
  IsBinaryVec z ∧ ∀ z' : ι → ℝ, IsBinaryVec z' → quboObj R r z ≤ quboObj R r z'

/-- Characterization of `IsQuboMinimizer`. -/
theorem isQuboMinimizer_iff {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ)
    (z : ι → ℝ) :
    IsQuboMinimizer R r z ↔
      IsBinaryVec z ∧ ∀ z' : ι → ℝ, IsBinaryVec z' → quboObj R r z ≤ quboObj R r z' := by rfl

/-- `s` is a global minimizer of the bipolar Ising objective `sᵀ Q s + qᵀ s` over `{-1, 1}^N`
(`main.tex:386`, `eq:Ising`). -/
def IsIsingMinimizer {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) : Prop :=
  IsBipolarVec s ∧ ∀ s' : ι → ℝ, IsBipolarVec s' → quboObj Q q s ≤ quboObj Q q s'

/-- Characterization of `IsIsingMinimizer`. -/
theorem isIsingMinimizer_iff {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (s : ι → ℝ) :
    IsIsingMinimizer Q q s ↔
      IsBipolarVec s ∧ ∀ s' : ι → ℝ, IsBipolarVec s' → quboObj Q q s ≤ quboObj Q q s' := by rfl

/-- The Hopfield network energy `-(1/2) sᵀ W s + θᵀ s` (`main.tex:395`, `eq:Hopfield`). -/
noncomputable def hopfieldEnergy {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (θ : ι → ℝ)
    (s : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (s ⬝ᵥ (W *ᵥ s)) + θ ⬝ᵥ s

/-- Explicit formula for `hopfieldEnergy`. -/
theorem hopfieldEnergy_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (θ : ι → ℝ) (s : ι → ℝ) :
    hopfieldEnergy W θ s = -(1 / 2 : ℝ) * (s ⬝ᵥ (W *ᵥ s)) + θ ⬝ᵥ s := by rfl

/-- `s` is a global minimizer of the Hopfield energy over bipolar states `{-1, 1}^N`
(`main.tex:395`, `eq:Hopfield`). -/
def IsHopfieldMinimizer {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (θ : ι → ℝ)
    (s : ι → ℝ) : Prop :=
  IsBipolarVec s ∧ ∀ s' : ι → ℝ, IsBipolarVec s' → hopfieldEnergy W θ s ≤ hopfieldEnergy W θ s'

/-- Characterization of `IsHopfieldMinimizer`. -/
theorem isHopfieldMinimizer_iff {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (θ : ι → ℝ)
    (s : ι → ℝ) :
    IsHopfieldMinimizer W θ s ↔
      IsBipolarVec s ∧
        ∀ s' : ι → ℝ, IsBipolarVec s' → hopfieldEnergy W θ s ≤ hopfieldEnergy W θ s' := by rfl

/-- Squared Euclidean norm `‖v‖² = ∑ i, (v i)²` of a real vector (`main.tex:43`). -/
def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

/-- Sum formula for `sqNorm`. -/
theorem sqNorm_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    sqNorm v = ∑ i, (v i) ^ 2 := by rfl

/-- The `L¹` norm `∑ i, |x i|` of a real vector (`main.tex:365`). -/
def l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

/-- Sum formula for `l1Norm`. -/
theorem l1Norm_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l1Norm x = ∑ i, |x i| := by rfl

/-- `L¹`-normalized vector `x'_i = x_i / ∑_j |x_j|` (`main.tex:365`, `eq:normalization`). -/
noncomputable def l1Normalize {ι : Type*} [Fintype ι] (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i / l1Norm x

/-- Coordinate formula for `l1Normalize`. -/
theorem l1Normalize_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    l1Normalize x i = x i / l1Norm x := by rfl

/-- Squared Euclidean norm equals the self dot product `v ⬝ᵥ v`. -/
theorem sqNorm_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    sqNorm v = v ⬝ᵥ v := by
  simp only [sqNorm, dotProduct, sq]

/-- Squared Euclidean norm is nonnegative. -/
theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- The `L¹` norm is nonnegative. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-! ### Vectorization, Matricization, and Kronecker Matrices -/

/-- Column-major vectorization `vec(M) ∈ ℝ^{n²}` stacking the columns of `M ∈ ℝ^{n × n}`
(`main.tex:138`, `main.tex:472`). Index `(col, row)` maps via `finProdFinEquiv` to
`col * n + row`. -/
def vecMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin (n * n) → ℝ :=
  fun k ↦ M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1

/-- Column-major matricization `mat(v) ∈ ℝ^{n × n}` inverting `vecMat` (`main.tex:138`). -/
def matVec {n : ℕ} (v : Fin (n * n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

/-- Entry of `vecMat M` at paired index `finProdFinEquiv (c, r)` is `M r c`. -/
@[simp]
theorem vecMat_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c r : Fin n) :
    vecMat M (finProdFinEquiv (c, r)) = M r c := by
  simp [vecMat]

/-- Entry of `matVec v` at `(i, j)` is `v (finProdFinEquiv (j, i))`. -/
theorem matVec_apply {n : ℕ} (v : Fin (n * n) → ℝ) (i j : Fin n) :
    matVec v i j = v (finProdFinEquiv (j, i)) := by rfl

/-- `matVec` is a left inverse of `vecMat` (`main.tex:138`). -/
@[simp]
theorem matVec_vecMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matVec (vecMat M) = M := by
  ext i j
  rw [matVec_apply, vecMat_apply]

/-- `vecMat` is a left inverse of `matVec` (`main.tex:138`). -/
@[simp]
theorem vecMat_matVec {n : ℕ} (v : Fin (n * n) → ℝ) :
    vecMat (matVec v) = v := by
  ext k
  change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
  rw [Equiv.apply_symm_apply]

/-- `vecMat M` is binary iff `M` is a binary matrix. -/
theorem isBinaryVec_vecMat_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsBinaryVec (vecMat M) ↔ IsBinaryMatrix M := by
  constructor
  · intro h i j
    simpa [vecMat] using h (finProdFinEquiv (j, i))
  · intro h k
    exact h (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1

/-- `matVec v` is binary iff `v` is a binary vector. -/
theorem isBinaryMatrix_matVec_iff {n : ℕ} (v : Fin (n * n) → ℝ) :
    IsBinaryMatrix (matVec v) ↔ IsBinaryVec v := by
  rw [← isBinaryVec_vecMat_iff (matVec v), vecMat_matVec]

/-- View `v : Fin n → ℝ` as a `1 × n` row matrix `vᵀ` (`Matrix Unit (Fin n) ℝ`). -/
def rowVec {n : ℕ} (v : Fin n → ℝ) : Matrix Unit (Fin n) ℝ :=
  Matrix.of fun _ j ↦ v j

/-- The `n × n²` Kronecker product `I_n ⊗ vᵀ` (`main.tex:182`, `main.tex:473`), constructed from
Mathlib's `Matrix.kronecker` (`⊗ₖ`) and reindexed to `Fin n × Fin (n * n)`. -/
def kronEyeRow {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin (n * n)) ℝ :=
  Matrix.reindex (Equiv.prodPUnit (Fin n)) finProdFinEquiv
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ rowVec v)

/-- The `n × n²` Kronecker product `vᵀ ⊗ I_n` (`main.tex:193`), constructed from
Mathlib's `Matrix.kronecker` (`⊗ₖ`) and reindexed to `Fin n × Fin (n * n)`. -/
def kronRowEye {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin (n * n)) ℝ :=
  Matrix.reindex (Equiv.punitProd (Fin n)) finProdFinEquiv
    (rowVec v ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Entry formula for `I_n ⊗ vᵀ` at row `i` and column `finProdFinEquiv (c, r)`. -/
@[simp]
theorem kronEyeRow_apply {n : ℕ} (v : Fin n → ℝ) (i c r : Fin n) :
    kronEyeRow v i (finProdFinEquiv (c, r)) = if i = c then v r else 0 := by
  simp only [kronEyeRow, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply,
    Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.one_apply, rowVec, Matrix.of_apply]
  split_ifs <;> simp

/-- Entry formula for `vᵀ ⊗ I_n` at row `i` and column `finProdFinEquiv (c, r)`. -/
@[simp]
theorem kronRowEye_apply {n : ℕ} (v : Fin n → ℝ) (i c r : Fin n) :
    kronRowEye v i (finProdFinEquiv (c, r)) = if i = r then v c else 0 := by
  simp only [kronRowEye, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.punitProd_symm_apply,
    Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.one_apply, rowVec, Matrix.of_apply]
  split_ifs <;> simp

/-- Objective matrix `N = I_n ⊗ nᵀ ∈ ℝ^{n × n²}` (`main.tex:182`, `eq:matN`). -/
def matN {n : ℕ} (nvec : Fin n → ℝ) : Matrix (Fin n) (Fin (n * n)) ℝ :=
  kronEyeRow nvec

/-- Row-sum constraint matrix `C_r = 1ᵀ ⊗ I_n ∈ ℝ^{n × n²}` (`main.tex:193`, `eq:matCr`). -/
def matCr (n : ℕ) : Matrix (Fin n) (Fin (n * n)) ℝ :=
  kronRowEye (1 : Fin n → ℝ)

/-- Column-sum constraint matrix `C_c = I_n ⊗ 1ᵀ ∈ ℝ^{n × n²}` (`main.tex:194`, `eq:matCc`). -/
def matCc (n : ℕ) : Matrix (Fin n) (Fin (n * n)) ℝ :=
  kronEyeRow (1 : Fin n → ℝ)

/-- `matN` equals `kronEyeRow nvec`. -/
theorem matN_eq {n : ℕ} (nvec : Fin n → ℝ) : matN nvec = kronEyeRow nvec := by rfl

/-- `matCr` equals `kronRowEye 1`. -/
theorem matCr_eq (n : ℕ) : matCr n = kronRowEye (1 : Fin n → ℝ) := by rfl

/-- `matCc` equals `kronEyeRow 1`. -/
theorem matCc_eq (n : ℕ) : matCc n = kronEyeRow (1 : Fin n → ℝ) := by rfl

/-- Entry formula for `matN nvec`. -/
@[simp]
theorem matN_apply {n : ℕ} (nvec : Fin n → ℝ) (i c r : Fin n) :
    matN nvec i (finProdFinEquiv (c, r)) = if i = c then nvec r else 0 :=
  kronEyeRow_apply nvec i c r

/-- Entry formula for `matCr n`. -/
@[simp]
theorem matCr_apply {n : ℕ} (i c r : Fin n) :
    matCr n i (finProdFinEquiv (c, r)) = if i = r then 1 else 0 := by
  simp [matCr]

/-- Entry formula for `matCc n`. -/
@[simp]
theorem matCc_apply {n : ℕ} (i c r : Fin n) :
    matCc n i (finProdFinEquiv (c, r)) = if i = c then 1 else 0 := by
  simp [matCc]

/-! ### Matrix LP, Vector LP, Lagrangian, and Sorting/Reordering QUBO Parameters -/

/-- `P` solves the constrained binary matrix LP (`main.tex:166`, `eq:qubo-step1`):
minimize `-xᵀ Zᵀ n` over `Z ∈ {0, 1}^{n × n}` with `Z 1 = 1` and `Zᵀ 1 = 1`. -/
def IsMatrixLPMinimizer {n : ℕ} (x nvec : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsBinaryMatrix P ∧ P *ᵥ 1 = 1 ∧ Pᵀ *ᵥ 1 = 1 ∧
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsBinaryMatrix Z → Z *ᵥ 1 = 1 → Zᵀ *ᵥ 1 = 1 →
      -(x ⬝ᵥ (Pᵀ *ᵥ nvec)) ≤ -(x ⬝ᵥ (Zᵀ *ᵥ nvec))

/-- Characterization of `IsMatrixLPMinimizer`. -/
theorem isMatrixLPMinimizer_iff {n : ℕ} (x nvec : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixLPMinimizer x nvec P ↔
      IsBinaryMatrix P ∧ P *ᵥ 1 = 1 ∧ Pᵀ *ᵥ 1 = 1 ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsBinaryMatrix Z → Z *ᵥ 1 = 1 → Zᵀ *ᵥ 1 = 1 →
          -(x ⬝ᵥ (Pᵀ *ᵥ nvec)) ≤ -(x ⬝ᵥ (Zᵀ *ᵥ nvec)) := by rfl

/-- `z` solves the constrained binary vector LP (`main.tex:199`, `eq:qubo-step3`):
minimize `-xᵀ N z` over `z ∈ {0, 1}^{n²}` with `C_r z = 1` and `C_c z = 1`. -/
def IsVectorLPMinimizer {n : ℕ} (x nvec : Fin n → ℝ) (z : Fin (n * n) → ℝ) : Prop :=
  IsBinaryVec z ∧ matCr n *ᵥ z = 1 ∧ matCc n *ᵥ z = 1 ∧
    ∀ z' : Fin (n * n) → ℝ, IsBinaryVec z' → matCr n *ᵥ z' = 1 → matCc n *ᵥ z' = 1 →
      -(x ⬝ᵥ (matN nvec *ᵥ z)) ≤ -(x ⬝ᵥ (matN nvec *ᵥ z'))

/-- Characterization of `IsVectorLPMinimizer`. -/
theorem isVectorLPMinimizer_iff {n : ℕ} (x nvec : Fin n → ℝ) (z : Fin (n * n) → ℝ) :
    IsVectorLPMinimizer x nvec z ↔
      IsBinaryVec z ∧ matCr n *ᵥ z = 1 ∧ matCc n *ᵥ z = 1 ∧
        ∀ z' : Fin (n * n) → ℝ, IsBinaryVec z' → matCr n *ᵥ z' = 1 → matCc n *ᵥ z' = 1 →
          -(x ⬝ᵥ (matN nvec *ᵥ z)) ≤ -(x ⬝ᵥ (matN nvec *ᵥ z')) := by rfl

/-- The Lagrangian `L(z, λ_r, λ_c)` (`main.tex:225–228`). -/
def quboLagrangian {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ) (z : Fin (n * n) → ℝ) : ℝ :=
  -(x ⬝ᵥ (matN nvec *ᵥ z))
    + lamR * (z ⬝ᵥ (((matCr n)ᵀ * matCr n) *ᵥ z) - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCr n *ᵥ z)))
    + lamC * (z ⬝ᵥ (((matCc n)ᵀ * matCc n) *ᵥ z) - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCc n *ᵥ z)))

/-- Explicit formula for `quboLagrangian`. -/
theorem quboLagrangian_eq {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (z : Fin (n * n) → ℝ) :
    quboLagrangian x nvec lamR lamC z =
      -(x ⬝ᵥ (matN nvec *ᵥ z))
        + lamR * (z ⬝ᵥ (((matCr n)ᵀ * matCr n) *ᵥ z)
          - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCr n *ᵥ z)))
        + lamC * (z ⬝ᵥ (((matCc n)ᵀ * matCc n) *ᵥ z)
          - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCc n *ᵥ z))) := by rfl

/-- The QUBO quadratic matrix `R = λ_r C_rᵀ C_r + λ_c C_cᵀ C_c` (`main.tex:236`, `eq:matR`). -/
def quboMatR (n : ℕ) (lamR lamC : ℝ) : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  lamR • ((matCr n)ᵀ * matCr n) + lamC • ((matCc n)ᵀ * matCc n)

/-- Explicit formula for `quboMatR`. -/
theorem quboMatR_eq (n : ℕ) (lamR lamC : ℝ) :
    quboMatR n lamR lamC =
      lamR • ((matCr n)ᵀ * matCr n) + lamC • ((matCc n)ᵀ * matCc n) := by rfl

/-- The QUBO linear vector `r = -Nᵀ x - 2 (λ_r C_r + λ_c C_c)ᵀ 1` (`main.tex:237`, `eq:vecR`). -/
def quboVecR {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ) : Fin (n * n) → ℝ :=
  -((matN nvec)ᵀ *ᵥ x) - (2 : ℝ) • ((lamR • matCr n + lamC • matCc n)ᵀ *ᵥ (1 : Fin n → ℝ))

/-- Explicit formula for `quboVecR`. -/
theorem quboVecR_eq {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ) :
    quboVecR x nvec lamR lamC =
      -((matN nvec)ᵀ *ᵥ x)
        - (2 : ℝ) • ((lamR • matCr n + lamC • matCc n)ᵀ *ᵥ (1 : Fin n → ℝ)) := by rfl

/-- Ascending sorting auxiliary vector `n = [1, 2, …, n]ᵀ` (`main.tex:160`). -/
def sortWeights (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (i.val : ℝ) + 1

/-- Reverse descending auxiliary vector `[n, n - 1, …, 1]ᵀ`, a strict `b`-ary max-heap program
for every branching factor `b ≥ 1` (`main.tex:273`). -/
def reverseWeights (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (n - i.val : ℝ)

/-- Coordinate formula for `sortWeights`. -/
theorem sortWeights_apply {n : ℕ} (i : Fin n) : sortWeights n i = (i.val : ℝ) + 1 := by rfl

/-- Coordinate formula for `reverseWeights`. -/
theorem reverseWeights_apply {n : ℕ} (i : Fin n) :
    reverseWeights n i = (n - i.val : ℝ) := by rfl

/-! ### Ising and Hopfield Parameter Maps -/

/-- Ising quadratic matrix `Q = (1/4) R` (`main.tex:388`, `eq:Ising`). -/
noncomputable def isingMatQ {ι : Type*} (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 4 : ℝ) • R

/-- Explicit formula for `isingMatQ`. -/
theorem isingMatQ_eq {ι : Type*} (R : Matrix ι ι ℝ) :
    isingMatQ R = (1 / 4 : ℝ) • R := by rfl

/-- Ising linear vector `q = (1/2) R 1 + (1/2) r` (`main.tex:388`, `eq:Ising`). -/
noncomputable def isingVecq {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (R *ᵥ 1) + (1 / 2 : ℝ) • r

/-- Explicit formula for `isingVecq`. -/
theorem isingVecq_eq {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) :
    isingVecq R r = (1 / 2 : ℝ) • (R *ᵥ 1) + (1 / 2 : ℝ) • r := by rfl

/-- Hopfield weight matrix `W = -2 Q` (`main.tex:392`, `eq:Hopfield`). -/
noncomputable def hopfieldWeightW {ι : Type*} (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (-2 : ℝ) • isingMatQ R

/-- Explicit formula for `hopfieldWeightW`. -/
theorem hopfieldWeightW_eq {ι : Type*} (R : Matrix ι ι ℝ) :
    hopfieldWeightW R = (-2 : ℝ) • isingMatQ R := by rfl

/-- Hopfield bias vector `θ = q` (`main.tex:392`, `eq:Hopfield`). -/
noncomputable def hopfieldBiasθ {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) : ι → ℝ :=
  isingVecq R r

/-- Explicit formula for `hopfieldBiasθ`. -/
theorem hopfieldBiasθ_eq {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (r : ι → ℝ) :
    hopfieldBiasθ R r = isingVecq R r := by rfl

/-- Zero out the diagonal of a square matrix (standard zero-diagonal Hopfield weight convention
used in the Figure 3 energy traces of `main.tex:304–356`). -/
def zeroDiag {ι : Type*} [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else W i j

/-- Flip the `k`-th coordinate of a bipolar vector `s` (single-spin flip). -/
def flipCoord {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (k : ι) : ι → ℝ :=
  Function.update s k (-s k)

/-- A bipolar state `s` is a strict single-spin-flip (Hamming-1) local minimum of energy `E`
if flipping any single coordinate strictly increases `E` (`main.tex:399`). -/
def IsStrictSingleFlipLocalMin {ι : Type*} [DecidableEq ι] (E : (ι → ℝ) → ℝ)
    (s : ι → ℝ) : Prop :=
  IsBipolarVec s ∧ ∀ k : ι, E s < E (flipCoord s k)

/-- Characterization of `IsStrictSingleFlipLocalMin`. -/
theorem isStrictSingleFlipLocalMin_iff {ι : Type*} [DecidableEq ι] (E : (ι → ℝ) → ℝ)
    (s : ι → ℝ) :
    IsStrictSingleFlipLocalMin E s ↔
      IsBipolarVec s ∧ ∀ k : ι, E s < E (flipCoord s k) := by rfl

/-- Entry formula for `zeroDiag`. -/
theorem zeroDiag_apply {ι : Type*} [DecidableEq ι] (W : Matrix ι ι ℝ) (i j : ι) :
    zeroDiag W i j = if i = j then 0 else W i j := by rfl

/-- `flipCoord s k` negates coordinate `k`. -/
@[simp]
theorem flipCoord_self {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (k : ι) :
    flipCoord s k k = -s k := by
  simp [flipCoord]

/-- `flipCoord s k` leaves every coordinate `j ≠ k` unchanged. -/
theorem flipCoord_ne {ι : Type*} [DecidableEq ι] (s : ι → ℝ) {k j : ι} (h : j ≠ k) :
    flipCoord s k j = s j := by
  simp [flipCoord, h]

/-- Flipping a single coordinate preserves bipolarity. -/
theorem isBipolar_flipCoord {ι : Type*} [DecidableEq ι] {s : ι → ℝ} (hs : IsBipolarVec s)
    (k : ι) : IsBipolarVec (flipCoord s k) := by
  intro j
  by_cases h : j = k
  · subst h
    rcases hs j with hj | hj
    · right; simp [hj]
    · left; simp [hj]
  · rw [flipCoord_ne s h]; exact hs j

/-! ### Breadth-First Tree Serialization, Binary Search Trees, and `b`-ary Max-Heaps -/

/-- Reachability relation in the infinite 0-indexed binary tree (`r ↦ 2 * r + 1, 2 * r + 2`). -/
inductive IsBfsDescendant : ℕ → ℕ → Prop
  | refl (r : ℕ) : IsBfsDescendant r r
  | left {r i : ℕ} : IsBfsDescendant (2 * r + 1) i → IsBfsDescendant r i
  | right {r i : ℕ} : IsBfsDescendant (2 * r + 2) i → IsBfsDescendant r i

/-- Root-to-node path in the 0-indexed BFS binary tree (`false` = left, `true` = right). -/
def bfsPath : ℕ → List Bool
  | 0 => []
  | idx + 1 => bfsPath (idx / 2) ++ [decide (idx % 2 = 1)]
termination_by idx => idx

/-- `bfsPath 0` is the empty path. -/
@[simp]
theorem bfsPath_zero : bfsPath 0 = [] := by
  rw [bfsPath]

/-- Step equation for `bfsPath` at `idx + 1`. -/
theorem bfsPath_succ (idx : ℕ) :
    bfsPath (idx + 1) = bfsPath (idx / 2) ++ [decide (idx % 2 = 1)] := by
  rw [bfsPath]

/-- Follow a root-to-node Boolean path inside a `BinaryTree`. -/
def subtreeAt {α : Type*} : BinaryTree α → List Bool → BinaryTree α
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node _ l _, false :: ps => subtreeAt l ps
  | .node _ _ r, true :: ps => subtreeAt r ps

/-- Empty path returns the tree itself. -/
@[simp]
theorem subtreeAt_empty {α : Type*} (t : BinaryTree α) : subtreeAt t [] = t := by
  cases t <;> rfl

/-- Any path inside `.nil` returns `.nil`. -/
@[simp]
theorem subtreeAt_nil {α : Type*} (q : List Bool) :
    subtreeAt (.nil : BinaryTree α) q = .nil := by
  cases q with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Stepping left from a node follows its left subtree. -/
@[simp]
theorem subtreeAt_node_false {α : Type*} (a : α) (l r : BinaryTree α) (ps : List Bool) :
    subtreeAt (.node a l r) (false :: ps) = subtreeAt l ps := by rfl

/-- Stepping right from a node follows its right subtree. -/
@[simp]
theorem subtreeAt_node_true {α : Type*} (a : α) (l r : BinaryTree α) (ps : List Bool) :
    subtreeAt (.node a l r) (true :: ps) = subtreeAt r ps := by rfl

/-- Reconstruct the subtree rooted at 0-indexed BFS position `idx` from an array `y : Fin n → α`,
putting the left child at `2 * idx + 1` and the right child at `2 * idx + 2` (`main.tex:265`). -/
def bfsSubtree {α : Type*} {n : ℕ} (y : Fin n → α) (idx : ℕ) : BinaryTree α :=
  if h : idx < n then
    .node (y ⟨idx, h⟩) (bfsSubtree y (2 * idx + 1)) (bfsSubtree y (2 * idx + 2))
  else
    .nil
termination_by n - idx

/-- Reconstruct the complete binary tree `BinaryTree α` from its 0-indexed breadth-first
serialization `y : Fin n → α` (`main.tex:265`, Fig. 1). -/
def bfsToTree {α : Type*} {n : ℕ} (y : Fin n → α) : BinaryTree α :=
  bfsSubtree y 0

/-- `bfsToTree` equals `bfsSubtree y 0`. -/
theorem bfsToTree_eq {α : Type*} {n : ℕ} (y : Fin n → α) :
    bfsToTree y = bfsSubtree y 0 := by rfl

/-- Unfolding equation for `bfsSubtree` at an in-bounds index `idx < n`. -/
theorem bfsSubtree_of_lt {α : Type*} {n : ℕ} (y : Fin n → α) {idx : ℕ} (h : idx < n) :
    bfsSubtree y idx =
      .node (y ⟨idx, h⟩) (bfsSubtree y (2 * idx + 1)) (bfsSubtree y (2 * idx + 2)) := by
  rw [bfsSubtree]
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `bfsSubtree` at an out-of-bounds index `n ≤ idx`. -/
theorem bfsSubtree_of_ge {α : Type*} {n : ℕ} (y : Fin n → α) {idx : ℕ} (h : n ≤ idx) :
    bfsSubtree y idx = .nil := by
  rw [bfsSubtree]
  simp only [Nat.not_lt.mpr h, ↓reduceDIte]

/-- Weak binary search tree invariant (allowing equal keys via `≤`) on `BinaryTree ℝ`,
complementing the strict `Cslib.DataStructure.SearchTree.Ordered` for possibly repeated keys. -/
def IsWeakBST : BinaryTree ℝ → Prop
  | .nil => True
  | .node a l r =>
      IsWeakBST l ∧ IsWeakBST r ∧
        (∀ x ∈ Cslib.DataStructure.SearchTree.elements l, x ≤ a) ∧
        (∀ x ∈ Cslib.DataStructure.SearchTree.elements r, a ≤ x)

/-- Empty tree satisfies `IsWeakBST`. -/
@[simp]
theorem isWeakBST_nil : IsWeakBST .nil := by
  trivial

/-- Node characterization of `IsWeakBST`. -/
theorem isWeakBST_node_iff (a : ℝ) (l r : BinaryTree ℝ) :
    IsWeakBST (.node a l r) ↔
      IsWeakBST l ∧ IsWeakBST r ∧
        (∀ x ∈ Cslib.DataStructure.SearchTree.elements l, x ≤ a) ∧
        (∀ x ∈ Cslib.DataStructure.SearchTree.elements r, a ≤ x) := by rfl

/-- Number of nodes in the complete binary tree on `Fin n` rooted at 0-indexed position `idx`. -/
def bfsSubtreeSize (n idx : ℕ) : ℕ :=
  if idx < n then 1 + bfsSubtreeSize n (2 * idx + 1) + bfsSubtreeSize n (2 * idx + 2) else 0
termination_by n - idx

/-- Unfolding equation for `bfsSubtreeSize` at `idx < n`. -/
theorem bfsSubtreeSize_of_lt {n idx : ℕ} (h : idx < n) :
    bfsSubtreeSize n idx = 1 + bfsSubtreeSize n (2 * idx + 1) + bfsSubtreeSize n (2 * idx + 2) := by
  rw [bfsSubtreeSize]
  simp only [h, ↓reduceIte]

/-- Unfolding equation for `bfsSubtreeSize` at `n ≤ idx`. -/
theorem bfsSubtreeSize_of_ge {n idx : ℕ} (h : n ≤ idx) :
    bfsSubtreeSize n idx = 0 := by
  rw [bfsSubtreeSize]
  simp only [Nat.not_lt.mpr h, ↓reduceIte]

/-- Minimum 0-based inorder rank in the subtree rooted at `idx` of a complete binary tree
of size `n` (subtraction-free recursion on `idx`). -/
def bstSubtreeLo (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | idx + 1 =>
      let p := idx / 2
      if idx % 2 = 0 then
        bstSubtreeLo n p
      else
        bstSubtreeLo n p + bfsSubtreeSize n (2 * p + 1) + 1
termination_by idx => idx

/-- Root subtree lower bound is `0`. -/
@[simp]
theorem bstSubtreeLo_zero (n : ℕ) : bstSubtreeLo n 0 = 0 := by
  rw [bstSubtreeLo]

/-- Left child `2 * p + 1` inherits the lower bound of its parent `p`. -/
theorem bstSubtreeLo_left (n p : ℕ) :
    bstSubtreeLo n (2 * p + 1) = bstSubtreeLo n p := by
  rw [bstSubtreeLo]
  have hdiv : 2 * p / 2 = p := by omega
  simp [hdiv]

/-- Right child `2 * p + 2` starts immediately after the parent's inorder rank. -/
theorem bstSubtreeLo_right (n p : ℕ) :
    bstSubtreeLo n (2 * p + 2) = bstSubtreeLo n p + bfsSubtreeSize n (2 * p + 1) + 1 := by
  have heq : 2 * p + 2 = (2 * p + 1) + 1 := by omega
  rw [heq, bstSubtreeLo]
  have hdiv : (2 * p + 1) / 2 = p := by omega
  simp [hdiv]

/-- 0-based inorder rank of node `idx` in the complete binary tree of size `n`. -/
def bstInorderRank (n idx : ℕ) : ℕ :=
  bstSubtreeLo n idx + bfsSubtreeSize n (2 * idx + 1)

/-- Explicit formula for `bstInorderRank`. -/
theorem bstInorderRank_eq (n idx : ℕ) :
    bstInorderRank n idx = bstSubtreeLo n idx + bfsSubtreeSize n (2 * idx + 1) := by rfl

/-- General `n`-element BST program vector (`1`-based inorder ranks in `[1, n]`), generalizing
Eq. (20) `[4, 2, 6, 1, 3, 5, 7]` to arbitrary `n : ℕ` (`main.tex:269–273`). -/
def bstProgram (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (bstInorderRank n i.val : ℝ) + 1

/-- Coordinate formula for `bstProgram`. -/
theorem bstProgram_apply (n : ℕ) (i : Fin n) :
    bstProgram n i = (bstInorderRank n i.val : ℝ) + 1 := by rfl

/-- A serialized `b`-ary maximum heap (`b ≥ 1`): every internal node `i` has label `≥` each
child at index `b * i + c < n` for `1 ≤ c ≤ b` (`main.tex:265`, `main.tex:273`, `main.tex:285`). -/
def IsMaxHeap {n : ℕ} (b : ℕ) (y : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (c : ℕ), 1 ≤ c → c ≤ b → (h : b * i.val + c < n) →
    y ⟨b * i.val + c, h⟩ ≤ y i

/-- Characterization of `IsMaxHeap`. -/
theorem isMaxHeap_iff {n : ℕ} (b : ℕ) (y : Fin n → ℝ) :
    IsMaxHeap b y ↔
      ∀ (i : Fin n) (c : ℕ), 1 ≤ c → c ≤ b → (h : b * i.val + c < n) →
        y ⟨b * i.val + c, h⟩ ≤ y i := by rfl

/-- Strict `b`-ary maximum heap property (strict `>` between parent and children), used to
characterize valid max-heap program vectors `n` (`main.tex:285–291`). -/
def IsStrictMaxHeap {n : ℕ} (b : ℕ) (y : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (c : ℕ), 1 ≤ c → c ≤ b → (h : b * i.val + c < n) →
    y ⟨b * i.val + c, h⟩ < y i

/-- Characterization of `IsStrictMaxHeap`. -/
theorem isStrictMaxHeap_iff {n : ℕ} (b : ℕ) (y : Fin n → ℝ) :
    IsStrictMaxHeap b y ↔
      ∀ (i : Fin n) (c : ℕ), 1 ≤ c → c ≤ b → (h : b * i.val + c < n) →
        y ⟨b * i.val + c, h⟩ < y i := by rfl

/-! ### Concrete `n = 7` Paper Vectors (Sections 3 and 4.5) -/

/-- The paper's 7-element input vector `x = [46, 52, -12, 33, 10, 51, 24]ᵀ` (`main.tex:418`). -/
def paperX7 : Fin 7 → ℝ :=
  ![46, 52, -12, 33, 10, 51, 24]

/-- Explicit value of `paperX7`. -/
theorem paperX7_eq : paperX7 = ![46, 52, -12, 33, 10, 51, 24] := by rfl

/-- The paper's 7-element sorting program `n_S = [1, 2, 3, 4, 5, 6, 7]ᵀ` (`main.tex:423`). -/
def sortProgram7 : Fin 7 → ℝ :=
  sortWeights 7

/-- Explicit value of `sortProgram7`. -/
theorem sortProgram7_eq : sortProgram7 = sortWeights 7 := by rfl

/-- The paper's 7-element binary search tree program `n_T = [4, 2, 6, 1, 3, 5, 7]ᵀ`
(`main.tex:269`, `main.tex:424`). -/
def treeProgram7 : Fin 7 → ℝ :=
  ![4, 2, 6, 1, 3, 5, 7]

/-- Explicit value of `treeProgram7`. -/
theorem treeProgram7_eq : treeProgram7 = ![4, 2, 6, 1, 3, 5, 7] := by rfl

/-- The paper's 7-element maximum heap program `n_H = [7, 3, 6, 1, 2, 4, 5]ᵀ`
(`main.tex:289`, `main.tex:425`). -/
def heapProgram7 : Fin 7 → ℝ :=
  ![7, 3, 6, 1, 2, 4, 5]

/-- Explicit value of `heapProgram7`. -/
theorem heapProgram7_eq : heapProgram7 = ![7, 3, 6, 1, 2, 4, 5] := by rfl

end Papers.arxiv_2203_08815
