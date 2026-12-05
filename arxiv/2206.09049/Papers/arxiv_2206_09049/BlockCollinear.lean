module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai,
   Shi Jin, Hao Wu, "Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate
   Computation of Optimal Transport", arXiv:2206.09049, https://arxiv.org/abs/2206.09049, DOI:
   https://doi.org/10.1007/s10915-023-02403-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09049.CollinearTriangularAlgebra
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Block Collinear Triangular Matrices

This module formalizes Section 5.1 of Liao et al. (`arXiv:2206.09049`) in Lean with standard
axioms: the space $\mathcal{C}^{N,M}$ of $MN \times MN$ block collinear triangular matrices,
membership of every $N \times N$ block in $\mathcal{C}^N$, the $O(MN)$ recursive block
matrix-vector multiplication, the Hadamard commutative monoid on $\mathcal{C}^{N,M}$ and Abelian
unit group on the nowhere-vanishing subset $\mathcal{C}^{N,M}_\times$, and unconditional diagonal
matrix-scaling permutations on both $\mathcal{C}^{N,M}$ and $\mathcal{C}^{N,M}_\times$.

## Main declarations

* `Papers.«arxiv-2206.09049».blockMat`, `matBlock`, `mulVec_blockMat`,
  `diagonal_mul_blockMat_mul_diagonal`: block-indexed `(Fin M × Fin N)` matrices, block
  extraction, block matrix-vector multiplication, and per-block diagonal matrix scaling.
* `Papers.«arxiv-2206.09049».blockColt`, `blockColtSet`, `blockColtUnitSet`,
  `mem_blockColtSet_iff_exists_blockColt`, `mem_blockColtUnitSet_iff`, `blockColtSet_unit_iff`:
  canonical definition and explicit parameter-tuple characterization of $\mathcal{C}^{N,M}$
  (`blockColtSet N M`) and its Hadamard unit subset $\mathcal{C}^{N,M}_\times$
  (`blockColtUnitSet N M`).
* `Papers.«arxiv-2206.09049».blockColtSet_all_blocks_mem`, `blockColt_all_blocks_mem`: every
  `(i, j)`-block of a matrix in `blockColtSet N M` (resp. `blockColtUnitSet N M`) belongs to
  `coltSet N` (resp. `coltUnitSet N`).
* `Papers.«arxiv-2206.09049».bcmv`, `bcmv_eq_mulVec`: $O(MN)$ recursive block matrix-vector
  multiplication and proof of exact agreement with `Matrix.mulVec`.
* `Papers.«arxiv-2206.09049».instCommMonoidBlockColtSet`, `instCommGroupBlockColtUnitSet`,
  `blockColtCounterexample`, `blockColtCounterexample_mem_and_not_exists_hadamard_inv`:
  commutative monoid structure on `blockColtSet N M` under entrywise Hadamard product `⊙`,
  explicit counterexample in `blockColtSet 2 2` without a Hadamard inverse, and Abelian group
  structure on `blockColtUnitSet N M`.
* `Papers.«arxiv-2206.09049».diag_mul_blockColt_mul_diag`, `blockColtLeftScalePerm`,
  `blockColtRightScalePerm`, `blockColtUnitLeftScalePerm`, `blockColtUnitRightScalePerm`,
  `blockColtSet_diagonal_scaling_perm`, `blockColtUnitSet_diagonal_scaling_perm`: explicit
  parameter-update law and unconditional left/right/two-sided diagonal-scaling permutations on
  both `blockColtSet N M` and `blockColtUnitSet N M`.
* `Papers.«arxiv-2206.09049».exists_blockColt_witness`: nontrivial $M = 3, N = 2$ non-vacuity
  witness in `blockColtUnitSet 2 3`.

## Source correspondence

* Section 5.1 (`\label{sec:fs2hd}`):
  - Definition 5.1 ($\mathcal{C}^{N,M}$): `blockColt`, `blockColtSet`, `blockColtUnitSet`,
    `mem_blockColtSet_iff_exists_blockColt`, `mem_blockColtUnitSet_iff`.
  - Equation (`\label{eqn:recursion2d}`): `bcmv`, `bcmv_eq_mulVec`.
  - Theorem 5.2 (`\label{thm:2d}`): `blockColtSet_all_blocks_mem`, `blockColt_all_blocks_mem`,
    `instCommMonoidBlockColtSet`, `blockColtSet_unit_iff`, `instCommGroupBlockColtUnitSet`,
    `blockColtCounterexample_mem_and_not_exists_hadamard_inv`, `diag_mul_blockColt_mul_diag`,
    `blockColtLeftScalePerm`, `blockColtRightScalePerm`, `blockColtUnitLeftScalePerm`,
    `blockColtUnitRightScalePerm`, `blockColtSet_diagonal_scaling_perm`,
    `blockColtUnitSet_diagonal_scaling_perm`.

## Formalization notes

* Definition 5.1 and Theorem 5.2 (`\label{thm:2d}`): as in Section 3 (`\label{thm:colt}` and
  `\label{cor:colt1}`), $(\mathcal{C}^{N,M}, \odot)$ (`blockColtSet N M`) is a commutative monoid
  with identity $\mathbf{1}_{MN}\mathbf{1}_{MN}^T$ and diagonal matrix scaling acts by
  permutations unconditionally on `blockColtSet N M` (`blockColtLeftScalePerm`,
  `blockColtRightScalePerm`), whereas Hadamard inverses require all entries (equivalently all
  diagonal and superdiagonal CoLT parameters $\gamma_{k,i}, \gamma'_{k,i}$ in addition to
  $r, r', r^L, r^U$) to be nonzero (`blockColtCounterexample_mem_and_not_exists_hadamard_inv`,
  `blockColtSet_unit_iff`, `instCommGroupBlockColtUnitSet`).
-/

public section

namespace Papers.arxiv_2206_09049

open scoped BigOperators Matrix

/-! ### Block-indexed matrices and vectors on `Fin M × Fin N` -/

/-- Matrix on `Fin M × Fin N` assembled from `M × M` blocks of size `N × N`. -/
def blockMat {N M : ℕ} (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  Matrix.of fun (a : Fin M × Fin N) (b : Fin M × Fin N) ↦ B a.1 b.1 a.2 b.2

@[simp, grind =]
theorem blockMat_apply {N M : ℕ} (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin M) (p q : Fin N) :
    blockMat B (i, p) (j, q) = B i j p q := by rfl

/-- Extract the `(i, j)`-th `N × N` block of a matrix on `Fin M × Fin N`. -/
def matBlock {N M : ℕ} (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) (i j : Fin M) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ A (i, p) (j, q)

@[simp, grind =]
theorem matBlock_apply {N M : ℕ} (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ)
    (i j : Fin M) (p q : Fin N) :
    matBlock A i j p q = A (i, p) (j, q) := by rfl

@[simp]
theorem blockMat_matBlock {N M : ℕ} (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) :
    blockMat (matBlock A) = A := by ext ⟨i, p⟩ ⟨j, q⟩; rfl

@[simp]
theorem matBlock_blockMat {N M : ℕ} (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ) :
    matBlock (blockMat B) = B := by ext i j p q; rfl

@[simp]
theorem blockMat_hadamard {N M : ℕ} (B₁ B₂ : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ) :
    blockMat B₁ ⊙ blockMat B₂ = blockMat fun i j ↦ B₁ i j ⊙ B₂ i j := by
  ext ⟨i, p⟩ ⟨j, q⟩; rfl

@[simp]
theorem blockMat_transpose {N M : ℕ} (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ) :
    (blockMat B)ᵀ = blockMat fun i j ↦ (B j i)ᵀ := by
  ext ⟨i, p⟩ ⟨j, q⟩; rfl

/-- Blockwise expansion of `(blockMat B *ᵥ x) (i, p)` as a sum over block columns `j : Fin M`. -/
theorem mulVec_blockMat {N M : ℕ} (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin M × Fin N → ℝ) (i : Fin M) (p : Fin N) :
    (blockMat B *ᵥ x) (i, p) = ∑ j : Fin M, (B i j *ᵥ fun q ↦ x (j, q)) p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockMat_apply]

/-- Left and right diagonal matrix scaling on `Fin M × Fin N` evaluated per block. -/
theorem diagonal_mul_blockMat_mul_diagonal {N M : ℕ} (φ ψ : Fin M × Fin N → ℝ)
    (B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ) :
    Matrix.diagonal φ * blockMat B * Matrix.diagonal ψ =
      blockMat fun i j ↦
        Matrix.diagonal (fun p ↦ φ (i, p)) * B i j * Matrix.diagonal (fun q ↦ ψ (j, q)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-! ### Block collinear triangular matrices $\mathcal{C}^{N,M}$ -/

/-- Lower off-diagonal block propagation factor $\prod_{m=j}^{i-1} \mathrm{diag}(r^L_m)$
applied to column `p` when $j \le i$. -/
def blockLowerProd {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) (p : Fin N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 ≤ m.1 ∧ m.1 < i.1), rL m p

/-- Upper off-diagonal block propagation factor $\prod_{m=i}^{j-1} \mathrm{diag}(r^U_m)$
applied to row `p` when $i \le j$. -/
def blockUpperProd {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) (p : Fin N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < j.1), rU m p

theorem blockLowerProd_def {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) (p : Fin N) :
    blockLowerProd rL i j p =
      ∏ m ∈ Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 ≤ m.1 ∧ m.1 < i.1), rL m p := by rfl

theorem blockUpperProd_def {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) (p : Fin N) :
    blockUpperProd rU i j p =
      ∏ m ∈ Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < j.1), rU m p := by rfl

/-- Backward block-column step for `blockLowerProd` when `j.1 < i.1`. -/
theorem blockLowerProd_pred_col {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ)
    (i : Fin M) (j : Fin (M - 1)) (hji : j.1 < i.1) (p : Fin N) :
    blockLowerProd rL i ⟨j.1, by omega⟩ p =
      rL j p * blockLowerProd rL i ⟨j.1 + 1, by omega⟩ p := by
  let s := Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 + 1 ≤ m.1 ∧ m.1 < i.1)
  have hj_notMem : j ∉ s := by simp [s]
  have hfilt : Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 ≤ m.1 ∧ m.1 < i.1) =
      insert j s := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [blockLowerProd, hfilt, Finset.prod_insert hj_notMem, blockLowerProd]

/-- Forward block-column step for `blockUpperProd` when `i.1 ≤ j.1`. -/
theorem blockUpperProd_succ_col {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ)
    (i : Fin M) (j : Fin (M - 1)) (hij : i.1 ≤ j.1) (p : Fin N) :
    blockUpperProd rU i ⟨j.1 + 1, by omega⟩ p =
      rU j p * blockUpperProd rU i ⟨j.1, by omega⟩ p := by
  let s := Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < j.1)
  have hj_notMem : j ∉ s := by simp [s]
  have hfilt : Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < j.1 + 1) =
      insert j s := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [blockUpperProd, hfilt, Finset.prod_insert hj_notMem, blockUpperProd]

private lemma card_fin_subinterval_bc {M a b : ℕ} (hb : b ≤ M) :
    (Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  let f : Fin (b - a) ↪ Fin M := ⟨fun t ↦ ⟨a + t.1, by omega⟩, fun x y h ↦ Fin.ext (by
    have := congr_arg Fin.val h; change a + x.1 = a + y.1 at this; omega)⟩
  have hmap : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b) = Finset.univ.map f := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.1 - a, by omega⟩, by change a + (k.1 - a) = k.1; omega⟩,
      fun ⟨t, ht⟩ ↦ by change a + t.1 = k.1 at ht; omega⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Closed-form geometric power `c ^ (i - j)` for `blockLowerProd` at a constant scalar `c`. -/
theorem blockLowerProd_const {N M : ℕ} (c : ℝ) (i j : Fin M) (p : Fin N) :
    blockLowerProd (fun _ _ ↦ c) i j p = c ^ (i.1 - j.1) := by
  rw [blockLowerProd, Finset.prod_const, card_fin_subinterval_bc (M := M - 1) (by omega)]

/-- Closed-form geometric power `c ^ (j - i)` for `blockUpperProd` at a constant scalar `c`. -/
theorem blockUpperProd_const {N M : ℕ} (c : ℝ) (i j : Fin M) (p : Fin N) :
    blockUpperProd (fun _ _ ↦ c) i j p = c ^ (j.1 - i.1) := by
  rw [blockUpperProd, Finset.prod_const, card_fin_subinterval_bc (M := M - 1) (by omega)]

@[simp]
theorem blockLowerProd_diag {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ) (i : Fin M) (p : Fin N) :
    blockLowerProd rL i i p = 1 := by
  have hemp : Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < i.1) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; omega
  rw [blockLowerProd, hemp, Finset.prod_empty]

@[simp]
theorem blockUpperProd_diag {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ) (i : Fin M) (p : Fin N) :
    blockUpperProd rU i i p = 1 := by
  have hemp : Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < i.1) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; omega
  rw [blockUpperProd, hemp, Finset.prod_empty]

/-- Forward block-row recurrence for `blockLowerProd` when `j.1 ≤ i.1`. -/
theorem blockLowerProd_succ_row {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ)
    (i : Fin (M - 1)) (j : Fin M) (hji : j.1 ≤ i.1) (p : Fin N) :
    blockLowerProd rL ⟨i.1 + 1, by omega⟩ j p = rL i p * blockLowerProd rL ⟨i.1, by omega⟩ j p := by
  set s := Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 ≤ m.1 ∧ m.1 < i.1)
  have hi_notMem : i ∉ s := by simp [s]
  have hfilt : Finset.univ.filter (fun m : Fin (M - 1) ↦ j.1 ≤ m.1 ∧ m.1 < i.1 + 1) =
      insert i s := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [blockLowerProd, hfilt, Finset.prod_insert hi_notMem, blockLowerProd]

/-- Backward block-row recurrence for `blockUpperProd` when `i.1 + 1 ≤ j.1`. -/
theorem blockUpperProd_pred_row {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ)
    (i : Fin (M - 1)) (j : Fin M) (hij : i.1 + 1 ≤ j.1) (p : Fin N) :
    blockUpperProd rU ⟨i.1, by omega⟩ j p = rU i p * blockUpperProd rU ⟨i.1 + 1, by omega⟩ j p := by
  set s := Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 + 1 ≤ m.1 ∧ m.1 < j.1)
  have hi_notMem : i ∉ s := by simp [s]
  have hfilt : Finset.univ.filter (fun m : Fin (M - 1) ↦ i.1 ≤ m.1 ∧ m.1 < j.1) =
      insert i s := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [blockUpperProd, hfilt, Finset.prod_insert hi_notMem, blockUpperProd]

/-- Multiplicativity of `blockLowerProd` under entrywise multiplication of `rL`. -/
theorem blockLowerProd_mul {N M : ℕ} (rL₁ rL₂ : Fin (M - 1) → Fin N → ℝ)
    (i j : Fin M) (p : Fin N) :
    blockLowerProd (fun m q ↦ rL₁ m q * rL₂ m q) i j p =
      blockLowerProd rL₁ i j p * blockLowerProd rL₂ i j p := by
  simp [blockLowerProd, Finset.prod_mul_distrib]

/-- Multiplicativity of `blockUpperProd` under entrywise multiplication of `rU`. -/
theorem blockUpperProd_mul {N M : ℕ} (rU₁ rU₂ : Fin (M - 1) → Fin N → ℝ)
    (i j : Fin M) (p : Fin N) :
    blockUpperProd (fun m q ↦ rU₁ m q * rU₂ m q) i j p =
      blockUpperProd rU₁ i j p * blockUpperProd rU₂ i j p := by
  simp [blockUpperProd, Finset.prod_mul_distrib]

/-- Inversion law for `blockLowerProd` under entrywise reciprocals. -/
theorem blockLowerProd_inv {N M : ℕ} {rL : Fin (M - 1) → Fin N → ℝ} (i j : Fin M) (p : Fin N) :
    blockLowerProd (fun m q ↦ (rL m q)⁻¹) i j p = (blockLowerProd rL i j p)⁻¹ := by
  simp [blockLowerProd, Finset.prod_inv_distrib]

/-- Inversion law for `blockUpperProd` under entrywise reciprocals. -/
theorem blockUpperProd_inv {N M : ℕ} {rU : Fin (M - 1) → Fin N → ℝ} (i j : Fin M) (p : Fin N) :
    blockUpperProd (fun m q ↦ (rU m q)⁻¹) i j p = (blockUpperProd rU i j p)⁻¹ := by
  simp [blockUpperProd, Finset.prod_inv_distrib]

/-- Nonvanishing of `blockLowerProd` when `rL` is entrywise nonzero. -/
theorem blockLowerProd_ne_zero {N M : ℕ} {rL : Fin (M - 1) → Fin N → ℝ}
    (hrL : ∀ m p, rL m p ≠ 0) (i j : Fin M) (p : Fin N) :
    blockLowerProd rL i j p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ ↦ hrL m p

/-- Nonvanishing of `blockUpperProd` when `rU` is entrywise nonzero. -/
theorem blockUpperProd_ne_zero {N M : ℕ} {rU : Fin (M - 1) → Fin N → ℝ}
    (hrU : ∀ m p, rU m p ≠ 0) (i j : Fin M) (p : Fin N) :
    blockUpperProd rU i j p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ ↦ hrU m p

/-- Strict positivity of `blockLowerProd` when `rL` is entrywise positive. -/
theorem blockLowerProd_pos {N M : ℕ} {rL : Fin (M - 1) → Fin N → ℝ}
    (hrL : ∀ m p, 0 < rL m p) (i j : Fin M) (p : Fin N) :
    0 < blockLowerProd rL i j p :=
  Finset.prod_induction _ (fun x ↦ 0 < x) (fun _ _ ha hb ↦ mul_pos ha hb) one_pos
    fun m _ ↦ hrL m p

/-- Strict positivity of `blockUpperProd` when `rU` is entrywise positive. -/
theorem blockUpperProd_pos {N M : ℕ} {rU : Fin (M - 1) → Fin N → ℝ}
    (hrU : ∀ m p, 0 < rU m p) (i j : Fin M) (p : Fin N) :
    0 < blockUpperProd rU i j p :=
  Finset.prod_induction _ (fun x ↦ 0 < x) (fun _ _ ha hb ↦ mul_pos ha hb) one_pos
    fun m _ ↦ hrU m p

/-- Explicit `(i, j)`-th `N × N` block of the block collinear triangular matrix determined by
diagonal blocks `coltMatrix (γ k) (γ' k) (r k) (r' k)` and inter-block ratio vectors `rL, rU`. -/
def blockColtBlock {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) : Matrix (Fin N) (Fin N) ℝ :=
  if j ≤ i then
    Matrix.diagonal (blockLowerProd rL i j) * coltMatrix (γ j) (γ' j) (r j) (r' j)
  else
    Matrix.diagonal (blockUpperProd rU i j) * coltMatrix (γ j) (γ' j) (r j) (r' j)

/-- Block collinear triangular matrix on `Fin M × Fin N` constructed from diagonal block CoLT
parameters `(γ, γ', r, r')` and inter-block ratio vectors `(rL, rU)`. -/
def blockColt {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  blockMat (blockColtBlock γ γ' r r' rL rU)

theorem blockColt_def {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) :
    blockColt γ γ' r r' rL rU = blockMat (blockColtBlock γ γ' r r' rL rU) := by rfl

@[simp]
theorem matBlock_blockColt {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i j : Fin M) :
    matBlock (blockColt γ γ' r r' rL rU) i j = blockColtBlock γ γ' r r' rL rU i j := by rfl

@[simp]
theorem blockColtBlock_diag {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (k : Fin M) :
    blockColtBlock γ γ' r r' rL rU k k = coltMatrix (γ k) (γ' k) (r k) (r' k) := by
  simp only [blockColtBlock, le_rfl, ↓reduceIte]
  ext p q; simp [Matrix.diagonal_mul]

/-- Lower-triangular block formula for `blockColtBlock` when `j ≤ i`. -/
theorem blockColtBlock_of_le {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) {i j : Fin M} (hji : j ≤ i) :
    blockColtBlock γ γ' r r' rL rU i j =
      Matrix.diagonal (blockLowerProd rL i j) * coltMatrix (γ j) (γ' j) (r j) (r' j) := by
  simp [blockColtBlock, hji]

/-- Strictly upper-triangular block formula for `blockColtBlock` when `i < j`. -/
theorem blockColtBlock_of_lt {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) {i j : Fin M} (hij : i < j) :
    blockColtBlock γ γ' r r' rL rU i j =
      Matrix.diagonal (blockUpperProd rU i j) * coltMatrix (γ j) (γ' j) (r j) (r' j) := by
  simp [blockColtBlock, not_le_of_gt hij]

/-- Downward inter-block propagation recurrence for `blockColtBlock` when `j.1 ≤ i.1`. -/
theorem blockColtBlock_succ_row {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i : Fin (M - 1)) (j : Fin M) (hji : j.1 ≤ i.1) :
    blockColtBlock γ γ' r r' rL rU ⟨i.1 + 1, by omega⟩ j =
      Matrix.diagonal (rL i) * blockColtBlock γ γ' r r' rL rU ⟨i.1, by omega⟩ j := by
  rw [blockColtBlock_of_le _ _ _ _ _ _ (Fin.mk_le_mk.mpr hji),
    blockColtBlock_of_le _ _ _ _ _ _ (Fin.mk_le_mk.mpr (Nat.le_succ_of_le hji))]
  ext p q
  simp only [Matrix.diagonal_mul, blockLowerProd_succ_row rL i j hji p, mul_assoc]

/-- Upward inter-block propagation recurrence for `blockColtBlock` when `i.1 < j.1`. -/
theorem blockColtBlock_pred_row {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i : Fin (M - 1)) (j : Fin M) (hij : i.1 < j.1) :
    blockColtBlock γ γ' r r' rL rU ⟨i.1, by omega⟩ j =
      Matrix.diagonal (rU i) * blockColtBlock γ γ' r r' rL rU ⟨i.1 + 1, by omega⟩ j := by
  rw [blockColtBlock_of_lt _ _ _ _ _ _ (Fin.mk_lt_mk.mpr hij)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h_eq | h_lt
  · have hj : (⟨i.1 + 1, by omega⟩ : Fin M) = j := Fin.ext h_eq
    rw [hj, blockColtBlock_diag]
    ext p q
    simp only [Matrix.diagonal_mul]
    rw [blockUpperProd_pred_row rU i j (by omega) p]
    have hdiag : blockUpperProd rU ⟨i.1 + 1, by omega⟩ j p = 1 := by
      rw [hj, blockUpperProd_diag]
    rw [hdiag, mul_one, ← hj]
  · rw [blockColtBlock_of_lt _ _ _ _ _ _ (Fin.mk_lt_mk.mpr h_lt)]
    ext p q
    simp only [Matrix.diagonal_mul, blockUpperProd_pred_row rU i j hij p, mul_assoc]

/-- Subset $\mathcal{C}^{N,M}_\times$ of block collinear triangular matrices on `Fin M × Fin N`
with all diagonal, superdiagonal, intra-block ratio, and inter-block ratio parameters nonzero. -/
def blockColtUnitSet (N M : ℕ) : Set (Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) :=
  {A | ∃ (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
      (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ),
      (∀ k p, γ k p ≠ 0) ∧ (∀ k p, γ' k p ≠ 0) ∧ (∀ k p, r k p ≠ 0) ∧
      (∀ k p, r' k p ≠ 0) ∧ (∀ m p, rL m p ≠ 0) ∧ (∀ m p, rU m p ≠ 0) ∧
      A = blockColt γ γ' r r' rL rU}

theorem blockColtUnitSet_def (N M : ℕ) :
    blockColtUnitSet N M =
      {A | ∃ (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
          (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ),
          (∀ k p, γ k p ≠ 0) ∧ (∀ k p, γ' k p ≠ 0) ∧ (∀ k p, r k p ≠ 0) ∧
          (∀ k p, r' k p ≠ 0) ∧ (∀ m p, rL m p ≠ 0) ∧ (∀ m p, rU m p ≠ 0) ∧
          A = blockColt γ γ' r r' rL rU} := by rfl

/-- Set $\mathcal{C}^{N,M}$ of block collinear triangular matrices on `Fin M × Fin N` whose
diagonal blocks belong to `coltSet N` and whose off-diagonal blocks propagate by entrywise nonzero
scaling vectors `rL, rU : Fin (M - 1) → Fin N → ℝ`. -/
def blockColtSet (N M : ℕ) : Set (Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) :=
  {A | (∀ k : Fin M, matBlock A k k ∈ coltSet N) ∧
    ∃ (rL rU : Fin (M - 1) → Fin N → ℝ),
      (∀ m p, rL m p ≠ 0) ∧ (∀ m p, rU m p ≠ 0) ∧
      (∀ (i : Fin (M - 1)) (j : Fin M), j.1 ≤ i.1 →
        matBlock A ⟨i.1 + 1, by omega⟩ j =
          Matrix.diagonal (rL i) * matBlock A ⟨i.1, by omega⟩ j) ∧
      (∀ (i : Fin (M - 1)) (j : Fin M), i.1 + 1 ≤ j.1 →
        matBlock A ⟨i.1, by omega⟩ j =
          Matrix.diagonal (rU i) * matBlock A ⟨i.1 + 1, by omega⟩ j)}

theorem blockColtSet_def (N M : ℕ) :
    blockColtSet N M =
      {A | (∀ k : Fin M, matBlock A k k ∈ coltSet N) ∧
        ∃ (rL rU : Fin (M - 1) → Fin N → ℝ),
          (∀ m p, rL m p ≠ 0) ∧ (∀ m p, rU m p ≠ 0) ∧
          (∀ (i : Fin (M - 1)) (j : Fin M), j.1 ≤ i.1 →
            matBlock A ⟨i.1 + 1, by omega⟩ j =
              Matrix.diagonal (rL i) * matBlock A ⟨i.1, by omega⟩ j) ∧
          (∀ (i : Fin (M - 1)) (j : Fin M), i.1 + 1 ≤ j.1 →
            matBlock A ⟨i.1, by omega⟩ j =
              Matrix.diagonal (rU i) * matBlock A ⟨i.1 + 1, by omega⟩ j)} := by rfl

/-- Membership constructor for `blockColtUnitSet N M` from nowhere-vanishing parameter arrays. -/
theorem blockColt_mem_blockColtUnitSet {N M : ℕ} {γ : Fin M → Fin N → ℝ}
    {γ' r : Fin M → Fin (N - 1) → ℝ} {r' : Fin M → Fin (N - 2) → ℝ}
    {rL rU : Fin (M - 1) → Fin N → ℝ}
    (hγ : ∀ k p, γ k p ≠ 0) (hγ' : ∀ k p, γ' k p ≠ 0) (hr : ∀ k p, r k p ≠ 0)
    (hr' : ∀ k p, r' k p ≠ 0) (hrL : ∀ m p, rL m p ≠ 0) (hrU : ∀ m p, rU m p ≠ 0) :
    blockColt γ γ' r r' rL rU ∈ blockColtUnitSet N M :=
  ⟨γ, γ', r, r', rL, rU, hγ, hγ', hr, hr', hrL, hrU, rfl⟩

/-- Any `blockColt` matrix with entrywise nonzero ratio vectors `r, r', rL, rU` belongs to
`blockColtSet N M`, with arbitrary diagonal and superdiagonal parameters `γ, γ'`. -/
theorem blockColt_mem_blockColtSet {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' : Fin M → Fin (N - 1) → ℝ) {r : Fin M → Fin (N - 1) → ℝ}
    {r' : Fin M → Fin (N - 2) → ℝ} {rL rU : Fin (M - 1) → Fin N → ℝ}
    (hr : ∀ k p, r k p ≠ 0) (hr' : ∀ k p, r' k p ≠ 0)
    (hrL : ∀ m p, rL m p ≠ 0) (hrU : ∀ m p, rU m p ≠ 0) :
    blockColt γ γ' r r' rL rU ∈ blockColtSet N M := by
  refine ⟨fun k ↦ ?_, rL, rU, hrL, hrU,
    fun i j hij ↦ blockColtBlock_succ_row γ γ' r r' rL rU i j hij,
    fun i j hij ↦ blockColtBlock_pred_row γ γ' r r' rL rU i j hij⟩
  simp only [matBlock_blockColt, blockColtBlock_diag]
  exact coltMatrix_mem_coltSet (γ k) (γ' k) (hr k) (hr' k)

/-- Every matrix in `blockColtUnitSet N M` belongs to `blockColtSet N M`. -/
theorem blockColtUnitSet_subset_blockColtSet (N M : ℕ) :
    blockColtUnitSet N M ⊆ blockColtSet N M := by
  rintro A ⟨γ, γ', r, r', rL, rU, _, _, hr, hr', hrL, hrU, rfl⟩
  exact blockColt_mem_blockColtSet γ γ' hr hr' hrL hrU

/-- Parameterization of `blockColtSet N M`: `A ∈ blockColtSet N M` if and only if
`A = blockColt γ γ' r r' rL rU` for diagonal block parameters `(γ, γ', r, r')` and inter-block
ratio vectors `(rL, rU)` with `r, r', rL, rU` entrywise nonzero. -/
theorem mem_blockColtSet_iff_exists_blockColt {N M : ℕ}
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} :
    A ∈ blockColtSet N M ↔
      ∃ (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
        (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ),
        (∀ k p, r k p ≠ 0) ∧ (∀ k p, r' k p ≠ 0) ∧
        (∀ m p, rL m p ≠ 0) ∧ (∀ m p, rU m p ≠ 0) ∧
        A = blockColt γ γ' r r' rL rU := by
  constructor
  · rintro ⟨hdiag, rL, rU, hrL, hrU, hlow, hup⟩
    classical
    let γ : Fin M → Fin N → ℝ := fun k ↦ (matBlock A k k).diag
    let γ' : Fin M → Fin (N - 1) → ℝ :=
      fun k p ↦ matBlock A k k ⟨p.1, by omega⟩ ⟨p.1 + 1, by omega⟩
    have hex : ∀ k : Fin M, ∃ (rk : Fin (N - 1) → ℝ) (rk' : Fin (N - 2) → ℝ),
        (∀ p, rk p ≠ 0) ∧ (∀ p, rk' p ≠ 0) ∧
        matBlock A k k = coltMatrix (γ k) (γ' k) rk rk' :=
      fun k ↦ mem_coltSet_iff_exists_coltMatrix.mp (hdiag k)
    choose r r' hrr' using hex
    refine ⟨γ, γ', r, r', rL, rU, fun k ↦ (hrr' k).1, fun k ↦ (hrr' k).2.1, hrL, hrU, ?_⟩
    rw [← blockMat_matBlock A, blockColt_def]
    congr 1; funext i j
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · have hclaim : ∀ d : ℕ, ∀ a : Fin M, a.1 + d = j.1 →
          matBlock A a j = blockColtBlock γ γ' r r' rL rU a j := by
        intro d; induction d with
        | zero =>
          intro a ha
          have haj : a = j := Fin.ext (by omega)
          subst haj
          rw [(hrr' a).2.2, blockColtBlock_diag]
        | succ d ih =>
          intro a ha
          let a₀ : Fin (M - 1) := ⟨a.1, by omega⟩
          let a' : Fin M := ⟨a.1 + 1, by omega⟩
          have ha_eq : (⟨a₀.1, by omega⟩ : Fin M) = a := Fin.ext rfl
          have hrec := hup a₀ j (by change a.1 + 1 ≤ j.1; omega)
          rw [ha_eq] at hrec
          change matBlock A a j = Matrix.diagonal (rU a₀) * matBlock A a' j at hrec
          rw [hrec, ih a' (by change a.1 + 1 + d = j.1; omega),
            ← blockColtBlock_pred_row γ γ' r r' rL rU a₀ j (by change a.1 < j.1; omega), ha_eq]
      exact hclaim (j.1 - i.1) i (by omega)
    · have heq : i = j := Fin.ext hij
      subst heq
      rw [(hrr' i).2.2, blockColtBlock_diag]
    · have hclaim : ∀ d : ℕ, ∀ a : Fin M, j.1 + d = a.1 →
          matBlock A a j = blockColtBlock γ γ' r r' rL rU a j := by
        intro d; induction d with
        | zero =>
          intro a ha
          have haj : a = j := Fin.ext (by omega)
          subst haj
          rw [(hrr' a).2.2, blockColtBlock_diag]
        | succ d ih =>
          intro a ha
          let a₀ : Fin (M - 1) := ⟨a.1 - 1, by omega⟩
          let a' : Fin M := ⟨a.1 - 1, by omega⟩
          have ha_eq : (⟨a₀.1 + 1, by omega⟩ : Fin M) = a :=
            Fin.ext (by change a.1 - 1 + 1 = a.1; omega)
          have hrec := hlow a₀ j (by change j.1 ≤ a.1 - 1; omega)
          rw [ha_eq] at hrec
          change matBlock A a j = Matrix.diagonal (rL a₀) * matBlock A a' j at hrec
          rw [hrec, ih a' (by change j.1 + d = a.1 - 1; omega),
            ← blockColtBlock_succ_row γ γ' r r' rL rU a₀ j (by change j.1 ≤ a.1 - 1; omega),
            ha_eq]
      exact hclaim (i.1 - j.1) i (by omega)
  · rintro ⟨γ, γ', r, r', rL, rU, hr, hr', hrL, hrU, rfl⟩
    exact blockColt_mem_blockColtSet γ γ' hr hr' hrL hrU

/-- Left diagonal multiplication on a `coltMatrix` by a nowhere-vanishing vector `d` explicitly
updates the four CoLT parameter vectors `(γ, γ', r, r')`. -/
theorem diagonal_mul_coltMatrix_eq {N : ℕ} {d : Fin N → ℝ} (hd : ∀ p, d p ≠ 0)
    (γ : Fin N → ℝ) (γ' r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    Matrix.diagonal d * coltMatrix γ γ' r r' =
      coltMatrix (d * γ)
        (fun i : Fin (N - 1) ↦ d ⟨i.1, by omega⟩ * γ' i)
        (fun i : Fin (N - 1) ↦ (d ⟨i.1 + 1, by omega⟩ / d ⟨i.1, by omega⟩) * r i)
        (fun i : Fin (N - 2) ↦ (d ⟨i.1, by omega⟩ / d ⟨i.1 + 1, by omega⟩) * r' i) :=
  diagonal_mul_coltMatrix hd γ γ' r r'

/-- Every `(i, j)`-th `N × N` block of `A ∈ blockColtUnitSet N M` belongs to `coltUnitSet N`. -/
theorem blockColt_all_blocks_mem {N M : ℕ} {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtUnitSet N M) (i j : Fin M) :
    matBlock A i j ∈ coltUnitSet N := by
  rcases hA with ⟨γ, γ', r, r', rL, rU, hγ, hγ', hr, hr', hrL, hrU, rfl⟩
  rw [matBlock_blockColt, blockColtBlock]
  split_ifs with hji
  · rw [diagonal_mul_coltMatrix_eq (blockLowerProd_ne_zero hrL i j)]
    refine coltMatrix_mem_coltUnitSet
      (fun p ↦ mul_ne_zero (blockLowerProd_ne_zero hrL i j p) (hγ j p))
      (fun p ↦ mul_ne_zero (blockLowerProd_ne_zero hrL i j ⟨p.1, by omega⟩) (hγ' j p))
      (fun p ↦ mul_ne_zero (div_ne_zero (blockLowerProd_ne_zero hrL i j ⟨p.1 + 1, by omega⟩)
        (blockLowerProd_ne_zero hrL i j ⟨p.1, by omega⟩)) (hr j p))
      (fun p ↦ mul_ne_zero (div_ne_zero (blockLowerProd_ne_zero hrL i j ⟨p.1, by omega⟩)
        (blockLowerProd_ne_zero hrL i j ⟨p.1 + 1, by omega⟩)) (hr' j p))
  · rw [diagonal_mul_coltMatrix_eq (blockUpperProd_ne_zero hrU i j)]
    refine coltMatrix_mem_coltUnitSet
      (fun p ↦ mul_ne_zero (blockUpperProd_ne_zero hrU i j p) (hγ j p))
      (fun p ↦ mul_ne_zero (blockUpperProd_ne_zero hrU i j ⟨p.1, by omega⟩) (hγ' j p))
      (fun p ↦ mul_ne_zero (div_ne_zero (blockUpperProd_ne_zero hrU i j ⟨p.1 + 1, by omega⟩)
        (blockUpperProd_ne_zero hrU i j ⟨p.1, by omega⟩)) (hr j p))
      (fun p ↦ mul_ne_zero (div_ne_zero (blockUpperProd_ne_zero hrU i j ⟨p.1, by omega⟩)
        (blockUpperProd_ne_zero hrU i j ⟨p.1 + 1, by omega⟩)) (hr' j p))

/-- Every `(i, j)`-th `N × N` block of `A ∈ blockColtSet N M` belongs to `coltSet N`. -/
theorem blockColtSet_all_blocks_mem {N M : ℕ} {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtSet N M) (i j : Fin M) :
    matBlock A i j ∈ coltSet N := by
  rcases mem_blockColtSet_iff_exists_blockColt.mp hA with
    ⟨γ, γ', r, r', rL, rU, hr, hr', hrL, hrU, rfl⟩
  rw [matBlock_blockColt, blockColtBlock]
  have hcolt := coltMatrix_mem_coltSet (γ j) (γ' j) (hr j) (hr' j)
  split_ifs
  · exact diagonal_mul_mem_coltSet (blockLowerProd_ne_zero hrL i j) hcolt
  · exact diagonal_mul_mem_coltSet (blockUpperProd_ne_zero hrU i j) hcolt

/-- Entrywise nonvanishing characterization of `blockColtUnitSet N M` inside
`blockColtSet N M`: `A ∈ blockColtUnitSet N M` if and only if `A ∈ blockColtSet N M` and every
entry of `A` is nonzero. -/
theorem mem_blockColtUnitSet_iff {N M : ℕ}
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} :
    A ∈ blockColtUnitSet N M ↔ A ∈ blockColtSet N M ∧ ∀ a b, A a b ≠ 0 := by
  constructor
  · intro hA
    refine ⟨blockColtUnitSet_subset_blockColtSet N M hA, fun a b ↦ ?_⟩
    exact (mem_coltUnitSet_iff.mp (blockColt_all_blocks_mem hA a.1 b.1)).2 a.2 b.2
  · rintro ⟨hA, hnz⟩
    rcases mem_blockColtSet_iff_exists_blockColt.mp hA with
      ⟨γ, γ', r, r', rL, rU, hr, hr', hrL, hrU, rfl⟩
    refine blockColt_mem_blockColtUnitSet (fun k p ↦ ?_) (fun k p ↦ ?_) hr hr' hrL hrU
    · have h := hnz (k, p) (k, p)
      simpa [blockColt_def] using h
    · have h := hnz (k, ⟨p.1, by omega⟩) (k, ⟨p.1 + 1, by omega⟩)
      simpa [blockColt_def] using h

/-! ### Fast $O(MN)$ recursive block matrix-vector multiplication -/

private def bcmvLowerRecAux {N M : ℕ} (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
    (r' : Fin M → Fin (N - 2) → ℝ) (rL : Fin (M - 1) → Fin N → ℝ)
    (x : Fin M × Fin N → ℝ) : (k : ℕ) → k < M → (Fin N → ℝ)
  | 0, hk => cmv (fun q ↦ x (⟨0, hk⟩, q)) (γ ⟨0, hk⟩) (γ' ⟨0, hk⟩) (r ⟨0, hk⟩) (r' ⟨0, hk⟩)
  | k + 1, hk =>
    let prev := bcmvLowerRecAux γ γ' r r' rL x k (by omega)
    let dx := cmv (fun q ↦ x (⟨k + 1, hk⟩, q))
      (γ ⟨k + 1, hk⟩) (γ' ⟨k + 1, hk⟩) (r ⟨k + 1, hk⟩) (r' ⟨k + 1, hk⟩)
    fun p ↦ rL ⟨k, by omega⟩ p * prev p + dx p

private def bcmvUpperRecAux {N M : ℕ} (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
    (r' : Fin M → Fin (N - 2) → ℝ) (rU : Fin (M - 1) → Fin N → ℝ)
    (x : Fin M × Fin N → ℝ) : (k : ℕ) → k < M → (Fin N → ℝ)
  | 0, _ => 0
  | m + 1, _ =>
    let prev := bcmvUpperRecAux γ γ' r r' rU x m (by omega)
    let j : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
    let k1 : Fin M := ⟨M - 1 - m, by omega⟩
    let dx := cmv (fun q ↦ x (k1, q)) (γ k1) (γ' k1) (r k1) (r' k1)
    fun p ↦ rU j p * (prev p + dx p)

/-- $O(MN)$ recursive block matrix-vector product `bcmv x γ γ' r r' rL rU` summing the downward
lower-block sweep and upward strictly-upper-block sweep on each block row `i : Fin M`. -/
def bcmv {N M : ℕ} (x : Fin M × Fin N → ℝ) (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) : Fin M × Fin N → ℝ :=
  fun (i, p) ↦
    bcmvLowerRecAux γ γ' r r' rL x i.1 i.2 p +
      bcmvUpperRecAux γ γ' r r' rU x (M - 1 - i.1) (by omega) p

private theorem bcmvLower_eq_sum {N M : ℕ} (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
    (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ)
    (x : Fin M × Fin N → ℝ) (i : Fin M) (p : Fin N) :
    bcmvLowerRecAux γ γ' r r' rL x i.1 i.2 p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1),
        (blockColtBlock γ γ' r r' rL rU i j *ᵥ fun q ↦ x (j, q)) p := by
  let P : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ a.1),
      (blockColtBlock γ γ' r r' rL rU a j *ᵥ fun s ↦ x (j, s)) q
  have haux : ∀ (k : ℕ) (hk : k < M),
      bcmvLowerRecAux γ γ' r r' rL x k hk = P ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      ext q
      dsimp only [bcmvLowerRecAux, P]
      rw [hfilt, Finset.sum_singleton, blockColtBlock_diag, cmv_eq_mulVec]
    | succ k ih =>
      intro hk
      let i₀ : Fin (M - 1) := ⟨k, by omega⟩
      let i₁ : Fin M := ⟨k + 1, hk⟩
      have hprev := ih (by omega)
      set s := Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k)
      have hi₁_notMem : i₁ ∉ s := by simp [s, i₁]
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k + 1) = insert i₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, i₁,
          Fin.ext_iff]; omega
      ext q
      dsimp only [bcmvLowerRecAux, P]
      rw [hprev, hfilt, Finset.sum_insert hi₁_notMem, blockColtBlock_diag, cmv_eq_mulVec,
        add_comm]
      congr 1
      dsimp only [P]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
      rw [blockColtBlock_succ_row γ γ' r r' rL rU i₀ j hjk]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
  exact congrFun (haux i.1 i.2) p

private theorem bcmvUpper_eq_sum {N M : ℕ} (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
    (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ)
    (x : Fin M × Fin N → ℝ) (i : Fin M) (p : Fin N) :
    bcmvUpperRecAux γ γ' r r' rU x (M - 1 - i.1) (by omega) p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1),
        (blockColtBlock γ γ' r r' rL rU i j *ᵥ fun q ↦ x (j, q)) p := by
  let Q : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ a.1 < j.1),
      (blockColtBlock γ γ' r r' rL rU a j *ᵥ fun s ↦ x (j, s)) q
  have haux : ∀ (k : ℕ) (hk : k < M),
      bcmvUpperRecAux γ γ' r r' rU x k hk = Q ⟨M - 1 - k, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin M ↦ (⟨M - 1 - 0, by omega⟩ : Fin M).1 < j.1) =
          ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; change ¬ (M - 1 < j.1); omega
      ext q; dsimp only [bcmvUpperRecAux, Q]; rw [hemp, Finset.sum_empty]; rfl
    | succ m ih =>
      intro hk
      have hprev := ih (by omega)
      let i₀ : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
      let a₀ : Fin M := ⟨i₀.1, by omega⟩
      let a₁ : Fin M := ⟨i₀.1 + 1, by omega⟩
      have ha₀_eq : (⟨M - 1 - (m + 1), by omega⟩ : Fin M) = a₀ := Fin.ext rfl
      have ha₁_eq : (⟨M - 1 - m, by omega⟩ : Fin M) = a₁ :=
        Fin.ext (by change M - 1 - m = M - 1 - (m + 1) + 1; omega)
      rw [ha₁_eq] at hprev
      set s := Finset.univ.filter (fun j : Fin M ↦ a₁.1 < j.1)
      have ha₁_notMem : a₁ ∉ s := by simp [s, a₁]
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ a₀.1 < j.1) = insert a₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
          Fin.ext_iff]; change i₀.1 < j.1 ↔ j.1 = i₀.1 + 1 ∨ i₀.1 + 1 < j.1; omega
      ext q
      dsimp only [bcmvUpperRecAux]
      rw [ha₀_eq, ha₁_eq, hprev, cmv_eq_mulVec]
      dsimp only [Q]
      rw [hfilt, Finset.sum_insert ha₁_notMem, mul_add, Finset.mul_sum, add_comm]
      congr 1
      · have hsucc := blockColtBlock_pred_row γ γ' r r' rL rU i₀ a₁
          (by change i₀.1 < i₀.1 + 1; omega)
        rw [hsucc, blockColtBlock_diag]
        simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h1j : i₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
        have hpred := blockColtBlock_pred_row γ γ' r r' rL rU i₀ j (by omega)
        rw [hpred]
        simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
  have h := congrFun (haux (M - 1 - i.1) (by omega)) p
  have hi : (⟨M - 1 - (M - 1 - i.1), by omega⟩ : Fin M) = i :=
    Fin.ext (by change M - 1 - (M - 1 - i.1) = i.1; omega)
  rwa [hi] at h

/-- Exactness of the $O(MN)$ recursive block matrix-vector product `bcmv` against `Matrix.mulVec`
for all block dimensions `N, M : ℕ`. -/
theorem bcmv_eq_mulVec {N M : ℕ} (x : Fin M × Fin N → ℝ) (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) :
    bcmv x γ γ' r r' rL rU = blockColt γ γ' r r' rL rU *ᵥ x := by
  ext ⟨i, p⟩
  · have hdisj : Disjoint (Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1))
        (Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)
    have hunion : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1) ∪
        Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [bcmv, bcmvLower_eq_sum, bcmvUpper_eq_sum, blockColt_def, mulVec_blockMat,
      ← Finset.sum_union hdisj, hunion]

/-! ### Hadamard monoid, unit group, and diagonal scaling permutations -/

/-- Closed-form parameter-update law for the Hadamard product of two `blockColt` matrices. -/
theorem blockColt_hadamard {N M : ℕ}
    (γ₁ γ₂ : Fin M → Fin N → ℝ) (γ₁' γ₂' r₁ r₂ : Fin M → Fin (N - 1) → ℝ)
    (r₁' r₂' : Fin M → Fin (N - 2) → ℝ) (rL₁ rL₂ rU₁ rU₂ : Fin (M - 1) → Fin N → ℝ) :
    blockColt γ₁ γ₁' r₁ r₁' rL₁ rU₁ ⊙ blockColt γ₂ γ₂' r₂ r₂' rL₂ rU₂ =
      blockColt (fun k p ↦ γ₁ k p * γ₂ k p) (fun k p ↦ γ₁' k p * γ₂' k p)
        (fun k p ↦ r₁ k p * r₂ k p) (fun k p ↦ r₁' k p * r₂' k p)
        (fun m p ↦ rL₁ m p * rL₂ m p) (fun m p ↦ rU₁ m p * rU₂ m p) := by
  rw [blockColt_def, blockColt_def, blockColt_def, blockMat_hadamard]
  congr 1; ext i j p q
  simp only [Matrix.hadamard_apply, blockColtBlock]
  split_ifs with hji
  · simp only [Matrix.diagonal_mul, blockLowerProd_mul]
    have h := coltMatrix_hadamard (γ₁ j) (γ₂ j) (γ₁' j) (γ₂' j) (r₁ j) (r₂ j) (r₁' j) (r₂' j)
    have hp := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q) h
    simp only [Matrix.hadamard_apply] at hp
    change (blockLowerProd rL₁ i j p * coltMatrix (γ₁ j) (γ₁' j) (r₁ j) (r₁' j) p q) *
        (blockLowerProd rL₂ i j p * coltMatrix (γ₂ j) (γ₂' j) (r₂ j) (r₂' j) p q) =
      (blockLowerProd rL₁ i j p * blockLowerProd rL₂ i j p) *
        coltMatrix (γ₁ j * γ₂ j) (γ₁' j * γ₂' j) (r₁ j * r₂ j) (r₁' j * r₂' j) p q
    rw [← hp]; ring
  · simp only [Matrix.diagonal_mul, blockUpperProd_mul]
    have h := coltMatrix_hadamard (γ₁ j) (γ₂ j) (γ₁' j) (γ₂' j) (r₁ j) (r₂ j) (r₁' j) (r₂' j)
    have hp := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q) h
    simp only [Matrix.hadamard_apply] at hp
    change (blockUpperProd rU₁ i j p * coltMatrix (γ₁ j) (γ₁' j) (r₁ j) (r₁' j) p q) *
        (blockUpperProd rU₂ i j p * coltMatrix (γ₂ j) (γ₂' j) (r₂ j) (r₂' j) p q) =
      (blockUpperProd rU₁ i j p * blockUpperProd rU₂ i j p) *
        coltMatrix (γ₁ j * γ₂ j) (γ₁' j * γ₂' j) (r₁ j * r₂ j) (r₁' j * r₂' j) p q
    rw [← hp]; ring

/-- Representation of the all-ones Hadamard identity `Matrix.of 1` as `blockColt 1 1 1 1 1 1`. -/
theorem blockColt_one (N M : ℕ) :
    (Matrix.of 1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      blockColt 1 1 1 1 1 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.of_apply, Pi.one_apply, blockColt_def, blockMat_apply, blockColtBlock]
  have hcolt1 : coltMatrix (1 : Fin N → ℝ) (1 : Fin (N - 1) → ℝ) (1 : Fin (N - 1) → ℝ)
      (1 : Fin (N - 2) → ℝ) p q = 1 := by
    have h := lColtOne_add_uColtOne N
    have hp := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q) h
    simpa [lColtOne_def, uColtOne_def, coltMatrix_def] using hp
  split_ifs
  · simp only [Matrix.diagonal_mul, blockLowerProd, Pi.one_apply, Finset.prod_const_one, one_mul,
      hcolt1]
  · simp only [Matrix.diagonal_mul, blockUpperProd, Pi.one_apply, Finset.prod_const_one, one_mul,
      hcolt1]

/-- The all-ones matrix `Matrix.of 1` belongs to `blockColtUnitSet N M`. -/
theorem blockColtUnitSet_one_mem (N M : ℕ) :
    (Matrix.of 1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) ∈ blockColtUnitSet N M := by
  rw [blockColt_one N M]
  exact blockColt_mem_blockColtUnitSet (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ one_ne_zero)

/-- The all-ones matrix `Matrix.of 1` belongs to `blockColtSet N M`. -/
theorem blockColtSet_one_mem (N M : ℕ) :
    (Matrix.of 1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) ∈ blockColtSet N M :=
  blockColtUnitSet_subset_blockColtSet N M (blockColtUnitSet_one_mem N M)

/-- Closure of `blockColtSet N M` under the entrywise Hadamard product `⊙`. -/
theorem blockColtSet_hadamard_mem {N M : ℕ}
    {A B : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtSet N M) (hB : B ∈ blockColtSet N M) :
    A ⊙ B ∈ blockColtSet N M := by
  rcases mem_blockColtSet_iff_exists_blockColt.mp hA with
    ⟨γ₁, γ₁', r₁, r₁', rL₁, rU₁, hr₁, hr₁', hrL₁, hrU₁, rfl⟩
  rcases mem_blockColtSet_iff_exists_blockColt.mp hB with
    ⟨γ₂, γ₂', r₂, r₂', rL₂, rU₂, hr₂, hr₂', hrL₂, hrU₂, rfl⟩
  rw [blockColt_hadamard]
  exact blockColt_mem_blockColtSet _ _
    (fun k p ↦ mul_ne_zero (hr₁ k p) (hr₂ k p))
    (fun k p ↦ mul_ne_zero (hr₁' k p) (hr₂' k p))
    (fun m p ↦ mul_ne_zero (hrL₁ m p) (hrL₂ m p))
    (fun m p ↦ mul_ne_zero (hrU₁ m p) (hrU₂ m p))

/-- Closure of `blockColtUnitSet N M` under the entrywise Hadamard product `⊙`. -/
theorem blockColtUnitSet_hadamard_mem {N M : ℕ}
    {A B : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtUnitSet N M) (hB : B ∈ blockColtUnitSet N M) :
    A ⊙ B ∈ blockColtUnitSet N M := by
  rcases hA with ⟨γ₁, γ₁', r₁, r₁', rL₁, rU₁, hγ₁, hγ₁', hr₁, hr₁', hrL₁, hrU₁, rfl⟩
  rcases hB with ⟨γ₂, γ₂', r₂, r₂', rL₂, rU₂, hγ₂, hγ₂', hr₂, hr₂', hrL₂, hrU₂, rfl⟩
  rw [blockColt_hadamard]
  exact blockColt_mem_blockColtUnitSet
    (fun k p ↦ mul_ne_zero (hγ₁ k p) (hγ₂ k p))
    (fun k p ↦ mul_ne_zero (hγ₁' k p) (hγ₂' k p))
    (fun k p ↦ mul_ne_zero (hr₁ k p) (hr₂ k p))
    (fun k p ↦ mul_ne_zero (hr₁' k p) (hr₂' k p))
    (fun m p ↦ mul_ne_zero (hrL₁ m p) (hrL₂ m p))
    (fun m p ↦ mul_ne_zero (hrU₁ m p) (hrU₂ m p))

/-- Closure of `blockColtUnitSet N M` under entrywise matrix reciprocation. -/
theorem blockColtUnitSet_inv_mem {N M : ℕ}
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} (hA : A ∈ blockColtUnitSet N M) :
    Matrix.of (fun a b ↦ (A a b)⁻¹) ∈ blockColtUnitSet N M := by
  rcases hA with ⟨γ, γ', r, r', rL, rU, hγ, hγ', hr, hr', hrL, hrU, rfl⟩
  let invA := blockColt (fun k p ↦ (γ k p)⁻¹) (fun k p ↦ (γ' k p)⁻¹)
    (fun k p ↦ (r k p)⁻¹) (fun k p ↦ (r' k p)⁻¹)
    (fun m p ↦ (rL m p)⁻¹) (fun m p ↦ (rU m p)⁻¹)
  have heq : Matrix.of (fun a b ↦ (blockColt γ γ' r r' rL rU a b)⁻¹) = invA := by
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.of_apply, blockColt_def, blockMat_apply, invA, blockColtBlock]
    have hc : (coltMatrix (γ j) (γ' j) (r j) (r' j) p q)⁻¹ =
        coltMatrix (fun t ↦ (γ j t)⁻¹) (fun t ↦ (γ' j t)⁻¹)
          (fun t ↦ (r j t)⁻¹) (fun t ↦ (r' j t)⁻¹) p q := by
      have hprod := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q)
        (coltMatrix_hadamard (γ j) (fun t ↦ (γ j t)⁻¹) (γ' j) (fun t ↦ (γ' j t)⁻¹)
          (r j) (fun t ↦ (r j t)⁻¹) (r' j) (fun t ↦ (r' j t)⁻¹))
      have hone : coltMatrix (γ j * fun t ↦ (γ j t)⁻¹) (γ' j * fun t ↦ (γ' j t)⁻¹)
          (r j * fun t ↦ (r j t)⁻¹) (r' j * fun t ↦ (r' j t)⁻¹) = Matrix.of 1 := by
        have h1 := lColtOne_add_uColtOne N
        rw [lColtOne_def, uColtOne_def, ← coltMatrix_def] at h1
        rw [← h1]
        congr 1 <;> ext t
        · exact mul_inv_cancel₀ (hγ j t)
        · exact mul_inv_cancel₀ (hγ' j t)
        · exact mul_inv_cancel₀ (hr j t)
        · exact mul_inv_cancel₀ (hr' j t)
      rw [hone, Matrix.hadamard_apply, Matrix.of_apply, Pi.one_apply] at hprod
      exact (eq_inv_of_mul_eq_one_right hprod).symm
    split_ifs
    · simp only [Matrix.diagonal_mul, mul_inv, blockLowerProd_inv, hc]
    · simp only [Matrix.diagonal_mul, mul_inv, blockUpperProd_inv, hc]
  rw [heq]
  exact blockColt_mem_blockColtUnitSet
    (fun k p ↦ inv_ne_zero (hγ k p)) (fun k p ↦ inv_ne_zero (hγ' k p))
    (fun k p ↦ inv_ne_zero (hr k p)) (fun k p ↦ inv_ne_zero (hr' k p))
    (fun m p ↦ inv_ne_zero (hrL m p)) (fun m p ↦ inv_ne_zero (hrU m p))

/-- Characterization of Hadamard invertibility in `blockColtSet N M`: for `A ∈ blockColtSet N M`,
every entry of `A` is nonzero if and only if `A` admits a Hadamard inverse in `blockColtSet N M`
for the all-ones matrix `Matrix.of 1`. -/
theorem blockColtSet_unit_iff {N M : ℕ}
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} (hA : A ∈ blockColtSet N M) :
    (∀ a b, A a b ≠ 0) ↔ ∃ B ∈ blockColtSet N M, A ⊙ B = Matrix.of 1 := by
  constructor
  · intro hnz
    have hAu : A ∈ blockColtUnitSet N M := mem_blockColtUnitSet_iff.mpr ⟨hA, hnz⟩
    refine ⟨Matrix.of fun a b ↦ (A a b)⁻¹,
      blockColtUnitSet_subset_blockColtSet N M (blockColtUnitSet_inv_mem hAu), ?_⟩
    ext a b
    exact mul_inv_cancel₀ (hnz a b)
  · rintro ⟨B, _, hAB⟩ a b
    exact left_ne_zero_of_mul_eq_one (congr($hAB a b))

/-- Commutative monoid structure on `blockColtSet N M` under the entrywise Hadamard product `⊙`
with identity `Matrix.of 1`. -/
instance instCommMonoidBlockColtSet (N M : ℕ) : CommMonoid (blockColtSet N M) where
  mul A B := ⟨A.1 ⊙ B.1, blockColtSet_hadamard_mem A.2 B.2⟩
  one := ⟨Matrix.of 1, blockColtSet_one_mem N M⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := Subtype.ext (Matrix.of_one_hadamard A.1)
  mul_one A := Subtype.ext (Matrix.hadamard_of_one A.1)
  mul_comm _ _ := Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_blockColtSet {N M : ℕ} (A B : blockColtSet N M) :
    ((A * B : blockColtSet N M) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      A.1 ⊙ B.1 := by rfl

/-- Underlying matrix of the Hadamard identity in `blockColtSet N M`. -/
theorem coe_one_blockColtSet (N M : ℕ) :
    ((1 : blockColtSet N M) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      Matrix.of 1 := by rfl

/-- Concrete $4 \times 4$ block collinear triangular matrix (`N = 2, M = 2`) assembled from four
copies of `coltCounterexample`, belonging to `blockColtSet 2 2` while having zero `(1, 1)`-entries
in each block. -/
def blockColtCounterexample : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  blockMat fun _ _ ↦ coltCounterexample

/-- `blockColtCounterexample` belongs to `blockColtSet 2 2`, yet admits no Hadamard inverse for
the all-ones identity matrix `Matrix.of 1`. -/
theorem blockColtCounterexample_mem_and_not_exists_hadamard_inv :
    blockColtCounterexample ∈ blockColtSet 2 2 ∧
      ¬ ∃ B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        blockColtCounterexample ⊙ B = Matrix.of 1 := by
  refine ⟨?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ coltCounterexample_mem_and_not_exists_hadamard_inv.1,
      1, 1, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
      fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · ext p q; simp [blockColtCounterexample]
    · ext p q; simp [blockColtCounterexample]
  · refine coltCounterexample_mem_and_not_exists_hadamard_inv.2 ⟨matBlock B 0 0, ?_⟩
    ext p q
    simpa [blockColtCounterexample] using congr($hB (0, p) (0, q))

/-- Abelian group structure on `blockColtUnitSet N M` under the entrywise Hadamard product `⊙`
with identity `Matrix.of 1` and entrywise reciprocal inverse `Matrix.of fun a b ↦ (A.1 a b)⁻¹`. -/
noncomputable instance instCommGroupBlockColtUnitSet (N M : ℕ) :
    CommGroup (blockColtUnitSet N M) where
  mul A B := ⟨A.1 ⊙ B.1, blockColtUnitSet_hadamard_mem A.2 B.2⟩
  one := ⟨Matrix.of 1, blockColtUnitSet_one_mem N M⟩
  inv A := ⟨Matrix.of fun a b ↦ (A.1 a b)⁻¹, blockColtUnitSet_inv_mem A.2⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := Subtype.ext (Matrix.of_one_hadamard A.1)
  mul_one A := Subtype.ext (Matrix.hadamard_of_one A.1)
  inv_mul_cancel A := Subtype.ext <| by
    ext a b
    exact inv_mul_cancel₀ ((mem_blockColtUnitSet_iff.mp A.2).2 a b)
  mul_comm _ _ := Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_blockColtUnitSet {N M : ℕ} (A B : blockColtUnitSet N M) :
    ((A * B : blockColtUnitSet N M) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      A.1 ⊙ B.1 := by rfl

/-- Underlying matrix of the Hadamard identity in `blockColtUnitSet N M`. -/
theorem coe_one_blockColtUnitSet (N M : ℕ) :
    ((1 : blockColtUnitSet N M) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      Matrix.of 1 := by rfl

@[simp, grind =]
theorem coe_inv_blockColtUnitSet {N M : ℕ} (A : blockColtUnitSet N M) :
    ((A⁻¹ : blockColtUnitSet N M) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      Matrix.of fun a b ↦ (A.1 a b)⁻¹ := by rfl

/-- Two-sided diagonal matrix-scaling formula for `blockColt`: left multiplication by a
nowhere-vanishing `Matrix.diagonal φ` and right multiplication by `Matrix.diagonal ψ` preserve the
`blockColt` form and update `(γ, γ', r, r', rL, rU)` explicitly in $O(MN)$ operations. -/
theorem diag_mul_blockColt_mul_diag {N M : ℕ} {φ : Fin M × Fin N → ℝ}
    (hφ : ∀ a, φ a ≠ 0) (ψ : Fin M × Fin N → ℝ)
    (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) :
    Matrix.diagonal φ * blockColt γ γ' r r' rL rU * Matrix.diagonal ψ =
      blockColt
        (fun k p ↦ φ (k, p) * γ k p * ψ (k, p))
        (fun k i ↦ φ (k, ⟨i.1, by omega⟩) * γ' k i * ψ (k, ⟨i.1 + 1, by omega⟩))
        (fun k i ↦ (φ (k, ⟨i.1 + 1, by omega⟩) / φ (k, ⟨i.1, by omega⟩)) * r k i)
        (fun k i ↦ (φ (k, ⟨i.1, by omega⟩) / φ (k, ⟨i.1 + 1, by omega⟩)) * r' k i)
        (fun m p ↦ (φ (⟨m.1 + 1, by omega⟩, p) / φ (⟨m.1, by omega⟩, p)) * rL m p)
        (fun m p ↦ (φ (⟨m.1, by omega⟩, p) / φ (⟨m.1 + 1, by omega⟩, p)) * rU m p) := by
  let rL' : Fin (M - 1) → Fin N → ℝ :=
    fun m p ↦ (φ (⟨m.1 + 1, by omega⟩, p) / φ (⟨m.1, by omega⟩, p)) * rL m p
  let rU' : Fin (M - 1) → Fin N → ℝ :=
    fun m p ↦ (φ (⟨m.1, by omega⟩, p) / φ (⟨m.1 + 1, by omega⟩, p)) * rU m p
  have hlow : ∀ (i j : Fin M) (hji : j.1 ≤ i.1) (p : Fin N),
      blockLowerProd rL' i j p = (φ (i, p) / φ (j, p)) * blockLowerProd rL i j p := by
    intro i j hji p
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji
    induction d generalizing i with
    | zero =>
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [blockLowerProd_diag, div_self (hφ (i, p))]
    | succ d ih =>
      have hi_pos : 0 < i.1 := by omega
      let m : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
      let i' : Fin M := ⟨m.1, by omega⟩
      have hi_eq : i = ⟨m.1 + 1, by omega⟩ := Fin.ext (by change i.1 = i.1 - 1 + 1; omega)
      have hjm : j.1 ≤ m.1 := by change j.1 ≤ i.1 - 1; omega
      have hdj : i'.1 = j.1 + d := by change i.1 - 1 = j.1 + d; omega
      rw [hi_eq, blockLowerProd_succ_row rL' m j hjm p,
        blockLowerProd_succ_row rL m j hjm p, ih i' hjm hdj]
      simp only [rL']
      have hp1 := hφ (⟨m.1, by omega⟩, p)
      have hp2 := hφ (j, p)
      change (φ (⟨m.1 + 1, by omega⟩, p) / φ (⟨m.1, by omega⟩, p) * rL m p) *
          ((φ (⟨m.1, by omega⟩, p) / φ (j, p)) * blockLowerProd rL ⟨m.1, by omega⟩ j p) =
        (φ (⟨m.1 + 1, by omega⟩, p) / φ (j, p)) *
          (rL m p * blockLowerProd rL ⟨m.1, by omega⟩ j p)
      field_simp
  have hup : ∀ (i j : Fin M) (hij : i.1 < j.1) (p : Fin N),
      blockUpperProd rU' i j p = (φ (i, p) / φ (j, p)) * blockUpperProd rU i j p := by
    intro i j hij p
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    induction d generalizing i with
    | zero =>
      have hi1 : i.1 + 1 = j.1 := by omega
      let m : Fin (M - 1) := ⟨i.1, by omega⟩
      have hi_eq : i = ⟨m.1, by omega⟩ := Fin.ext rfl
      have hj_eq : (⟨m.1 + 1, by omega⟩ : Fin M) = j := Fin.ext hi1
      have hm_le : m.1 + 1 ≤ j.1 := by change i.1 + 1 ≤ j.1; omega
      rw [hi_eq, blockUpperProd_pred_row rU' m j hm_le p,
        blockUpperProd_pred_row rU m j hm_le p, hj_eq, blockUpperProd_diag, blockUpperProd_diag]
      simp only [rU', mul_one, ← hi_eq, ← hj_eq]
    | succ d ih =>
      let m : Fin (M - 1) := ⟨i.1, by omega⟩
      let i' : Fin M := ⟨i.1 + 1, by omega⟩
      have hi'_lt : i'.1 < j.1 := by change i.1 + 1 < j.1; omega
      have hdj : j.1 = i'.1.succ + d := by change j.1 = i.1 + 1 + 1 + d; omega
      rw [blockUpperProd_pred_row rU' m j (Nat.succ_le_of_lt hij) p,
        blockUpperProd_pred_row rU m j (Nat.succ_le_of_lt hij) p, ih i' hi'_lt hdj]
      simp only [rU']
      have hp1 := hφ (i', p)
      have hp2 := hφ (j, p)
      change (φ (i, p) / φ (i', p) * rU m p) * ((φ (i', p) / φ (j, p)) *
          blockUpperProd rU i' j p) =
        (φ (i, p) / φ (j, p)) * (rU m p * blockUpperProd rU i' j p)
      field_simp
  rw [blockColt_def, diagonal_mul_blockMat_mul_diagonal, blockColt_def]
  congr 1; ext i j p q
  have hcolt_j := diagonal_mul_coltMatrix_mul_diagonal (fun s ↦ hφ (j, s)) (fun s ↦ ψ (j, s))
    (γ j) (γ' j) (r j) (r' j)
  rw [blockColtBlock]
  split_ifs with hji
  · rw [blockColtBlock_of_le _ _ _ _ _ _ hji]
    have hlow_ij := hlow i j hji p
    have hp := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q) hcolt_j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hp ⊢
    change φ (j, p) * coltMatrix (γ j) (γ' j) (r j) (r' j) p q * ψ (j, q) =
      coltMatrix (fun s ↦ φ (j, s) * γ j s * ψ (j, s))
        (fun a ↦ φ (j, ⟨a.1, by omega⟩) * γ' j a * ψ (j, ⟨a.1 + 1, by omega⟩))
        (fun a ↦ (φ (j, ⟨a.1 + 1, by omega⟩) / φ (j, ⟨a.1, by omega⟩)) * r j a)
        (fun a ↦ (φ (j, ⟨a.1, by omega⟩) / φ (j, ⟨a.1 + 1, by omega⟩)) * r' j a) p q at hp
    change φ (i, p) * (blockLowerProd rL i j p * coltMatrix (γ j) (γ' j) (r j) (r' j) p q) *
        ψ (j, q) =
      blockLowerProd rL' i j p *
        coltMatrix (fun s ↦ φ (j, s) * γ j s * ψ (j, s))
          (fun a ↦ φ (j, ⟨a.1, by omega⟩) * γ' j a * ψ (j, ⟨a.1 + 1, by omega⟩))
          (fun a ↦ (φ (j, ⟨a.1 + 1, by omega⟩) / φ (j, ⟨a.1, by omega⟩)) * r j a)
          (fun a ↦ (φ (j, ⟨a.1, by omega⟩) / φ (j, ⟨a.1 + 1, by omega⟩)) * r' j a) p q
    rw [← hp, hlow_ij]
    have hφjp : φ (j, p) ≠ 0 := hφ (j, p)
    field_simp
  · have hij : i < j := lt_of_not_ge hji
    rw [blockColtBlock_of_lt _ _ _ _ _ _ hij]
    have hup_ij := hup i j hij p
    have hp := congrArg (fun C : Matrix (Fin N) (Fin N) ℝ ↦ C p q) hcolt_j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hp ⊢
    change φ (j, p) * coltMatrix (γ j) (γ' j) (r j) (r' j) p q * ψ (j, q) =
      coltMatrix (fun s ↦ φ (j, s) * γ j s * ψ (j, s))
        (fun a ↦ φ (j, ⟨a.1, by omega⟩) * γ' j a * ψ (j, ⟨a.1 + 1, by omega⟩))
        (fun a ↦ (φ (j, ⟨a.1 + 1, by omega⟩) / φ (j, ⟨a.1, by omega⟩)) * r j a)
        (fun a ↦ (φ (j, ⟨a.1, by omega⟩) / φ (j, ⟨a.1 + 1, by omega⟩)) * r' j a) p q at hp
    change φ (i, p) * (blockUpperProd rU i j p * coltMatrix (γ j) (γ' j) (r j) (r' j) p q) *
        ψ (j, q) =
      blockUpperProd rU' i j p *
        coltMatrix (fun s ↦ φ (j, s) * γ j s * ψ (j, s))
          (fun a ↦ φ (j, ⟨a.1, by omega⟩) * γ' j a * ψ (j, ⟨a.1 + 1, by omega⟩))
          (fun a ↦ (φ (j, ⟨a.1 + 1, by omega⟩) / φ (j, ⟨a.1, by omega⟩)) * r j a)
          (fun a ↦ (φ (j, ⟨a.1, by omega⟩) / φ (j, ⟨a.1 + 1, by omega⟩)) * r' j a) p q
    rw [← hp, hup_ij]
    have hφjp : φ (j, p) ≠ 0 := hφ (j, p)
    field_simp

/-- Left diagonal matrix-scaling formula for `blockColt` with a nowhere-vanishing vector `x`. -/
theorem diagonal_mul_blockColt {N M : ℕ} {x : Fin M × Fin N → ℝ} (hx : ∀ a, x a ≠ 0)
    (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ)
    (r' : Fin M → Fin (N - 2) → ℝ) (rL rU : Fin (M - 1) → Fin N → ℝ) :
    Matrix.diagonal x * blockColt γ γ' r r' rL rU =
      blockColt
        (fun k p ↦ x (k, p) * γ k p)
        (fun k i ↦ x (k, ⟨i.1, by omega⟩) * γ' k i)
        (fun k i ↦ (x (k, ⟨i.1 + 1, by omega⟩) / x (k, ⟨i.1, by omega⟩)) * r k i)
        (fun k i ↦ (x (k, ⟨i.1, by omega⟩) / x (k, ⟨i.1 + 1, by omega⟩)) * r' k i)
        (fun m p ↦ (x (⟨m.1 + 1, by omega⟩, p) / x (⟨m.1, by omega⟩, p)) * rL m p)
        (fun m p ↦ (x (⟨m.1, by omega⟩, p) / x (⟨m.1 + 1, by omega⟩, p)) * rU m p) := by
  have h1 : Matrix.diagonal x * blockColt γ γ' r r' rL rU =
      Matrix.diagonal x * blockColt γ γ' r r' rL rU * Matrix.diagonal (1 : Fin M × Fin N → ℝ) := by
    simp
  rw [h1, diag_mul_blockColt_mul_diag hx 1]
  simp only [Pi.one_apply, mul_one]

/-- Right diagonal matrix-scaling formula for `blockColt`, scaling `γ` and `γ'` while preserving
all intra-block and inter-block ratio vectors `r, r', rL, rU`. -/
@[simp, grind =]
theorem blockColt_mul_diagonal {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (x : Fin M × Fin N → ℝ) :
    blockColt γ γ' r r' rL rU * Matrix.diagonal x =
      blockColt (fun k p ↦ γ k p * x (k, p))
        (fun k i ↦ γ' k i * x (k, ⟨i.1 + 1, by omega⟩)) r r' rL rU := by
  have h1 : blockColt γ γ' r r' rL rU * Matrix.diagonal x =
      Matrix.diagonal (1 : Fin M × Fin N → ℝ) * blockColt γ γ' r r' rL rU *
        Matrix.diagonal x := by
    simp
  rw [h1, diag_mul_blockColt_mul_diag (φ := 1) (fun _ ↦ one_ne_zero) x]
  simp only [Pi.one_apply, one_mul, div_one]

/-- Closure of `blockColtSet N M` under left diagonal multiplication by a nowhere-vanishing
vector `x`. -/
theorem diagonal_mul_mem_blockColtSet {N M : ℕ} {x : Fin M × Fin N → ℝ} (hx : ∀ a, x a ≠ 0)
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} (hA : A ∈ blockColtSet N M) :
    Matrix.diagonal x * A ∈ blockColtSet N M := by
  rcases mem_blockColtSet_iff_exists_blockColt.mp hA with
    ⟨γ, γ', r, r', rL, rU, hr, hr', hrL, hrU, rfl⟩
  rw [diagonal_mul_blockColt hx]
  exact blockColt_mem_blockColtSet _ _
    (fun k i ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hr k i))
    (fun k i ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hr' k i))
    (fun m p ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hrL m p))
    (fun m p ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hrU m p))

/-- Closure of `blockColtSet N M` under right diagonal multiplication by any vector `x`. -/
theorem mul_diagonal_mem_blockColtSet {N M : ℕ} (x : Fin M × Fin N → ℝ)
    {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ} (hA : A ∈ blockColtSet N M) :
    A * Matrix.diagonal x ∈ blockColtSet N M := by
  rcases mem_blockColtSet_iff_exists_blockColt.mp hA with
    ⟨γ, γ', r, r', rL, rU, hr, hr', hrL, hrU, rfl⟩
  rw [blockColt_mul_diagonal]
  exact blockColt_mem_blockColtSet _ _ hr hr' hrL hrU

private lemma diagonal_mul_mem_blockColtUnitSet {N M : ℕ} {x : Fin M × Fin N → ℝ}
    (hx : ∀ a, x a ≠ 0) {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtUnitSet N M) : Matrix.diagonal x * A ∈ blockColtUnitSet N M := by
  obtain ⟨hAC, hall⟩ := mem_blockColtUnitSet_iff.mp hA
  exact mem_blockColtUnitSet_iff.mpr ⟨diagonal_mul_mem_blockColtSet hx hAC, fun a b ↦ by
    rw [Matrix.diagonal_mul]; exact mul_ne_zero (hx a) (hall a b)⟩

private lemma mul_diagonal_mem_blockColtUnitSet {N M : ℕ} {x : Fin M × Fin N → ℝ}
    (hx : ∀ a, x a ≠ 0) {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ}
    (hA : A ∈ blockColtUnitSet N M) : A * Matrix.diagonal x ∈ blockColtUnitSet N M := by
  obtain ⟨hAC, hall⟩ := mem_blockColtUnitSet_iff.mp hA
  exact mem_blockColtUnitSet_iff.mpr ⟨mul_diagonal_mem_blockColtSet x hAC, fun a b ↦ by
    rw [Matrix.mul_diagonal]; exact mul_ne_zero (hall a b) (hx b)⟩

private noncomputable def blockLeftScalePermOfMem {N M : ℕ}
    {S : Set (Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ)}
    (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (hmem : ∀ {y : Fin M × Fin N → ℝ},
      (∀ a, y a ≠ 0) → ∀ {A}, A ∈ S → Matrix.diagonal y * A ∈ S) :
    Equiv.Perm S where
  toFun A := ⟨Matrix.diagonal x * A.1, hmem hx A.2⟩
  invFun A := ⟨Matrix.diagonal x⁻¹ * A.1, hmem (fun a ↦ inv_ne_zero (hx a)) A.2⟩
  left_inv A := Subtype.ext <| by
    ext a b; simp [Matrix.diagonal_mul, ← mul_assoc, inv_mul_cancel₀ (hx a)]
  right_inv A := Subtype.ext <| by
    ext a b; simp [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hx a)]

private noncomputable def blockRightScalePermOfMem {N M : ℕ}
    {S : Set (Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ)}
    (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (hmem : ∀ {y : Fin M × Fin N → ℝ},
      (∀ a, y a ≠ 0) → ∀ {A}, A ∈ S → A * Matrix.diagonal y ∈ S) :
    Equiv.Perm S where
  toFun A := ⟨A.1 * Matrix.diagonal x, hmem hx A.2⟩
  invFun A := ⟨A.1 * Matrix.diagonal x⁻¹, hmem (fun a ↦ inv_ne_zero (hx a)) A.2⟩
  left_inv A := Subtype.ext <| by
    ext a b; simp [Matrix.mul_diagonal, mul_assoc, mul_inv_cancel₀ (hx b)]
  right_inv A := Subtype.ext <| by
    ext a b; simp [Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hx b)]

/-- Unconditional left diagonal-scaling permutation $A \mapsto \mathrm{diag}(x)\, A$ on
`blockColtSet N M` for nowhere-vanishing `x : Fin M × Fin N → ℝ`. -/
noncomputable def blockColtLeftScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ)
    (hx : ∀ a, x a ≠ 0) : Equiv.Perm (blockColtSet N M) :=
  blockLeftScalePermOfMem x hx fun hy _ hA ↦ diagonal_mul_mem_blockColtSet hy hA

/-- Unconditional right diagonal-scaling permutation $A \mapsto A\, \mathrm{diag}(x)$ on
`blockColtSet N M` for nowhere-vanishing `x : Fin M × Fin N → ℝ`. -/
noncomputable def blockColtRightScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ)
    (hx : ∀ a, x a ≠ 0) : Equiv.Perm (blockColtSet N M) :=
  blockRightScalePermOfMem x hx fun _ _ hA ↦ mul_diagonal_mem_blockColtSet _ hA

/-- Left diagonal-scaling permutation $A \mapsto \mathrm{diag}(x)\, A$ on `blockColtUnitSet N M`
for nowhere-vanishing `x : Fin M × Fin N → ℝ`. -/
noncomputable def blockColtUnitLeftScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ)
    (hx : ∀ a, x a ≠ 0) : Equiv.Perm (blockColtUnitSet N M) :=
  blockLeftScalePermOfMem x hx fun hy _ hA ↦ diagonal_mul_mem_blockColtUnitSet hy hA

/-- Right diagonal-scaling permutation $A \mapsto A\, \mathrm{diag}(x)$ on `blockColtUnitSet N M`
for nowhere-vanishing `x : Fin M × Fin N → ℝ`. -/
noncomputable def blockColtUnitRightScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ)
    (hx : ∀ a, x a ≠ 0) : Equiv.Perm (blockColtUnitSet N M) :=
  blockRightScalePermOfMem x hx fun hy _ hA ↦ mul_diagonal_mem_blockColtUnitSet hy hA

@[simp, grind =]
theorem coe_blockColtLeftScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (A : blockColtSet N M) :
    (blockColtLeftScalePerm x hx A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      Matrix.diagonal x * A.1 := by rfl

@[simp, grind =]
theorem coe_blockColtRightScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (A : blockColtSet N M) :
    (blockColtRightScalePerm x hx A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      A.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_blockColtUnitLeftScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (A : blockColtUnitSet N M) :
    (blockColtUnitLeftScalePerm x hx A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      Matrix.diagonal x * A.1 := by rfl

@[simp, grind =]
theorem coe_blockColtUnitRightScalePerm {N M : ℕ} (x : Fin M × Fin N → ℝ) (hx : ∀ a, x a ≠ 0)
    (A : blockColtUnitSet N M) :
    (blockColtUnitRightScalePerm x hx A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) =
      A.1 * Matrix.diagonal x := by rfl

/-- Two-sided diagonal matrix scaling by nowhere-vanishing vectors `φ, ψ` maps `blockColtSet N M`
bijectively onto itself without any nonzero-entry restriction on the matrix. -/
theorem blockColtSet_diagonal_scaling_perm {N M : ℕ} {φ ψ : Fin M × Fin N → ℝ}
    (hφ : ∀ a, φ a ≠ 0) (hψ : ∀ b, ψ b ≠ 0) :
    Set.BijOn (fun A ↦ Matrix.diagonal φ * A * Matrix.diagonal ψ)
      (blockColtSet N M) (blockColtSet N M) := by
  refine ⟨fun A hA ↦ mul_diagonal_mem_blockColtSet ψ (diagonal_mul_mem_blockColtSet hφ hA),
    fun A _ B _ hAB ↦ ?_, fun B hB ↦ ?_⟩
  · ext a b
    have h := congr($hAB a b)
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    exact mul_left_cancel₀ (hφ a) (mul_right_cancel₀ (hψ b) h)
  · refine ⟨Matrix.diagonal φ⁻¹ * B * Matrix.diagonal ψ⁻¹,
      mul_diagonal_mem_blockColtSet ψ⁻¹
        (diagonal_mul_mem_blockColtSet (fun a ↦ inv_ne_zero (hφ a)) hB), ?_⟩
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    have ha := hφ a
    have hb := hψ b
    field_simp

/-- Two-sided diagonal matrix scaling by nowhere-vanishing vectors `φ, ψ` maps
`blockColtUnitSet N M` bijectively onto itself. -/
theorem blockColtUnitSet_diagonal_scaling_perm {N M : ℕ} {φ ψ : Fin M × Fin N → ℝ}
    (hφ : ∀ a, φ a ≠ 0) (hψ : ∀ b, ψ b ≠ 0) :
    Set.BijOn (fun A ↦ Matrix.diagonal φ * A * Matrix.diagonal ψ)
      (blockColtUnitSet N M) (blockColtUnitSet N M) := by
  refine ⟨fun A hA ↦ mul_diagonal_mem_blockColtUnitSet hψ
      (diagonal_mul_mem_blockColtUnitSet hφ hA),
    fun A _ B _ hAB ↦ ?_, fun B hB ↦ ?_⟩
  · ext a b
    have h := congr($hAB a b)
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    exact mul_left_cancel₀ (hφ a) (mul_right_cancel₀ (hψ b) h)
  · refine ⟨Matrix.diagonal φ⁻¹ * B * Matrix.diagonal ψ⁻¹,
      mul_diagonal_mem_blockColtUnitSet (fun b ↦ inv_ne_zero (hψ b))
        (diagonal_mul_mem_blockColtUnitSet (fun a ↦ inv_ne_zero (hφ a)) hB), ?_⟩
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    have ha := hφ a
    have hb := hψ b
    field_simp

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness on a $3 \times 3$ grid of $2 \times 2$ blocks (`N = 2, M = 3`) with
asymmetric inter-block ratios and non-constant diagonal CoLT parameters: exhibits an explicit
member of `blockColtUnitSet 2 3`, verifies all nine blocks lie in `coltUnitSet 2`, and checks
`bcmv = mulVec`. -/
theorem exists_blockColt_witness :
    let γ : Fin 3 → Fin 2 → ℝ := fun k p ↦ (k.1 : ℝ) + (p.1 : ℝ) + 1
    let γ' : Fin 3 → Fin 1 → ℝ := fun k _ ↦ (k.1 : ℝ) + 2
    let r : Fin 3 → Fin 1 → ℝ := fun k _ ↦ 1 / ((k.1 : ℝ) + 2)
    let r' : Fin 3 → Fin 0 → ℝ := fun _ i ↦ i.elim0
    let rL : Fin 2 → Fin 2 → ℝ := fun m p ↦ ((m.1 : ℝ) + 1) / ((p.1 : ℝ) + 2)
    let rU : Fin 2 → Fin 2 → ℝ := fun m p ↦ ((p.1 : ℝ) + 1) / ((m.1 : ℝ) + 3)
    let A := blockColt γ γ' r r' rL rU
    A ∈ blockColtUnitSet 2 3 ∧
      (∀ i j : Fin 3, matBlock A i j ∈ coltUnitSet 2) ∧
      ∀ x : Fin 3 × Fin 2 → ℝ, bcmv x γ γ' r r' rL rU = A *ᵥ x := by
  intro γ γ' r r' rL rU A
  have hmem : A ∈ blockColtUnitSet 2 3 :=
    blockColt_mem_blockColtUnitSet
      (fun k p ↦ by positivity) (fun k _ ↦ by positivity) (fun k _ ↦ by positivity)
      (fun _ i ↦ i.elim0) (fun m p ↦ by positivity) (fun m p ↦ by positivity)
  exact ⟨hmem, fun i j ↦ blockColt_all_blocks_mem hmem i j,
    fun x ↦ bcmv_eq_mulVec x γ γ' r r' rL rU⟩

end Papers.arxiv_2206_09049
