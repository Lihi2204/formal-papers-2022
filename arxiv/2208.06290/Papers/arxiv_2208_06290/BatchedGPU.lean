module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Chen, Per-Gunnar Martinsson, "Solving
   Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations",
   arXiv:2208.06290 (v1), https://arxiv.org/abs/2208.06290. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06290.NonrecursiveAlgorithm
import Mathlib.Data.Matrix.Block

/-!
# Batched GPU HODLR Algorithms, Block-Row Calculus, and Coupling Variants

Level-parallel batched GPU algorithms and algebraic equivalences for Chao Chen and Per-Gunnar
Martinsson, *Solving Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank
Approximations* (`arXiv:2208.06290v1`), Section III.C:
1. **Table I**: `blockRowView`, `blockRowAssemble`, `blockVecView`,
   `blockVecAssemble`, `blockRowMul` (`⊙ᵇ`), `Matrix.blockDiagonal'` bridge, `levelSliceBlockRow`,
   and parent-child re-indexing (`pairChildRows`, `unpairChildRows`, `pairChildVecs`,
   `unpairChildVecs`).
2. **Constant stride (`main.tex:1033`)**: `uniformNodeOffsetEquiv`,
   `uniformClusterTree_constant_stride`.
3. **Algorithms 3 & 4**: `gpuFactorize`, `gpuSolve`,
   `gpuFactorize_eq_nonrecFactorize`, and `gpuSolve_eq_nonrecSolve`.
4. **Coupling variants**: `coupling_variants_tfae` and pairwise equivalences.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06290.blockRowView`, `Papers.arxiv_2208_06290.blockRowAssemble`,
  `Papers.arxiv_2208_06290.blockRowMul`, `Papers.arxiv_2208_06290.uniformNodeOffsetEquiv`,
  `Papers.arxiv_2208_06290.uniformClusterTree_constant_stride`.
- `Papers.arxiv_2208_06290.gpuFactorize`, `Papers.arxiv_2208_06290.gpuSolve`,
  `Papers.arxiv_2208_06290.gpuFactorize_eq_nonrecFactorize`,
  `Papers.arxiv_2208_06290.gpuSolve_eq_nonrecSolve`,
  `Papers.arxiv_2208_06290.coupling_variants_tfae`.

## Source correspondence

- `main.tex` (`arXiv:2208.06290v1`), Section III.C (lines 1010–1228):
  Table I, line 1033, Algorithms 3–4,
  and Equation `\label{e:var}`.
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

/-! ### 1. Table I block-row views, block-wise operator `⊙`, and parent-child re-indexing -/

/-- Level-`ℓ` block-row view `M^ℓ` of `M : Matrix (Fin N) C R` (Table I). -/
def blockRowView {N L : ℕ} (T : ClusterTree N L) {C R : Type*} (ℓ : Fin (L + 1))
    (M : Matrix (Fin N) C R) (j : Fin (2 ^ ℓ.val)) : Matrix (T.nodes ℓ j) C R :=
  nodeRows T ℓ j M

theorem blockRowView_def {N L : ℕ} (T : ClusterTree N L) {C R : Type*} (ℓ : Fin (L + 1))
    (M : Matrix (Fin N) C R) (j : Fin (2 ^ ℓ.val)) :
    blockRowView T ℓ M j = nodeRows T ℓ j M := by rfl

@[simp, grind =] theorem blockRowView_apply {N L : ℕ} (T : ClusterTree N L) {C R : Type*}
    (ℓ : Fin (L + 1)) (M : Matrix (Fin N) C R) (j : Fin (2 ^ ℓ.val)) (x : T.nodes ℓ j) (c : C) :
    blockRowView T ℓ M j x c = M x.val c := by rw [blockRowView_def, nodeRows_apply]

/-- Inverse assembly of a family of level-`ℓ` row blocks `B` into `Matrix (Fin N) C R`. -/
noncomputable def blockRowAssemble {N L : ℕ} (T : ClusterTree N L) {C R : Type*} (ℓ : Fin (L + 1))
    (B : (j : Fin (2 ^ ℓ.val)) → Matrix (T.nodes ℓ j) C R) : Matrix (Fin N) C R :=
  fun i c ↦ B (T.nodeAt ℓ i) ⟨i, T.mem_nodes_nodeAt ℓ i⟩ c

theorem blockRowAssemble_def {N L : ℕ} (T : ClusterTree N L) {C R : Type*} (ℓ : Fin (L + 1))
    (B : (j : Fin (2 ^ ℓ.val)) → Matrix (T.nodes ℓ j) C R) :
    blockRowAssemble T ℓ B = fun i c ↦ B (T.nodeAt ℓ i) ⟨i, T.mem_nodes_nodeAt ℓ i⟩ c := by rfl

@[simp, grind =] theorem blockRowView_blockRowAssemble {N L : ℕ} (T : ClusterTree N L)
    {C R : Type*} (ℓ : Fin (L + 1)) (B : (j : Fin (2 ^ ℓ.val)) → Matrix (T.nodes ℓ j) C R) :
    blockRowView T ℓ (blockRowAssemble T ℓ B) = B := by
  funext j; ext x c; rw [blockRowView_apply, blockRowAssemble_def]
  have hj : T.nodeAt ℓ x.val = j := (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ ℓ.val)) (hmem : x.val ∈ T.nodes ℓ β),
      β = j → B β ⟨x.val, hmem⟩ c = B j x c := by intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt ℓ x.val) hj

@[simp, grind =] theorem blockRowAssemble_blockRowView {N L : ℕ} (T : ClusterTree N L)
    {C R : Type*} (ℓ : Fin (L + 1)) (M : Matrix (Fin N) C R) :
    blockRowAssemble T ℓ (blockRowView T ℓ M) = M := by ext i c; simp [blockRowAssemble_def]

/-- Level-`ℓ` block-vector view `x^ℓ` of `v : Fin N → R` (Algorithm 4). -/
def blockVecView {N L : ℕ} (T : ClusterTree N L) {R : Type*} (ℓ : Fin (L + 1))
    (v : Fin N → R) (j : Fin (2 ^ ℓ.val)) : T.nodes ℓ j → R :=
  nodeVec T ℓ j v

theorem blockVecView_def {N L : ℕ} (T : ClusterTree N L) {R : Type*} (ℓ : Fin (L + 1))
    (v : Fin N → R) (j : Fin (2 ^ ℓ.val)) : blockVecView T ℓ v j = nodeVec T ℓ j v := by rfl

@[simp, grind =] theorem blockVecView_apply {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (v : Fin N → R) (j : Fin (2 ^ ℓ.val)) (x : T.nodes ℓ j) :
    blockVecView T ℓ v j x = v x.val := by rw [blockVecView_def, nodeVec_apply]

/-- Inverse assembly of a family of level-`ℓ` node subvectors `f` into `Fin N → R`. -/
noncomputable def blockVecAssemble {N L : ℕ} (T : ClusterTree N L) {R : Type*} (ℓ : Fin (L + 1))
    (f : (j : Fin (2 ^ ℓ.val)) → T.nodes ℓ j → R) : Fin N → R :=
  fun i ↦ f (T.nodeAt ℓ i) ⟨i, T.mem_nodes_nodeAt ℓ i⟩

theorem blockVecAssemble_def {N L : ℕ} (T : ClusterTree N L) {R : Type*} (ℓ : Fin (L + 1))
    (f : (j : Fin (2 ^ ℓ.val)) → T.nodes ℓ j → R) :
    blockVecAssemble T ℓ f = fun i ↦ f (T.nodeAt ℓ i) ⟨i, T.mem_nodes_nodeAt ℓ i⟩ := by rfl

@[simp, grind =] theorem blockVecView_blockVecAssemble {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (f : (j : Fin (2 ^ ℓ.val)) → T.nodes ℓ j → R) :
    blockVecView T ℓ (blockVecAssemble T ℓ f) = f := by
  funext j; ext x; rw [blockVecView_apply, blockVecAssemble_def]
  have hj : T.nodeAt ℓ x.val = j := (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ ℓ.val)) (hmem : x.val ∈ T.nodes ℓ β),
      β = j → f β ⟨x.val, hmem⟩ = f j x := by intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt ℓ x.val) hj

@[simp, grind =] theorem blockVecAssemble_blockVecView {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (v : Fin N → R) :
    blockVecAssemble T ℓ (blockVecView T ℓ v) = v := by ext i; simp [blockVecAssemble_def]

/-- Block-wise matrix multiplication `⊙` between indexed matrix families (Table I). -/
def blockRowMul {ι R : Type*} {m n p : ι → Type*} [∀ j, Fintype (n j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (B : ∀ j, Matrix (n j) (p j) R) (j : ι) :
    Matrix (m j) (p j) R :=
  A j * B j

/-- Scoped notation `⊙ᵇ` for Table I's block-wise matrix product `blockRowMul`. -/
scoped infixl:70 " ⊙ᵇ " => blockRowMul

@[simp, grind =] theorem blockRowMul_apply {ι R : Type*} {m n p : ι → Type*}
    [∀ j, Fintype (n j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (B : ∀ j, Matrix (n j) (p j) R) (j : ι) :
    blockRowMul A B j = A j * B j := by rfl

/-- Block-wise matrix-vector multiplication `A ⊙ v` across an indexed block family. -/
def blockRowMulVec {ι R : Type*} {m n : ι → Type*} [∀ j, Fintype (n j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (v : ∀ j, n j → R) (j : ι) : m j → R :=
  A j *ᵥ v j

@[simp, grind =] theorem blockRowMulVec_apply {ι R : Type*} {m n : ι → Type*}
    [∀ j, Fintype (n j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (v : ∀ j, n j → R) (j : ι) :
    blockRowMulVec A v j = A j *ᵥ v j := by rfl

/-- Block-wise conjugate transpose `(V^{ℓ+1})^*` of an indexed matrix family (Table I). -/
def blockConjTranspose {ι R : Type*} {m n : ι → Type*} [Star R]
    (A : ∀ j, Matrix (m j) (n j) R) (j : ι) : Matrix (n j) (m j) R :=
  (A j)ᴴ

@[simp, grind =] theorem blockConjTranspose_apply {ι R : Type*} {m n : ι → Type*} [Star R]
    (A : ∀ j, Matrix (m j) (n j) R) (j : ι) : blockConjTranspose A j = (A j)ᴴ := by rfl

/-- Block-wise nonsingular matrix inverse `(D_big^L)⁻¹`, `(K_big^ℓ)⁻¹` (Table I). -/
noncomputable def blockInv {ι R : Type*} {m : ι → Type*} [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (m j)] [CommRing R]
    (A : ∀ j, Matrix (m j) (m j) R) (j : ι) : Matrix (m j) (m j) R :=
  (A j)⁻¹

@[simp, grind =] theorem blockInv_apply {ι R : Type*} {m : ι → Type*} [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (m j)] [CommRing R]
    (A : ∀ j, Matrix (m j) (m j) R) (j : ι) : blockInv A j = (A j)⁻¹ := by rfl

/-- Associativity of block-wise matrix multiplication `⊙ᵇ`. -/
theorem blockRowMul_assoc {ι R : Type*} {m n p q : ι → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (B : ∀ j, Matrix (n j) (p j) R)
    (C : ∀ j, Matrix (p j) (q j) R) : (A ⊙ᵇ B) ⊙ᵇ C = A ⊙ᵇ (B ⊙ᵇ C) := by
  funext j; exact Matrix.mul_assoc (A j) (B j) (C j)

/-- Left distributivity of `⊙ᵇ` over block-family addition. -/
theorem blockRowMul_add {ι R : Type*} {m n p : ι → Type*} [∀ j, Fintype (n j)] [Semiring R]
    (A : ∀ j, Matrix (m j) (n j) R) (B C : ∀ j, Matrix (n j) (p j) R) :
    A ⊙ᵇ (B + C) = A ⊙ᵇ B + A ⊙ᵇ C := by funext j; exact Matrix.mul_add (A j) (B j) (C j)

/-- Right distributivity of `⊙ᵇ` over block-family addition. -/
theorem add_blockRowMul {ι R : Type*} {m n p : ι → Type*} [∀ j, Fintype (n j)] [Semiring R]
    (A B : ∀ j, Matrix (m j) (n j) R) (C : ∀ j, Matrix (n j) (p j) R) :
    (A + B) ⊙ᵇ C = A ⊙ᵇ C + B ⊙ᵇ C := by funext j; exact Matrix.add_mul (A j) (B j) (C j)

/-- Under `T.levelEquiv ℓ`, `⊙ᵇ` on `blockRowView T ℓ M` equals left multiplication by
`Matrix.blockDiagonal' D`. -/
theorem submatrix_levelEquiv_blockRowAssemble_blockRowMul {N L : ℕ} (T : ClusterTree N L)
    {C R : Type*} [Semiring R] (ℓ : Fin (L + 1))
    (D : (j : Fin (2 ^ ℓ.val)) → Matrix (T.nodes ℓ j) (T.nodes ℓ j) R) (M : Matrix (Fin N) C R) :
    (blockRowAssemble T ℓ (D ⊙ᵇ blockRowView T ℓ M)).submatrix (T.levelEquiv ℓ) id =
      Matrix.blockDiagonal' D * M.submatrix (T.levelEquiv ℓ) id := by
  ext ⟨j, x⟩ c
  have hlhs :
      (blockRowAssemble T ℓ (D ⊙ᵇ blockRowView T ℓ M)).submatrix (T.levelEquiv ℓ) id ⟨j, x⟩ c =
        (D j * blockRowView T ℓ M j) x c := by
    rw [submatrix_apply, T.levelEquiv_apply, id_eq,
      ← blockRowView_apply T ℓ (blockRowAssemble T ℓ (D ⊙ᵇ blockRowView T ℓ M)) j x c,
      blockRowView_blockRowAssemble, blockRowMul_apply]
  rw [hlhs, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]; symm
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_; simp
  · intro j' _ hj'; refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply', Ne.symm hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Table I shorthand `Y^{ℓ+1}` / `V^{ℓ+1}`: level-`(ℓ + 1)` block-row view of `colSlice M ℓ`. -/
def levelSliceBlockRow {N L r : ℕ} (T : ClusterTree N L) {R : Type*}
    (M : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    (j : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ j) (Fin r) R :=
  blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (colSlice M ℓ)

theorem levelSliceBlockRow_def {N L r : ℕ} (T : ClusterTree N L) {R : Type*}
    (M : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    levelSliceBlockRow T M ℓ =
      blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (colSlice M ℓ) := by rfl

@[simp, grind =] theorem levelSliceBlockRow_concatRightBases {N L r : ℕ} {T : ClusterTree N L}
    {R : Type*} (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    levelSliceBlockRow T (concatRightBases F) ℓ α = nodeRightBasis F ℓ α := by
  rw [levelSliceBlockRow_def, blockRowView_def, nodeRows_colSlice_concatRightBases]

@[simp, grind =] theorem levelSliceBlockRow_concatLeftBases {N L r : ℕ} {T : ClusterTree N L}
    {R : Type*} (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    levelSliceBlockRow T (concatLeftBases F) ℓ α = F.leftBasis ℓ α := by
  rw [levelSliceBlockRow_def, blockRowView_def, nodeRows_colSlice_concatLeftBases]

/-- Re-index `2 ^ (ℓ + 1)` child blocks (`Fin r`) into `2 ^ ℓ` parent blocks (`Fin r ⊕ Fin r`). -/
def pairChildRows {ℓ r : ℕ} {C R : Type*}
    (B : Fin (2 ^ (ℓ + 1)) → Matrix (Fin r) C R) (γ : Fin (2 ^ ℓ)) : Matrix (Fin r ⊕ Fin r) C R :=
  stackRows (B (leftChild γ)) (B (rightChild γ))

/-- Inverse re-indexing from `2 ^ ℓ` parent blocks (`Fin r ⊕ Fin r`) to `2 ^ (ℓ + 1)` children. -/
def unpairChildRows {ℓ r : ℕ} {C R : Type*}
    (P : Fin (2 ^ ℓ) → Matrix (Fin r ⊕ Fin r) C R) (α : Fin (2 ^ (ℓ + 1))) : Matrix (Fin r) C R :=
  if α.val % 2 = 0 then (P (parentNode α)).submatrix Sum.inl id
  else (P (parentNode α)).submatrix Sum.inr id

@[simp, grind =] theorem unpairChildRows_leftChild {ℓ r : ℕ} {C R : Type*}
    (P : Fin (2 ^ ℓ) → Matrix (Fin r ⊕ Fin r) C R) (γ : Fin (2 ^ ℓ)) :
    unpairChildRows P (leftChild γ) = (P γ).submatrix Sum.inl id := by simp [unpairChildRows]
@[simp, grind =] theorem unpairChildRows_rightChild {ℓ r : ℕ} {C R : Type*}
    (P : Fin (2 ^ ℓ) → Matrix (Fin r ⊕ Fin r) C R) (γ : Fin (2 ^ ℓ)) :
    unpairChildRows P (rightChild γ) = (P γ).submatrix Sum.inr id := by simp [unpairChildRows]
@[simp, grind =] theorem unpairChildRows_pairChildRows {ℓ r : ℕ} {C R : Type*}
    (B : Fin (2 ^ (ℓ + 1)) → Matrix (Fin r) C R) : unpairChildRows (pairChildRows B) = B := by
  funext α
  rcases eq_leftChild_or_rightChild α with h | h <;> rw [h] <;> ext <;> simp [pairChildRows]
@[simp, grind =] theorem pairChildRows_unpairChildRows {ℓ r : ℕ} {C R : Type*}
    (P : Fin (2 ^ ℓ) → Matrix (Fin r ⊕ Fin r) C R) : pairChildRows (unpairChildRows P) = P := by
  funext γ; ext (i | i) c <;> simp [pairChildRows]

/-- Re-index `2 ^ (ℓ + 1)` child vectors `Fin r → R` into `2 ^ ℓ` parent vectors. -/
def pairChildVecs {ℓ r : ℕ} {R : Type*}
    (v : Fin (2 ^ (ℓ + 1)) → Fin r → R) (γ : Fin (2 ^ ℓ)) : Fin r ⊕ Fin r → R :=
  Sum.elim (v (leftChild γ)) (v (rightChild γ))

/-- Inverse re-indexing from `2 ^ ℓ` parent vectors to `2 ^ (ℓ + 1)` child vectors. -/
def unpairChildVecs {ℓ r : ℕ} {R : Type*}
    (p : Fin (2 ^ ℓ) → Fin r ⊕ Fin r → R) (α : Fin (2 ^ (ℓ + 1))) : Fin r → R :=
  if α.val % 2 = 0 then p (parentNode α) ∘ Sum.inl else p (parentNode α) ∘ Sum.inr

@[simp, grind =] theorem unpairChildVecs_leftChild {ℓ r : ℕ} {R : Type*}
    (p : Fin (2 ^ ℓ) → Fin r ⊕ Fin r → R) (γ : Fin (2 ^ ℓ)) :
    unpairChildVecs p (leftChild γ) = p γ ∘ Sum.inl := by simp [unpairChildVecs]
@[simp, grind =] theorem unpairChildVecs_rightChild {ℓ r : ℕ} {R : Type*}
    (p : Fin (2 ^ ℓ) → Fin r ⊕ Fin r → R) (γ : Fin (2 ^ ℓ)) :
    unpairChildVecs p (rightChild γ) = p γ ∘ Sum.inr := by simp [unpairChildVecs]
@[simp, grind =] theorem unpairChildVecs_pairChildVecs {ℓ r : ℕ} {R : Type*}
    (v : Fin (2 ^ (ℓ + 1)) → Fin r → R) : unpairChildVecs (pairChildVecs v) = v := by
  funext α
  rcases eq_leftChild_or_rightChild α with h | h <;> rw [h] <;> ext <;> simp [pairChildVecs]
@[simp, grind =] theorem pairChildVecs_unpairChildVecs {ℓ r : ℕ} {R : Type*}
    (p : Fin (2 ^ ℓ) → Fin r ⊕ Fin r → R) : pairChildVecs (unpairChildVecs p) = p := by
  funext γ; ext (i | i) <;> simp [pairChildVecs]

/-! ### 2. Constant-stride property on uniform cluster trees -/

private lemma uniformNodeOffset_lt (m L : ℕ) (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val))
    (k : Fin (m * 2 ^ (L - ℓ.val))) : j.val * (m * 2 ^ (L - ℓ.val)) + k.val < m * 2 ^ L := by
  have hpow : 2 ^ ℓ.val * 2 ^ (L - ℓ.val) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ ℓ.isLt)]
  calc j.val * (m * 2 ^ (L - ℓ.val)) + k.val
      < (j.val + 1) * (m * 2 ^ (L - ℓ.val)) := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left k.isLt _
    _ ≤ 2 ^ ℓ.val * (m * 2 ^ (L - ℓ.val)) := Nat.mul_le_mul_right _ j.isLt
    _ = m * 2 ^ L := by rw [← hpow]; ring

private lemma uniformNodeOffset_mem (m L : ℕ) (hm : 0 < m) (ℓ : Fin (L + 1))
    (j : Fin (2 ^ ℓ.val)) (k : Fin (m * 2 ^ (L - ℓ.val))) :
    (⟨j.val * (m * 2 ^ (L - ℓ.val)) + k.val, uniformNodeOffset_lt m L ℓ j k⟩ :
        Fin (m * 2 ^ L)) ∈ (uniformClusterTree m L hm).nodes ℓ j := by
  rw [uniformClusterTree_nodes, mem_uniformClusterNodes_iff]; dsimp only
  exact ⟨Nat.le_add_right _ _, by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left k.isLt _⟩

/-- Order-preserving intra-node coordinate equivalence between `Fin (m * 2 ^ (L - ℓ))` and node
`j` at level `ℓ` of `uniformClusterTree m L hm`, sending offset `k` to `j * s + k`. -/
def uniformNodeOffsetEquiv (m L : ℕ) (hm : 0 < m) (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    Fin (m * 2 ^ (L - ℓ.val)) ≃ (uniformClusterTree m L hm).nodes ℓ j where
  toFun k := ⟨⟨j.val * (m * 2 ^ (L - ℓ.val)) + k.val, uniformNodeOffset_lt m L ℓ j k⟩,
    uniformNodeOffset_mem m L hm ℓ j k⟩
  invFun x := ⟨x.val.val - j.val * (m * 2 ^ (L - ℓ.val)), by
    have hx : x.val ∈ uniformClusterNodes m L ℓ j :=
      uniformClusterTree_nodes m L hm ℓ j ▸ x.property
    obtain ⟨_, hhi⟩ := mem_uniformClusterNodes_iff.mp hx
    rw [Nat.add_mul, Nat.one_mul] at hhi; omega⟩
  left_inv k := by ext; dsimp only; omega
  right_inv x := by
    have hx : x.val ∈ uniformClusterNodes m L ℓ j :=
      uniformClusterTree_nodes m L hm ℓ j ▸ x.property
    obtain ⟨hlo, _⟩ := mem_uniformClusterNodes_iff.mp hx
    ext; dsimp only; omega

@[simp, grind =] theorem uniformNodeOffsetEquiv_val_val (m L : ℕ) (hm : 0 < m) (ℓ : Fin (L + 1))
    (j : Fin (2 ^ ℓ.val)) (k : Fin (m * 2 ^ (L - ℓ.val))) :
    ((uniformNodeOffsetEquiv m L hm ℓ j k).val).val =
      j.val * (m * 2 ^ (L - ℓ.val)) + k.val := by rfl

/-- `uniformNodeOffsetEquiv` is strictly order-preserving on intra-block offsets. -/
theorem uniformNodeOffsetEquiv_strictMono (m L : ℕ) (hm : 0 < m) (ℓ : Fin (L + 1))
    (j : Fin (2 ^ ℓ.val)) : StrictMono (uniformNodeOffsetEquiv m L hm ℓ j) := by
  intro k₁ k₂ hk
  change ((uniformNodeOffsetEquiv m L hm ℓ j k₁).val).val <
    ((uniformNodeOffsetEquiv m L hm ℓ j k₂).val).val
  rw [uniformNodeOffsetEquiv_val_val, uniformNodeOffsetEquiv_val_val]
  exact Nat.add_lt_add_left hk _

/-- **Constant-stride property (`main.tex:1033`)**: in `uniformClusterTree m L hm`, corresponding
intra-block offsets `k` in consecutive nodes `j` and `j + 1` at level `ℓ` differ by the constant
stride `m * 2 ^ (L - ℓ)` independent of `j` and `k`, enabling `gemmStridedBatched`. -/
theorem uniformClusterTree_constant_stride (m L : ℕ) (hm : 0 < m) (ℓ : Fin (L + 1))
    (j : ℕ) (hj : j + 1 < 2 ^ ℓ.val) (k : Fin (m * 2 ^ (L - ℓ.val))) :
    ((uniformNodeOffsetEquiv m L hm ℓ ⟨j + 1, hj⟩ k).val).val -
      ((uniformNodeOffsetEquiv m L hm ℓ ⟨j, Nat.lt_of_succ_lt hj⟩ k).val).val =
      m * 2 ^ (L - ℓ.val) := by
  rw [uniformNodeOffsetEquiv_val_val, uniformNodeOffsetEquiv_val_val]
  dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega

/-! ### 3. Batched GPU Algorithms 3 & 4 and exact equivalence with Algorithms 1 & 2 -/

/-- Lines 1–3 of Algorithm 3: `Y_big^L ← (D_big^L)⁻¹ ⊙ U_big^L`. -/
noncomputable def gpuFactorizeLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) : Matrix (Fin N) (Fin (L * r)) R :=
  blockRowAssemble T ⟨L, Nat.lt_succ_self L⟩
    (blockInv F.leafDiag ⊙ᵇ blockRowView T ⟨L, Nat.lt_succ_self L⟩ (concatLeftBases F))

/-- Line 5 of Algorithm 3: `T^{ℓ+1} ← (V^{ℓ+1})^* ⊙ Y^{ℓ+1}`. -/
noncomputable def gpuTempT {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [Semiring R] [StarRing R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    Fin (2 ^ (ℓ.val + 1)) → Matrix (Fin r) (Fin r) R :=
  blockConjTranspose (levelSliceBlockRow T (concatRightBases F) ℓ) ⊙ᵇ levelSliceBlockRow T Y ℓ

/-- Line 7 of Algorithm 3: form batched coupling matrices `K_big^ℓ`. -/
noncomputable def gpuCouplingBatch {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [Semiring R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R :=
  fromBlocks (gpuTempT F Y ℓ (leftChild γ)) 1 1 (gpuTempT F Y ℓ (rightChild γ))

/-- Lines 6 & 9 of Algorithm 3: `W^ℓ ← (K_big^ℓ)⁻¹ ⊙ W^ℓ` on columns `1 : rℓ`. -/
noncomputable def gpuFactorizeWeights {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    Fin (2 ^ ℓ.val) → Matrix (Fin r ⊕ Fin r) (Fin (ℓ.val * r)) R :=
  blockInv (gpuCouplingBatch F Y ℓ) ⊙ᵇ
    pairChildRows (blockConjTranspose (levelSliceBlockRow T (concatRightBases F) ℓ) ⊙ᵇ
      blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (colPrefix Y ℓ.val ℓ.isLt.le))

/-- Lines 5–10 of Algorithm 3: one bottom-up batched GPU factorization step. -/
noncomputable def gpuFactorizeStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : Matrix (Fin N) (Fin (L * r)) R :=
  let Ypref :=
    blockRowAssemble T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
      (blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (colPrefix Y ℓ.val ℓ.isLt.le) -
        (levelSliceBlockRow T Y ℓ ⊙ᵇ unpairChildRows (gpuFactorizeWeights F Y ℓ)))
  fun i c ↦ if hc : c.val < ℓ.val * r then Ypref i ⟨c.val, hc⟩ else Y i c

/-- Execute `k` bottom-up level steps (`L - 1, ..., L - k`) of Algorithm 3. -/
noncomputable def gpuFactorizeFrom {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    (k : ℕ) → k ≤ L → Matrix (Fin N) (Fin (L * r)) R
  | 0, _ => gpuFactorizeLeaf F
  | k + 1, _ => gpuFactorizeStep F ⟨L - (k + 1), by omega⟩ (gpuFactorizeFrom F k (by omega))

/-- **Algorithm 3**: Full batched GPU factorization stage producing `Y_big`. -/
noncomputable def gpuFactorize {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    Matrix (Fin N) (Fin (L * r)) R :=
  gpuFactorizeFrom F L le_rfl

/-- Lines 1–2 of Algorithm 4: `x^L ← (D_big^L)⁻¹ ⊙ b^L`. -/
noncomputable def gpuSolveLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) : Fin N → R :=
  blockVecAssemble T ⟨L, Nat.lt_succ_self L⟩
    (blockRowMulVec (blockInv F.leafDiag) (blockVecView T ⟨L, Nat.lt_succ_self L⟩ b))

/-- Lines 4–5 of Algorithm 4: `w^ℓ ← (K_big^ℓ)⁻¹ ⊙ w^ℓ`. -/
noncomputable def gpuSolveWeights {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) :
    Fin (2 ^ ℓ.val) → Fin r ⊕ Fin r → R :=
  blockRowMulVec (blockInv (gpuCouplingBatch F Y ℓ))
    (pairChildVecs
      (blockRowMulVec (blockConjTranspose (levelSliceBlockRow T (concatRightBases F) ℓ))
        (blockVecView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ x)))

/-- Lines 4–6 of Algorithm 4: one bottom-up batched GPU solve step. -/
noncomputable def gpuSolveStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) : Fin N → R :=
  blockVecAssemble T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    (blockVecView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ x -
      blockRowMulVec (levelSliceBlockRow T Y ℓ) (unpairChildVecs (gpuSolveWeights F Y ℓ x)))

/-- Execute `k` bottom-up level steps (`L - 1, ..., L - k`) of Algorithm 4. -/
noncomputable def gpuSolveFrom {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) : (k : ℕ) → k ≤ L → (Fin N → R)
  | 0, _ => gpuSolveLeaf F b
  | k + 1, _ => gpuSolveStep F Y ⟨L - (k + 1), by omega⟩ (gpuSolveFrom F Y b k (by omega))

/-- **Algorithm 4**: Full batched GPU solution stage returning `x`. -/
noncomputable def gpuSolve {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) :
    Fin N → R :=
  gpuSolveFrom F Y b L le_rfl

/-- Leaf initialization of Algorithm 3 coincides identically with Algorithm 1. -/
theorem gpuFactorizeLeaf_eq_nonrecFactorizeLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    gpuFactorizeLeaf F = nonrecFactorizeLeaf F := by
  ext i c; simp [gpuFactorizeLeaf, blockRowAssemble_def, nonrecFactorizeLeaf_def, blockRowView_def]

/-- Batched coupling matrix `gpuCouplingBatch` in Algorithm 3 equals `nonrecCoupling`. -/
theorem gpuCouplingBatch_eq_nonrecCoupling {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [Semiring R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    gpuCouplingBatch F Y ℓ γ = nonrecCoupling F Y ℓ γ := by
  rw [gpuCouplingBatch, nonrecCoupling_def, couplingMatrix_def]
  simp [gpuTempT, levelSliceBlockRow_def, blockRowView_def]

/-- Every bottom-up level step of Algorithm 3 equals the corresponding step of Algorithm 1. -/
theorem gpuFactorizeStep_eq_nonrecFactorizeStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : gpuFactorizeStep F ℓ Y = nonrecFactorizeStep F ℓ Y := by
  have hw : ∀ γ, gpuFactorizeWeights F Y ℓ γ = nonrecFactorizeWeights F Y ℓ γ := fun γ ↦ by
    simp [gpuFactorizeWeights, nonrecFactorizeWeights_def, gpuCouplingBatch_eq_nonrecCoupling,
      pairChildRows, blockRowView_def]
  have hpref : colPrefix (gpuFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le =
      colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le := by
    rw [← blockRowAssemble_blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
        (colPrefix (gpuFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le),
      ← blockRowAssemble_blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
        (colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le)]
    congr 1
    have hlhs : colPrefix (gpuFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le =
        blockRowAssemble T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
          (blockRowView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (colPrefix Y ℓ.val ℓ.isLt.le) -
            (levelSliceBlockRow T Y ℓ ⊙ᵇ unpairChildRows (gpuFactorizeWeights F Y ℓ))) := by
      ext i c; rw [colPrefix_apply]; dsimp only [gpuFactorizeStep]
      split_ifs with hc
      · rfl
      · exact absurd c.isLt hc
    rw [hlhs, blockRowView_blockRowAssemble]; funext α
    rcases eq_leftChild_or_rightChild α with hα | hα <;> rw [hα]
    · simp [blockRowView_def, levelSliceBlockRow_def, hw,
        nodeRows_colPrefix_nonrecFactorizeStep_left]
    · simp [blockRowView_def, levelSliceBlockRow_def, hw,
        nodeRows_colPrefix_nonrecFactorizeStep_right]
  ext i c
  by_cases hc : c.val < ℓ.val * r
  · have hcast : Fin.castLE (Nat.mul_le_mul_right r ℓ.isLt.le) ⟨c.val, hc⟩ = c := by ext; rfl
    simpa [colPrefix_apply, hcast] using congrFun (congrFun hpref i) ⟨c.val, hc⟩
  · rw [nonrecFactorizeStep_of_ge F ℓ Y i c (Nat.le_of_not_lt hc)]; simp [gpuFactorizeStep, hc]

/-- **Equivalence of Algorithm 3 and Algorithm 1**:
batched GPU factorization produces the exact same `Y_big` matrix as nonrecursive factorization. -/
theorem gpuFactorize_eq_nonrecFactorize {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    gpuFactorize F = nonrecFactorize F := by
  rw [gpuFactorize, nonrecFactorize_def]
  suffices ∀ (k : ℕ) (hk : k ≤ L), gpuFactorizeFrom F k hk = nonrecFactorizeFrom F k hk from
    this L le_rfl
  intro k; induction k with
  | zero => intro _; rw [gpuFactorizeFrom, nonrecFactorizeFrom_zero]
            exact gpuFactorizeLeaf_eq_nonrecFactorizeLeaf F
  | succ k ih =>
      intro _; rw [gpuFactorizeFrom, nonrecFactorizeFrom_succ, ih (by omega),
        gpuFactorizeStep_eq_nonrecFactorizeStep]

/-- Leaf solve initialization of Algorithm 4 coincides identically with Algorithm 2. -/
theorem gpuSolveLeaf_eq_nonrecSolveLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) :
    gpuSolveLeaf F b = nonrecSolveLeaf F b := by
  ext i; simp [gpuSolveLeaf, blockVecAssemble_def, nonrecSolveLeaf_def, blockVecView_def]

/-- Every bottom-up level step of Algorithm 4 equals the corresponding step of Algorithm 2. -/
theorem gpuSolveStep_eq_nonrecSolveStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) :
    gpuSolveStep F Y ℓ x = nonrecSolveStep F Y ℓ x := by
  have hw : ∀ γ, gpuSolveWeights F Y ℓ x γ = nonrecSolveWeights F Y ℓ γ x := fun γ ↦ by
    simp [gpuSolveWeights, nonrecSolveWeights_def, gpuCouplingBatch_eq_nonrecCoupling,
      pairChildVecs, blockVecView_def]
  rw [← blockVecAssemble_blockVecView T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    (nonrecSolveStep F Y ℓ x)]
  unfold gpuSolveStep; congr 1; funext α
  rcases eq_leftChild_or_rightChild α with hα | hα <;> rw [hα]
  · simp [blockVecView_def, levelSliceBlockRow_def, blockRowView_def, hw,
      nodeVec_nonrecSolveStep_left]
  · simp [blockVecView_def, levelSliceBlockRow_def, blockRowView_def, hw,
      nodeVec_nonrecSolveStep_right]

/-- **Equivalence of Algorithm 4 and Algorithm 2**:
batched GPU solve produces the exact same solution vector `x` as nonrecursive solve. -/
theorem gpuSolve_eq_nonrecSolve {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) :
    gpuSolve F Y b = nonrecSolve F Y b := by
  rw [gpuSolve, nonrecSolve_def]
  suffices ∀ (k : ℕ) (hk : k ≤ L), gpuSolveFrom F Y b k hk = nonrecSolveFrom F Y b k hk from
    this L le_rfl
  intro k; induction k with
  | zero => intro _; rw [gpuSolveFrom, nonrecSolveFrom_zero]
            exact gpuSolveLeaf_eq_nonrecSolveLeaf F b
  | succ k ih =>
      intro _
      rw [gpuSolveFrom, nonrecSolveFrom_succ, ih (by omega), gpuSolveStep_eq_nonrecSolveStep]

/-- Algorithm 3's batched factorizability condition matches `IsFactorizableHODLR`. -/
theorem isFactorizableHODLR_iff_gpu {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    IsFactorizableHODLR F ↔
      (∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α)) ∧
        (∀ (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)),
          IsUnit (gpuCouplingBatch F (gpuFactorize F) ℓ γ)) := by
  simp only [isFactorizableHODLR_def, gpuCouplingBatch_eq_nonrecCoupling,
    gpuFactorize_eq_nonrecFactorize]

/-! ### 4. Identity-diagonal coupling variants -/

/-- Equivalence between the parent coupling system `(e:node)` and the first identity-diagonal
variant in `(e:var)` (`main.tex:1194–1207`, reordered right-hand side). -/
theorem couplingMatrix_mulVec_iff_reordered_rhs {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Semiring R] [StarRing R] (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (Y₂ : Matrix n₂ k₂ R) (z₁ : n₁ → R) (z₂ : n₂ → R) (w₁ : k₁ → R) (w₂ : k₂ → R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₁ w₂ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) ↔
      fromBlocks 1 (V₂ᴴ * Y₂) (V₁ᴴ * Y₁) 1 *ᵥ Sum.elim w₁ w₂ =
        Sum.elim (V₂ᴴ *ᵥ z₂) (V₁ᴴ *ᵥ z₁) := by
  simp only [couplingMatrix_def, fromBlocks_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Sum.elim_eq_iff]
  exact and_comm

/-- Equivalence between the parent coupling system `(e:node)` and the second identity-diagonal
variant in `(e:var)` (`main.tex:1211–1225`, reordered solution `Sum.elim w₂ w₁`). -/
theorem couplingMatrix_mulVec_iff_woodburyCore {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Semiring R] [StarRing R] (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (Y₂ : Matrix n₂ k₂ R) (z₁ : n₁ → R) (z₂ : n₂ → R) (w₁ : k₁ → R) (w₂ : k₂ → R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₁ w₂ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) ↔
      woodburyCore V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₂ w₁ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) := by
  simp only [couplingMatrix_def, woodburyCore_def, fromBlocks_mulVec, one_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_eq_iff]
  rw [add_comm w₂ ((V₁ᴴ * Y₁) *ᵥ w₁), add_comm ((V₂ᴴ * Y₂) *ᵥ w₂) w₁]

/-- Pairwise equivalence between the two identity-diagonal coupling variants in `(e:var)`. -/
theorem reordered_rhs_mulVec_iff_woodburyCore {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Semiring R] [StarRing R] (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (Y₂ : Matrix n₂ k₂ R) (z₁ : n₁ → R) (z₂ : n₂ → R) (w₁ : k₁ → R) (w₂ : k₂ → R) :
    fromBlocks 1 (V₂ᴴ * Y₂) (V₁ᴴ * Y₁) 1 *ᵥ Sum.elim w₁ w₂ = Sum.elim (V₂ᴴ *ᵥ z₂) (V₁ᴴ *ᵥ z₁) ↔
      woodburyCore V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₂ w₁ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) := by
  rw [← couplingMatrix_mulVec_iff_reordered_rhs, couplingMatrix_mulVec_iff_woodburyCore]

/-- **Three-way equivalence of coupling formulations** over
any `Semiring` with `StarRing`: original `(e:node)`, RHS-reordered, and solution-reordered. -/
theorem coupling_variants_tfae {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Semiring R] [StarRing R] (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (Y₂ : Matrix n₂ k₂ R) (z₁ : n₁ → R) (z₂ : n₂ → R) (w₁ : k₁ → R) (w₂ : k₂ → R) :
    List.TFAE
      [couplingMatrix V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₁ w₂ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂),
       fromBlocks 1 (V₂ᴴ * Y₂) (V₁ᴴ * Y₁) 1 *ᵥ Sum.elim w₁ w₂ = Sum.elim (V₂ᴴ *ᵥ z₂) (V₁ᴴ *ᵥ z₁),
       woodburyCore V₁ Y₁ V₂ Y₂ *ᵥ Sum.elim w₂ w₁ = Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂)] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨couplingMatrix_mulVec_iff_reordered_rhs V₁ Y₁ V₂ Y₂ z₁ z₂ w₁ w₂,
    reordered_rhs_mulVec_iff_woodburyCore V₁ Y₁ V₂ Y₂ z₁ z₂ w₁ w₂, List.tfae_singleton _⟩

end Papers.arxiv_2208_06290
