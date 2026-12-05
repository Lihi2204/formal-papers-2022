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

public import PaperLib.NumericalAnalysis.LinearAlgebra.HODLR.Decomposition
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core HODLR Data Structures, Two-Block Matrices, and Concatenated Bases

Core definitions and algebraic interfaces for Chao Chen and Per-Gunnar Martinsson,
*Solving Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations*
(`arXiv:2208.06290v1`), Sections II and III.A–III.B:

1. **Exact HODLR rank & concrete tessellation example (Section II)**:
   `HasExactHODLRRank` capturing exact maximum off-diagonal block rank `r`, alongside the concrete
   3-level (`N = 400`, `L = 2`) cluster tree `fig1ClusterTree` from Figures 1 and 2.
2. **Two-block matrices, coupling matrices, and recursive step (Section III.A)**:
   `twoBlockMatrix`, `couplingMatrix`, `woodburyCore`, `twoBlockCoupleSolve`, and `twoBlockSolve`
   corresponding to Equations `(e:axb_blk)`–`(e:k)`.
3. **Node-aligned right bases and concatenated basis matrices (Section III.B)**:
   `nodeRightBasis`, `concatLeftBases` (`U_big`), `concatRightBases` (`V_big`), column-slice and
   prefix projections `colSlice` and `colPrefix`, and row-block stacking helpers.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06290.HasExactHODLRRank`, `Papers.arxiv_2208_06290.fig1ClusterTree`.
- `Papers.arxiv_2208_06290.twoBlockMatrix`, `Papers.arxiv_2208_06290.couplingMatrix`,
  `Papers.arxiv_2208_06290.woodburyCore`, `Papers.arxiv_2208_06290.twoBlockCoupleSolve`,
  `Papers.arxiv_2208_06290.twoBlockSolve`.
- `Papers.arxiv_2208_06290.nodeRightBasis`, `Papers.arxiv_2208_06290.concatLeftBases`,
  `Papers.arxiv_2208_06290.concatRightBases`, `Papers.arxiv_2208_06290.colSlice`,
  `Papers.arxiv_2208_06290.colPrefix`, `Papers.arxiv_2208_06290.nodeRows`,
  `Papers.arxiv_2208_06290.nodeVec`, `Papers.arxiv_2208_06290.stackRows`.

## Source correspondence

- `main.tex` (`arXiv:2208.06290v1`):
  - Definition 1 (`\label{d:tree}`, lines 250–275) and Figures 1–2 (`\label{f:tree}`, lines
    286–345): `Matrix.ClusterTree`, `fig1ClusterTree`.
  - Definition 2 (lines 357–360): `Matrix.ClusterTree.IsHODLRMatrix`, `HasExactHODLRRank`.
  - Equations `\label{e:axb_blk}`–`\label{e:k}` (lines 397–595): `twoBlockMatrix`,
    `couplingMatrix`, `woodburyCore`, `twoBlockCoupleSolve`, `twoBlockSolve`.
  - Concatenated bases `\label{e:u}` and Figure 3 `\label{f:cat}` (lines 751–869):
    `nodeRightBasis`, `concatLeftBases`, `concatRightBases`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section III.D complexity notes).
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

/-! ### 1. Exact HODLR rank predicate and Figures 1–2 cluster tree -/

section Preliminaries

/-- Exact HODLR rank predicate: `A` is a HODLR matrix of exact rank `r` relative to `T` when the
maximum algebraic rank across all sibling off-diagonal blocks equals `r`. -/
def HasExactHODLRRank {N L : ℕ} (T : ClusterTree N L) {K : Type*} [Field K]
    (A : Matrix (Fin N) (Fin N) K) (r : ℕ) : Prop :=
  T.maxOffDiagRank A = r

theorem hasExactHODLRRank_def {N L : ℕ} (T : ClusterTree N L) {K : Type*} [Field K]
    (A : Matrix (Fin N) (Fin N) K) (r : ℕ) :
    HasExactHODLRRank T A r ↔ T.maxOffDiagRank A = r := by rfl

/-- `HasExactHODLRRank T A r` holds iff `T.IsHODLRMatrix A r` holds and no strictly smaller bound
`r' < r` bounds all sibling off-diagonal ranks. -/
theorem hasExactHODLRRank_iff {N L : ℕ} (T : ClusterTree N L) {K : Type*} [Field K]
    (A : Matrix (Fin N) (Fin N) K) (r : ℕ) :
    HasExactHODLRRank T A r ↔
      T.IsHODLRMatrix A r ∧ ∀ r' < r, ¬ T.IsHODLRMatrix A r' := by
  rw [hasExactHODLRRank_def, T.isHODLRMatrix_iff_maxOffDiagRank_le]
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨le_rfl, fun r' hr' hle ↦ ?_⟩
    rw [T.isHODLRMatrix_iff_maxOffDiagRank_le] at hle
    exact Nat.not_le_of_gt hr' hle
  · rintro ⟨hle, hmin⟩
    by_contra hne
    exact hmin (T.maxOffDiagRank A) (lt_of_le_of_ne hle hne)
      ((T.isHODLRMatrix_iff_maxOffDiagRank_le A _).mpr le_rfl)

/-- Concrete 3-level (`L = 2`, `N = 400`, leaf size `100`) binary cluster tree depicted in
Figures 1 and 2 of the source paper (`100 * 2 ^ 2 = 400`). -/
def fig1ClusterTree : ClusterTree (100 * 2 ^ 2) 2 :=
  uniformClusterTree 100 2 (by decide)

theorem fig1ClusterTree_def :
    fig1ClusterTree = uniformClusterTree 100 2 (by decide) := by rfl

@[simp, grind =]
theorem mem_fig1ClusterTree_nodes_iff (ℓ : Fin 3) (j : Fin (2 ^ ℓ.val))
    (i : Fin (100 * 2 ^ 2)) :
    i ∈ fig1ClusterTree.nodes ℓ j ↔
      j.val * (100 * 2 ^ (2 - ℓ.val)) ≤ i.val ∧
        i.val < (j.val + 1) * (100 * 2 ^ (2 - ℓ.val)) := by
  rw [fig1ClusterTree_def, uniformClusterTree_nodes, mem_uniformClusterNodes_iff]

end Preliminaries

/-! ### 2. Two-block matrices, coupling matrices, and recursive step -/

section TwoBlockDefs

/-- A `2 × 2` block matrix with diagonal blocks `A₁`, `A₂` and factorized off-diagonal blocks
`U₁ * V₂ᴴ` and `U₂ * V₁ᴴ`. -/
def twoBlockMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂] [Semiring R] [Star R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
  fromBlocks A₁ (U₁ * V₂ᴴ) (U₂ * V₁ᴴ) A₂

theorem twoBlockMatrix_def {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂]
    [Semiring R] [Star R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ = fromBlocks A₁ (U₁ * V₂ᴴ) (U₂ * V₁ᴴ) A₂ := by rfl

@[simp, grind =]
theorem toBlocks₁₁_twoBlockMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂]
    [Semiring R] [Star R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁).toBlocks₁₁ = A₁ := by rfl

@[simp, grind =]
theorem toBlocks₁₂_twoBlockMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂]
    [Semiring R] [Star R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁).toBlocks₁₂ = U₁ * V₂ᴴ := by rfl

@[simp, grind =]
theorem toBlocks₂₁_twoBlockMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂]
    [Semiring R] [Star R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁).toBlocks₂₁ = U₂ * V₁ᴴ := by rfl

@[simp, grind =]
theorem toBlocks₂₂_twoBlockMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype k₁] [Fintype k₂]
    [Semiring R] [Star R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁).toBlocks₂₂ = A₂ := by rfl

/-- Small coupling matrix `K_γ = fromBlocks (V₁ᴴ * Y₁) 1 1 (V₂ᴴ * Y₂)` at a parent node. -/
def couplingMatrix {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) : Matrix (k₂ ⊕ k₁) (k₁ ⊕ k₂) R :=
  fromBlocks (V₁ᴴ * Y₁) 1 1 (V₂ᴴ * Y₂)

theorem couplingMatrix_def {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ = fromBlocks (V₁ᴴ * Y₁) 1 1 (V₂ᴴ * Y₂) := by rfl

/-- Column-swapped Woodbury core matrix `fromBlocks 1 (V₁ᴴ * Y₁) (V₂ᴴ * Y₂) 1`. -/
def woodburyCore {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) : Matrix (k₂ ⊕ k₁) (k₂ ⊕ k₁) R :=
  fromBlocks 1 (V₁ᴴ * Y₁) (V₂ᴴ * Y₂) 1

theorem woodburyCore_def {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    woodburyCore V₁ Y₁ V₂ Y₂ = fromBlocks 1 (V₁ᴴ * Y₁) (V₂ᴴ * Y₂) 1 := by rfl

/-- Solve the parent-node coupling system `couplingMatrix V₁ Y₁ V₂ Y₂ *ᵥ w = [V₁ᴴ z₁; V₂ᴴ z₂]`. -/
noncomputable def twoBlockCoupleSolve {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R)
    (z₁ : n₁ → R) (z₂ : n₂ → R) : k₁ ⊕ k₂ → R :=
  fun i ↦
    ((woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ *ᵥ Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂))
      ((Equiv.sumComm k₁ k₂) i)

theorem twoBlockCoupleSolve_def {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R)
    (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R)
    (z₁ : n₁ → R) (z₂ : n₂ → R) :
    twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ =
      fun i ↦ ((woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ *ᵥ Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂))
        ((Equiv.sumComm k₁ k₂) i) := by rfl

/-- Two-block recursive HODLR solver returning `Sum.elim (z₁ - Y₁ *ᵥ w₁) (z₂ - Y₂ *ᵥ w₂)`. -/
noncomputable def twoBlockSolve {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq k₁] [DecidableEq k₂]
    [CommRing R] [StarRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R)
    (b₁ : n₁ → R) (b₂ : n₂ → R) : n₁ ⊕ n₂ → R :=
  let z₁ := A₁⁻¹ *ᵥ b₁
  let z₂ := A₂⁻¹ *ᵥ b₂
  let Y₁ := A₁⁻¹ * U₁
  let Y₂ := A₂⁻¹ * U₂
  let w := twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂
  Sum.elim (z₁ - Y₁ *ᵥ (w ∘ Sum.inl)) (z₂ - Y₂ *ᵥ (w ∘ Sum.inr))

theorem twoBlockSolve_def {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq k₁] [DecidableEq k₂]
    [CommRing R] [StarRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R)
    (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R)
    (b₁ : n₁ → R) (b₂ : n₂ → R) :
    twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
      let z₁ := A₁⁻¹ *ᵥ b₁
      let z₂ := A₂⁻¹ *ᵥ b₂
      let Y₁ := A₁⁻¹ * U₁
      let Y₂ := A₂⁻¹ * U₂
      let w := twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂
      Sum.elim (z₁ - Y₁ *ᵥ (w ∘ Sum.inl)) (z₂ - Y₂ *ᵥ (w ∘ Sum.inr)) := by rfl

end TwoBlockDefs

/-! ### 3. Node-aligned right bases, concatenated bases (`U_big`, `V_big`), and slices -/

section ConcatenatedBases

/-- Node-aligned right low-rank basis `V_β` on `T.nodes (ℓ + 1) β` extracted from a uniform-rank
`F : HODLRFactors T (fun _ _ ↦ r) R` via `siblingNode_siblingNode`. -/
def nodeRightBasis {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (β : Fin (2 ^ (ℓ.val + 1))) :
    Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β) (Fin r) R :=
  (F.rightBasis ℓ (siblingNode β)).submatrix
    (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k))
      (siblingNode_siblingNode β).symm)) id

theorem nodeRightBasis_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (β : Fin (2 ^ (ℓ.val + 1))) :
    nodeRightBasis F ℓ β =
      (F.rightBasis ℓ (siblingNode β)).submatrix
        (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k))
          (siblingNode_siblingNode β).symm)) id := by rfl

private lemma rightBasis_cast {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    {a b : Fin (2 ^ (ℓ.val + 1))} (hab : a = b) (hsib : siblingNode b = siblingNode a)
    (x : T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (siblingNode b)) (k : Fin r) :
    F.rightBasis ℓ a
      (Equiv.cast (congrArg (fun t ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ t)) hsib) x)
      k = F.rightBasis ℓ b x k := by
  subst hab; rfl

@[simp, grind =]
theorem nodeRightBasis_ofUniform {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (D : (α : Fin (2 ^ L)) →
      Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R)
    (U V : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) R)
    (ℓ : Fin L) (β : Fin (2 ^ (ℓ.val + 1))) :
    nodeRightBasis (HODLRFactors.ofUniform D U V) ℓ β = V ℓ β := by
  have hcast : ∀ {a b : Fin (2 ^ (ℓ.val + 1))} (hab : a = b)
      (x : T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ a) (k : Fin r),
      V ℓ b (Equiv.cast (congrArg (fun t ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ t)) hab)
        x) k = V ℓ a x k := by
    intro a b hab x k; cases hab; rfl
  ext x k
  rw [nodeRightBasis_def, submatrix_apply, id_eq, HODLRFactors.ofUniform_rightBasis]
  exact hcast (siblingNode_siblingNode β).symm x k

/-- Every sibling off-diagonal block `A(I_α, I_β)` (`siblingNode α = β`) of `F.toMatrix` equals
`F.leftBasis ℓ α * (nodeRightBasis F ℓ β)ᴴ` directly without index casts. -/
theorem offDiagBlock_toMatrix_eq_mul_nodeRightBasis {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [Semiring R] [Star R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (ℓ : Fin L) {α β : Fin (2 ^ (ℓ.val + 1))} (hβ : siblingNode α = β) :
    T.offDiagBlock F.toMatrix ℓ.isLt α β =
      F.leftBasis ℓ α * (nodeRightBasis F ℓ β)ᴴ := by
  subst hβ
  rw [F.offDiagBlock_toMatrix ℓ α]
  congr 1
  ext k x
  simp only [conjTranspose_apply, nodeRightBasis_def, submatrix_apply, id_eq]
  rw [rightBasis_cast F ℓ (siblingNode_siblingNode α)
    (siblingNode_siblingNode (siblingNode α)).symm x k]

/-- Concatenated left basis matrix `U_big : Matrix (Fin N) (Fin (L * r)) R` placing level `(ℓ + 1)`
left bases `F.leftBasis ℓ α` into column block `ℓ` (`finProdFinEquiv (ℓ, k)`). -/
noncomputable def concatLeftBases {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) : Matrix (Fin N) (Fin (L * r)) R :=
  fun i c ↦
    let p := finProdFinEquiv.symm c
    F.leftBasis p.1 (T.nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i)
      ⟨i, T.mem_nodes_nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i⟩ p.2

theorem concatLeftBases_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) :
    concatLeftBases F = fun i c ↦
      let p := finProdFinEquiv.symm c
      F.leftBasis p.1 (T.nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i)
        ⟨i, T.mem_nodes_nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i⟩ p.2 := by rfl

/-- Concatenated right basis matrix `V_big : Matrix (Fin N) (Fin (L * r)) R` placing level
`(ℓ + 1)` right bases `nodeRightBasis F ℓ α` into column block `ℓ` (`finProdFinEquiv (ℓ, k)`). -/
noncomputable def concatRightBases {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) : Matrix (Fin N) (Fin (L * r)) R :=
  fun i c ↦
    let p := finProdFinEquiv.symm c
    nodeRightBasis F p.1 (T.nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i)
      ⟨i, T.mem_nodes_nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i⟩ p.2

theorem concatRightBases_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) :
    concatRightBases F = fun i c ↦
      let p := finProdFinEquiv.symm c
      nodeRightBasis F p.1 (T.nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i)
        ⟨i, T.mem_nodes_nodeAt ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ i⟩ p.2 := by rfl

/-- Extract column block `m : Fin L` (`r * m .. r * (m + 1) - 1`) of an `N × (L * r)` matrix. -/
def colSlice {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R) (m : Fin L) :
    Matrix (Fin N) (Fin r) R :=
  fun i k ↦ M i (finProdFinEquiv (m, k))

theorem colSlice_def {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R) (m : Fin L) :
    colSlice M m = fun i k ↦ M i (finProdFinEquiv (m, k)) := by rfl

@[simp, grind =]
theorem colSlice_apply {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R)
    (m : Fin L) (i : Fin N) (k : Fin r) :
    colSlice M m i k = M i (finProdFinEquiv (m, k)) := by rfl

/-- Extract the prefix `0 .. r * ℓ - 1` (`1 : rℓ`) of an `N × (L * r)` matrix for `ℓ ≤ L`. -/
def colPrefix {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R)
    (ℓ : ℕ) (hℓ : ℓ ≤ L) : Matrix (Fin N) (Fin (ℓ * r)) R :=
  fun i c ↦ M i (Fin.castLE (Nat.mul_le_mul_right r hℓ) c)

theorem colPrefix_def {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R)
    (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    colPrefix M ℓ hℓ = fun i c ↦ M i (Fin.castLE (Nat.mul_le_mul_right r hℓ) c) := by rfl

@[simp, grind =]
theorem colPrefix_apply {N L r : ℕ} {R : Type*} (M : Matrix (Fin N) (Fin (L * r)) R)
    (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : Fin N) (c : Fin (ℓ * r)) :
    colPrefix M ℓ hℓ i c = M i (Fin.castLE (Nat.mul_le_mul_right r hℓ) c) := by rfl

/-- Relating `colPrefix M ℓ` at `finProdFinEquiv (m, k)` (`m : Fin ℓ`) to `colSlice M`. -/
theorem colPrefix_finProdFinEquiv {N L r : ℕ} {R : Type*}
    (M : Matrix (Fin N) (Fin (L * r)) R) {ℓ : ℕ} (hℓ : ℓ ≤ L) (m : Fin ℓ) (k : Fin r)
    (i : Fin N) :
    colPrefix M ℓ hℓ i (finProdFinEquiv (m, k)) =
      colSlice M ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ i k := by
  rw [colPrefix_apply, colSlice_apply]
  congr 1

/-- Node row-block extraction `M(I_{ℓ, γ}, :)` for any `M : Matrix (Fin N) C R`. -/
def nodeRows {N L : ℕ} (T : ClusterTree N L) {C R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (M : Matrix (Fin N) C R) :
    Matrix (T.nodes ℓ γ) C R :=
  M.submatrix Subtype.val id

theorem nodeRows_def {N L : ℕ} (T : ClusterTree N L) {C R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (M : Matrix (Fin N) C R) :
    nodeRows T ℓ γ M = M.submatrix Subtype.val id := by rfl

@[simp, grind =]
theorem nodeRows_apply {N L : ℕ} (T : ClusterTree N L) {C R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (M : Matrix (Fin N) C R)
    (x : T.nodes ℓ γ) (c : C) :
    nodeRows T ℓ γ M x c = M x.val c := by rfl

/-- Node subvector extraction `v(I_{ℓ, γ})` for any `v : Fin N → R`. -/
def nodeVec {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (v : Fin N → R) : T.nodes ℓ γ → R :=
  fun x ↦ v x.val

theorem nodeVec_def {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (v : Fin N → R) :
    nodeVec T ℓ γ v = fun x ↦ v x.val := by rfl

@[simp, grind =]
theorem nodeVec_apply {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (v : Fin N → R) (x : T.nodes ℓ γ) :
    nodeVec T ℓ γ v x = v x.val := by rfl

@[simp, grind =]
theorem nodeRows_colSlice_concatLeftBases {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice (concatLeftBases F) ℓ) =
      F.leftBasis ℓ α := by
  ext x k
  rw [nodeRows_apply, colSlice_apply, concatLeftBases_def]
  dsimp only
  rw [Equiv.symm_apply_apply]
  have hα : T.nodeAt ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ x.val = α :=
    (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ (ℓ.val + 1)))
      (hmem : x.val ∈ T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β),
      β = α → F.leftBasis ℓ β ⟨x.val, hmem⟩ k = F.leftBasis ℓ α x k := by
    intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt _ x.val) hα

@[simp, grind =]
theorem nodeRows_colSlice_concatRightBases {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice (concatRightBases F) ℓ) =
      nodeRightBasis F ℓ α := by
  ext x k
  rw [nodeRows_apply, colSlice_apply, concatRightBases_def]
  dsimp only
  rw [Equiv.symm_apply_apply]
  have hα : T.nodeAt ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ x.val = α :=
    (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ (ℓ.val + 1)))
      (hmem : x.val ∈ T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β),
      β = α → nodeRightBasis F ℓ β ⟨x.val, hmem⟩ k = nodeRightBasis F ℓ α x k := by
    intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt _ x.val) hα

/-- Stack two matrices `M₁ : Matrix n₁ C R` and `M₂ : Matrix n₂ C R` vertically along `n₁ ⊕ n₂`. -/
def stackRows {n₁ n₂ C R : Type*} (M₁ : Matrix n₁ C R) (M₂ : Matrix n₂ C R) :
    Matrix (n₁ ⊕ n₂) C R :=
  Matrix.of (Sum.elim M₁ M₂)

theorem stackRows_def {n₁ n₂ C R : Type*} (M₁ : Matrix n₁ C R) (M₂ : Matrix n₂ C R) :
    stackRows M₁ M₂ = Matrix.of (Sum.elim M₁ M₂) := by rfl

@[simp, grind =]
theorem stackRows_inl {n₁ n₂ C R : Type*} (M₁ : Matrix n₁ C R) (M₂ : Matrix n₂ C R)
    (i : n₁) (c : C) :
    stackRows M₁ M₂ (Sum.inl i) c = M₁ i c := by rfl

@[simp, grind =]
theorem stackRows_inr {n₁ n₂ C R : Type*} (M₁ : Matrix n₁ C R) (M₂ : Matrix n₂ C R)
    (j : n₂) (c : C) :
    stackRows M₁ M₂ (Sum.inr j) c = M₂ j c := by rfl

end ConcatenatedBases

end Papers.arxiv_2208_06290
