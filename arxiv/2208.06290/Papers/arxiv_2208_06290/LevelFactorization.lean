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

public import Papers.arxiv_2208_06290.RecursiveSolver
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Multilevel Matrix Factorization, Determinant Formula, and Extended Sparse System

Formalization of Section III.E (*Two perspectives and connections*) of Chao
Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with Hierarchically Off-Diagonal
Low-Rank Approximations* (`arXiv:2208.06290v1`), under standard Lean axioms.

## Main declarations
- Multilevel factors (`Example 2`, lines 1329–1381): `leafLevelFactor`, `nodeLevelMatrix`,
  `internalNodeFactor`, `internalLevelFactor`, `IsSolvedOffDiagBases`, `prefixLevelProd`,
  `nodeLevelMatrix_eq_succ_mul_internalLevelFactor`, `hodlrFactoredMatrix`,
  `toMatrix_eq_hodlrFactoredMatrix_of_solved`, `example2_three_level_factorization`.
- Inverse & determinants (lines 1382–1394): `det_leafLevelFactor`, `isUnit_leafLevelFactor_iff`,
  `leafLevelFactor_inv_mulVec`, `det_internalLevelFactor`, `isUnit_internalLevelFactor_iff`,
  `internalLevelFactor_inv_mulVec`, `nonrecSolve_eq_inv_hodlrFactoredMatrix_mulVec`,
  `nonrecSolve_nonrecFactorize_eq_inv_hodlrFactoredMatrix_mulVec`, `det_toMatrix_eq_prod_of_solved`,
  `example2_nonrecSolve_eq_inv_factors_mulVec`, `example2_det_eq_prod`.
- Extended sparse system (`Example 3`, lines 1447–1523): `extendedSparseSwapNegOne`,
  `extendedSparseMatrix`, `extendedSparseMatrix_mulVec_iff`, `extendedSparseMatrix_schurComplement`,
  `extendedSparseMatrix_blockLU`, `extendedSparseMatrix_reduced_system_iff`,
  `extendedSparseMatrix_gaussian_elimination_iff`.

## Source correspondence & errata
- `main.tex` (`arXiv:2208.06290v1`), Section III.E (lines 1323–1528).
- Errata: None in this module (see `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2208_06290
open Matrix

/-! ### 1. Multilevel HODLR matrix factors and telescoping factorization -/

/-- Leaf-level block-diagonal matrix factor $A^{(L+1)}$ built from `F.leafDiag`. -/
noncomputable def leafLevelFactor {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [Zero R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) : Matrix (Fin N) (Fin N) R :=
  (Matrix.blockDiagonal' F.leafDiag).submatrix
    (T.levelEquiv ⟨L, Nat.lt_succ_self L⟩).symm (T.levelEquiv ⟨L, Nat.lt_succ_self L⟩).symm
theorem leafLevelFactor_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [Zero R]
    (F : HODLRFactors T (fun _ _ ↦ r) R) : leafLevelFactor F =
      (Matrix.blockDiagonal' F.leafDiag).submatrix (T.levelEquiv ⟨L, Nat.lt_succ_self L⟩).symm
        (T.levelEquiv ⟨L, Nat.lt_succ_self L⟩).symm := by rfl

section MultilevelSemiring
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [Semiring R] [Star R]

/-- Block-diagonal matrix at level `ℓ : Fin (L + 1)` placing `T.nodeSubmatrix F.toMatrix ℓ γ` on
each cluster `T.nodes ℓ γ`. -/
noncomputable def nodeLevelMatrix (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin (L + 1)) :
    Matrix (Fin N) (Fin N) R :=
  (Matrix.blockDiagonal' (fun γ : Fin (2 ^ ℓ.val) ↦ T.nodeSubmatrix F.toMatrix ℓ γ)).submatrix
    (T.levelEquiv ℓ).symm (T.levelEquiv ℓ).symm
theorem nodeLevelMatrix_def (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin (L + 1)) :
    nodeLevelMatrix F ℓ =
      (Matrix.blockDiagonal' (fun γ : Fin (2 ^ ℓ.val) ↦ T.nodeSubmatrix F.toMatrix ℓ γ)).submatrix
        (T.levelEquiv ℓ).symm (T.levelEquiv ℓ).symm := by rfl
@[simp, grind =] theorem nodeLevelMatrix_submatrix_levelEquiv (F : HODLRFactors T (fun _ _ ↦ r) R)
    (ℓ : Fin (L + 1)) : (nodeLevelMatrix F ℓ).submatrix (T.levelEquiv ℓ) (T.levelEquiv ℓ) =
      Matrix.blockDiagonal' (fun γ : Fin (2 ^ ℓ.val) ↦ T.nodeSubmatrix F.toMatrix ℓ γ) := by
  rw [nodeLevelMatrix_def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- Entrywise characterization of `nodeLevelMatrix F ℓ`. -/
theorem nodeLevelMatrix_apply (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin (L + 1)) (i j : Fin N) :
    nodeLevelMatrix F ℓ i j = if T.nodeAt ℓ i = T.nodeAt ℓ j then F.toMatrix i j else 0 := by
  have hsymm : ∀ k : Fin N, (T.levelEquiv ℓ).symm k =
      ⟨T.nodeAt ℓ k, ⟨k, T.mem_nodes_nodeAt ℓ k⟩⟩ := fun k ↦
    (T.levelEquiv ℓ).injective (by rw [Equiv.apply_symm_apply, T.levelEquiv_apply])
  rw [nodeLevelMatrix_def, submatrix_apply, hsymm i, hsymm j]
  have hgen : ∀ (α β : Fin (2 ^ ℓ.val)) (hi : i ∈ T.nodes ℓ α) (hj : j ∈ T.nodes ℓ β),
      Matrix.blockDiagonal' (fun γ : Fin (2 ^ ℓ.val) ↦ T.nodeSubmatrix F.toMatrix ℓ γ)
        ⟨α, ⟨i, hi⟩⟩ ⟨β, ⟨j, hj⟩⟩ = if α = β then F.toMatrix i j else 0 := by
    intro α β hi hj; by_cases hab : α = β
    · subst hab; simp [Matrix.blockDiagonal'_apply_eq]
    · simp [hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  exact hgen _ _ (T.mem_nodes_nodeAt ℓ i) (T.mem_nodes_nodeAt ℓ j)
/-- At root level `0`, `nodeLevelMatrix F 0` equals `F.toMatrix`. -/
@[simp, grind =] theorem nodeLevelMatrix_zero (F : HODLRFactors T (fun _ _ ↦ r) R) :
    nodeLevelMatrix F 0 = F.toMatrix := by
  ext i j; rw [nodeLevelMatrix_apply]; split_ifs with h0
  · rfl
  · exfalso; apply h0; ext; have hi := (T.nodeAt 0 i).isLt; have hj := (T.nodeAt 0 j).isLt
    simp only [Fin.val_zero, pow_zero] at hi hj; omega
/-- At leaf level `L`, `nodeLevelMatrix` coincides with `leafLevelFactor F` ($A^{(L+1)}$). -/
@[simp, grind =] theorem nodeLevelMatrix_last (F : HODLRFactors T (fun _ _ ↦ r) R) :
    nodeLevelMatrix F ⟨L, Nat.lt_succ_self L⟩ = leafLevelFactor F := by
  rw [nodeLevelMatrix_def, leafLevelFactor_def]
  congr 2; ext α x y; rw [← T.leafBlock_def, F.leafBlock_toMatrix]

/-- Single-node `2 × 2` block factor on `T.nodes ℓ γ` with off-diagonals `Y_α V_βᴴ`, `Y_β V_αᴴ`. -/
noncomputable def internalNodeFactor (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    Matrix (T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ)
      (T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ) R :=
  (fromBlocks 1 (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *
      (nodeRightBasis F ℓ (rightChild γ))ᴴ)
    (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *
      (nodeRightBasis F ℓ (leftChild γ))ᴴ) 1).submatrix
    (T.childrenEquiv ℓ.isLt γ).symm (T.childrenEquiv ℓ.isLt γ).symm
theorem internalNodeFactor_def (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    internalNodeFactor F Y ℓ γ = (fromBlocks 1
      (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *
        (nodeRightBasis F ℓ (rightChild γ))ᴴ)
      (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *
        (nodeRightBasis F ℓ (leftChild γ))ᴴ) 1).submatrix
      (T.childrenEquiv ℓ.isLt γ).symm (T.childrenEquiv ℓ.isLt γ).symm := by rfl

/-- Global level factor $A^{(\ell+1)}$ assembling `internalNodeFactor F Y ℓ` across level `ℓ`. -/
noncomputable def internalLevelFactor (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) : Matrix (Fin N) (Fin N) R :=
  (Matrix.blockDiagonal' (internalNodeFactor F Y ℓ)).submatrix
    (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩).symm
    (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩).symm
theorem internalLevelFactor_def (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    internalLevelFactor F Y ℓ = (Matrix.blockDiagonal' (internalNodeFactor F Y ℓ)).submatrix
      (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩).symm
      (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩).symm := by rfl
@[simp, grind =] theorem internalLevelFactor_submatrix_levelEquiv
    (F : HODLRFactors T (fun _ _ ↦ r) R) (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    (internalLevelFactor F Y ℓ).submatrix (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)
      (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) =
      Matrix.blockDiagonal' (internalNodeFactor F Y ℓ) := by
  rw [internalLevelFactor_def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- Predicate stating `A_α * Y_α = U_α` on every level-`(ℓ + 1)` cluster `α`. -/
def IsSolvedOffDiagBases (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : Prop :=
  ∀ (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))),
    T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α *
      nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice Y ℓ) = F.leftBasis ℓ α
theorem isSolvedOffDiagBases_def (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : IsSolvedOffDiagBases F Y ↔
      ∀ (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))),
        T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α *
          nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice Y ℓ) = F.leftBasis ℓ α := by
  rfl
private lemma nodeLevelMatrix_succ_submatrix_levelEquiv (F : HODLRFactors T (fun _ _ ↦ r) R)
    (ℓ : Fin L) : (nodeLevelMatrix F ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩).submatrix
        (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)
        (T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩) =
      Matrix.blockDiagonal' (fun γ : Fin (2 ^ ℓ.val) ↦
        (fromBlocks (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))
          0 0 (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
            (rightChild γ))).submatrix
          (T.childrenEquiv ℓ.isLt γ).symm (T.childrenEquiv ℓ.isLt γ).symm) := by
  ext ⟨γ₁, x⟩ ⟨γ₂, y⟩
  rw [submatrix_apply, T.levelEquiv_apply, T.levelEquiv_apply, nodeLevelMatrix_apply]
  by_cases hγ : γ₁ = γ₂
  · subst hγ; rw [Matrix.blockDiagonal'_apply_eq, submatrix_apply]
    obtain ⟨u, rfl⟩ := (T.childrenEquiv ℓ.isLt γ₁).surjective x
    obtain ⟨v, rfl⟩ := (T.childrenEquiv ℓ.isLt γ₁).surjective y
    simp only [Equiv.symm_apply_apply]; rcases u with u | u <;> rcases v with v | v <;>
      simp [T.childrenEquiv_inl_val, T.childrenEquiv_inr_val,
        (T.nodeAt_eq_iff (ℓ := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩)).mpr u.property,
        (T.nodeAt_eq_iff (ℓ := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩)).mpr v.property,
        leftChild_ne_rightChild, (leftChild_ne_rightChild γ₁).symm]
  · have hne : T.nodeAt ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ x.val ≠
        T.nodeAt ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ y.val := fun hnode ↦ hγ <| by
      have hpar := congrArg parentNode hnode
      rwa [T.parentNode_nodeAt ℓ.isLt, T.parentNode_nodeAt ℓ.isLt,
        (T.nodeAt_eq_iff (ℓ := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)).mpr x.property,
        (T.nodeAt_eq_iff (ℓ := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)).mpr y.property] at hpar
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hγ, hne]

/-- **Single-level telescoping factorization**: under `IsSolvedOffDiagBases F Y`,
`nodeLevelMatrix F ℓ = nodeLevelMatrix F (ℓ + 1) * internalLevelFactor F Y ℓ`. -/
theorem nodeLevelMatrix_eq_succ_mul_internalLevelFactor {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} (hY : IsSolvedOffDiagBases F Y) (ℓ : Fin L) :
    nodeLevelMatrix F ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ =
      nodeLevelMatrix F ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ * internalLevelFactor F Y ℓ := by
  set e := T.levelEquiv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  suffices hsub : (nodeLevelMatrix F ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩).submatrix e e =
      (nodeLevelMatrix F ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ *
        internalLevelFactor F Y ℓ).submatrix e e by
    ext i j; simpa [e] using congrFun (congrFun hsub (e.symm i)) (e.symm j)
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, nodeLevelMatrix_submatrix_levelEquiv,
    internalLevelFactor_submatrix_levelEquiv, nodeLevelMatrix_succ_submatrix_levelEquiv,
    ← Matrix.blockDiagonal'_mul]
  congr 1; ext γ x y; set c := T.childrenEquiv ℓ.isLt γ
  rw [internalNodeFactor_def, Matrix.submatrix_mul_equiv _ _ _ c.symm _, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc,
    hY ℓ (leftChild γ), hY ℓ (rightChild γ)]
  rw [← twoBlockMatrix_def, ← nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix F ℓ γ,
    submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- Prefix product `A^{(s)} ⋯ A^{(1)}` of the top `s` internal level factors (`0 ≤ s ≤ L`). -/
noncomputable def prefixLevelProd (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : (s : ℕ) → s ≤ L → Matrix (Fin N) (Fin N) R
  | 0, _ => 1
  | s + 1, hs => internalLevelFactor F Y ⟨s, hs⟩ * prefixLevelProd F Y s (Nat.le_of_succ_le hs)
@[simp, grind =] theorem prefixLevelProd_zero (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (h0 : 0 ≤ L) : prefixLevelProd F Y 0 h0 = 1 := by rfl
@[simp, grind =] theorem prefixLevelProd_succ (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (s : ℕ) (hs : s + 1 ≤ L) : prefixLevelProd F Y (s + 1) hs =
      internalLevelFactor F Y ⟨s, hs⟩ * prefixLevelProd F Y s (Nat.le_of_succ_le hs) := by rfl
/-- Complete `(L + 1)`-factor HODLR matrix product $A^{(L+1)} A^{(L)} \cdots A^{(1)}$. -/
noncomputable def hodlrFactoredMatrix (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : Matrix (Fin N) (Fin N) R :=
  leafLevelFactor F * prefixLevelProd F Y L le_rfl
theorem hodlrFactoredMatrix_def (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) :
    hodlrFactoredMatrix F Y = leafLevelFactor F * prefixLevelProd F Y L le_rfl := by rfl
/-- Partial telescoping identity `F.toMatrix = nodeLevelMatrix F s * prefixLevelProd F Y s`. -/
theorem toMatrix_eq_nodeLevelMatrix_mul_prefixLevelProd {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} (hY : IsSolvedOffDiagBases F Y) :
    ∀ (s : ℕ) (hs : s ≤ L),
      F.toMatrix = nodeLevelMatrix F ⟨s, Nat.lt_succ_of_le hs⟩ * prefixLevelProd F Y s hs
  | 0, _ => by rw [prefixLevelProd_zero, Matrix.mul_one]; exact (nodeLevelMatrix_zero F).symm
  | s + 1, hs => by
      rw [toMatrix_eq_nodeLevelMatrix_mul_prefixLevelProd hY s (Nat.le_of_succ_le hs),
        nodeLevelMatrix_eq_succ_mul_internalLevelFactor hY ⟨s, hs⟩, Matrix.mul_assoc,
        ← prefixLevelProd_succ]
/-- **Multilevel HODLR matrix factorization (`Example 2` / `Theorem`, lines 1329–1386)**:
under `IsSolvedOffDiagBases F Y`, `F.toMatrix` equals `hodlrFactoredMatrix F Y`. -/
theorem toMatrix_eq_hodlrFactoredMatrix_of_solved {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} (hY : IsSolvedOffDiagBases F Y) :
    F.toMatrix = hodlrFactoredMatrix F Y := by
  rw [toMatrix_eq_nodeLevelMatrix_mul_prefixLevelProd hY L le_rfl, nodeLevelMatrix_last,
    hodlrFactoredMatrix_def]
end MultilevelSemiring

/-- **Example 2 (`main.tex`, lines 1329–1381)**: three-level (`L = 2`) HODLR factorization
$A = A^{(3)} A^{(2)} A^{(1)}$. -/
theorem example2_three_level_factorization {N r : ℕ} {T : ClusterTree N 2} {R : Type*}
    [Semiring R] [Star R] {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (2 * r)) R} (hY : IsSolvedOffDiagBases F Y) :
    F.toMatrix = leafLevelFactor F * internalLevelFactor F Y 1 * internalLevelFactor F Y 0 := by
  rw [toMatrix_eq_hodlrFactoredMatrix_of_solved hY, hodlrFactoredMatrix_def, prefixLevelProd_succ,
    prefixLevelProd_succ, prefixLevelProd_zero, Matrix.mul_one, ← Matrix.mul_assoc]; rfl

/-! ### 2. Inverse application equivalence and determinant evaluation -/
private lemma blockDiagonal'_mulVec_apply {ι R : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ γ, Fintype (m γ)] [Semiring R]
    (D : (γ : ι) → Matrix (m γ) (m γ) R) (g : (Σ γ, m γ) → R) (γ : ι) (x : m γ) :
    (Matrix.blockDiagonal' D *ᵥ g) ⟨γ, x⟩ = (D γ *ᵥ fun y ↦ g ⟨γ, y⟩) x := by
  simp only [mulVec, dotProduct]; rw [Fintype.sum_sigma, Finset.sum_eq_single γ]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · exact fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne.symm, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ γ) hmem
private lemma nodeVec_blockDiagonal'_submatrix_levelEquiv_mulVec {N L : ℕ} (T : ClusterTree N L)
    {R : Type*} [Semiring R] (ℓ : Fin (L + 1))
    (D : (γ : Fin (2 ^ ℓ.val)) → Matrix (T.nodes ℓ γ) (T.nodes ℓ γ) R)
    (u : Fin N → R) (γ : Fin (2 ^ ℓ.val)) :
    nodeVec T ℓ γ ((Matrix.blockDiagonal' D).submatrix
      (T.levelEquiv ℓ).symm (T.levelEquiv ℓ).symm *ᵥ u) = D γ *ᵥ nodeVec T ℓ γ u := by
  ext x; rw [nodeVec_apply]
  have hsum : ((Matrix.blockDiagonal' D).submatrix
        (T.levelEquiv ℓ).symm (T.levelEquiv ℓ).symm *ᵥ u) x.val =
      (Matrix.blockDiagonal' D *ᵥ (u ∘ T.levelEquiv ℓ)) ((T.levelEquiv ℓ).symm x.val) := by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact (Equiv.sum_comp (T.levelEquiv ℓ) fun j ↦ Matrix.blockDiagonal' D
      ((T.levelEquiv ℓ).symm x.val) ((T.levelEquiv ℓ).symm j) * u j).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [Equiv.symm_apply_apply])
  have hx : (T.levelEquiv ℓ).symm x.val = ⟨γ, x⟩ :=
    (T.levelEquiv ℓ).injective (by rw [Equiv.apply_symm_apply, T.levelEquiv_apply])
  rw [hsum, hx, blockDiagonal'_mulVec_apply]; congr 1; ext y; simp [nodeVec_apply]
private lemma eq_of_forall_nodeVec_eq {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin (L + 1)) {u v : Fin N → R}
    (h : ∀ γ : Fin (2 ^ ℓ.val), nodeVec T ℓ γ u = nodeVec T ℓ γ v) : u = v := by
  ext i; simpa [nodeVec_apply] using congrFun (h (T.nodeAt ℓ i)) ⟨i, T.mem_nodes_nodeAt ℓ i⟩

section LeafCommRing
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R]
/-- Determinant of `leafLevelFactor F` ($A^{(L+1)}$) equals the product of leaf determinants. -/
theorem det_leafLevelFactor (F : HODLRFactors T (fun _ _ ↦ r) R) :
    (leafLevelFactor F).det = ∏ α : Fin (2 ^ L), (F.leafDiag α).det := by
  rw [leafLevelFactor_def, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal']
/-- `leafLevelFactor F` is a unit iff every leaf diagonal block `F.leafDiag α` is a unit. -/
theorem isUnit_leafLevelFactor_iff (F : HODLRFactors T (fun _ _ ↦ r) R) :
    IsUnit (leafLevelFactor F) ↔ ∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α) := by
  simp_rw [isUnit_iff_isUnit_det, det_leafLevelFactor, IsUnit.prod_univ_iff]
/-- Applying `(leafLevelFactor F)⁻¹` equals `nonrecSolveLeaf F b` (lines 1–5 of Algorithm 2). -/
theorem leafLevelFactor_inv_mulVec {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hD : ∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α)) (b : Fin N → R) :
    (leafLevelFactor F)⁻¹ *ᵥ b = nonrecSolveLeaf F b := by
  have hunit := (isUnit_leafLevelFactor_iff F).mpr hD
  have hfwd : leafLevelFactor F *ᵥ nonrecSolveLeaf F b = b :=
    eq_of_forall_nodeVec_eq T ⟨L, Nat.lt_succ_self L⟩ fun α ↦ by
      rw [leafLevelFactor_def, nodeVec_blockDiagonal'_submatrix_levelEquiv_mulVec,
        nodeVec_nonrecSolveLeaf, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hD α)), one_mulVec]
  nth_rw 1 [← hfwd]
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]
end LeafCommRing

section MultilevelCommRing
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]
/-- Sylvester determinant identity for a single `internalNodeFactor F Y ℓ γ`. -/
theorem det_internalNodeFactor (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    (internalNodeFactor F Y ℓ γ).det = (-1 : R) ^ r * (nonrecCoupling F Y ℓ γ).det := by
  rw [internalNodeFactor_def, Matrix.det_submatrix_equiv_self, det_fromBlocks_one_offDiag,
    det_woodburyCore_eq_neg_one_pow_mul_det_coupling, Fintype.card_fin, ← nonrecCoupling_def]
/-- Sylvester determinant formula for `internalLevelFactor F Y ℓ` ($A^{(\ell+1)}$). -/
theorem det_internalLevelFactor (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) : (internalLevelFactor F Y ℓ).det =
      ∏ γ : Fin (2 ^ ℓ.val), ((-1 : R) ^ r * (nonrecCoupling F Y ℓ γ).det) := by
  rw [internalLevelFactor_def, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun γ _ ↦ det_internalNodeFactor F Y ℓ γ
/-- `internalNodeFactor F Y ℓ γ` is a unit iff `nonrecCoupling F Y ℓ γ` is a unit. -/
theorem isUnit_internalNodeFactor_iff (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    IsUnit (internalNodeFactor F Y ℓ γ) ↔ IsUnit (nonrecCoupling F Y ℓ γ) := by
  have hsign : IsUnit ((-1 : R) ^ r) := IsUnit.pow r isUnit_one.neg
  rw [isUnit_iff_isUnit_det, det_internalNodeFactor, IsUnit.mul_iff, and_iff_right hsign,
    ← isUnit_iff_isUnit_det]
/-- `internalLevelFactor F Y ℓ` is a unit iff all level-`ℓ` coupling matrices are units. -/
theorem isUnit_internalLevelFactor_iff (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) :
    IsUnit (internalLevelFactor F Y ℓ) ↔
      ∀ γ : Fin (2 ^ ℓ.val), IsUnit (nonrecCoupling F Y ℓ γ) := by
  rw [internalLevelFactor_def, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal', IsUnit.prod_univ_iff]
  exact forall_congr' fun γ ↦ by rw [← isUnit_iff_isUnit_det, isUnit_internalNodeFactor_iff]

/-- Applying `(internalLevelFactor F Y ℓ)⁻¹` equals `nonrecSolveStep F Y ℓ x` (Algorithm 2). -/
theorem internalLevelFactor_inv_mulVec {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} {ℓ : Fin L}
    (hK : ∀ γ : Fin (2 ^ ℓ.val), IsUnit (nonrecCoupling F Y ℓ γ)) (x : Fin N → R) :
    (internalLevelFactor F Y ℓ)⁻¹ *ᵥ x = nonrecSolveStep F Y ℓ x := by
  let ℓ₀ : Fin (L + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓ₁ : Fin (L + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  have hunit := (isUnit_internalLevelFactor_iff F Y ℓ).mpr hK
  have hfwd : internalLevelFactor F Y ℓ *ᵥ nonrecSolveStep F Y ℓ x = x :=
    eq_of_forall_nodeVec_eq T ℓ₀ fun γ ↦ by
      rw [internalLevelFactor_def, nodeVec_blockDiagonal'_submatrix_levelEquiv_mulVec]
      set c := T.childrenEquiv ℓ.isLt γ
      suffices hc : (internalNodeFactor F Y ℓ γ *ᵥ nodeVec T ℓ₀ γ (nonrecSolveStep F Y ℓ x)) ∘ c =
          (nodeVec T ℓ₀ γ x) ∘ c by ext z; simpa [c] using congrFun hc (c.symm z)
      have hmul : ∀ (M : Matrix _ _ R) (v : T.nodes ℓ₀ γ → R),
          (M.submatrix c.symm c.symm *ᵥ v) ∘ c = M *ᵥ (v ∘ c) := fun M v ↦ funext fun p ↦ by
        simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
        exact (Equiv.sum_comp c fun z ↦ M p (c.symm z) * v z).symm.trans
          (Finset.sum_congr rfl fun _ _ ↦ by rw [Equiv.symm_apply_apply])
      have hsplit : ∀ v : Fin N → R, (nodeVec T ℓ₀ γ v) ∘ c =
          Sum.elim (nodeVec T ℓ₁ (leftChild γ) v) (nodeVec T ℓ₁ (rightChild γ) v) := fun v ↦ by
        ext (u | u) <;> simp [c, nodeVec_apply]
      rw [internalNodeFactor_def, hmul, hsplit (nonrecSolveStep F Y ℓ x), hsplit x,
        nodeVec_nonrecSolveStep_left, nodeVec_nonrecSolveStep_right, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec]
      have hw : nonrecCoupling F Y ℓ γ *ᵥ nonrecSolveWeights F Y ℓ γ x =
          Sum.elim ((nodeRightBasis F ℓ (leftChild γ))ᴴ *ᵥ nodeVec T ℓ₁ (leftChild γ) x)
            ((nodeRightBasis F ℓ (rightChild γ))ᴴ *ᵥ nodeVec T ℓ₁ (rightChild γ) x) := by
        rw [nonrecSolveWeights_def, mulVec_mulVec,
          mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hK γ)), one_mulVec]
      set w := nonrecSolveWeights F Y ℓ γ x
      rw [nonrecCoupling_def, couplingMatrix_def, (Sum.elim_comp_inl_inr w).symm,
        fromBlocks_mulVec] at hw
      have hw₁ := congrArg (· ∘ Sum.inl) hw; have hw₂ := congrArg (· ∘ Sum.inr) hw
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec] at hw₁ hw₂
      congr 1
      · rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← hw₂, add_sub_cancel_right, sub_add_cancel]
      · rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← hw₁, add_sub_cancel_left, add_sub_cancel]
  nth_rw 1 [← hfwd]
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]

/-- Determinant of `prefixLevelProd F Y s hs` as the product of internal level determinants. -/
theorem det_prefixLevelProd (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : ∀ (s : ℕ) (hs : s ≤ L),
      (prefixLevelProd F Y s hs).det =
        ∏ i : Fin s, (internalLevelFactor F Y ⟨i.val, lt_of_lt_of_le i.isLt hs⟩).det
  | 0, _ => by simp
  | s + 1, hs => by
      rw [prefixLevelProd_succ, det_mul, det_prefixLevelProd F Y s (Nat.le_of_succ_le hs),
        Fin.prod_univ_castSucc, mul_comm]; rfl

private lemma inv_prefixLevelProd_mulVec_nonrecSolveFrom {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R}
    (hK : ∀ (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)), IsUnit (nonrecCoupling F Y ℓ γ)) (b : Fin N → R) :
    ∀ (s : ℕ) (hs : s ≤ L) (k : ℕ) (hk : k ≤ L), s + k = L →
      (prefixLevelProd F Y s hs)⁻¹ *ᵥ nonrecSolveFrom F Y b k hk = nonrecSolveFrom F Y b L le_rfl
  | 0, _, k, _, hsk => by
      obtain rfl : k = L := by omega
      rw [prefixLevelProd_zero, Matrix.inv_eq_left_inv (Matrix.mul_one 1), one_mulVec]
  | s + 1, hs, k, _, hsk => by
      have hk1 : k + 1 ≤ L := by omega
      have hfin : (⟨s, hs⟩ : Fin L) = ⟨L - (k + 1), by omega⟩ := by ext; dsimp; omega
      rw [prefixLevelProd_succ, Matrix.mul_inv_rev, ← mulVec_mulVec,
        internalLevelFactor_inv_mulVec (hK ⟨s, hs⟩), hfin, ← nonrecSolveFrom_succ F Y b k hk1]
      exact inv_prefixLevelProd_mulVec_nonrecSolveFrom hK b s (Nat.le_of_succ_le hs) (k + 1) hk1
        (by omega)

/-- **Inverse application equivalence (`Theorem`, `main.tex`, lines 1384–1386)**:
when all leaf diagonal blocks and parent coupling matrices are units, Algorithm 2 (`nonrecSolve`)
computes `(hodlrFactoredMatrix F Y)⁻¹ *ᵥ b`. -/
theorem nonrecSolve_eq_inv_hodlrFactoredMatrix_mulVec {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} (hD : ∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α))
    (hK : ∀ (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)), IsUnit (nonrecCoupling F Y ℓ γ)) (b : Fin N → R) :
    nonrecSolve F Y b = (hodlrFactoredMatrix F Y)⁻¹ *ᵥ b := by
  rw [hodlrFactoredMatrix_def, Matrix.mul_inv_rev, ← mulVec_mulVec, leafLevelFactor_inv_mulVec hD,
    ← nonrecSolveFrom_zero F Y b (Nat.zero_le L),
    inv_prefixLevelProd_mulVec_nonrecSolveFrom hK b L le_rfl 0 (Nat.zero_le L) (Nat.add_zero L),
    nonrecSolve_def]

/-- Specialization of `nonrecSolve_eq_inv_hodlrFactoredMatrix_mulVec` to `Y = nonrecFactorize F`
under `IsFactorizableHODLR F`. -/
theorem nonrecSolve_nonrecFactorize_eq_inv_hodlrFactoredMatrix_mulVec
    {F : HODLRFactors T (fun _ _ ↦ r) R} (hFac : IsFactorizableHODLR F) (b : Fin N → R) :
    nonrecSolve F (nonrecFactorize F) b = (hodlrFactoredMatrix F (nonrecFactorize F))⁻¹ *ᵥ b := by
  rcases (isFactorizableHODLR_def F).mp hFac with ⟨hD, hK⟩
  exact nonrecSolve_eq_inv_hodlrFactoredMatrix_mulVec hD hK b

/-- **Multilevel HODLR determinant formula (`main.tex`, lines 1389–1394)**: under
`IsSolvedOffDiagBases F Y`, `F.toMatrix.det` equals the product of all leaf diagonal determinants
and signed coupling determinants `(-1) ^ r * (nonrecCoupling F Y ℓ γ).det`. -/
theorem det_toMatrix_eq_prod_of_solved {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (L * r)) R} (hY : IsSolvedOffDiagBases F Y) :
    F.toMatrix.det = (∏ α : Fin (2 ^ L), (F.leafDiag α).det) *
      ∏ ℓ : Fin L, ∏ γ : Fin (2 ^ ℓ.val), ((-1 : R) ^ r * (nonrecCoupling F Y ℓ γ).det) := by
  rw [toMatrix_eq_hodlrFactoredMatrix_of_solved hY, hodlrFactoredMatrix_def, det_mul,
    det_leafLevelFactor, det_prefixLevelProd]
  congr 1; exact Finset.prod_congr rfl fun ℓ _ ↦ det_internalLevelFactor F Y ℓ
end MultilevelCommRing

section Example2
variable {N r : ℕ} {T : ClusterTree N 2} {R : Type*} [CommRing R] [StarRing R]
/-- **Example 2 inverse sequence (`main.tex`, lines 1382–1386)**: on a 3-level (`L = 2`) cluster
tree, `nonrecSolve F Y b` applies `(A^{(3)})⁻¹`, `(A^{(2)})⁻¹`, and `(A^{(1)})⁻¹` in sequence. -/
theorem example2_nonrecSolve_eq_inv_factors_mulVec {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (2 * r)) R} (hD : ∀ α : Fin (2 ^ 2), IsUnit (F.leafDiag α))
    (hK : ∀ (ℓ : Fin 2) (γ : Fin (2 ^ ℓ.val)), IsUnit (nonrecCoupling F Y ℓ γ))
    (b : Fin N → R) : nonrecSolve F Y b = (internalLevelFactor F Y 0)⁻¹ *ᵥ
      ((internalLevelFactor F Y 1)⁻¹ *ᵥ ((leafLevelFactor F)⁻¹ *ᵥ b)) := by
  rw [nonrecSolve_def, nonrecSolveFrom_succ, nonrecSolveFrom_succ, nonrecSolveFrom_zero]
  change nonrecSolveStep F Y 0 (nonrecSolveStep F Y 1 (nonrecSolveLeaf F b)) = _
  rw [← internalLevelFactor_inv_mulVec (hK 0), ← internalLevelFactor_inv_mulVec (hK 1),
    ← leafLevelFactor_inv_mulVec hD]
/-- **Example 2 determinant product (`main.tex`, line 1391)**: for `L = 2`,
$\det(A) = \det(A^{(1)}) \det(A^{(2)}) \det(A^{(3)})$. -/
theorem example2_det_eq_prod {F : HODLRFactors T (fun _ _ ↦ r) R}
    {Y : Matrix (Fin N) (Fin (2 * r)) R} (hY : IsSolvedOffDiagBases F Y) :
    F.toMatrix.det = (internalLevelFactor F Y 0).det * (internalLevelFactor F Y 1).det *
      (leafLevelFactor F).det := by
  rw [example2_three_level_factorization hY, det_mul, det_mul]; ring
end Example2

/-! ### 3. Example 3: extended block-sparse linear system and Schur complement -/

/-- Anti-diagonal negative-identity block `fromBlocks 0 (-1) (-1) 0` in Example 3. -/
def extendedSparseSwapNegOne (k₁ k₂ R : Type*) [DecidableEq k₁] [DecidableEq k₂]
    [Zero R] [One R] [Neg R] : Matrix (k₂ ⊕ k₁) (k₁ ⊕ k₂) R := fromBlocks 0 (-1) (-1) 0
theorem extendedSparseSwapNegOne_def (k₁ k₂ R : Type*) [DecidableEq k₁] [DecidableEq k₂]
    [Zero R] [One R] [Neg R] : extendedSparseSwapNegOne k₁ k₂ R = fromBlocks 0 (-1) (-1) 0 := by rfl

/-- Extended `4 × 4` block-sparse coefficient matrix of Example 3 (`main.tex`, lines 1467–1472). -/
def extendedSparseMatrix {n₂ n₃ k₁ k₂ R : Type*} [DecidableEq k₁] [DecidableEq k₂]
    [Zero R] [One R] [Neg R] [Star R] (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R) :
    Matrix ((n₂ ⊕ n₃) ⊕ (k₂ ⊕ k₁)) ((n₂ ⊕ n₃) ⊕ (k₁ ⊕ k₂)) R :=
  fromBlocks (fromBlocks A₂ 0 0 A₃) (fromBlocks U₂ 0 0 U₃)
    (fromBlocks V₂ᴴ 0 0 V₃ᴴ) (extendedSparseSwapNegOne k₁ k₂ R)
theorem extendedSparseMatrix_def {n₂ n₃ k₁ k₂ R : Type*} [DecidableEq k₁] [DecidableEq k₂]
    [Zero R] [One R] [Neg R] [Star R] (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R) :
    extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂ =
      fromBlocks (fromBlocks A₂ 0 0 A₃) (fromBlocks U₂ 0 0 U₃)
        (fromBlocks V₂ᴴ 0 0 V₃ᴴ) (extendedSparseSwapNegOne k₁ k₂ R) := by rfl

private lemma sum_elim_eq_iff {α β γ : Type*} {f₁ g₁ : α → γ} {f₂ g₂ : β → γ} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
private lemma sum_elim_add {α β R : Type*} [Add R] (u p : α → R) (v q : β → R) :
    Sum.elim u v + Sum.elim p q = Sum.elim (u + p) (v + q) := by ext (_ | _) <;> rfl

/-- **Example 3 sparse embedding equivalence (`main.tex`, lines 1465–1486)**: the extended
block-sparse linear system holds iff `(x₂, x₃)` solves the dense `twoBlockMatrix` system and
`w₃ = V₂ᴴ *ᵥ x₂`, `w₂ = V₃ᴴ *ᵥ x₃`. -/
theorem extendedSparseMatrix_mulVec_iff {n₂ n₃ k₁ k₂ R : Type*}
    [Fintype n₂] [Fintype n₃] [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    [Ring R] [Star R] (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R)
    (x₂ b₂ : n₂ → R) (x₃ b₃ : n₃ → R) (w₂ : k₁ → R) (w₃ : k₂ → R) :
    extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂ *ᵥ Sum.elim (Sum.elim x₂ x₃) (Sum.elim w₂ w₃) =
      Sum.elim (Sum.elim b₂ b₃) 0 ↔
      (twoBlockMatrix A₂ A₃ U₂ V₃ U₃ V₂ *ᵥ Sum.elim x₂ x₃ = Sum.elim b₂ b₃ ∧
        w₃ = V₂ᴴ *ᵥ x₂ ∧ w₂ = V₃ᴴ *ᵥ x₃) := by
  have h0 : (0 : k₂ ⊕ k₁ → R) = Sum.elim (0 : k₂ → R) (0 : k₁ → R) := by ext (_ | _) <;> rfl
  rw [extendedSparseMatrix_def, extendedSparseSwapNegOne_def, twoBlockMatrix_def, h0]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    zero_add, neg_mulVec, one_mulVec, sum_elim_add, sum_elim_eq_iff, ← mulVec_mulVec]
  simp only [← sub_eq_add_neg, sub_eq_zero]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨hb₂, hb₃⟩, hw₃, hw₂⟩
    rw [← hw₂] at hb₂; rw [← hw₃, add_comm] at hb₃; exact ⟨⟨hb₂, hb₃⟩, hw₃.symm, hw₂.symm⟩
  · rintro ⟨⟨hb₂, hb₃⟩, rfl, rfl⟩; rw [add_comm] at hb₃; exact ⟨⟨hb₂, hb₃⟩, rfl, rfl⟩

private lemma fromBlocks_diag_inv {n₂ n₃ R : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₂]
    [DecidableEq n₃] [CommRing R] {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R} (hA₂ : IsUnit A₂)
    (hA₃ : IsUnit A₃) :
    (fromBlocks A₂ (0 : Matrix n₂ n₃ R) (0 : Matrix n₃ n₂ R) A₃)⁻¹ = fromBlocks A₂⁻¹ 0 0 A₃⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, mul_nonsing_inv A₂ ((isUnit_iff_isUnit_det A₂).mp hA₂),
    mul_nonsing_inv A₃ ((isUnit_iff_isUnit_det A₃).mp hA₃), ← fromBlocks_one]; simp

private lemma mulVec_add_eq_iff {n c R : Type*} [Fintype n] [DecidableEq n] [Fintype c]
    [CommRing R] {A : Matrix n n R} (hA : IsUnit A) (U : Matrix n c R) (x b : n → R) (w : c → R) :
    A *ᵥ x + U *ᵥ w = b ↔ x = A⁻¹ *ᵥ b - (A⁻¹ * U) *ᵥ w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (A⁻¹ *ᵥ ·) (eq_sub_of_add_eq h)
    rwa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA), one_mulVec,
      mulVec_sub, mulVec_mulVec] at h'
  · subst h; simp [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)]

/-- **Example 3 Schur complement identity (`main.tex`, lines 1488–1505)**: eliminating the
top-left diagonal block `fromBlocks A₂ 0 0 A₃` produces `- couplingMatrix V₂ Y₂ V₃ Y₃`. -/
theorem extendedSparseMatrix_schurComplement {n₂ n₃ k₁ k₂ R : Type*}
    [Fintype n₂] [Fintype n₃] [DecidableEq n₂] [DecidableEq n₃] [DecidableEq k₁] [DecidableEq k₂]
    [CommRing R] [StarRing R] {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₂ : IsUnit A₂) (hA₃ : IsUnit A₃)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R) :
    let E := extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂
    E.toBlocks₂₂ - E.toBlocks₂₁ * E.toBlocks₁₁⁻¹ * E.toBlocks₁₂ =
      -couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃) := by
  dsimp only; rw [extendedSparseMatrix_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, fromBlocks_diag_inv hA₂ hA₃,
    extendedSparseSwapNegOne_def, couplingMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.mul_assoc]

section Example3Schur
variable {n₂ n₃ k₁ k₂ R : Type*} [Fintype n₂] [Fintype n₃] [Fintype k₁] [Fintype k₂]
  [DecidableEq n₂] [DecidableEq n₃] [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]
/-- **Example 3 block-LU factorization (`main.tex`, line 1488)**: explicit block-LU decomposition
of `extendedSparseMatrix` with Schur complement `- couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃)`. -/
theorem extendedSparseMatrix_blockLU {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₂ : IsUnit A₂) (hA₃ : IsUnit A₃)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R) :
    let E := extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂
    E = fromBlocks (1 : Matrix (n₂ ⊕ n₃) (n₂ ⊕ n₃) R) 0 (E.toBlocks₂₁ * E.toBlocks₁₁⁻¹)
          (1 : Matrix (k₂ ⊕ k₁) (k₂ ⊕ k₁) R) *
        fromBlocks E.toBlocks₁₁ E.toBlocks₁₂ 0 (-couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃)) := by
  dsimp only
  have hD₁₁ : IsUnit (fromBlocks A₂ (0 : Matrix n₂ n₃ R) (0 : Matrix n₃ n₂ R) A₃) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂]
    exact ((isUnit_iff_isUnit_det A₂).mp hA₂).mul ((isUnit_iff_isUnit_det A₃).mp hA₃)
  rw [← extendedSparseMatrix_schurComplement hA₂ hA₃ U₂ V₃ U₃ V₂, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [Matrix.mul_assoc, show (extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂).toBlocks₁₁ =
      fromBlocks A₂ 0 0 A₃ by rw [extendedSparseMatrix_def, toBlocks_fromBlocks₁₁],
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD₁₁), Matrix.mul_one, add_sub_cancel,
    extendedSparseMatrix_def, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]

/-- **Example 3 reduced Schur system and backward substitution (`main.tex`, lines 1489–1522)**:
when `A₂` and `A₃` are units, the extended sparse system reduces to the coupling equation for
`(w₂, w₃)` together with `x₂ = z₂ - Y₂ *ᵥ w₂` and `x₃ = z₃ - Y₃ *ᵥ w₃`. -/
theorem extendedSparseMatrix_reduced_system_iff {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₂ : IsUnit A₂) (hA₃ : IsUnit A₃)
    (U₂ : Matrix n₂ k₁ R) (V₃ : Matrix n₃ k₁ R) (U₃ : Matrix n₃ k₂ R) (V₂ : Matrix n₂ k₂ R)
    (x₂ b₂ : n₂ → R) (x₃ b₃ : n₃ → R) (w₂ : k₁ → R) (w₃ : k₂ → R) :
    extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂ *ᵥ Sum.elim (Sum.elim x₂ x₃) (Sum.elim w₂ w₃) =
      Sum.elim (Sum.elim b₂ b₃) 0 ↔
      (couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃) *ᵥ Sum.elim w₂ w₃ =
          Sum.elim (V₂ᴴ *ᵥ (A₂⁻¹ *ᵥ b₂)) (V₃ᴴ *ᵥ (A₃⁻¹ *ᵥ b₃)) ∧
        x₂ = A₂⁻¹ *ᵥ b₂ - (A₂⁻¹ * U₂) *ᵥ w₂ ∧ x₃ = A₃⁻¹ *ᵥ b₃ - (A₃⁻¹ * U₃) *ᵥ w₃) := by
  have h0 : (0 : k₂ ⊕ k₁ → R) = Sum.elim (0 : k₂ → R) (0 : k₁ → R) := by ext (_ | _) <;> rfl
  rw [extendedSparseMatrix_def, extendedSparseSwapNegOne_def, h0]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    zero_add, neg_mulVec, one_mulVec, sum_elim_add, sum_elim_eq_iff, mulVec_add_eq_iff hA₂,
    mulVec_add_eq_iff hA₃, couplingMatrix_def]
  simp only [← sub_eq_add_neg, sub_eq_zero]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨rfl, rfl⟩, hw₃, hw₂⟩
    rw [mulVec_sub, mulVec_mulVec w₂ V₂ᴴ (A₂⁻¹ * U₂)] at hw₃
    rw [mulVec_sub, mulVec_mulVec w₃ V₃ᴴ (A₃⁻¹ * U₃)] at hw₂
    exact ⟨⟨by rw [← hw₃, add_sub_cancel], by rw [← hw₂, sub_add_cancel]⟩, rfl, rfl⟩
  · rintro ⟨⟨hc₁, hc₂⟩, rfl, rfl⟩; refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_mulVec w₂ V₂ᴴ (A₂⁻¹ * U₂), ← hc₁, add_sub_cancel_left]
    · rw [mulVec_sub, mulVec_mulVec w₃ V₃ᴴ (A₃⁻¹ * U₃), ← hc₂, add_sub_cancel_right]
end Example3Schur

/-- **Example 3 Gaussian elimination solution equivalence (`main.tex`, lines 1489–1522)**:
when `A₂`, `A₃`, and `couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃)` (`k₁ = k₂ = k`) are units,
solving the extended block-sparse system yields `twoBlockCoupleSolve` and `twoBlockSolve`. -/
theorem extendedSparseMatrix_gaussian_elimination_iff {n₂ n₃ k R : Type*}
    [Fintype n₂] [Fintype n₃] [Fintype k] [DecidableEq n₂] [DecidableEq n₃] [DecidableEq k]
    [CommRing R] [StarRing R] {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    {U₂ : Matrix n₂ k R} {V₃ : Matrix n₃ k R} {U₃ : Matrix n₃ k R} {V₂ : Matrix n₂ k R}
    (hA₂ : IsUnit A₂) (hA₃ : IsUnit A₃)
    (hK : IsUnit (couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃)))
    (x₂ b₂ : n₂ → R) (x₃ b₃ : n₃ → R) (w₂ w₃ : k → R) :
    extendedSparseMatrix A₂ A₃ U₂ V₃ U₃ V₂ *ᵥ Sum.elim (Sum.elim x₂ x₃) (Sum.elim w₂ w₃) =
      Sum.elim (Sum.elim b₂ b₃) 0 ↔
      (Sum.elim w₂ w₃ =
          twoBlockCoupleSolve V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃) (A₂⁻¹ *ᵥ b₂) (A₃⁻¹ *ᵥ b₃) ∧
        Sum.elim x₂ x₃ = twoBlockSolve A₂ A₃ U₂ V₃ U₃ V₂ b₂ b₃) := by
  rw [extendedSparseMatrix_reduced_system_iff hA₂ hA₃]
  set K := couplingMatrix V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃)
  have hw_iff : K *ᵥ Sum.elim w₂ w₃ = Sum.elim (V₂ᴴ *ᵥ (A₂⁻¹ *ᵥ b₂)) (V₃ᴴ *ᵥ (A₃⁻¹ *ᵥ b₃)) ↔
      Sum.elim w₂ w₃ =
        twoBlockCoupleSolve V₂ (A₂⁻¹ * U₂) V₃ (A₃⁻¹ * U₃) (A₂⁻¹ *ᵥ b₂) (A₃⁻¹ *ᵥ b₃) := by
    rw [twoBlockCoupleSolve_eq_inv_coupling_mulVec]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (K⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hK), one_mulVec] at h'
    · rw [h, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK), one_mulVec]
  rw [hw_iff, twoBlockSolve_def]; dsimp only; refine ⟨?_, ?_⟩
  · rintro ⟨hw, rfl, rfl⟩; refine ⟨hw, ?_⟩; rw [← hw, Sum.elim_comp_inl, Sum.elim_comp_inr]
  · rintro ⟨hw, hx⟩
    rw [← hw, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_eq_iff] at hx; exact ⟨hw, hx.1, hx.2⟩
end Papers.arxiv_2208_06290
