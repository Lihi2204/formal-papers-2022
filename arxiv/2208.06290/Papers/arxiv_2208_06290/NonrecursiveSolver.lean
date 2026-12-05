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
public import Papers.arxiv_2208_06290.BatchedGPU
public import Mathlib.Basic.Real.Star

/-!
# Loop Invariants, Invertibility Equivalence, and Exactness of HODLR Solvers

Bottom-up loop invariants, node-invertibility equivalence, exact linear-system specifications, and
a singular-coupling sharpness counterexample for Chao Chen and Per-Gunnar Martinsson,
*Solving Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations*
(`arXiv:2208.06290v1`), Sections III.B–III.C. All declarations are proved under standard Lean
axioms.

## Main declarations
- Slice & coupling stability: `colSlice_nonrecFactorizeFrom_of_ge`,
  `colSlice_nonrecFactorize_eq_from`, `nonrecCoupling_nonrecFactorize_eq_at_step`.
- Factorization invariants & invertibility equivalence: `isUnit_nodeSubmatrix_iff_nonrecCoupling`,
  `nonrecFactorizeStep_prefix_eq_inv_mul`, `isAllNodesInvertible_iff_isFactorizableHODLR`,
  `isUnit_toMatrix_of_isFactorizableHODLR`, `nonrecFactorizeFrom_prefix_invariant`,
  `nonrecFactorize_colSlice_eq_inv_mul`, `mul_nonrecFactorize_colSlice_eq_leftBasis`,
  `nonrecCoupling_nonrecFactorize_eq`.
- Solution stage & GPU exactness: `nonrecSolveFrom_invariant`, `nonrecSolve_spec`,
  `nonrecSolve_eq_recursiveSolve`, `gpuSolve_spec`.
- Sharpness counterexample: `exists_singular_coupling_counterexample`.

## Source correspondence
- `main.tex` (`arXiv:2208.06290v1`):
  - Algorithm 1 (`\label{a:fact}`, lines 876–944) and `\label{e:node1}`–`\label{e:node2}`:
    `colSlice_nonrecFactorizeFrom_of_ge`, `nonrecCoupling_nonrecFactorize_eq_at_step`,
    `isUnit_nodeSubmatrix_iff_nonrecCoupling`, `nonrecFactorizeStep_prefix_eq_inv_mul`,
    `isAllNodesInvertible_iff_isFactorizableHODLR`, `nonrecFactorizeFrom_prefix_invariant`,
    `nonrecFactorize_colSlice_eq_inv_mul`, `mul_nonrecFactorize_colSlice_eq_leftBasis`.
  - Algorithm 2 (`\label{a:solve}`, lines 948–1006) and `\label{e:node3}`–`\label{e:node4}`:
    `nonrecSolveFrom_invariant`, `nonrecSolve_spec`, `nonrecSolve_eq_recursiveSolve`.
  - Algorithm 4 (`\label{a:gpus}`, lines 1143–1188): `gpuSolve_spec`.

## Formalization Notes
None in this module (see `README.md#formalization-notes` for Section III.D complexity notes).
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

/-! ### 1. Equivalence reindexing helpers and column-slice stability -/

private lemma isUnit_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (A : Matrix β β R) (e : α ≃ β) :
    IsUnit (A.submatrix e e) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]

private lemma submatrix_equiv_mul {α β C D R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A : Matrix β β R) (B : Matrix β D R) (e : α ≃ β) (g : C → D) :
    A.submatrix e e * B.submatrix e g = (A * B).submatrix e g := by
  ext i c; simp only [Matrix.mul_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun b ↦ A (e i) b * B b (g c))

private lemma inv_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (A : Matrix β β R) (e : α ≃ β) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [submatrix_equiv_mul, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)]
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  · have hAe : ¬ IsUnit (A.submatrix e e) := mt (isUnit_submatrix_equiv A e).mp hA
    rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hAe),
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hA)]
    ext i j; rfl

private lemma submatrix_equiv_mulVec_comp {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A : Matrix β β R) (e : α ≃ β) (v : β → R) : A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  ext i; simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun b ↦ A (e i) b * v b)

private lemma nodeRows_submatrix_childrenEquiv {N L : ℕ} (T : ClusterTree N L) {C R : Type*}
    (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) (M : Matrix (Fin N) C R) :
    (nodeRows T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ M).submatrix (T.childrenEquiv ℓ.isLt γ) id =
      stackRows (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) M)
        (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) M) := by
  ext (x | y) c <;> simp

private lemma nodeVec_comp_childrenEquiv {N L : ℕ} (T : ClusterTree N L) {R : Type*}
    (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) (v : Fin N → R) :
    nodeVec T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ v ∘ T.childrenEquiv ℓ.isLt γ =
      Sum.elim (nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) v)
        (nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) v) := by
  ext (x | y) <;> simp

section SliceStability
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]

private lemma colSlice_nonrecFactorizeFrom_of_sub_succ_le (F : HODLRFactors T (fun _ _ ↦ r) R)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) (hk : k₁ ≤ k₂) (m : Fin L)
    (hm : L - (k₁ + 1) ≤ m.val) :
    colSlice (nonrecFactorizeFrom F k₂ hk₂) m = colSlice (nonrecFactorizeFrom F k₁ hk₁) m := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := by omega
            rfl
  | succ k ih =>
      by_cases hk_eq : k₁ = k + 1
      · subst hk_eq; rfl
      · rw [nonrecFactorizeFrom_succ,
          colSlice_nonrecFactorizeStep_of_ge F ⟨L - (k + 1), by omega⟩ m (by dsimp only; omega),
          ih (by omega) (by omega)]

/-- Column slices `m : Fin L` with `L - k₁ ≤ m.val` remain unchanged across all subsequent
bottom-up steps from `k₁` to `k₂` in `nonrecFactorizeFrom`. -/
theorem colSlice_nonrecFactorizeFrom_of_ge (F : HODLRFactors T (fun _ _ ↦ r) R)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) (hk : k₁ ≤ k₂) (m : Fin L) (hm : L - k₁ ≤ m.val) :
    colSlice (nonrecFactorizeFrom F k₂ hk₂) m = colSlice (nonrecFactorizeFrom F k₁ hk₁) m := by
  exact colSlice_nonrecFactorizeFrom_of_sub_succ_le F hk₁ hk₂ hk m (by omega)

/-- Column slice `ℓ` of `nonrecFactorize F` freezes after `L - (ℓ.val + 1)` bottom-up steps. -/
theorem colSlice_nonrecFactorize_eq_from (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (hk : L - (ℓ.val + 1) ≤ L) :
    colSlice (nonrecFactorize F) ℓ = colSlice (nonrecFactorizeFrom F (L - (ℓ.val + 1)) hk) ℓ := by
  rw [nonrecFactorize_def]
  exact colSlice_nonrecFactorizeFrom_of_sub_succ_le F hk le_rfl (by omega) ℓ
    (by have := ℓ.isLt; omega)

/-- The coupling matrix `nonrecCoupling F (nonrecFactorize F) ℓ γ` read from the final `Y_big`
coincides with the coupling matrix formed when level `ℓ` is processed at `k = L - (ℓ.val + 1)`. -/
theorem nonrecCoupling_nonrecFactorize_eq_at_step (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (γ : Fin (2 ^ ℓ.val)) (hk : L - (ℓ.val + 1) ≤ L) :
    nonrecCoupling F (nonrecFactorize F) ℓ γ =
      nonrecCoupling F (nonrecFactorizeFrom F (L - (ℓ.val + 1)) hk) ℓ γ := by
  rw [nonrecCoupling_def, nonrecCoupling_def, colSlice_nonrecFactorize_eq_from F ℓ hk]

end SliceStability

/-! ### 2. Factorization loop invariants and node-invertibility equivalence -/

private lemma mul_submatrix_id_right {α β γ δ R : Type*} [Fintype β] [Semiring R]
    (P : Matrix α β R) (Q : Matrix β γ R) (f : δ → γ) :
    (P * Q).submatrix id f = P * Q.submatrix id f := by
  ext i d; simp [Matrix.mul_apply]

section FactorizationInvariants
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R]

private lemma nodeRows_colSlice_of_colPrefix_succ (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (δ : Fin (2 ^ (ℓ.val + 1)))
    (P : Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ)
      (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ) R)
    (hpref : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
        (colPrefix Y (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)) =
      P * nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
        (colPrefix (concatLeftBases F) (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ (colSlice Y ℓ) = P * F.leftBasis ℓ δ := by
  let f : Fin r → Fin ((ℓ.val + 1) * r) :=
    fun j ↦ finProdFinEquiv (⟨ℓ.val, Nat.lt_succ_self ℓ.val⟩, j)
  have hextract (M : Matrix (Fin N) (Fin (L * r)) R) :
      (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
          (colPrefix M (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))).submatrix id f =
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ (colSlice M ℓ) := by
    ext x j; simp only [submatrix_apply, id_eq, nodeRows_apply, f]
    exact colPrefix_finProdFinEquiv M (Nat.succ_le_of_lt ℓ.isLt) ⟨ℓ.val, Nat.lt_succ_self ℓ.val⟩
      j x.val
  have h := congrArg (fun M ↦ M.submatrix id f) hpref
  rwa [hextract Y, mul_submatrix_id_right, hextract (concatLeftBases F),
    nodeRows_colSlice_concatLeftBases] at h

private lemma nodeRows_colPrefix_of_colPrefix_succ (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (δ : Fin (2 ^ (ℓ.val + 1)))
    (P : Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ)
      (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ) R)
    (hpref : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
        (colPrefix Y (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)) =
      P * nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
        (colPrefix (concatLeftBases F) (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ (colPrefix Y ℓ.val ℓ.isLt.le) =
      P * nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
        (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le) := by
  let g : Fin (ℓ.val * r) → Fin ((ℓ.val + 1) * r) :=
    Fin.castLE (Nat.mul_le_mul_right r (Nat.le_succ ℓ.val))
  have hextract (M : Matrix (Fin N) (Fin (L * r)) R) :
      (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ
          (colPrefix M (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))).submatrix id g =
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ δ (colPrefix M ℓ.val ℓ.isLt.le) := by
    ext x c; simp [g]
  have h := congrArg (fun M ↦ M.submatrix id g) hpref
  rwa [hextract Y, mul_submatrix_id_right, hextract (concatLeftBases F)] at h

variable [StarRing R]

private lemma leaf_prefix_invariant (F : HODLRFactors T (fun _ _ ↦ r) R) (α : Fin (2 ^ L)) :
    nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (colPrefix (nonrecFactorizeLeaf F) L le_rfl) =
      (T.nodeSubmatrix F.toMatrix ⟨L, Nat.lt_succ_self L⟩ α)⁻¹ *
        nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (colPrefix (concatLeftBases F) L le_rfl) := by
  have hleaf : T.nodeSubmatrix F.toMatrix ⟨L, Nat.lt_succ_self L⟩ α = F.leafDiag α := by
    simpa [ClusterTree.leafBlock_def] using F.leafBlock_toMatrix α
  have hcol (M : Matrix (Fin N) (Fin (L * r)) R) :
      nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (colPrefix M L le_rfl) =
        nodeRows T ⟨L, Nat.lt_succ_self L⟩ α M := by ext x c; simp
  rw [hleaf, hcol, hcol, nodeRows_nonrecFactorizeLeaf]

/-- Assuming invertible child blocks `A₁, A₂` and resolved child slices `Y_α = A₁⁻¹ U_α`,
`Y_β = A₂⁻¹ U_β`, the parent node submatrix `A_γ` is a unit iff `nonrecCoupling F Y ℓ γ` is. -/
theorem isUnit_nodeSubmatrix_iff_nonrecCoupling (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val))
    (hA₁ : IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)))
    (hA₂ : IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)))
    (hYα : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))⁻¹ *
        F.leftBasis ℓ (leftChild γ))
    (hYβ : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))⁻¹ *
        F.leftBasis ℓ (rightChild γ)) :
    IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ) ↔
      IsUnit (nonrecCoupling F Y ℓ γ) := by
  rw [← isUnit_submatrix_equiv _ (T.childrenEquiv ℓ.isLt γ),
    nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix,
    isUnit_twoBlockMatrix_iff_coupling hA₁ hA₂, nonrecCoupling_def, hYα, hYβ]

/-- Single-level inductive step of the nonrecursive factorization stage: if both children `α, β`
of `(ℓ, γ)` have invertible submatrices, resolved column slices `ℓ`, resolved prefixes `< rℓ`,
and invertible parent coupling `nonrecCoupling F Y ℓ γ`, then the parent submatrix `A_γ` is a
unit and `nonrecFactorizeStep F ℓ Y` resolves the parent prefix `< rℓ`. -/
theorem nonrecFactorizeStep_prefix_eq_inv_mul (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val))
    (hA₁ : IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)))
    (hA₂ : IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)))
    (hYα : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))⁻¹ *
        F.leftBasis ℓ (leftChild γ))
    (hYβ : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))⁻¹ *
        F.leftBasis ℓ (rightChild γ))
    (hZα : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
        (colPrefix Y ℓ.val ℓ.isLt.le) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))⁻¹ *
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
          (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le))
    (hZβ : nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
        (colPrefix Y ℓ.val ℓ.isLt.le) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))⁻¹ *
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
          (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le))
    (hK : IsUnit (nonrecCoupling F Y ℓ γ)) :
    IsUnit (T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ) ∧
      nodeRows T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
          (colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le) =
        (T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ)⁻¹ *
          nodeRows T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
            (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le) := by
  refine ⟨(isUnit_nodeSubmatrix_iff_nonrecCoupling F Y ℓ γ hA₁ hA₂ hYα hYβ).mpr hK, ?_⟩
  set e := T.childrenEquiv ℓ.isLt γ
  set Aγ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
  set A₁ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
  set A₂ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
  set U₁ := F.leftBasis ℓ (leftChild γ); set U₂ := F.leftBasis ℓ (rightChild γ)
  set V₁ := nodeRightBasis F ℓ (leftChild γ); set V₂ := nodeRightBasis F ℓ (rightChild γ)
  set Bγ := nodeRows T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
    (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le)
  set B₁ := nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
    (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le)
  set B₂ := nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
    (colPrefix (concatLeftBases F) ℓ.val ℓ.isLt.le)
  have hK' : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)) := by
    rwa [← hYα, ← hYβ, ← nonrecCoupling_def]
  have hlhs : (nodeRows T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
        (colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le)).submatrix e id =
      twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ := by
    rw [nodeRows_submatrix_childrenEquiv, nodeRows_colPrefix_nonrecFactorizeStep_left,
      nodeRows_colPrefix_nonrecFactorizeStep_right, nonrecFactorizeWeights_def,
      nonrecCoupling_def, hYα, hYβ, hZα, hZβ, twoBlockMatrixSolve_def]
  have hrhs : twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ = (Aγ⁻¹ * Bγ).submatrix e id := by
    rw [twoBlockMatrixSolve_eq_inv_mul hA₁ hA₂ hK' B₁ B₂,
      ← nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix F ℓ γ,
      (nodeRows_submatrix_childrenEquiv T ℓ γ _).symm, inv_submatrix_equiv Aγ e,
      submatrix_equiv_mul]
  ext z c
  simpa [submatrix_apply, e.apply_symm_apply] using
    congrFun (congrFun (hlhs.trans hrhs) (e.symm z)) c

private lemma factorizeFrom_bundle_of_isFactorizable {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) :
    ∀ (k d : ℕ) (hk : k ≤ L) (_hd : d = L - k) (hdL : d ≤ L) (γ : Fin (2 ^ d)),
      IsUnit (T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ) ∧
        nodeRows T ⟨d, Nat.lt_succ_of_le hdL⟩ γ (colPrefix (nonrecFactorizeFrom F k hk) d hdL) =
          (T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ)⁻¹ *
            nodeRows T ⟨d, Nat.lt_succ_of_le hdL⟩ γ (colPrefix (concatLeftBases F) d hdL) := by
  rw [isFactorizableHODLR_def] at hFac; intro k; induction k with
  | zero =>
      intro d hk hd hdL γ; have hd_eq : d = L := by omega
      subst hd_eq
      have hleaf : T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ = F.leafDiag γ := by
        simpa [ClusterTree.leafBlock_def] using F.leafBlock_toMatrix γ
      rw [nonrecFactorizeFrom_zero]; exact ⟨hleaf ▸ hFac.1 γ, leaf_prefix_invariant F γ⟩
  | succ k ih =>
      intro d hk hd hdL γ; subst hd; set ℓ : Fin L := ⟨L - (k + 1), by omega⟩
      have hk_le : k ≤ L := (by omega); have hd_succ : ℓ.val + 1 = L - k := by dsimp only [ℓ]; omega
      have ihα := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (leftChild γ)
      have ihβ := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (rightChild γ)
      have hK : IsUnit (nonrecCoupling F (nonrecFactorizeFrom F k hk_le) ℓ γ) := by
        have hk_eq : L - (ℓ.val + 1) = k := by dsimp only [ℓ]; omega
        have hcast : nonrecFactorizeFrom F (L - (ℓ.val + 1)) (by omega) =
            nonrecFactorizeFrom F k hk_le := by congr 1
        rw [← hcast, ← nonrecCoupling_nonrecFactorize_eq_at_step F ℓ γ (by omega)]; exact hFac.2 ℓ γ
      rw [nonrecFactorizeFrom_succ]
      exact nonrecFactorizeStep_prefix_eq_inv_mul F (nonrecFactorizeFrom F k hk_le) ℓ γ ihα.1 ihβ.1
        (nodeRows_colSlice_of_colPrefix_succ F _ ℓ (leftChild γ) _ ihα.2)
        (nodeRows_colSlice_of_colPrefix_succ F _ ℓ (rightChild γ) _ ihβ.2)
        (nodeRows_colPrefix_of_colPrefix_succ F _ ℓ (leftChild γ) _ ihα.2)
        (nodeRows_colPrefix_of_colPrefix_succ F _ ℓ (rightChild γ) _ ihβ.2) hK

/-- **Equivalence of subtree invertibility and nonrecursive factorizability**: every node
submatrix `T.nodeSubmatrix F.toMatrix ℓ j` across levels `0 ≤ ℓ ≤ L` is a unit iff every leaf
block `F.leafDiag α` and coupling matrix `nonrecCoupling F (nonrecFactorize F) ℓ γ` is a unit. -/
theorem isAllNodesInvertible_iff_isFactorizableHODLR (F : HODLRFactors T (fun _ _ ↦ r) R) :
    IsAllNodesInvertible F ↔ IsFactorizableHODLR F := by
  constructor
  · intro hInv; rw [isAllNodesInvertible_def] at hInv; rw [isFactorizableHODLR_def]
    have hbundle : ∀ (k d : ℕ) (hk : k ≤ L) (_hd : d = L - k) (hdL : d ≤ L) (γ : Fin (2 ^ d)),
        nodeRows T ⟨d, Nat.lt_succ_of_le hdL⟩ γ (colPrefix (nonrecFactorizeFrom F k hk) d hdL) =
          (T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ)⁻¹ *
            nodeRows T ⟨d, Nat.lt_succ_of_le hdL⟩ γ (colPrefix (concatLeftBases F) d hdL) := by
      intro k; induction k with
      | zero =>
          intro d hk hd hdL γ; have hd_eq : d = L := by omega
          subst hd_eq; rw [nonrecFactorizeFrom_zero]; exact leaf_prefix_invariant F γ
      | succ k ih =>
          intro d hk hd hdL γ; subst hd; set ℓ : Fin L := ⟨L - (k + 1), by omega⟩
          have hk_le : k ≤ L := by omega
          have hd_succ : ℓ.val + 1 = L - k := by dsimp only [ℓ]; omega
          have hα := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (leftChild γ)
          have hβ := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (rightChild γ)
          have hA₁ := hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
          have hA₂ := hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
          have hYα := nodeRows_colSlice_of_colPrefix_succ F _ ℓ (leftChild γ) _ hα
          have hYβ := nodeRows_colSlice_of_colPrefix_succ F _ ℓ (rightChild γ) _ hβ
          have hK := (isUnit_nodeSubmatrix_iff_nonrecCoupling F _ ℓ γ hA₁ hA₂ hYα hYβ).mp
            (hInv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ)
          rw [nonrecFactorizeFrom_succ]
          exact (nonrecFactorizeStep_prefix_eq_inv_mul F _ ℓ γ hA₁ hA₂ hYα hYβ
            (nodeRows_colPrefix_of_colPrefix_succ F _ ℓ (leftChild γ) _ hα)
            (nodeRows_colPrefix_of_colPrefix_succ F _ ℓ (rightChild γ) _ hβ) hK).2
    refine ⟨fun α ↦ ?_, fun ℓ γ ↦ ?_⟩
    · have hleaf : T.nodeSubmatrix F.toMatrix ⟨L, Nat.lt_succ_self L⟩ α = F.leafDiag α := by
        simpa [ClusterTree.leafBlock_def] using F.leafBlock_toMatrix α
      exact hleaf ▸ hInv ⟨L, Nat.lt_succ_self L⟩ α
    · set k := L - (ℓ.val + 1); have hk : k ≤ L := by omega
      have hα := hbundle k (ℓ.val + 1) hk (by omega) (Nat.succ_le_of_lt ℓ.isLt) (leftChild γ)
      have hβ := hbundle k (ℓ.val + 1) hk (by omega) (Nat.succ_le_of_lt ℓ.isLt) (rightChild γ)
      rw [nonrecCoupling_nonrecFactorize_eq_at_step F ℓ γ hk]
      exact (isUnit_nodeSubmatrix_iff_nonrecCoupling F (nonrecFactorizeFrom F k hk) ℓ γ
        (hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))
        (hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))
        (nodeRows_colSlice_of_colPrefix_succ F _ ℓ (leftChild γ) _ hα)
        (nodeRows_colSlice_of_colPrefix_succ F _ ℓ (rightChild γ) _ hβ)).mp
        (hInv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ)
  · intro hFac; rw [isAllNodesInvertible_def]; intro ℓ j
    exact (factorizeFrom_bundle_of_isFactorizable hFac (L - ℓ.val) ℓ.val
      (Nat.sub_le L ℓ.val) (by omega) (Nat.le_of_lt_succ ℓ.isLt) j).1

/-- Under `IsFactorizableHODLR F`, the full HODLR matrix `F.toMatrix` is a unit. -/
theorem isUnit_toMatrix_of_isFactorizableHODLR {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) : IsUnit F.toMatrix := by
  have hInv := (isAllNodesInvertible_iff_isFactorizableHODLR F).mpr hFac
  rw [← T.nodeSubmatrix_root_submatrix_rootEquiv F.toMatrix, isUnit_submatrix_equiv]
  rw [isAllNodesInvertible_def] at hInv; exact hInv 0 0

/-- **Downward prefix loop invariant of `nonrecFactorizeFrom`**: after `k ≤ L` bottom-up steps,
for every node `γ` at level `L - k`, the prefix `0 .. r(L - k) - 1` of `Y_big(I_γ, :)` equals
`(A_{L - k, γ})⁻¹ * U_big(I_γ, 0 .. r(L - k) - 1)`. -/
theorem nonrecFactorizeFrom_prefix_invariant {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (k : ℕ) (hk : k ≤ L) (γ : Fin (2 ^ (L - k))) :
    nodeRows T ⟨L - k, Nat.sub_lt_succ L k⟩ γ
        (colPrefix (nonrecFactorizeFrom F k hk) (L - k) (Nat.sub_le L k)) =
      (T.nodeSubmatrix F.toMatrix ⟨L - k, Nat.sub_lt_succ L k⟩ γ)⁻¹ *
        nodeRows T ⟨L - k, Nat.sub_lt_succ L k⟩ γ
          (colPrefix (concatLeftBases F) (L - k) (Nat.sub_le L k)) := by
  exact (factorizeFrom_bundle_of_isFactorizable hFac k (L - k) hk rfl (Nat.sub_le L k) γ).2

/-- **Column-slice characterization of `nonrecFactorize`**: under `IsFactorizableHODLR F`, for
every `ℓ : Fin L` and `α : Fin (2 ^ (ℓ.val + 1))`, slice `ℓ` of `nonrecFactorize F` on `I_α`
equals `(A_{ℓ + 1, α})⁻¹ * F.leftBasis ℓ α`. -/
theorem nonrecFactorize_colSlice_eq_inv_mul {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice (nonrecFactorize F) ℓ) =
      (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α)⁻¹ *
        F.leftBasis ℓ α := by
  have hk : L - (ℓ.val + 1) ≤ L := Nat.sub_le _ _
  rw [colSlice_nonrecFactorize_eq_from F ℓ hk]
  exact nodeRows_colSlice_of_colPrefix_succ F (nonrecFactorizeFrom F (L - (ℓ.val + 1)) hk) ℓ α _
    (factorizeFrom_bundle_of_isFactorizable hFac (L - (ℓ.val + 1)) (ℓ.val + 1) hk (by omega)
      (Nat.succ_le_of_lt ℓ.isLt) α).2

/-- Left-multiplying slice `ℓ` of `nonrecFactorize F` on `I_α` by `A_{ℓ + 1, α}` recovers
`F.leftBasis ℓ α`. -/
theorem mul_nonrecFactorize_colSlice_eq_leftBasis {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α *
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colSlice (nonrecFactorize F) ℓ) =
      F.leftBasis ℓ α := by
  have hInv := (isAllNodesInvertible_iff_isFactorizableHODLR F).mpr hFac
  rw [isAllNodesInvertible_def] at hInv
  rw [nonrecFactorize_colSlice_eq_inv_mul hFac ℓ α, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      (hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α)), Matrix.one_mul]

/-- Under `IsFactorizableHODLR F`, every coupling matrix `nonrecCoupling F (nonrecFactorize F) ℓ γ`
equals the exact analytical two-block coupling matrix built from `A_α⁻¹ U_α` and `A_β⁻¹ U_β`. -/
theorem nonrecCoupling_nonrecFactorize_eq {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    nonrecCoupling F (nonrecFactorize F) ℓ γ =
      couplingMatrix (nodeRightBasis F ℓ (leftChild γ))
        ((T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))⁻¹ *
          F.leftBasis ℓ (leftChild γ))
        (nodeRightBasis F ℓ (rightChild γ))
        ((T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))⁻¹ *
          F.leftBasis ℓ (rightChild γ)) := by
  rw [nonrecCoupling_def, nonrecFactorize_colSlice_eq_inv_mul hFac ℓ (leftChild γ),
    nonrecFactorize_colSlice_eq_inv_mul hFac ℓ (rightChild γ)]

end FactorizationInvariants

/-! ### 3. Solution stage loop invariant and exactness of nonrecursive and GPU solvers -/

section SolutionInvariants
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]

private lemma solveFrom_step_invariant {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (b : Fin N → R) :
    ∀ (k d : ℕ) (hk : k ≤ L) (_hd : d = L - k) (hdL : d ≤ L) (γ : Fin (2 ^ d)),
      nodeVec T ⟨d, Nat.lt_succ_of_le hdL⟩ γ (nonrecSolveFrom F (nonrecFactorize F) b k hk) =
        (T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ)⁻¹ *ᵥ
          nodeVec T ⟨d, Nat.lt_succ_of_le hdL⟩ γ b := by
  have hInv := (isAllNodesInvertible_iff_isFactorizableHODLR F).mpr hFac
  rw [isAllNodesInvertible_def] at hInv; have hFac' := hFac; rw [isFactorizableHODLR_def] at hFac'
  intro k; induction k with
  | zero =>
      intro d hk hd hdL γ; have hd_eq : d = L := by omega
      subst hd_eq
      have hleaf : T.nodeSubmatrix F.toMatrix ⟨d, Nat.lt_succ_of_le hdL⟩ γ = F.leafDiag γ := by
        simpa [ClusterTree.leafBlock_def] using F.leafBlock_toMatrix γ
      rw [nonrecSolveFrom_zero, hleaf, nodeVec_nonrecSolveLeaf]
  | succ k ih =>
      intro d hk hd hdL γ; subst hd; set ℓ : Fin L := ⟨L - (k + 1), by omega⟩
      have hk_le : k ≤ L := (by omega); have hd_succ : ℓ.val + 1 = L - k := by dsimp only [ℓ]; omega
      set x := nonrecSolveFrom F (nonrecFactorize F) b k hk_le; set e := T.childrenEquiv ℓ.isLt γ
      set Aγ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
      set A₁ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
      set A₂ := T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
      set U₁ := F.leftBasis ℓ (leftChild γ); set U₂ := F.leftBasis ℓ (rightChild γ)
      set V₁ := nodeRightBasis F ℓ (leftChild γ); set V₂ := nodeRightBasis F ℓ (rightChild γ)
      set b₁ := nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) b
      set b₂ := nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) b
      have hxα := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (leftChild γ)
      have hxβ := ih (ℓ.val + 1) hk_le hd_succ (Nat.succ_le_of_lt ℓ.isLt) (rightChild γ)
      have hK' : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)) := by
        simpa [nonrecCoupling_nonrecFactorize_eq hFac ℓ γ] using hFac'.2 ℓ γ
      have hw : nonrecSolveWeights F (nonrecFactorize F) ℓ γ x =
          twoBlockCoupleSolve V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂) (A₁⁻¹ *ᵥ b₁) (A₂⁻¹ *ᵥ b₂) := by
        rw [nonrecSolveWeights_def, nonrecCoupling_nonrecFactorize_eq hFac ℓ γ, hxα, hxβ,
          twoBlockCoupleSolve_eq_inv_coupling_mulVec]
      have hlhs : nodeVec T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ
            (nonrecSolveStep F (nonrecFactorize F) ℓ x) ∘ e =
          twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ := by
        rw [nodeVec_comp_childrenEquiv, nodeVec_nonrecSolveStep_left,
          nodeVec_nonrecSolveStep_right, hxα, hxβ,
          nonrecFactorize_colSlice_eq_inv_mul hFac ℓ (leftChild γ),
          nonrecFactorize_colSlice_eq_inv_mul hFac ℓ (rightChild γ), hw, twoBlockSolve_def]
      have hrhs : twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
          (Aγ⁻¹ *ᵥ nodeVec T ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ b) ∘ e := by
        rw [twoBlockSolve_eq_inv_mulVec
            (hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))
            (hInv ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)) hK' b₁ b₂,
          ← nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix F ℓ γ,
          (nodeVec_comp_childrenEquiv T ℓ γ b).symm, inv_submatrix_equiv Aγ e,
          submatrix_equiv_mulVec_comp]
      rw [nonrecSolveFrom_succ]; ext z
      simpa [Function.comp_apply, e.apply_symm_apply] using congrFun (hlhs.trans hrhs) (e.symm z)

/-- **Loop invariant of `nonrecSolveFrom`**: under `IsFactorizableHODLR F`, after `k ≤ L`
bottom-up solution steps, every node subvector at level `L - k` equals
`(A_{L - k, γ})⁻¹ *ᵥ b(I_{L - k, γ})`. -/
theorem nonrecSolveFrom_invariant {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (b : Fin N → R) (k : ℕ) (hk : k ≤ L)
    (γ : Fin (2 ^ (L - k))) :
    nodeVec T ⟨L - k, Nat.sub_lt_succ L k⟩ γ (nonrecSolveFrom F (nonrecFactorize F) b k hk) =
      (T.nodeSubmatrix F.toMatrix ⟨L - k, Nat.sub_lt_succ L k⟩ γ)⁻¹ *ᵥ
        nodeVec T ⟨L - k, Nat.sub_lt_succ L k⟩ γ b := by
  exact solveFrom_step_invariant hFac b k (L - k) hk rfl (Nat.sub_le L k) γ

/-- **Exact correctness of the nonrecursive HODLR solver**: under `IsFactorizableHODLR F`,
`nonrecSolve F (nonrecFactorize F) b` solves `F.toMatrix *ᵥ x = b` via `F.toMatrix⁻¹ *ᵥ b`. -/
theorem nonrecSolve_spec {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (b : Fin N → R) :
    F.toMatrix *ᵥ nonrecSolve F (nonrecFactorize F) b = b ∧
      nonrecSolve F (nonrecFactorize F) b = F.toMatrix⁻¹ *ᵥ b := by
  have hF : IsUnit F.toMatrix := isUnit_toMatrix_of_isFactorizableHODLR hFac
  have hroot0 : nodeVec T 0 0 (nonrecSolve F (nonrecFactorize F) b) =
      (T.nodeSubmatrix F.toMatrix 0 0)⁻¹ *ᵥ nodeVec T 0 0 b := by
    rw [nonrecSolve_def]
    exact solveFrom_step_invariant hFac b L 0 le_rfl (Nat.sub_self L).symm (Nat.zero_le L) 0
  have hn (v : Fin N → R) : nodeVec T 0 0 v = v ∘ T.rootEquiv := by ext x; simp
  rw [hn, hn] at hroot0
  have hinv_eq : nonrecSolve F (nonrecFactorize F) b = F.toMatrix⁻¹ *ᵥ b := by
    have hsub : F.toMatrix⁻¹ =
        (T.nodeSubmatrix F.toMatrix 0 0)⁻¹.submatrix T.rootEquiv.symm T.rootEquiv.symm := by
      rw [← inv_submatrix_equiv, T.nodeSubmatrix_root_submatrix_rootEquiv]
    have hm := submatrix_equiv_mulVec_comp (T.nodeSubmatrix F.toMatrix 0 0)⁻¹
      T.rootEquiv.symm (b ∘ T.rootEquiv)
    have hbr : (b ∘ T.rootEquiv) ∘ T.rootEquiv.symm = b := by ext i; simp
    rw [hbr] at hm; rw [hsub, hm, ← hroot0]; ext i; simp
  refine ⟨?_, hinv_eq⟩
  rw [hinv_eq, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec]

/-- **Equivalence of nonrecursive and recursive HODLR solvers**: under `IsFactorizableHODLR F`,
`nonrecSolve F (nonrecFactorize F) b` equals `recursiveSolve F b` for every right-hand side `b`. -/
theorem nonrecSolve_eq_recursiveSolve {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (b : Fin N → R) :
    nonrecSolve F (nonrecFactorize F) b = recursiveSolve F b := by
  have hInv := (isAllNodesInvertible_iff_isFactorizableHODLR F).mpr hFac
  rw [(nonrecSolve_spec hFac b).2, (recursiveSolve_spec hInv b).2]

/-- **Exact correctness of the batched GPU HODLR solver**: under `IsFactorizableHODLR F`,
`gpuSolve F (gpuFactorize F) b` solves `F.toMatrix *ᵥ x = b` and equals `F.toMatrix⁻¹ *ᵥ b`. -/
theorem gpuSolve_spec {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) (b : Fin N → R) :
    F.toMatrix *ᵥ gpuSolve F (gpuFactorize F) b = b ∧
      gpuSolve F (gpuFactorize F) b = F.toMatrix⁻¹ *ᵥ b := by
  rw [gpuFactorize_eq_nonrecFactorize, gpuSolve_eq_nonrecSolve]; exact nonrecSolve_spec hFac b

end SolutionInvariants

/-! ### 4. Sharpness counterexample: invertible leaves with singular coupling matrix -/

section SingularCouplingCounterexample

private def singularCouplingFactors :
    HODLRFactors (uniformClusterTree 1 1 Nat.one_pos) (fun _ _ ↦ 1) ℝ :=
  HODLRFactors.ofUniform
    (fun α ↦ (1 : Matrix ((uniformClusterTree 1 1 Nat.one_pos).nodes ⟨1, Nat.lt_succ_self 1⟩ α)
      ((uniformClusterTree 1 1 Nat.one_pos).nodes ⟨1, Nat.lt_succ_self 1⟩ α) ℝ))
    (fun _ _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ ↦ Matrix.of fun _ _ ↦ 1)

private lemma toMatrix_singularCouplingFactors :
    singularCouplingFactors.toMatrix = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  symm; apply HODLRFactors.eq_toMatrix_of_representsOffDiag
  rw [HODLRFactors.representsOffDiag_def]; refine ⟨fun α ↦ ?_, fun ℓ α ↦ ?_⟩
  · ext ⟨xv, hx⟩ ⟨yv, hy⟩
    rw [ClusterTree.leafBlock_apply, singularCouplingFactors, HODLRFactors.ofUniform_leafDiag]
    rw [uniformClusterTree_nodes, mem_uniformClusterNodes_iff] at hx hy
    have hxy : xv = yv := by simp at hx hy; omega
    subst hxy; simp
  · ext x y; rw [ClusterTree.offDiagBlock_apply, singularCouplingFactors,
      HODLRFactors.ofUniform_leftBasis, HODLRFactors.ofUniform_rightBasis, Matrix.mul_apply]; simp

/-- **Sharpness of the coupling-invertibility hypothesis in `IsFactorizableHODLR`**: there exists
a `1`-level (`L = 1, m = 1, N = 2, r = 1`) real HODLR factorization `F` with unit leaf blocks `1`,
singular `nonrecCoupling F (nonrecFactorize F) 0 0` (`¬ IsFactorizableHODLR F`), singular
`F.toMatrix = !![1, 1; 1, 1]`, and no solution `x : Fin 2 → ℝ` to `F.toMatrix *ᵥ x = ![1, 0]`. -/
theorem exists_singular_coupling_counterexample :
    ∃ F : HODLRFactors (uniformClusterTree 1 1 Nat.one_pos) (fun _ _ ↦ 1) ℝ,
      F.toMatrix = !![(1 : ℝ), 1; 1, 1] ∧ (∀ α : Fin (2 ^ 1), IsUnit (F.leafDiag α)) ∧
      ¬ IsUnit (nonrecCoupling F (nonrecFactorize F) 0 0) ∧ ¬ IsFactorizableHODLR F ∧
      ¬ IsUnit F.toMatrix ∧ ∃ b : Fin 2 → ℝ, ∀ x : Fin 2 → ℝ, F.toMatrix *ᵥ x ≠ b := by
  have hleaves : ∀ α : Fin (2 ^ 1), IsUnit (singularCouplingFactors.leafDiag α) := fun α ↦ by
    rw [singularCouplingFactors, HODLRFactors.ofUniform_leafDiag]; exact isUnit_one
  have hno_sol : ∀ x : Fin 2 → ℝ, singularCouplingFactors.toMatrix *ᵥ x ≠ ![(1 : ℝ), 0] := by
    intro x hx; rw [toMatrix_singularCouplingFactors] at hx
    have h0 := congrFun hx 0; have h1 := congrFun hx 1
    simp only [mulVec, dotProduct, Matrix.of_apply, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hsum : (∑ j : Fin (1 * 2 ^ 1), x j) = x 0 + x 1 := Fin.sum_univ_two x
    rw [hsum] at h0 h1; linarith
  have hnot_fac : ¬ IsFactorizableHODLR singularCouplingFactors :=
    fun hFac ↦ hno_sol _ (nonrecSolve_spec hFac ![(1 : ℝ), 0]).1
  refine ⟨singularCouplingFactors, ?_, hleaves, ?_, hnot_fac, ?_, ![(1 : ℝ), 0], hno_sol⟩
  · rw [toMatrix_singularCouplingFactors]; ext i j
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals rfl
  · intro hK0; apply hnot_fac; rw [isFactorizableHODLR_def]; refine ⟨hleaves, fun ℓ γ ↦ ?_⟩
    obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
    have hγ : γ = 0 := by ext; have h := γ.isLt; simp at h ⊢
    subst hγ; exact hK0
  · intro hU; refine hno_sol (singularCouplingFactors.toMatrix⁻¹ *ᵥ ![(1 : ℝ), 0]) ?_
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU), one_mulVec]

end SingularCouplingCounterexample

end Papers.arxiv_2208_06290
