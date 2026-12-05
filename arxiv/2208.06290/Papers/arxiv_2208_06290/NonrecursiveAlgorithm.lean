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

public import Papers.arxiv_2208_06290.Defs

/-!
# Nonrecursive HODLR Factorization and Solution Stages (Algorithms 1 & 2)

Nonrecursive factorization and solution stage definitions and single-step structural lemmas for
Chao Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with Hierarchically
Off-Diagonal Low-Rank Approximations* (`arXiv:2208.06290v1`), Section III.B:

1. **Algorithm 1**: leaf initialization `nonrecFactorizeLeaf`, parent coupling
   matrices `nonrecCoupling`, coupling weights `nonrecFactorizeWeights`, bottom-up level updates
   `nonrecFactorizeStep` (Equations `(e:node1)`–`(e:node2)`), and full pass `nonrecFactorize`.
2. **Algorithm 2**: leaf solve `nonrecSolveLeaf`, parent coupling solve vector
   `nonrecSolveWeights`, bottom-up level updates `nonrecSolveStep` (Equations
   `(e:node3)`–`(e:node4)`), and full pass `nonrecSolve`.
3. **Invertibility predicates**: `IsAllNodesInvertible` and `IsFactorizableHODLR`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06290.nonrecFactorizeLeaf`, `Papers.arxiv_2208_06290.nonrecCoupling`,
  `Papers.arxiv_2208_06290.nonrecFactorizeWeights`,
  `Papers.arxiv_2208_06290.nonrecFactorizeStep`,
  `Papers.arxiv_2208_06290.nonrecFactorizeFrom`, `Papers.arxiv_2208_06290.nonrecFactorize`.
- `Papers.arxiv_2208_06290.nonrecSolveLeaf`, `Papers.arxiv_2208_06290.nonrecSolveWeights`,
  `Papers.arxiv_2208_06290.nonrecSolveStep`, `Papers.arxiv_2208_06290.nonrecSolveFrom`,
  `Papers.arxiv_2208_06290.nonrecSolve`.
- `Papers.arxiv_2208_06290.IsAllNodesInvertible`,
  `Papers.arxiv_2208_06290.IsFactorizableHODLR`.

## Source correspondence

- `main.tex` (`arXiv:2208.06290v1`):
  - Algorithm 1 (`\label{a:fact}`, lines 876–944) and Equations `\label{e:node1}`–`\label{e:node2}`:
    `nonrecFactorizeLeaf`, `nonrecCoupling`, `nonrecFactorizeWeights`, `nonrecFactorizeStep`,
    `nonrecFactorizeFrom`, `nonrecFactorize`.
  - Algorithm 2 (`\label{a:solve}`, lines 948–1006) and Equations
    `\label{e:node3}`–`\label{e:node4}`: `nonrecSolveLeaf`, `nonrecSolveWeights`,
    `nonrecSolveStep`, `nonrecSolveFrom`, `nonrecSolve`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section III.D complexity notes).
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

section NonrecursiveAlgorithms

/-- Leaf-level initialization of Algorithm 1 (lines 1–5 of `\label{a:fact}`): initializes
`Y_big := U_big` and applies `(F.leafDiag α)⁻¹` to each leaf row block `Y_big(I_{L, α}, :)`. -/
noncomputable def nonrecFactorizeLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) : Matrix (Fin N) (Fin (L * r)) R :=
  fun i c ↦
    let α := T.nodeAt ⟨L, Nat.lt_succ_self L⟩ i
    ((F.leafDiag α)⁻¹ * nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (concatLeftBases F))
      ⟨i, T.mem_nodes_nodeAt ⟨L, Nat.lt_succ_self L⟩ i⟩ c

theorem nonrecFactorizeLeaf_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    nonrecFactorizeLeaf F = fun i c ↦
      let α := T.nodeAt ⟨L, Nat.lt_succ_self L⟩ i
      ((F.leafDiag α)⁻¹ * nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (concatLeftBases F))
        ⟨i, T.mem_nodes_nodeAt ⟨L, Nat.lt_succ_self L⟩ i⟩ c := by rfl

@[simp, grind =]
theorem nodeRows_nonrecFactorizeLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (α : Fin (2 ^ L)) :
    nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (nonrecFactorizeLeaf F) =
      (F.leafDiag α)⁻¹ * nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (concatLeftBases F) := by
  ext x c
  rw [nodeRows_apply, nonrecFactorizeLeaf_def]
  have hα : T.nodeAt ⟨L, Nat.lt_succ_self L⟩ x.val = α := (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ L)) (hmem : x.val ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ β),
      β = α →
      ((F.leafDiag β)⁻¹ * nodeRows T ⟨L, Nat.lt_succ_self L⟩ β (concatLeftBases F))
        ⟨x.val, hmem⟩ c =
      ((F.leafDiag α)⁻¹ * nodeRows T ⟨L, Nat.lt_succ_self L⟩ α (concatLeftBases F)) x c := by
    intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt _ x.val) hα

/-- Coupling matrix `K_{ℓ, γ}` formed at level `ℓ : Fin L` and parent node `γ : Fin (2 ^ ℓ.val)`
during Algorithm 1 from the current `Y_big` matrix. -/
noncomputable def nonrecCoupling {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [Semiring R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R :=
  couplingMatrix (nodeRightBasis F ℓ (leftChild γ))
    (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ))
    (nodeRightBasis F ℓ (rightChild γ))
    (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ))

theorem nonrecCoupling_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [Semiring R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    nonrecCoupling F Y ℓ γ =
      couplingMatrix (nodeRightBasis F ℓ (leftChild γ))
        (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ))
        (nodeRightBasis F ℓ (rightChild γ))
        (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ)) := by rfl

/-- Parent-node coupling solve matrix `W = K_{ℓ, γ}⁻¹ * [V_αᴴ Z_α; V_βᴴ Z_β]` in Algorithm 1. -/
noncomputable def nonrecFactorizeWeights {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    Matrix (Fin r ⊕ Fin r) (Fin (ℓ.val * r)) R :=
  let α := leftChild γ
  let β := rightChild γ
  let Zα := nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α (colPrefix Y ℓ.val ℓ.isLt.le)
  let Zβ := nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β (colPrefix Y ℓ.val ℓ.isLt.le)
  (nonrecCoupling F Y ℓ γ)⁻¹ * stackRows ((nodeRightBasis F ℓ α)ᴴ * Zα)
    ((nodeRightBasis F ℓ β)ᴴ * Zβ)

theorem nonrecFactorizeWeights_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)) :
    nonrecFactorizeWeights F Y ℓ γ =
      (nonrecCoupling F Y ℓ γ)⁻¹ *
        stackRows
          ((nodeRightBasis F ℓ (leftChild γ))ᴴ *
            nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
              (colPrefix Y ℓ.val ℓ.isLt.le))
          ((nodeRightBasis F ℓ (rightChild γ))ᴴ *
            nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
              (colPrefix Y ℓ.val ℓ.isLt.le)) := by rfl

/-- One bottom-up level step `ℓ : Fin L` of Algorithm 1 (lines 7–13 of `\label{a:fact}`). -/
noncomputable def nonrecFactorizeStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) : Matrix (Fin N) (Fin (L * r)) R :=
  fun i c ↦
    if hc : c.val < ℓ.val * r then
      let γ := T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ i
      let W := nonrecFactorizeWeights F Y ℓ γ
      match (T.childrenEquiv ℓ.isLt γ).symm
          ⟨i, T.mem_nodes_nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ i⟩ with
      | Sum.inl u =>
          Y i c -
            (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *
              W.submatrix Sum.inl id) u ⟨c.val, hc⟩
      | Sum.inr v =>
          Y i c -
            (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *
              W.submatrix Sum.inr id) v ⟨c.val, hc⟩
    else
      Y i c

theorem nonrecFactorizeStep_of_ge {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (i : Fin N) (c : Fin (L * r))
    (hc : ℓ.val * r ≤ c.val) :
    nonrecFactorizeStep F ℓ Y i c = Y i c := by
  dsimp only [nonrecFactorizeStep]
  split_ifs with hlt
  · omega
  · rfl

/-- Column slices `m : Fin L` with `ℓ ≤ m` are left untouched by `nonrecFactorizeStep F ℓ Y`. -/
theorem colSlice_nonrecFactorizeStep_of_ge {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ m : Fin L)
    (hm : ℓ.val ≤ m.val) (Y : Matrix (Fin N) (Fin (L * r)) R) :
    colSlice (nonrecFactorizeStep F ℓ Y) m = colSlice Y m := by
  ext i k
  rw [colSlice_apply, colSlice_apply]
  apply nonrecFactorizeStep_of_ge
  have hval : (finProdFinEquiv (m, k)).val = k.val + r * m.val := rfl
  rw [hval]
  nlinarith [Nat.mul_le_mul_left r hm]

/-- Left-child prefix update formula for `nonrecFactorizeStep` (Equation `(e:node2)` top half). -/
theorem nodeRows_colPrefix_nonrecFactorizeStep_left {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (γ : Fin (2 ^ ℓ.val)) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
        (colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le) =
      nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
          (colPrefix Y ℓ.val ℓ.isLt.le) -
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *
          (nonrecFactorizeWeights F Y ℓ γ).submatrix Sum.inl id := by
  ext x c
  rw [nodeRows_apply, colPrefix_apply]
  dsimp only [nonrecFactorizeStep]
  split_ifs with hc
  · have hx_par : x.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ :=
      by simpa using T.subset_parent ℓ.isLt (leftChild γ) x.property
    have hγ : T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ x.val = γ :=
      (T.nodeAt_eq_iff).mpr hx_par
    have hgoal :
        ∀ (γ' : Fin (2 ^ ℓ.val)) (hmem : x.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ'),
          γ' = γ →
          (match (T.childrenEquiv ℓ.isLt γ').symm ⟨x.val, hmem⟩ with
           | Sum.inl u =>
               Y x.val (Fin.castLE (Nat.mul_le_mul_right r ℓ.isLt.le) c) -
                 (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ') (colSlice Y ℓ) *
                   (nonrecFactorizeWeights F Y ℓ γ').submatrix Sum.inl id) u c
           | Sum.inr v =>
               Y x.val (Fin.castLE (Nat.mul_le_mul_right r ℓ.isLt.le) c) -
                 (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ') (colSlice Y ℓ) *
                   (nonrecFactorizeWeights F Y ℓ γ').submatrix Sum.inr id) v c) =
          (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)
              (colPrefix Y ℓ.val ℓ.isLt.le) -
            nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *
              (nonrecFactorizeWeights F Y ℓ γ).submatrix Sum.inl id) x c := by
      intro γ' hmem hγ'
      subst hγ'
      have hsymm : (T.childrenEquiv ℓ.isLt γ').symm ⟨x.val, hmem⟩ = Sum.inl x := by
        apply (T.childrenEquiv ℓ.isLt γ').injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (T.childrenEquiv_inl_val ℓ.isLt γ' x).symm
      simp [hsymm]
    exact hgoal _ (T.mem_nodes_nodeAt _ x.val) hγ
  · exact absurd c.isLt hc

/-- Right-child prefix update formula for `nonrecFactorizeStep` (Equation `(e:node2)` bottom). -/
theorem nodeRows_colPrefix_nonrecFactorizeStep_right {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (γ : Fin (2 ^ ℓ.val)) :
    nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
        (colPrefix (nonrecFactorizeStep F ℓ Y) ℓ.val ℓ.isLt.le) =
      nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
          (colPrefix Y ℓ.val ℓ.isLt.le) -
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *
          (nonrecFactorizeWeights F Y ℓ γ).submatrix Sum.inr id := by
  ext y c
  rw [nodeRows_apply, colPrefix_apply]
  dsimp only [nonrecFactorizeStep]
  split_ifs with hc
  · have hy_par : y.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ :=
      by simpa using T.subset_parent ℓ.isLt (rightChild γ) y.property
    have hγ : T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ y.val = γ :=
      (T.nodeAt_eq_iff).mpr hy_par
    have hgoal :
        ∀ (γ' : Fin (2 ^ ℓ.val)) (hmem : y.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ'),
          γ' = γ →
          (match (T.childrenEquiv ℓ.isLt γ').symm ⟨y.val, hmem⟩ with
           | Sum.inl u =>
               Y y.val (Fin.castLE (Nat.mul_le_mul_right r ℓ.isLt.le) c) -
                 (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ') (colSlice Y ℓ) *
                   (nonrecFactorizeWeights F Y ℓ γ').submatrix Sum.inl id) u c
           | Sum.inr v =>
               Y y.val (Fin.castLE (Nat.mul_le_mul_right r ℓ.isLt.le) c) -
                 (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ') (colSlice Y ℓ) *
                   (nonrecFactorizeWeights F Y ℓ γ').submatrix Sum.inr id) v c) =
          (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)
              (colPrefix Y ℓ.val ℓ.isLt.le) -
            nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *
              (nonrecFactorizeWeights F Y ℓ γ).submatrix Sum.inr id) y c := by
      intro γ' hmem hγ'
      subst hγ'
      have hsymm : (T.childrenEquiv ℓ.isLt γ').symm ⟨y.val, hmem⟩ = Sum.inr y := by
        apply (T.childrenEquiv ℓ.isLt γ').injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (T.childrenEquiv_inr_val ℓ.isLt γ' y).symm
      simp [hsymm]
    exact hgoal _ (T.mem_nodes_nodeAt _ y.val) hγ
  · exact absurd c.isLt hc

/-- Execute `k` bottom-up level steps (`L - 1, ..., L - k`) of Algorithm 1. -/
noncomputable def nonrecFactorizeFrom {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    (k : ℕ) → k ≤ L → Matrix (Fin N) (Fin (L * r)) R
  | 0, _ => nonrecFactorizeLeaf F
  | k + 1, hk =>
      nonrecFactorizeStep F ⟨L - (k + 1), by omega⟩ (nonrecFactorizeFrom F k (by omega))

@[simp, grind =]
theorem nonrecFactorizeFrom_zero {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (h0 : 0 ≤ L) :
    nonrecFactorizeFrom F 0 h0 = nonrecFactorizeLeaf F := by rfl

@[simp, grind =]
theorem nonrecFactorizeFrom_succ {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (k : ℕ) (hk : k + 1 ≤ L) :
    nonrecFactorizeFrom F (k + 1) hk =
      nonrecFactorizeStep F ⟨L - (k + 1), by omega⟩ (nonrecFactorizeFrom F k (by omega)) := by rfl

/-- **Algorithm 1**: Full nonrecursive factorization stage producing `Y_big`. -/
noncomputable def nonrecFactorize {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    Matrix (Fin N) (Fin (L * r)) R :=
  nonrecFactorizeFrom F L le_rfl

theorem nonrecFactorize_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    nonrecFactorize F = nonrecFactorizeFrom F L le_rfl := by rfl

/-- Leaf-level initialization of Algorithm 2 (lines 1–5 of `\label{a:solve}`). -/
noncomputable def nonrecSolveLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) : Fin N → R :=
  fun i ↦
    let α := T.nodeAt ⟨L, Nat.lt_succ_self L⟩ i
    ((F.leafDiag α)⁻¹ *ᵥ nodeVec T ⟨L, Nat.lt_succ_self L⟩ α b)
      ⟨i, T.mem_nodes_nodeAt ⟨L, Nat.lt_succ_self L⟩ i⟩

theorem nonrecSolveLeaf_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) :
    nonrecSolveLeaf F b = fun i ↦
      let α := T.nodeAt ⟨L, Nat.lt_succ_self L⟩ i
      ((F.leafDiag α)⁻¹ *ᵥ nodeVec T ⟨L, Nat.lt_succ_self L⟩ α b)
        ⟨i, T.mem_nodes_nodeAt ⟨L, Nat.lt_succ_self L⟩ i⟩ := by rfl

@[simp, grind =]
theorem nodeVec_nonrecSolveLeaf {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) (α : Fin (2 ^ L)) :
    nodeVec T ⟨L, Nat.lt_succ_self L⟩ α (nonrecSolveLeaf F b) =
      (F.leafDiag α)⁻¹ *ᵥ nodeVec T ⟨L, Nat.lt_succ_self L⟩ α b := by
  ext x
  rw [nodeVec_apply, nonrecSolveLeaf_def]
  have hα : T.nodeAt ⟨L, Nat.lt_succ_self L⟩ x.val = α := (T.nodeAt_eq_iff).mpr x.property
  have hgen : ∀ (β : Fin (2 ^ L)) (hmem : x.val ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ β),
      β = α →
      ((F.leafDiag β)⁻¹ *ᵥ nodeVec T ⟨L, Nat.lt_succ_self L⟩ β b) ⟨x.val, hmem⟩ =
      ((F.leafDiag α)⁻¹ *ᵥ nodeVec T ⟨L, Nat.lt_succ_self L⟩ α b) x := by
    intro β hmem hβ; subst hβ; rfl
  exact hgen _ (T.mem_nodes_nodeAt _ x.val) hα

/-- Parent-node coupling solve vector `w = K_{ℓ, γ}⁻¹ *ᵥ [V_αᴴ x_α; V_βᴴ x_β]` in Algorithm 2. -/
noncomputable def nonrecSolveWeights {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val))
    (x : Fin N → R) : Fin r ⊕ Fin r → R :=
  let α := leftChild γ
  let β := rightChild γ
  (nonrecCoupling F Y ℓ γ)⁻¹ *ᵥ
    Sum.elim
      ((nodeRightBasis F ℓ α)ᴴ *ᵥ nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α x)
      ((nodeRightBasis F ℓ β)ᴴ *ᵥ nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β x)

theorem nonrecSolveWeights_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val))
    (x : Fin N → R) :
    nonrecSolveWeights F Y ℓ γ x =
      (nonrecCoupling F Y ℓ γ)⁻¹ *ᵥ
        Sum.elim
          ((nodeRightBasis F ℓ (leftChild γ))ᴴ *ᵥ
            nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) x)
          ((nodeRightBasis F ℓ (rightChild γ))ᴴ *ᵥ
            nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) x) := by rfl

/-- One bottom-up level step `ℓ : Fin L` of Algorithm 2 (lines 6–12 of `\label{a:solve}`). -/
noncomputable def nonrecSolveStep {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) : Fin N → R :=
  fun i ↦
    let γ := T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ i
    let w := nonrecSolveWeights F Y ℓ γ x
    match (T.childrenEquiv ℓ.isLt γ).symm
        ⟨i, T.mem_nodes_nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ i⟩ with
    | Sum.inl u =>
        x i -
          (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *ᵥ
            (w ∘ Sum.inl)) u
    | Sum.inr v =>
        x i -
          (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *ᵥ
            (w ∘ Sum.inr)) v

/-- Left-child subvector update formula for `nonrecSolveStep` (Equation `(e:node4)` top half). -/
theorem nodeVec_nonrecSolveStep_left {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) (γ : Fin (2 ^ ℓ.val)) :
    nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (nonrecSolveStep F Y ℓ x) =
      nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) x -
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *ᵥ
          (nonrecSolveWeights F Y ℓ γ x ∘ Sum.inl) := by
  ext u
  rw [nodeVec_apply]
  dsimp only [nonrecSolveStep]
  have hu_par : u.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ :=
    by simpa using T.subset_parent ℓ.isLt (leftChild γ) u.property
  have hγ : T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ u.val = γ :=
    (T.nodeAt_eq_iff).mpr hu_par
  have hgoal :
      ∀ (γ' : Fin (2 ^ ℓ.val)) (hmem : u.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ'),
        γ' = γ →
        (match (T.childrenEquiv ℓ.isLt γ').symm ⟨u.val, hmem⟩ with
         | Sum.inl p =>
             x u.val -
               (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ') (colSlice Y ℓ) *ᵥ
                 (nonrecSolveWeights F Y ℓ γ' x ∘ Sum.inl)) p
         | Sum.inr q =>
             x u.val -
               (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ') (colSlice Y ℓ) *ᵥ
                 (nonrecSolveWeights F Y ℓ γ' x ∘ Sum.inr)) q) =
        (nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) x -
          nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ) (colSlice Y ℓ) *ᵥ
            (nonrecSolveWeights F Y ℓ γ x ∘ Sum.inl)) u := by
    intro γ' hmem hγ'
    subst hγ'
    have hsymm : (T.childrenEquiv ℓ.isLt γ').symm ⟨u.val, hmem⟩ = Sum.inl u := by
      apply (T.childrenEquiv ℓ.isLt γ').injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (T.childrenEquiv_inl_val ℓ.isLt γ' u).symm
    simp [hsymm]
  exact hgoal _ (T.mem_nodes_nodeAt _ u.val) hγ

/-- Right-child subvector update formula for `nonrecSolveStep` (Equation `(e:node4)` bottom). -/
theorem nodeVec_nonrecSolveStep_right {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (ℓ : Fin L) (x : Fin N → R) (γ : Fin (2 ^ ℓ.val)) :
    nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (nonrecSolveStep F Y ℓ x) =
      nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) x -
        nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *ᵥ
          (nonrecSolveWeights F Y ℓ γ x ∘ Sum.inr) := by
  ext v
  rw [nodeVec_apply]
  dsimp only [nonrecSolveStep]
  have hv_par : v.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ :=
    by simpa using T.subset_parent ℓ.isLt (rightChild γ) v.property
  have hγ : T.nodeAt ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ v.val = γ :=
    (T.nodeAt_eq_iff).mpr hv_par
  have hgoal :
      ∀ (γ' : Fin (2 ^ ℓ.val)) (hmem : v.val ∈ T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ'),
        γ' = γ →
        (match (T.childrenEquiv ℓ.isLt γ').symm ⟨v.val, hmem⟩ with
         | Sum.inl p =>
             x v.val -
               (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ') (colSlice Y ℓ) *ᵥ
                 (nonrecSolveWeights F Y ℓ γ' x ∘ Sum.inl)) p
         | Sum.inr q =>
             x v.val -
               (nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ') (colSlice Y ℓ) *ᵥ
                 (nonrecSolveWeights F Y ℓ γ' x ∘ Sum.inr)) q) =
        (nodeVec T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) x -
          nodeRows T ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ) (colSlice Y ℓ) *ᵥ
            (nonrecSolveWeights F Y ℓ γ x ∘ Sum.inr)) v := by
    intro γ' hmem hγ'
    subst hγ'
    have hsymm : (T.childrenEquiv ℓ.isLt γ').symm ⟨v.val, hmem⟩ = Sum.inr v := by
      apply (T.childrenEquiv ℓ.isLt γ').injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (T.childrenEquiv_inr_val ℓ.isLt γ' v).symm
    simp [hsymm]
  exact hgoal _ (T.mem_nodes_nodeAt _ v.val) hγ

/-- Execute `k` bottom-up level steps (`L - 1, ..., L - k`) of Algorithm 2. -/
noncomputable def nonrecSolveFrom {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) :
    (k : ℕ) → k ≤ L → (Fin N → R)
  | 0, _ => nonrecSolveLeaf F b
  | k + 1, hk =>
      nonrecSolveStep F Y ⟨L - (k + 1), by omega⟩ (nonrecSolveFrom F Y b k (by omega))

@[simp, grind =]
theorem nonrecSolveFrom_zero {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) (h0 : 0 ≤ L) :
    nonrecSolveFrom F Y b 0 h0 = nonrecSolveLeaf F b := by rfl

@[simp, grind =]
theorem nonrecSolveFrom_succ {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) (k : ℕ) (hk : k + 1 ≤ L) :
    nonrecSolveFrom F Y b (k + 1) hk =
      nonrecSolveStep F Y ⟨L - (k + 1), by omega⟩ (nonrecSolveFrom F Y b k (by omega)) := by rfl

/-- **Algorithm 2**: Full nonrecursive solution stage returning `x`. -/
noncomputable def nonrecSolve {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) : Fin N → R :=
  nonrecSolveFrom F Y b L le_rfl

theorem nonrecSolve_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R)
    (Y : Matrix (Fin N) (Fin (L * r)) R) (b : Fin N → R) :
    nonrecSolve F Y b = nonrecSolveFrom F Y b L le_rfl := by rfl

/-- All node submatrices `T.nodeSubmatrix F.toMatrix ℓ j` across levels `0 ≤ ℓ ≤ L` are units. -/
def IsAllNodesInvertible {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [Star R] (F : HODLRFactors T (fun _ _ ↦ r) R) : Prop :=
  ∀ (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)), IsUnit (T.nodeSubmatrix F.toMatrix ℓ j)

theorem isAllNodesInvertible_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [Star R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    IsAllNodesInvertible F ↔
      ∀ (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)), IsUnit (T.nodeSubmatrix F.toMatrix ℓ j) := by rfl

/-- Algorithm 1's factorizability condition: every leaf diagonal block `F.leafDiag α` and every
coupling matrix `nonrecCoupling F (nonrecFactorize F) ℓ γ` is a unit. -/
def IsFactorizableHODLR {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) : Prop :=
  (∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α)) ∧
    (∀ (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)), IsUnit (nonrecCoupling F (nonrecFactorize F) ℓ γ))

theorem isFactorizableHODLR_def {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    [CommRing R] [StarRing R] (F : HODLRFactors T (fun _ _ ↦ r) R) :
    IsFactorizableHODLR F ↔
      (∀ α : Fin (2 ^ L), IsUnit (F.leafDiag α)) ∧
        (∀ (ℓ : Fin L) (γ : Fin (2 ^ ℓ.val)),
          IsUnit (nonrecCoupling F (nonrecFactorize F) ℓ γ)) := by rfl

end NonrecursiveAlgorithms

end Papers.arxiv_2208_06290
