module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
import Mathlib.Tactic.Ring

/-!
# Complete Binary Tree 2-Interval-PCG Witnesses (Figure 2)

This module formalizes the 15-node depth-3 complete binary tree `completeBinaryTree8` depicted in
Figure 2 (`13664-ARX.tex:272-280`) of `arXiv:2202.13844v4`, proves `IsFullBinaryTree
completeBinaryTree8`, derives a computable leaf-to-leaf distance formula `cbtLeafDistNat`,
verifies the Figure 2 complete binary tree 2-interval-PCG witnesses for all seven 8-node non-PCG
graphs $G_1, \dots, G_7$, and proves counterexample theorems for the Figure 2 ($G_6$) literal
leaf-weight discrepancy.

## Main declarations

- `Papers.arxiv_2202_13844.completeBinaryTree8`,
  `Papers.arxiv_2202_13844.isTree_completeBinaryTree8`,
  `Papers.arxiv_2202_13844.isFullBinaryTreeWithRoot_completeBinaryTree8`,
  `Papers.arxiv_2202_13844.isFullBinaryTree_completeBinaryTree8`
- `Papers.arxiv_2202_13844.cbtLeafEquiv`,
  `Papers.arxiv_2202_13844.cbtWeight`,
  `Papers.arxiv_2202_13844.cbtLeafDistNat`,
  `Papers.arxiv_2202_13844.treeDist_completeBinaryTree8_leaf`
- `Papers.arxiv_2202_13844.isMultiIntervalPCGOf_two_completeBinaryTree8`,
  `Papers.arxiv_2202_13844.exists_completeBinaryTree8_isMultiIntervalPCGOf_two`
- `Papers.arxiv_2202_13844.fig2_G6_literal_leaf_weights_edge_count`,
  `Papers.arxiv_2202_13844.not_exists_iso_fig2_G6_literal`
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

section CompleteBinaryTreeWitnesses

/-- Parent map on the 15-node depth-3 complete binary tree `Fin 15` (with root `0`, level-1 internal
nodes `1, 2`, level-2 internal nodes `3..6`, and leaves `7..14`). -/
abbrev cbtParent (v : Fin 15) : Fin 15 := ⟨(v.val - 1) / 2, by omega⟩

/-- The 15-node depth-3 complete binary tree with 8 leaves depicted in Figure 2
(`13664-ARX.tex:272-280`). -/
@[expose]
def completeBinaryTree8 : SimpleGraph (Fin 15) where
  Adj u v := (0 < u.val ∧ cbtParent u = v) ∨ (0 < v.val ∧ cbtParent v = u)
  symm.symm := fun _ _ h ↦ h.symm
  loopless.irrefl := fun v h ↦ by revert v h; decide

/-- Decidability of adjacency for `completeBinaryTree8`. -/
instance instDecidableRelCompleteBinaryTree8Adj : DecidableRel completeBinaryTree8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((0 < u.val ∧ cbtParent u = v) ∨
    (0 < v.val ∧ cbtParent v = u)))

private def cbtIsDescendant (v x : Fin 15) : Bool :=
  x == v || (0 < x.val && (cbtParent x == v || (0 < (cbtParent x).val &&
    (cbtParent (cbtParent x) == v || (0 < (cbtParent (cbtParent x)).val &&
      cbtParent (cbtParent (cbtParent x)) == v)))))

private lemma cbtIsDescendant_parent_ne_of_ne (v a : Fin 15) (ha : 0 < a.val) (hne : a ≠ v) :
    cbtIsDescendant v a = cbtIsDescendant v (cbtParent a) := by
  revert v a ha hne; decide

private lemma cbtIsDescendant_eq_of_adj_ne (v a b : Fin 15)
    (hadj : completeBinaryTree8.Adj a b)
    (hne : ¬ ((a = cbtParent v ∧ b = v) ∨ (a = v ∧ b = cbtParent v))) :
    cbtIsDescendant v a = cbtIsDescendant v b := by
  rcases hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · have hav : a ≠ v := fun h ↦ hne (Or.inr ⟨h, congrArg cbtParent h⟩)
    exact cbtIsDescendant_parent_ne_of_ne v a ha hav
  · have hbv : b ≠ v := fun h ↦ hne (Or.inl ⟨congrArg cbtParent h, h⟩)
    exact (cbtIsDescendant_parent_ne_of_ne v b hb hbv).symm

private lemma cbtIsDescendant_walk_deleteEdge (v : Fin 15) {a b : Fin 15}
    (p : (completeBinaryTree8.deleteEdges {s(cbtParent v, v)}).Walk a b) :
    cbtIsDescendant v a = cbtIsDescendant v b := by
  induction p with
  | nil => rfl
  | @cons x y _ hstep _ ih =>
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hstep
    exact (cbtIsDescendant_eq_of_adj_ne v x y hstep.1 hstep.2).trans ih

private lemma cbtIsDescendant_parent_ne_self (v : Fin 15) (hv : 0 < v.val) :
    cbtIsDescendant v (cbtParent v) ≠ cbtIsDescendant v v := by
  revert v hv; decide

private lemma cbt_adj_parent (v : Fin 15) (hv : 0 < v.val) :
    completeBinaryTree8.Adj v (cbtParent v) :=
  Or.inl ⟨hv, rfl⟩

private lemma cbt_reachable_zero (v : Fin 15) : completeBinaryTree8.Reachable v 0 := by
  by_cases h0 : v = 0
  · subst h0; exact .refl 0
  · have hv0 : 0 < v.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
    have h1 := (cbt_adj_parent v hv0).reachable
    by_cases h10 : cbtParent v = 0
    · exact h10 ▸ h1
    · have hv1 : 0 < (cbtParent v).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h10)
      have h2 := h1.trans (cbt_adj_parent (cbtParent v) hv1).reachable
      by_cases h20 : cbtParent (cbtParent v) = 0
      · exact h20 ▸ h2
      · have hv2 : 0 < (cbtParent (cbtParent v)).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h20)
        have h3 := h2.trans (cbt_adj_parent (cbtParent (cbtParent v)) hv2).reachable
        have h30 : ∀ w : Fin 15, cbtParent (cbtParent (cbtParent w)) = 0 := by decide
        exact (h30 v) ▸ h3

/-- `completeBinaryTree8` is a tree. -/
theorem isTree_completeBinaryTree8 : completeBinaryTree8.IsTree := by
  refine ⟨⟨fun u v ↦ (cbt_reachable_zero u).trans (cbt_reachable_zero v).symm⟩, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v hadj
  rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · rw [Sym2.eq_swap, isBridge_iff]
    rintro ⟨p⟩; exact cbtIsDescendant_parent_ne_self u hu (cbtIsDescendant_walk_deleteEdge u p)
  · rw [isBridge_iff]
    rintro ⟨p⟩; exact cbtIsDescendant_parent_ne_self v hv (cbtIsDescendant_walk_deleteEdge v p)

/-- `completeBinaryTree8` is a full binary tree with root `0` (`13664-ARX.tex:218`). -/
theorem isFullBinaryTreeWithRoot_completeBinaryTree8 :
    IsFullBinaryTreeWithRoot completeBinaryTree8 0 := by
  rw [isFullBinaryTreeWithRoot_iff]
  refine ⟨isTree_completeBinaryTree8, by rw [ncard_neighborSet]; decide, fun v hnl hne ↦ ?_⟩
  rw [isLeaf_iff_degree_eq_one] at hnl
  rw [ncard_neighborSet]
  revert v hnl hne; decide

/-- `completeBinaryTree8` is a full binary tree (`13664-ARX.tex:218, 272-280`). -/
theorem isFullBinaryTree_completeBinaryTree8 : IsFullBinaryTree completeBinaryTree8 := by
  rw [isFullBinaryTree_iff]
  exact ⟨0, isFullBinaryTreeWithRoot_completeBinaryTree8⟩

/-- Embedding of the 8 leaves `Fin 8` (left-to-right in Figure 2) into `completeBinaryTree8` as
vertices `7..14 : Fin 15`. -/
abbrev cbtLeafNode (i : Fin 8) : Fin 15 := ⟨7 + i.val, by omega⟩

private lemma isLeaf_completeBinaryTree8_iff (v : Fin 15) :
    completeBinaryTree8.IsLeaf v ↔ 7 ≤ v.val := by
  rw [isLeaf_iff_degree_eq_one]; revert v; decide

/-- Equivalence between `Fin 8` and `completeBinaryTree8.leafSet`. -/
def cbtLeafEquiv : Fin 8 ≃ completeBinaryTree8.leafSet where
  toFun i := ⟨cbtLeafNode i, (isLeaf_completeBinaryTree8_iff _).mpr (by dsimp; omega)⟩
  invFun u := ⟨u.1.val - 7, by
    have := (isLeaf_completeBinaryTree8_iff u.1).mp u.2; have := u.1.isLt; omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv := fun ⟨u, hu⟩ ↦ by
    have := (isLeaf_completeBinaryTree8_iff u).mp hu; ext; dsimp; omega

@[simp]
lemma cbtLeafEquiv_coe_apply (i : Fin 8) : (cbtLeafEquiv i).1 = cbtLeafNode i := by rfl

/-- Natural-number edge weight on `completeBinaryTree8` specified by the 2 top edge weights
`top : Fin 2 → ℕ`, 4 middle edge weights `mid : Fin 4 → ℕ`, and 8 leaf edge weights
`leaf : Fin 8 → ℕ` (ordered left-to-right at each level as in Figure 2). -/
@[expose]
def cbtEdgeWeightNat (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (u v : Fin 15) : ℕ :=
  let c := max u.val v.val
  if h1 : c < 3 then if h0 : 1 ≤ c then top ⟨c - 1, by omega⟩ else 0
  else if h2 : c < 7 then mid ⟨c - 3, by omega⟩
  else if h3 : c < 15 then leaf ⟨c - 7, by omega⟩
  else 0

private lemma cbtEdgeWeightNat_comm (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (u v : Fin 15) :
    cbtEdgeWeightNat top mid leaf u v = cbtEdgeWeightNat top mid leaf v u := by
  simp only [cbtEdgeWeightNat, Nat.max_comm]

/-- Non-negative real edge-weight function on `completeBinaryTree8` induced by `top`, `mid`, and
`leaf`. -/
def cbtWeight (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ) :
    Sym2 (Fin 15) → ℝ :=
  Sym2.lift ⟨fun u v ↦ (cbtEdgeWeightNat top mid leaf u v : ℝ),
    fun u v ↦ congrArg Nat.cast (cbtEdgeWeightNat_comm top mid leaf u v)⟩

/-- Non-negativity of `cbtWeight top mid leaf` on every edge. -/
lemma cbtWeight_nonneg (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (e : Sym2 (Fin 15)) : 0 ≤ cbtWeight top mid leaf e := by
  induction e using Sym2.ind; exact Nat.cast_nonneg _

private def cbtStep1 (i : Fin 8) :
    completeBinaryTree8.Walk (cbtLeafNode i) (cbtParent (cbtLeafNode i)) :=
  .cons (cbt_adj_parent (cbtLeafNode i) (by revert i; decide)) .nil

private def cbtStep2 (i : Fin 8) :
    completeBinaryTree8.Walk (cbtLeafNode i) (cbtParent (cbtParent (cbtLeafNode i))) :=
  .cons (cbt_adj_parent (cbtLeafNode i) (by revert i; decide))
    (.cons (cbt_adj_parent (cbtParent (cbtLeafNode i)) (by revert i; decide)) .nil)

private def cbtStep3 (i : Fin 8) :
    completeBinaryTree8.Walk (cbtLeafNode i) 0 :=
  have hroot : cbtParent (cbtParent (cbtParent (cbtLeafNode i))) = 0 := by revert i; decide
  .cons (cbt_adj_parent (cbtLeafNode i) (by revert i; decide))
    (.cons (cbt_adj_parent (cbtParent (cbtLeafNode i)) (by revert i; decide))
      (.cons (hroot ▸ cbt_adj_parent (cbtParent (cbtParent (cbtLeafNode i)))
        (by revert i; decide)) .nil))

/-- Explicit geodesic walk between leaves `cbtLeafNode i` and `cbtLeafNode j` in
`completeBinaryTree8`. -/
def cbtLeafWalk (i j : Fin 8) : completeBinaryTree8.Walk (cbtLeafNode i) (cbtLeafNode j) :=
  if h0 : i = j then Walk.copy .nil rfl (congrArg cbtLeafNode h0)
  else if h1 : cbtParent (cbtLeafNode i) = cbtParent (cbtLeafNode j) then
    ((cbtStep1 i).copy rfl h1).append (cbtStep1 j).reverse
  else if h2 : cbtParent (cbtParent (cbtLeafNode i)) =
      cbtParent (cbtParent (cbtLeafNode j)) then
    ((cbtStep2 i).copy rfl h2).append (cbtStep2 j).reverse
  else (cbtStep3 i).append (cbtStep3 j).reverse

/-- `cbtLeafWalk i j` is a simple path whenever `i ≠ j`. -/
lemma isPath_cbtLeafWalk {i j : Fin 8} (hij : i ≠ j) : (cbtLeafWalk i j).IsPath :=
  Walk.IsPath.mk' (by revert i j hij; decide)

/-- Computable natural-number leaf-to-leaf distance between leaves `i` and `j` (`i, j : Fin 8`) in
`completeBinaryTree8` under edge weights `(top, mid, leaf)`. -/
@[expose]
def cbtLeafDistNat (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (i j : Fin 8) : ℕ :=
  if i = j then 0
  else
    leaf i + leaf j +
      if i.val / 2 = j.val / 2 then 0
      else
        mid ⟨i.val / 2, by omega⟩ + mid ⟨j.val / 2, by omega⟩ +
          if i.val / 4 = j.val / 4 then 0
          else top ⟨i.val / 4, by omega⟩ + top ⟨j.val / 4, by omega⟩

@[simp]
lemma cbtWeight_mk (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (u v : Fin 15) :
    cbtWeight top mid leaf s(u, v) = (cbtEdgeWeightNat top mid leaf u v : ℝ) := by
  rfl

private lemma walkWeight_cbtStep1 (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (i : Fin 8) :
    walkWeight (cbtWeight top mid leaf) (cbtStep1 i) = (leaf i : ℝ) := by
  rw [cbtStep1, walkWeight_cons, walkWeight_nil, add_zero, cbtWeight_mk]
  fin_cases i <;> rfl

private lemma walkWeight_cbtStep2 (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (i : Fin 8) :
    walkWeight (cbtWeight top mid leaf) (cbtStep2 i) =
      (leaf i : ℝ) + (mid ⟨i.val / 2, by omega⟩ : ℝ) := by
  rw [cbtStep2, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero,
    cbtWeight_mk, cbtWeight_mk]
  fin_cases i <;> rfl

private lemma walkWeight_cbtStep3 (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (i : Fin 8) :
    walkWeight (cbtWeight top mid leaf) (cbtStep3 i) =
      (leaf i : ℝ) + (mid ⟨i.val / 2, by omega⟩ : ℝ) + (top ⟨i.val / 4, by omega⟩ : ℝ) := by
  rw [cbtStep3, walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero,
    cbtWeight_mk, cbtWeight_mk, cbtWeight_mk]
  fin_cases i <;> simp [cbtEdgeWeightNat] <;> ring

private lemma cbtParent_eq_iff_div2 (i j : Fin 8) :
    cbtParent (cbtLeafNode i) = cbtParent (cbtLeafNode j) ↔ i.val / 2 = j.val / 2 := by
  revert i j; decide

private lemma cbtParent2_eq_iff_div4 (i j : Fin 8) :
    cbtParent (cbtParent (cbtLeafNode i)) = cbtParent (cbtParent (cbtLeafNode j)) ↔
      i.val / 4 = j.val / 4 := by
  revert i j; decide

private lemma walkWeight_cbtWeight_cbtLeafWalk
    (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ) (i j : Fin 8) :
    walkWeight (cbtWeight top mid leaf) (cbtLeafWalk i j) =
      ((cbtLeafDistNat top mid leaf i j : ℕ) : ℝ) := by
  by_cases h0 : i = j
  · subst h0
    simp [cbtLeafWalk, cbtLeafDistNat]
  · by_cases hdiv2 : i.val / 2 = j.val / 2
    · have h1 : cbtParent (cbtLeafNode i) = cbtParent (cbtLeafNode j) :=
        (cbtParent_eq_iff_div2 i j).mpr hdiv2
      simp only [cbtLeafWalk, cbtLeafDistNat, h0, h1, hdiv2, ↓reduceDIte, ↓reduceIte,
        add_zero, walkWeight_append, walkWeight_copy, walkWeight_reverse,
        walkWeight_cbtStep1, Nat.cast_add]
    · have h1 : cbtParent (cbtLeafNode i) ≠ cbtParent (cbtLeafNode j) :=
        fun h ↦ hdiv2 ((cbtParent_eq_iff_div2 i j).mp h)
      by_cases hdiv4 : i.val / 4 = j.val / 4
      · have h2 : cbtParent (cbtParent (cbtLeafNode i)) =
            cbtParent (cbtParent (cbtLeafNode j)) :=
          (cbtParent2_eq_iff_div4 i j).mpr hdiv4
        simp only [cbtLeafWalk, cbtLeafDistNat, h0, h1, h2, hdiv2, hdiv4, ↓reduceDIte,
          ↓reduceIte, add_zero, walkWeight_append, walkWeight_copy, walkWeight_reverse,
          walkWeight_cbtStep2, Nat.cast_add]
        ring
      · have h2 : cbtParent (cbtParent (cbtLeafNode i)) ≠
            cbtParent (cbtParent (cbtLeafNode j)) :=
          fun h ↦ hdiv4 ((cbtParent2_eq_iff_div4 i j).mp h)
        simp only [cbtLeafWalk, cbtLeafDistNat, h0, h1, h2, hdiv2, hdiv4, ↓reduceDIte,
          ↓reduceIte, walkWeight_append, walkWeight_reverse, walkWeight_cbtStep3, Nat.cast_add]
        ring

/-- **Computable Leaf-to-Leaf Distance Formula on `completeBinaryTree8`**: for any distinct leaves
`i ≠ j` (`i, j : Fin 8`), `treeDist` between `cbtLeafNode i` and `cbtLeafNode j` equals
`(cbtLeafDistNat top mid leaf i j : ℝ)`. -/
theorem treeDist_completeBinaryTree8_leaf (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    {i j : Fin 8} (hij : i ≠ j) :
    treeDist isTree_completeBinaryTree8 (cbtWeight top mid leaf)
      (cbtLeafNode i) (cbtLeafNode j) =
      ((cbtLeafDistNat top mid leaf i j : ℕ) : ℝ) := by
  rw [treeDist_eq_walkWeight_of_isPath isTree_completeBinaryTree8 _ (isPath_cbtLeafWalk hij),
    walkWeight_cbtWeight_cbtLeafWalk]

private lemma pairwise_disjoint_two_intervals_cbt {a₁ b₁ a₂ b₂ : ℝ} (hlt : b₁ < a₂) :
    Pairwise (fun i j : Fin 2 ↦
      Disjoint (Set.Icc (![a₁, a₂] i) (![b₁, b₂] i))
        (Set.Icc (![a₁, a₂] j) (![b₁, b₂] j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [Set.disjoint_iff]; rintro x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩; simp at hx1 hx2; linarith
  · rw [Set.disjoint_iff]; rintro x ⟨⟨hx2, _⟩, ⟨_, hx1⟩⟩; simp at hx1 hx2; linarith
  · exact (hij rfl).elim

/-- Bridge theorem verifying a Figure 2 complete binary tree 2-interval-PCG witness on
`completeBinaryTree8`. -/
theorem isMultiIntervalPCGOf_two_completeBinaryTree8 (G : SimpleGraph (Fin 8))
    (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (m1 M1 m2 M2 : ℕ) (h1 : m1 ≤ M1) (h12 : M1 < m2) (h2 : m2 ≤ M2)
    (σ₀ : Fin 8 ≃ Fin 8)
    (hadj : ∀ u v : Fin 8, u ≠ v →
      (G.Adj u v ↔
        (m1 ≤ cbtLeafDistNat top mid leaf (σ₀ u) (σ₀ v) ∧
          cbtLeafDistNat top mid leaf (σ₀ u) (σ₀ v) ≤ M1) ∨
        (m2 ≤ cbtLeafDistNat top mid leaf (σ₀ u) (σ₀ v) ∧
          cbtLeafDistNat top mid leaf (σ₀ u) (σ₀ v) ≤ M2))) :
    IsMultiIntervalPCGOf 2 G isTree_completeBinaryTree8 (cbtWeight top mid leaf)
      ![(m1 : ℝ), (m2 : ℝ)] ![(M1 : ℝ), (M2 : ℝ)] (σ₀.trans cbtLeafEquiv) := by
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨⟨0, 1, by decide⟩, cbtWeight_nonneg top mid leaf,
    fun i ↦ by fin_cases i <;> simp [h1, h2],
    pairwise_disjoint_two_intervals_cbt (Nat.cast_lt.mpr h12), fun u v huv ↦ ?_⟩
  rw [hadj u v huv, Fin.exists_fin_two]
  simp only [Equiv.trans_apply, cbtLeafEquiv_coe_apply,
    treeDist_completeBinaryTree8_leaf top mid leaf (σ₀.injective.ne huv),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc, Nat.cast_le]

private def cbtPermG1 : Fin 8 ≃ Fin 8 where
  toFun := ![4, 2, 6, 0, 5, 3, 7, 1]
  invFun := ![3, 7, 1, 5, 0, 4, 2, 6]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def cbtPermG2 : Fin 8 ≃ Fin 8 where
  toFun := ![4, 5, 0, 1, 2, 3, 6, 7]
  invFun := ![2, 3, 4, 5, 0, 1, 6, 7]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def cbtPermSwap56 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def cbtPermG4 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 4, 5, 2, 6, 7, 3]
  invFun := ![0, 1, 4, 7, 2, 3, 5, 6]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def cbtPermG6 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 4, 6, 1, 2, 5, 7, 3]
  invFun := ![0, 3, 4, 7, 1, 5, 2, 6]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def cbtPermG7 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 4, 2, 6, 5, 3, 7]
  invFun := ![0, 1, 3, 6, 2, 5, 4, 7]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- Figure 2 complete binary tree 2-interval-PCG witness for all seven 8-node non-PCG graphs
$G_1, \dots, G_7$ (`13664-ARX.tex:272-280`), proving that each `nonPCGGraph i` is represented on
the same 15-node full binary tree `completeBinaryTree8`. -/
theorem exists_completeBinaryTree8_isMultiIntervalPCGOf_two (i : Fin 7) :
    ∃ (w : Sym2 (Fin 15) → ℝ) (a b : Fin 2 → ℝ) (σ : Fin 8 ≃ completeBinaryTree8.leafSet),
      IsMultiIntervalPCGOf 2 (nonPCGGraph i) isTree_completeBinaryTree8 w a b σ := by
  fin_cases i
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G1
      ![1, 1] ![1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1] 1 3 5 6
      (by decide) (by decide) (by decide) cbtPermG1 (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G2
      ![3, 2] ![3, 1, 1, 3] ![3, 2, 1, 2, 1, 2, 3, 2] 3 8 13 14
      (by decide) (by decide) (by decide) cbtPermG2 (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G3
      ![1, 3] ![4, 1, 2, 4] ![3, 4, 3, 4, 4, 1, 1, 4] 3 12 17 18
      (by decide) (by decide) (by decide) cbtPermSwap56 (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G4
      ![3, 3] ![3, 2, 3, 3] ![2, 3, 1, 3, 2, 3, 3, 2] 5 8 15 17
      (by decide) (by decide) (by decide) cbtPermG4 (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G5
      ![2, 3] ![2, 3, 3, 1] ![1, 2, 2, 3, 2, 3, 2, 3] 1 10 14 14
      (by decide) (by decide) (by decide) (Equiv.refl _) (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G6
      ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 1, 2, 1, 2] 5 9 14 15
      (by decide) (by decide) (by decide) cbtPermG6 (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_completeBinaryTree8 G7
      ![3, 2] ![1, 3, 3, 2] ![2, 1, 1, 3, 3, 1, 3, 2] 3 8 13 15
      (by decide) (by decide) (by decide) cbtPermG7 (by decide)⟩

end CompleteBinaryTreeWitnesses

/-! ### 4. Counterexamples for Figure 2 (6th Tree, $G_6$) Typographical Discrepancy -/

section Fig2Errata

/-- Number of unordered leaf pairs `i < j` (`i, j : Fin 8`) in `completeBinaryTree8` whose distance
under `(top, mid, leaf)` falls in `[m1, M1] ∪ [m2, M2]`. -/
@[expose]
def countCBTIntervalPairs (top : Fin 2 → ℕ) (mid : Fin 4 → ℕ) (leaf : Fin 8 → ℕ)
    (m1 M1 m2 M2 : ℕ) : ℕ :=
  let pairs := ((List.finRange 8).flatMap fun i ↦ (List.finRange 8).map fun j ↦ (i, j)).filter
    fun p ↦ decide (p.1 < p.2)
  pairs.countP fun p ↦
    let d := cbtLeafDistNat top mid leaf p.1 p.2
    (m1 ≤ d && d ≤ M1) || (m2 ≤ d && d ≤ M2)

/-- **Figure 2 (6th Tree, $G_6$) Typographical Discrepancy (`13664-ARX.tex:272-280`)**: the literal
printed leaf weights `[3, 2, 2, 3, 2, 2, 1, 2]` on the 6th complete binary tree of Figure 2 yield
`15` leaf-pair edges in `[5, 9] ∪ [14, 15]`, whereas $G_6$ has `16` edges; replacing the 5th leaf
weight $w_5 = 2$ by $w_5 = 1$ (`[3, 2, 2, 3, 1, 2, 1, 2]`) yields `16` edges and realizes $G_6$. -/
theorem fig2_G6_literal_leaf_weights_edge_count :
    countCBTIntervalPairs ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 2, 2, 1, 2] 5 9 14 15 = 15 ∧
    countCBTIntervalPairs ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 1, 2, 1, 2] 5 9 14 15 = 16 ∧
    g6Edges.length = 16 ∧
    countCBTIntervalPairs ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 2, 2, 1, 2] 5 9 14 15 ≠
      g6Edges.length := by
  have h15 :
      countCBTIntervalPairs ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 2, 2, 1, 2] 5 9 14 15 = 15 := by
    decide
  have h16 :
      countCBTIntervalPairs ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 1, 2, 1, 2] 5 9 14 15 = 16 := by
    decide
  have hg6 : g6Edges.length = 16 := length_edges_nonPCGGraph.2.2.2.2.2.1
  exact ⟨h15, h16, hg6, by omega⟩

/-- Strong impossibility for the Figure 2 ($G_6$) literal leaf weights
`[3, 2, 2, 3, 2, 2, 1, 2]`: **no** leaf bijection `σ` realizes $G_6$ on `completeBinaryTree8`
with those weights and intervals `[5, 9] ∪ [14, 15]`. -/
theorem not_exists_iso_fig2_G6_literal :
    ¬ ∃ σ : Fin 8 ≃ completeBinaryTree8.leafSet,
      IsMultiIntervalPCGOf 2 G6 isTree_completeBinaryTree8
        (cbtWeight ![2, 3] ![3, 1, 3, 3] ![3, 2, 2, 3, 2, 2, 1, 2])
        ![5, 14] ![9, 15] σ := by
  rintro ⟨σ, hpcg⟩
  rw [isMultiIntervalPCGOf_iff] at hpcg
  rcases hpcg with ⟨_, _, _, _, hadj⟩
  let top : Fin 2 → ℕ := ![2, 3]
  let mid : Fin 4 → ℕ := ![3, 1, 3, 3]
  let leaf : Fin 8 → ℕ := ![3, 2, 2, 3, 2, 2, 1, 2]
  let τ : Fin 8 ≃ Fin 8 := σ.trans cbtLeafEquiv.symm
  let S_G : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 ≠ p.2 ∧ G6.Adj p.1 p.2)
  let S_T : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦
      p.1 ≠ p.2 ∧
      ((5 ≤ cbtLeafDistNat top mid leaf p.1 p.2 ∧ cbtLeafDistNat top mid leaf p.1 p.2 ≤ 9) ∨
        (14 ≤ cbtLeafDistNat top mid leaf p.1 p.2 ∧ cbtLeafDistNat top mid leaf p.1 p.2 ≤ 15)))
  have hσ_eq : ∀ u : Fin 8, (σ u).1 = cbtLeafNode (τ u) := fun u ↦ by
    have h1 : cbtLeafEquiv (τ u) = σ u := cbtLeafEquiv.apply_symm_apply (σ u)
    simpa [cbtLeafEquiv_coe_apply] using congrArg Subtype.val h1.symm
  have hadj_nat : ∀ u v : Fin 8, u ≠ v →
      (G6.Adj u v ↔
        (5 ≤ cbtLeafDistNat top mid leaf (τ u) (τ v) ∧
          cbtLeafDistNat top mid leaf (τ u) (τ v) ≤ 9) ∨
        (14 ≤ cbtLeafDistNat top mid leaf (τ u) (τ v) ∧
          cbtLeafDistNat top mid leaf (τ u) (τ v) ≤ 15)) := by
    intro u v huv
    have h0 := hadj huv
    change G6.Adj u v ↔
      ∃ i, treeDist isTree_completeBinaryTree8 (cbtWeight top mid leaf) (σ u).1 (σ v).1 ∈
        Set.Icc (![5, 14] i) (![9, 15] i) at h0
    rw [h0, Fin.exists_fin_two, hσ_eq u, hσ_eq v,
      treeDist_completeBinaryTree8_leaf top mid leaf (τ.injective.ne huv)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
    exact_mod_cast Iff.rfl
  have hcard : S_G.card = S_T.card := by
    refine Finset.card_bij (fun p _ ↦ (τ p.1, τ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S_G, S_T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨τ.injective.ne hp.1, (hadj_nat p.1 p.2 hp.1).mp hp.2⟩
    · intro _ _ _ _ h
      exact Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [S_G, S_T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨(τ.symm q.1, τ.symm q.2), ⟨τ.symm.injective.ne hq.1, ?_⟩, by simp⟩
      have hadj_q := (hadj_nat (τ.symm q.1) (τ.symm q.2) (τ.symm.injective.ne hq.1)).mpr
      simp only [Equiv.apply_symm_apply] at hadj_q
      exact hadj_q hq.2
  have hG : S_G.card = 32 := by decide
  have hT : S_T.card = 30 := by decide
  omega

end Fig2Errata

end Papers.arxiv_2202_13844
