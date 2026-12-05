module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pairwise Non-Isomorphic Bounded-Degree Trees and Prefix-Connected Orderings

This module develops deterministic tree-counting and vertex-ordering ingredients for constructing
large families of pairwise non-isomorphic edge-color classes in dense Erdős–Rényi random graphs:

1. **Central binomial and Catalan lower bounds**: proves the lower bound
   `2 ^ (2 * t - 1) / √t ≤ Nat.centralBinom t` for every `t ≥ 1` and deduces the normalized Catalan
   ratio bound `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1)) ≤ catalan t / (t * 2 ^ t)`.
2. **Simple graphs of planar binary trees (`NodeIdx`, `binaryTreeNodeGraph`)**: associates to each
   `x : BinaryTree Unit` the finite type `NodeIdx x` of its `x.numNodes` internal nodes and the
   underlying simple graph `binaryTreeNodeGraph x`, proving that `binaryTreeNodeGraph x` is a tree
   whenever `x ≠ .nil`, has root degree at most `2`, and has maximum degree at most `3`.
3. **Isomorphism fiber bound (`≤ t * 2 ^ t`) and pairwise non-isomorphic tree families**: proves
   that for `t ≥ 1` and any `G : SimpleGraph (Fin t)`, at most `t * 2 ^ t` planar binary trees in
   `BinaryTree.treesOfNumNodesEq t` have underlying graph isomorphic to `G`, via an injective
   encoding into `Fin t × (Fin t → Bool)` recording the root image and local child-orientation
   bits. Deduces the existence of at least `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1))` pairwise
   non-isomorphic trees on `Fin t` of maximum degree at most `3`, together with the
   `t = ⌊3 log₂ n⌋₊` specialization yielding at least `n ^ 2` trees eventually as `n → ∞`.
4. **Prefix-connected vertex ordering of finite trees**: proves by leaf-removal induction that
   every tree `T : SimpleGraph (Fin t)` (`t ≥ 1`) admits a relabeling `u : Fin t ≃ Fin t` and a
   parent map `parent : Fin (t - 1) → Fin t` with `(parent k).val ≤ k.val` such that each vertex
   `j > 0` has `parent ⟨j.val - 1, _⟩` as its unique neighbor in `T.comap u` among
   `{i | i.val < j.val}`, so every non-empty prefix induces a connected subgraph and each vertex
   serves as `parent` at most `T.degree (u v)` times (at most `3` when `T` has max degree `≤ 3`).

## Main declarations

- `Papers.arxiv_2210_02301.two_pow_div_sqrt_le_centralBinom`:
  `2 ^ (2 * t - 1) / √t ≤ Nat.centralBinom t` for all `t ≥ 1`.
- `Papers.arxiv_2210_02301.two_pow_div_rpow_mul_le_catalan_div`:
  `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1)) ≤ catalan t / (t * 2 ^ t)` for all `t ≥ 1`.
- `Papers.arxiv_2210_02301.NodeIdx`, `Papers.arxiv_2210_02301.card_nodeIdx`,
  `Papers.arxiv_2210_02301.binaryTreeNodeGraph`: internal-node type and underlying simple
  graph of a `BinaryTree Unit`.
- `Papers.arxiv_2210_02301.isTree_binaryTreeNodeGraph`,
  `Papers.arxiv_2210_02301.degree_binaryTreeNodeGraph_root_le_two`,
  `Papers.arxiv_2210_02301.degree_binaryTreeNodeGraph_le_three`: tree property and degree
  bounds for `binaryTreeNodeGraph x`.
- `Papers.arxiv_2210_02301.card_filter_iso_binaryTreeNodeGraph_le`: at most `t * 2 ^ t`
  planar binary trees on `t ≥ 1` nodes are graph-isomorphic to a fixed `G : SimpleGraph (Fin t)`.
- `Papers.arxiv_2210_02301.exists_nonIso_trees_degree_le_three`: existence of a family of
  pairwise non-isomorphic trees on `Fin t` of maximum degree at most `3` of cardinality at least
  `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1))`.
- `Papers.arxiv_2210_02301.eventually_floor_three_logb_two_bounds`,
  `Papers.arxiv_2210_02301.eventually_exists_nonIso_trees_card_ge_sq`: logarithmic bounds on
  `t = ⌊3 * Real.logb 2 n⌋₊` and eventual `n ^ 2 ≤ 𝒯.card` lower bound.
- `Papers.arxiv_2210_02301.exists_prefix_connected_equiv_of_isTree`,
  `Papers.arxiv_2210_02301.connected_induce_prefix_of_parent`,
  `Papers.arxiv_2210_02301.card_filter_parent_eq_le_degree`,
  `Papers.arxiv_2210_02301.card_filter_parent_eq_le_three`: prefix-connected vertex ordering
  of a finite tree and parent multiplicity bounds.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 2.2, Proposition 2.1
  (, lines 364–386): `two_pow_div_sqrt_le_centralBinom`,
  `two_pow_div_rpow_mul_le_catalan_div`, `card_filter_iso_binaryTreeNodeGraph_le`,
  `exists_nonIso_trees_degree_le_three`.
- `main.tex` (`arXiv:2210.02301`), Section 2.2, lines 388–391
  and line 429:
  `eventually_floor_three_logb_two_bounds`, `eventually_exists_nonIso_trees_card_ge_sq`.
- `main.tex` (`arXiv:2210.02301`), Section 2.2, lines 395–401
  and line 439:
  `exists_prefix_connected_equiv_of_isTree`, `connected_induce_prefix_of_parent`,
  `card_filter_parent_eq_le_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_02301

open Finset SimpleGraph

attribute [local instance 10] Classical.propDecidable

/-! ### Central Binomial and Catalan Lower Bounds -/

private lemma two_mul_sqrt_mul_sqrt_le_two_mul_add_one (t : ℕ) :
    2 * Real.sqrt (t : ℝ) * Real.sqrt ((t : ℝ) + 1) ≤ 2 * (t : ℝ) + 1 := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have ht1 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  have hsq :
      (2 * Real.sqrt (t : ℝ) * Real.sqrt ((t : ℝ) + 1)) ^ 2 ≤ (2 * (t : ℝ) + 1) ^ 2 := by
    have h1 : (2 * Real.sqrt (t : ℝ) * Real.sqrt ((t : ℝ) + 1)) ^ 2 =
        4 * (t : ℝ) * ((t : ℝ) + 1) := by
      calc
        (2 * Real.sqrt (t : ℝ) * Real.sqrt ((t : ℝ) + 1)) ^ 2
            = 4 * Real.sqrt (t : ℝ) ^ 2 * Real.sqrt ((t : ℝ) + 1) ^ 2 := by ring
        _ = 4 * (t : ℝ) * ((t : ℝ) + 1) := by rw [Real.sq_sqrt ht0, Real.sq_sqrt ht1]
    rw [h1]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- For every `t ≥ 1`, the central binomial coefficient `Nat.centralBinom t = (2 * t).choose t`
satisfies `2 ^ (2 * t - 1) / √t ≤ Nat.centralBinom t`. -/
theorem two_pow_div_sqrt_le_centralBinom {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ (2 * t - 1) / Real.sqrt (t : ℝ) ≤ (Nat.centralBinom t : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero =>
    norm_num [Nat.centralBinom, Nat.choose]
  | succ k ih =>
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsqrt_m : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsqrt_m1 : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    have ih_mul : (2 : ℝ) ^ (2 * m - 1) ≤ (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ) :=
      (div_le_iff₀ hsqrt_m).mp ih
    have hrec :
        ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hexp : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
    rw [div_le_iff₀ hsqrt_m1]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hstep := two_mul_sqrt_mul_sqrt_le_two_mul_add_one m
    have hcb_nonneg : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) := Nat.cast_nonneg _
    have hmain :
        ((m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1) ≤
          ((m : ℝ) + 1) * ((Nat.centralBinom (m + 1) : ℝ) * Real.sqrt ((m : ℝ) + 1)) := by
      calc
        ((m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1)
            = 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (2 * m - 1) := by
              rw [hexp, pow_add]
              ring
        _ ≤ 4 * ((m : ℝ) + 1) * ((Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) := by
              gcongr
        _ = 2 * (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) *
              (Nat.centralBinom m : ℝ) * Real.sqrt ((m : ℝ) + 1) := by
              have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
                Real.mul_self_sqrt hm1_pos.le
              calc
                4 * ((m : ℝ) + 1) * ((Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ))
                    = 4 * (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) *
                        ((Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) := by rw [hsq]
                _ = 2 * (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) *
                      (Nat.centralBinom m : ℝ) * Real.sqrt ((m : ℝ) + 1) := by ring
        _ ≤ 2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) * Real.sqrt ((m : ℝ) + 1) := by
              gcongr
        _ = ((m : ℝ) + 1) * ((Nat.centralBinom (m + 1) : ℝ) * Real.sqrt ((m : ℝ) + 1)) := by
              rw [← hrec]
              ring
    exact le_of_mul_le_mul_left hmain hm1_pos

/-- For every `t ≥ 1`, dividing the `t`-th Catalan number `catalan t` by `t * 2 ^ t` is bounded
below by `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1))`. -/
theorem two_pow_div_rpow_mul_le_catalan_div {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ (t - 1) / ((t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1)) ≤
      (catalan t : ℝ) / ((t : ℝ) * (2 : ℝ) ^ t) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hrpow : (t : ℝ) ^ ((3 : ℝ) / 2) = (t : ℝ) * Real.sqrt (t : ℝ) := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add ht_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcat : ((t : ℝ) + 1) * (catalan t : ℝ) = (Nat.centralBinom t : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom t
  have hexp : 2 * t - 1 = (t - 1) + t := by omega
  have hcb := two_pow_div_sqrt_le_centralBinom ht
  rw [hrpow]
  calc
    (2 : ℝ) ^ (t - 1) / ((t : ℝ) * Real.sqrt (t : ℝ) * ((t : ℝ) + 1))
        = ((2 : ℝ) ^ (2 * t - 1) / Real.sqrt (t : ℝ)) /
            (((t : ℝ) + 1) * ((t : ℝ) * (2 : ℝ) ^ t)) := by
          rw [hexp, pow_add]
          field_simp
    _ ≤ (Nat.centralBinom t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) * (2 : ℝ) ^ t)) := by
          gcongr
    _ = (((t : ℝ) + 1) * (catalan t : ℝ)) / (((t : ℝ) + 1) * ((t : ℝ) * (2 : ℝ) ^ t)) := by
          rw [hcat]
    _ = (catalan t : ℝ) / ((t : ℝ) * (2 : ℝ) ^ t) :=
          mul_div_mul_left _ _ ht1_pos.ne'

/-! ### Underlying Simple Graph of a Planar Binary Tree -/

/-- Type of internal nodes of a planar binary tree `x : BinaryTree Unit`: empty on `.nil`, and
generated by `.root`, `.left w`, and `.right w` on `.node u l r`. -/
inductive NodeIdx : BinaryTree Unit → Type
  | root {u : Unit} {l r : BinaryTree Unit} : NodeIdx (.node u l r)
  | left {u : Unit} {l r : BinaryTree Unit} : NodeIdx l → NodeIdx (.node u l r)
  | right {u : Unit} {l r : BinaryTree Unit} : NodeIdx r → NodeIdx (.node u l r)
  deriving DecidableEq

/-- Decomposition equivalence between internal nodes of `.node u l r` and `Option` of the disjoint
sum of internal nodes of `l` and `r`. -/
def nodeIdxEquiv (u : Unit) (l r : BinaryTree Unit) :
    NodeIdx (.node u l r) ≃ Option (NodeIdx l ⊕ NodeIdx r) where
  toFun
    | .root => none
    | .left w => some (.inl w)
    | .right w => some (.inr w)
  invFun
    | none => .root
    | some (.inl w) => .left w
    | some (.inr w) => .right w
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with _ | (_ | _) <;> rfl

/-- Finite-type structure on `NodeIdx x`. -/
instance instFintypeNodeIdx : (x : BinaryTree Unit) → Fintype (NodeIdx x)
  | .nil => ⟨∅, fun v ↦ nomatch v⟩
  | .node u l r =>
    let _ := instFintypeNodeIdx l
    let _ := instFintypeNodeIdx r
    Fintype.ofEquiv (Option (NodeIdx l ⊕ NodeIdx r)) (nodeIdxEquiv u l r).symm

/-- The number of elements in `NodeIdx x` equals the number of internal nodes `x.numNodes`. -/
@[simp, grind =]
theorem card_nodeIdx (x : BinaryTree Unit) : Fintype.card (NodeIdx x) = x.numNodes := by
  induction x with
  | nil => rfl
  | node u l r ihl ihr =>
    rw [Fintype.card_congr (nodeIdxEquiv u l r), Fintype.card_option, Fintype.card_sum, ihl, ihr]
    rfl

/-- Boolean indicator of whether an internal node `v : NodeIdx x` is the root of `x`. -/
def isRootNode : {x : BinaryTree Unit} → NodeIdx x → Bool
  | .node _ _ _, .root => true
  | .node _ _ _, .left _ => false
  | .node _ _ _, .right _ => false

/-- The root `.root` of `.node u l r` satisfies `isRootNode .root = true`. -/
@[simp, grind =]
theorem isRootNode_root {u : Unit} {l r : BinaryTree Unit} :
    isRootNode (.root : NodeIdx (.node u l r)) = true :=
  rfl

/-- Any left-subtree node `.left w` satisfies `isRootNode (.left w) = false`. -/
@[simp, grind =]
theorem isRootNode_left {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx l) :
    isRootNode (.left w : NodeIdx (.node u l r)) = false :=
  rfl

/-- Any right-subtree node `.right w` satisfies `isRootNode (.right w) = false`. -/
@[simp, grind =]
theorem isRootNode_right {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx r) :
    isRootNode (.right w : NodeIdx (.node u l r)) = false :=
  rfl

private def rootNodeOpt : (x : BinaryTree Unit) → Option (NodeIdx x)
  | .nil => none
  | .node _ _ _ => some .root

private lemma isRootNode_eq_true_iff :
    ∀ {x : BinaryTree Unit} (v : NodeIdx x), isRootNode v = true ↔ rootNodeOpt x = some v
  | .node _ _ _, .root => by simp [rootNodeOpt]
  | .node _ _ _, .left _ => by simp [rootNodeOpt]
  | .node _ _ _, .right _ => by simp [rootNodeOpt]

/-- Boolean adjacency test between internal nodes of a planar binary tree `x : BinaryTree Unit`. -/
def binaryTreeAdj : {x : BinaryTree Unit} → NodeIdx x → NodeIdx x → Bool
  | .node _ _ _, .root, .root => false
  | .node _ _ _, .root, .left w => isRootNode w
  | .node _ _ _, .root, .right w => isRootNode w
  | .node _ _ _, .left w, .root => isRootNode w
  | .node _ _ _, .right w, .root => isRootNode w
  | .node _ _ _, .left w₁, .left w₂ => binaryTreeAdj w₁ w₂
  | .node _ _ _, .left _, .right _ => false
  | .node _ _ _, .right _, .left _ => false
  | .node _ _ _, .right w₁, .right w₂ => binaryTreeAdj w₁ w₂

private lemma binaryTreeAdj_symm :
    ∀ {x : BinaryTree Unit} (u v : NodeIdx x), binaryTreeAdj u v = binaryTreeAdj v u
  | .node _ _ _, .root, .root => rfl
  | .node _ _ _, .root, .left _ => rfl
  | .node _ _ _, .root, .right _ => rfl
  | .node _ _ _, .left _, .root => rfl
  | .node _ _ _, .right _, .root => rfl
  | .node _ _ _, .left w₁, .left w₂ => binaryTreeAdj_symm w₁ w₂
  | .node _ _ _, .left _, .right _ => rfl
  | .node _ _ _, .right _, .left _ => rfl
  | .node _ _ _, .right w₁, .right w₂ => binaryTreeAdj_symm w₁ w₂

private lemma binaryTreeAdj_irrefl :
    ∀ {x : BinaryTree Unit} (u : NodeIdx x), binaryTreeAdj u u = false
  | .node _ _ _, .root => rfl
  | .node _ _ _, .left w => binaryTreeAdj_irrefl w
  | .node _ _ _, .right w => binaryTreeAdj_irrefl w

/-- The underlying simple graph on `NodeIdx x` of a planar binary tree `x : BinaryTree Unit`, in
which the root of each `.node () l r` is adjacent to the roots of `l` and `r` (when non-empty). -/
def binaryTreeNodeGraph (x : BinaryTree Unit) : SimpleGraph (NodeIdx x) where
  Adj u v := binaryTreeAdj u v = true
  symm := ⟨fun _ _ h ↦ by rwa [binaryTreeAdj_symm]⟩
  loopless := ⟨fun u h ↦ by rw [binaryTreeAdj_irrefl] at h; exact Bool.false_ne_true h⟩

/-- The root `.root` of `.node u l r` is adjacent to `.left w` iff `w` is the root of `l`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_root_left {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx l) :
    (binaryTreeNodeGraph (.node u l r)).Adj .root (.left w) ↔ isRootNode w = true :=
  Iff.rfl

/-- The root `.root` of `.node u l r` is adjacent to `.right w` iff `w` is the root of `r`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_root_right {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx r) :
    (binaryTreeNodeGraph (.node u l r)).Adj .root (.right w) ↔ isRootNode w = true :=
  Iff.rfl

/-- A left-subtree node `.left w` is adjacent to `.root` iff `w` is the root of `l`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_left_root {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx l) :
    (binaryTreeNodeGraph (.node u l r)).Adj (.left w) .root ↔ isRootNode w = true :=
  Iff.rfl

/-- A right-subtree node `.right w` is adjacent to `.root` iff `w` is the root of `r`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_right_root {u : Unit} {l r : BinaryTree Unit} (w : NodeIdx r) :
    (binaryTreeNodeGraph (.node u l r)).Adj (.right w) .root ↔ isRootNode w = true :=
  Iff.rfl

/-- Two left-subtree nodes `.left w₁` and `.left w₂` are adjacent iff `w₁` and `w₂` are adjacent
in `binaryTreeNodeGraph l`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_left_left {u : Unit} {l r : BinaryTree Unit} (w₁ w₂ : NodeIdx l) :
    (binaryTreeNodeGraph (.node u l r)).Adj (.left w₁) (.left w₂) ↔
      (binaryTreeNodeGraph l).Adj w₁ w₂ :=
  Iff.rfl

/-- Two right-subtree nodes `.right w₁` and `.right w₂` are adjacent iff `w₁` and `w₂` are
adjacent in `binaryTreeNodeGraph r`. -/
@[simp, grind =]
theorem binaryTreeNodeGraph_adj_right_right {u : Unit} {l r : BinaryTree Unit}
    (w₁ w₂ : NodeIdx r) :
    (binaryTreeNodeGraph (.node u l r)).Adj (.right w₁) (.right w₂) ↔
      (binaryTreeNodeGraph r).Adj w₁ w₂ :=
  Iff.rfl

/-- Nodes in the left and right subtrees of `.node u l r` are never adjacent. -/
@[simp]
theorem not_binaryTreeNodeGraph_adj_left_right {u : Unit} {l r : BinaryTree Unit}
    (w₁ : NodeIdx l) (w₂ : NodeIdx r) :
    ¬(binaryTreeNodeGraph (.node u l r)).Adj (.left w₁) (.right w₂) :=
  Bool.false_ne_true

/-- Nodes in the right and left subtrees of `.node u l r` are never adjacent. -/
@[simp]
theorem not_binaryTreeNodeGraph_adj_right_left {u : Unit} {l r : BinaryTree Unit}
    (w₁ : NodeIdx r) (w₂ : NodeIdx l) :
    ¬(binaryTreeNodeGraph (.node u l r)).Adj (.right w₁) (.left w₂) :=
  Bool.false_ne_true

private def rootNodeOfNeNil : {x : BinaryTree Unit} → x ≠ .nil → NodeIdx x
  | .nil, h => absurd rfl h
  | .node _ _ _, _ => .root

private def leftGraphHom (u : Unit) (l r : BinaryTree Unit) :
    binaryTreeNodeGraph l →g binaryTreeNodeGraph (.node u l r) where
  toFun := NodeIdx.left
  map_rel' h := h

private def rightGraphHom (u : Unit) (l r : BinaryTree Unit) :
    binaryTreeNodeGraph r →g binaryTreeNodeGraph (.node u l r) where
  toFun := NodeIdx.right
  map_rel' h := h

private lemma reachable_rootNodeOfNeNil (x : BinaryTree Unit) (hx : x ≠ .nil) :
    ∀ v : NodeIdx x, (binaryTreeNodeGraph x).Reachable (rootNodeOfNeNil hx) v := by
  induction x with
  | nil => exact absurd rfl hx
  | node u l r ihl ihr =>
    intro v
    cases v with
    | root => exact Reachable.refl NodeIdx.root
    | left w =>
      have hl : l ≠ .nil := fun h ↦ nomatch (h ▸ w)
      have hadj : (binaryTreeNodeGraph (.node u l r)).Adj .root (.left (rootNodeOfNeNil hl)) := by
        cases l with
        | nil => exact absurd rfl hl
        | node _ _ _ => rfl
      exact hadj.reachable.trans ((ihl hl w).map (leftGraphHom u l r))
    | right w =>
      have hr : r ≠ .nil := fun h ↦ nomatch (h ▸ w)
      have hadj : (binaryTreeNodeGraph (.node u l r)).Adj .root (.right (rootNodeOfNeNil hr)) := by
        cases r with
        | nil => exact absurd rfl hr
        | node _ _ _ => rfl
      exact hadj.reachable.trans ((ihr hr w).map (rightGraphHom u l r))

private lemma connected_binaryTreeNodeGraph {x : BinaryTree Unit} (hx : x ≠ .nil) :
    (binaryTreeNodeGraph x).Connected := by
  have : Nonempty (NodeIdx x) := ⟨rootNodeOfNeNil hx⟩
  exact Connected.mk fun v w ↦
    (reachable_rootNodeOfNeNil x hx v).symm.trans (reachable_rootNodeOfNeNil x hx w)

private lemma card_filter_isRootNode (x : BinaryTree Unit) :
    #(univ.filter (fun v : NodeIdx x ↦ isRootNode v = true)) = if x = .nil then 0 else 1 := by
  cases x with
  | nil => rfl
  | node u l r =>
    have hfilter : univ.filter (fun v : NodeIdx (.node u l r) ↦ isRootNode v = true) = {.root} := by
      ext v
      cases v <;> simp
    rw [hfilter, card_singleton]
    simp

private def neighborSetRootEquiv (u : Unit) (l r : BinaryTree Unit) :
    (binaryTreeNodeGraph (.node u l r)).neighborSet .root ≃
      {w : NodeIdx l // isRootNode w = true} ⊕ {w : NodeIdx r // isRootNode w = true} where
  toFun
    | ⟨.root, hv⟩ => Bool.noConfusion hv
    | ⟨.left w, hv⟩ => .inl ⟨w, hv⟩
    | ⟨.right w, hv⟩ => .inr ⟨w, hv⟩
  invFun
    | .inl ⟨w, hw⟩ => ⟨.left w, hw⟩
    | .inr ⟨w, hw⟩ => ⟨.right w, hw⟩
  left_inv := fun ⟨v, hv⟩ ↦ by cases v <;> [exact Bool.noConfusion hv; rfl; rfl]
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private lemma degree_binaryTreeNodeGraph_root (u : Unit) (l r : BinaryTree Unit) :
    (binaryTreeNodeGraph (.node u l r)).degree .root =
      (if l = .nil then 0 else 1) + (if r = .nil then 0 else 1) := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (neighborSetRootEquiv u l r),
    Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype, card_filter_isRootNode,
    card_filter_isRootNode]

/-- The root vertex `.root` of `binaryTreeNodeGraph (.node u l r)` has degree at most `2`. -/
theorem degree_binaryTreeNodeGraph_root_le_two (u : Unit) (l r : BinaryTree Unit) :
    (binaryTreeNodeGraph (.node u l r)).degree .root ≤ 2 := by
  rw [degree_binaryTreeNodeGraph_root]
  split_ifs <;> omega

private def neighborSetLeftEquiv (u : Unit) (l r : BinaryTree Unit) (w : NodeIdx l) :
    (binaryTreeNodeGraph (.node u l r)).neighborSet (.left w) ≃
      (binaryTreeNodeGraph l).neighborSet w ⊕ {_p : Unit // isRootNode w = true} where
  toFun
    | ⟨.root, hv⟩ => .inr ⟨(), hv⟩
    | ⟨.left w', hv⟩ => .inl ⟨w', hv⟩
    | ⟨.right _, hv⟩ => Bool.noConfusion hv
  invFun
    | .inl ⟨w', hw'⟩ => ⟨.left w', hw'⟩
    | .inr ⟨(), hw⟩ => ⟨.root, hw⟩
  left_inv := fun ⟨v, hv⟩ ↦ by cases v <;> [rfl; rfl; exact Bool.noConfusion hv]
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨⟨⟩, _⟩ <;> rfl

private lemma degree_binaryTreeNodeGraph_left (u : Unit) (l r : BinaryTree Unit) (w : NodeIdx l) :
    (binaryTreeNodeGraph (.node u l r)).degree (.left w) =
      (binaryTreeNodeGraph l).degree w + (if isRootNode w = true then 1 else 0) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (neighborSetLeftEquiv u l r w), Fintype.card_sum]
  congr 1
  by_cases h : isRootNode w = true <;> simp [h]

private def neighborSetRightEquiv (u : Unit) (l r : BinaryTree Unit) (w : NodeIdx r) :
    (binaryTreeNodeGraph (.node u l r)).neighborSet (.right w) ≃
      (binaryTreeNodeGraph r).neighborSet w ⊕ {_p : Unit // isRootNode w = true} where
  toFun
    | ⟨.root, hv⟩ => .inr ⟨(), hv⟩
    | ⟨.left _, hv⟩ => Bool.noConfusion hv
    | ⟨.right w', hv⟩ => .inl ⟨w', hv⟩
  invFun
    | .inl ⟨w', hw'⟩ => ⟨.right w', hw'⟩
    | .inr ⟨(), hw⟩ => ⟨.root, hw⟩
  left_inv := fun ⟨v, hv⟩ ↦ by cases v <;> [rfl; exact Bool.noConfusion hv; rfl]
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨⟨⟩, _⟩ <;> rfl

private lemma degree_binaryTreeNodeGraph_right (u : Unit) (l r : BinaryTree Unit) (w : NodeIdx r) :
    (binaryTreeNodeGraph (.node u l r)).degree (.right w) =
      (binaryTreeNodeGraph r).degree w + (if isRootNode w = true then 1 else 0) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (neighborSetRightEquiv u l r w), Fintype.card_sum]
  congr 1
  by_cases h : isRootNode w = true <;> simp [h]

private lemma degree_le_two_of_isRootNode :
    ∀ {x : BinaryTree Unit} {w : NodeIdx x},
      isRootNode w = true → (binaryTreeNodeGraph x).degree w ≤ 2
  | .node u l r, .root, _ => degree_binaryTreeNodeGraph_root_le_two u l r
  | .node _ _ _, .left _, hw => Bool.noConfusion hw
  | .node _ _ _, .right _, hw => Bool.noConfusion hw

/-- Every vertex in `binaryTreeNodeGraph x` has degree at most `3`. -/
theorem degree_binaryTreeNodeGraph_le_three (x : BinaryTree Unit) (v : NodeIdx x) :
    (binaryTreeNodeGraph x).degree v ≤ 3 := by
  induction x with
  | nil => nomatch v
  | node u l r ihl ihr =>
    cases v with
    | root => exact (degree_binaryTreeNodeGraph_root_le_two u l r).trans (by omega)
    | left w =>
      rw [degree_binaryTreeNodeGraph_left]
      split_ifs with hw
      · have := degree_le_two_of_isRootNode hw; omega
      · simpa using ihl w
    | right w =>
      rw [degree_binaryTreeNodeGraph_right]
      split_ifs with hw
      · have := degree_le_two_of_isRootNode hw; omega
      · simpa using ihr w

private lemma sum_degrees_binaryTreeNodeGraph (x : BinaryTree Unit) :
    ∑ v : NodeIdx x, (binaryTreeNodeGraph x).degree v = 2 * (x.numNodes - 1) := by
  induction x with
  | nil => rfl
  | node u l r ihl ihr =>
    have hsum :
        (∑ v : NodeIdx (.node u l r), (binaryTreeNodeGraph (.node u l r)).degree v) =
          (binaryTreeNodeGraph (.node u l r)).degree .root +
            (∑ w : NodeIdx l, (binaryTreeNodeGraph (.node u l r)).degree (.left w)) +
            (∑ w : NodeIdx r, (binaryTreeNodeGraph (.node u l r)).degree (.right w)) := by
      have h1 := Fintype.sum_equiv (nodeIdxEquiv u l r)
        (fun v ↦ (binaryTreeNodeGraph (.node u l r)).degree v)
        (fun s ↦ (binaryTreeNodeGraph (.node u l r)).degree ((nodeIdxEquiv u l r).symm s))
        (fun v ↦ by rw [(nodeIdxEquiv u l r).symm_apply_apply])
      rw [h1, Fintype.sum_option, Fintype.sum_sum_type, add_assoc]
      rfl
    rw [hsum, degree_binaryTreeNodeGraph_root]
    simp_rw [degree_binaryTreeNodeGraph_left, degree_binaryTreeNodeGraph_right,
      Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, card_filter_isRootNode, ihl, ihr]
    cases l <;> cases r <;> simp only [BinaryTree.numNodes, reduceCtorEq, ↓reduceIte] <;> omega

/-- For every non-empty planar binary tree `x : BinaryTree Unit`, its underlying simple graph
`binaryTreeNodeGraph x` is a tree. -/
theorem isTree_binaryTreeNodeGraph {x : BinaryTree Unit} (hx : x ≠ .nil) :
    (binaryTreeNodeGraph x).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_binaryTreeNodeGraph hx, ?_⟩
  have h2 := (binaryTreeNodeGraph x).sum_degrees_eq_twice_card_edges
  rw [sum_degrees_binaryTreeNodeGraph] at h2
  have hx1 : 1 ≤ x.numNodes := by
    cases x with
    | nil => exact absurd rfl hx
    | node _ _ _ => simp
  have hedge : #(binaryTreeNodeGraph x).edgeFinset = x.numNodes - 1 := by omega
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hedge, Nat.card_eq_fintype_card, card_nodeIdx]
  omega

/-! ### Isomorphism Fiber Bound (`≤ t * 2 ^ t`) -/

private def nodeDepth : {x : BinaryTree Unit} → NodeIdx x → ℕ
  | .node _ _ _, .root => 0
  | .node _ _ _, .left w => nodeDepth w + 1
  | .node _ _ _, .right w => nodeDepth w + 1

private lemma nodeDepth_eq_zero_iff :
    ∀ {x : BinaryTree Unit} (v : NodeIdx x), nodeDepth v = 0 ↔ isRootNode v = true
  | .node _ _ _, .root => by simp [nodeDepth, isRootNode]
  | .node _ _ _, .left _ => by simp [nodeDepth, isRootNode]
  | .node _ _ _, .right _ => by simp [nodeDepth, isRootNode]

private def parentOpt : {x : BinaryTree Unit} → NodeIdx x → Option (NodeIdx x)
  | .node _ _ _, .root => none
  | .node _ _ _, .left w =>
    if isRootNode w = true then some .root else (parentOpt w).map NodeIdx.left
  | .node _ _ _, .right w =>
    if isRootNode w = true then some .root else (parentOpt w).map NodeIdx.right

/-- Optional left (`b = false`) or right (`b = true`) child of `u : NodeIdx x`. -/
private def childOpt (b : Bool) : {x : BinaryTree Unit} → NodeIdx x → Option (NodeIdx x)
  | .node _ l r, .root =>
    match b with
    | false => (rootNodeOpt l).map NodeIdx.left
    | true => (rootNodeOpt r).map NodeIdx.right
  | .node _ _ _, .left w => (childOpt b w).map NodeIdx.left
  | .node _ _ _, .right w => (childOpt b w).map NodeIdx.right

private def subtreeAt : {x : BinaryTree Unit} → NodeIdx x → BinaryTree Unit
  | .node _ l r, .root => .node () l r
  | .node _ _ _, .left w => subtreeAt w
  | .node _ _ _, .right w => subtreeAt w

private lemma parentOpt_eq_none_iff :
    ∀ {x : BinaryTree Unit} (u : NodeIdx x), parentOpt u = none ↔ isRootNode u = true
  | .node _ _ _, .root => by simp [parentOpt]
  | .node _ _ _, .left w => by
    simp only [parentOpt, isRootNode_left, Bool.false_eq_true, iff_false]
    split_ifs with h
    · simp
    · rw [Option.map_eq_none_iff]
      exact fun hp ↦ h ((parentOpt_eq_none_iff w).mp hp)
  | .node _ _ _, .right w => by
    simp only [parentOpt, isRootNode_right, Bool.false_eq_true, iff_false]
    split_ifs with h
    · simp
    · rw [Option.map_eq_none_iff]
      exact fun hp ↦ h ((parentOpt_eq_none_iff w).mp hp)

private lemma nodeDepth_parentOpt :
    ∀ {x : BinaryTree Unit} {u p : NodeIdx x},
      parentOpt u = some p → nodeDepth p + 1 = nodeDepth u
  | .node _ _ _, .root, _, hp => by simp [parentOpt] at hp
  | .node _ _ _, .left w, p, hp => by
    rw [parentOpt] at hp
    split_ifs at hp with hw
    · injection hp with hp
      subst hp
      simp [nodeDepth, (nodeDepth_eq_zero_iff w).mpr hw]
    · rw [Option.map_eq_some_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩
      have ih := nodeDepth_parentOpt hp'
      simp only [nodeDepth]; omega
  | .node _ _ _, .right w, p, hp => by
    rw [parentOpt] at hp
    split_ifs at hp with hw
    · injection hp with hp
      subst hp
      simp [nodeDepth, (nodeDepth_eq_zero_iff w).mpr hw]
    · rw [Option.map_eq_some_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩
      have ih := nodeDepth_parentOpt hp'
      simp only [nodeDepth]; omega

private lemma nodeDepth_childOpt (b : Bool) :
    ∀ {x : BinaryTree Unit} {u c : NodeIdx x},
      childOpt b u = some c → nodeDepth c = nodeDepth u + 1
  | .node _ l r, .root, c, hc => by
    cases b <;>
    · simp only [childOpt, Option.map_eq_some_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      simp [nodeDepth, (nodeDepth_eq_zero_iff c').mpr ((isRootNode_eq_true_iff c').mpr hc')]
  | .node _ _ _, .left w, c, hc => by
    simp only [childOpt, Option.map_eq_some_iff] at hc
    rcases hc with ⟨c', hc', rfl⟩
    simp [nodeDepth, nodeDepth_childOpt b hc']
  | .node _ _ _, .right w, c, hc => by
    simp only [childOpt, Option.map_eq_some_iff] at hc
    rcases hc with ⟨c', hc', rfl⟩
    simp [nodeDepth, nodeDepth_childOpt b hc']

private lemma childOpt_false_ne_childOpt_true :
    ∀ {x : BinaryTree Unit} {u cL cR : NodeIdx x},
      childOpt false u = some cL → childOpt true u = some cR → cL ≠ cR
  | .node _ _ _, .root, cL, cR, hcL, hcR => by
    simp only [childOpt, Option.map_eq_some_iff] at hcL hcR
    rcases hcL with ⟨_, _, rfl⟩
    rcases hcR with ⟨_, _, rfl⟩
    simp
  | .node _ _ _, .left w, cL, cR, hcL, hcR => by
    simp only [childOpt, Option.map_eq_some_iff] at hcL hcR
    rcases hcL with ⟨cL', hcL', rfl⟩
    rcases hcR with ⟨cR', hcR', rfl⟩
    exact fun h ↦ childOpt_false_ne_childOpt_true hcL' hcR' (NodeIdx.left.inj h)
  | .node _ _ _, .right w, cL, cR, hcL, hcR => by
    simp only [childOpt, Option.map_eq_some_iff] at hcL hcR
    rcases hcL with ⟨cL', hcL', rfl⟩
    rcases hcR with ⟨cR', hcR', rfl⟩
    exact fun h ↦ childOpt_false_ne_childOpt_true hcL' hcR' (NodeIdx.right.inj h)

private lemma parentOpt_of_childOpt (b : Bool) :
    ∀ {x : BinaryTree Unit} {u c : NodeIdx x},
      childOpt b u = some c → parentOpt c = some u
  | .node _ l r, .root, c, hc => by
    cases b <;>
    · simp only [childOpt, Option.map_eq_some_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      simp [parentOpt, (isRootNode_eq_true_iff c').mpr hc']
  | .node _ _ _, .left w, c, hc => by
    simp only [childOpt, Option.map_eq_some_iff] at hc
    rcases hc with ⟨c', hc', rfl⟩
    have hd := nodeDepth_childOpt b hc'
    have hnr : ¬isRootNode c' = true := fun hr ↦ by
      have h0 := (nodeDepth_eq_zero_iff c').mpr hr; omega
    simp [parentOpt, hnr, parentOpt_of_childOpt b hc']
  | .node _ _ _, .right w, c, hc => by
    simp only [childOpt, Option.map_eq_some_iff] at hc
    rcases hc with ⟨c', hc', rfl⟩
    have hd := nodeDepth_childOpt b hc'
    have hnr : ¬isRootNode c' = true := fun hr ↦ by
      have h0 := (nodeDepth_eq_zero_iff c').mpr hr; omega
    simp [parentOpt, hnr, parentOpt_of_childOpt b hc']

private lemma adj_binaryTreeNodeGraph_iff_parent_or_child :
    ∀ {x : BinaryTree Unit} (u z : NodeIdx x),
      (binaryTreeNodeGraph x).Adj u z ↔
        parentOpt u = some z ∨ childOpt false u = some z ∨ childOpt true u = some z
  | .node _ l r, .root, .root => by
    simp [parentOpt, childOpt]
  | .node _ l r, .root, .left w => by
    simp [parentOpt, childOpt, isRootNode_eq_true_iff]
  | .node _ l r, .root, .right w => by
    simp [parentOpt, childOpt, isRootNode_eq_true_iff]
  | .node _ l r, .left w, .root => by
    by_cases hw : isRootNode w = true <;> simp [parentOpt, childOpt, hw]
  | .node _ l r, .right w, .root => by
    by_cases hw : isRootNode w = true <;> simp [parentOpt, childOpt, hw]
  | .node _ l r, .left w₁, .left w₂ => by
    rw [binaryTreeNodeGraph_adj_left_left, adj_binaryTreeNodeGraph_iff_parent_or_child]
    by_cases hw : isRootNode w₁ = true
    · simp [parentOpt, childOpt, hw, (parentOpt_eq_none_iff w₁).mpr hw]
    · simp [parentOpt, childOpt, hw]
  | .node _ l r, .left w₁, .right w₂ => by
    by_cases hw : isRootNode w₁ = true <;> simp [parentOpt, childOpt, hw]
  | .node _ l r, .right w₁, .left w₂ => by
    by_cases hw : isRootNode w₁ = true <;> simp [parentOpt, childOpt, hw]
  | .node _ l r, .right w₁, .right w₂ => by
    rw [binaryTreeNodeGraph_adj_right_right, adj_binaryTreeNodeGraph_iff_parent_or_child]
    by_cases hw : isRootNode w₁ = true
    · simp [parentOpt, childOpt, hw, (parentOpt_eq_none_iff w₁).mpr hw]
    · simp [parentOpt, childOpt, hw]

private lemma subtreeAt_eq_node :
    ∀ {x : BinaryTree Unit} (u : NodeIdx x),
      subtreeAt u =
        .node ()
          (match childOpt false u with | none => .nil | some c => subtreeAt c)
          (match childOpt true u with | none => .nil | some c => subtreeAt c)
  | .node _ l r, .root => by
    rcases l with _ | ⟨⟨⟩, _, _⟩ <;> rcases r with _ | ⟨⟨⟩, _, _⟩ <;> rfl
  | .node _ _ _, .left w => by
    have ih := subtreeAt_eq_node w
    cases hL : childOpt false w <;> cases hR : childOpt true w <;>
    · rw [hL, hR] at ih; simpa [subtreeAt, childOpt, hL, hR] using ih
  | .node _ _ _, .right w => by
    have ih := subtreeAt_eq_node w
    cases hL : childOpt false w <;> cases hR : childOpt true w <;>
    · rw [hL, hR] at ih; simpa [subtreeAt, childOpt, hL, hR] using ih

private def childOrientBit {t : ℕ} {G : SimpleGraph (Fin t)} (x : BinaryTree Unit)
    (φ : binaryTreeNodeGraph x ≃g G) (v : Fin t) : Bool :=
  let u := φ.symm v
  match childOpt false u, childOpt true u with
  | none, some _ => true
  | some cL, some cR => decide (φ cL < φ cR)
  | _, _ => false

private lemma child_image_iff {t : ℕ} {G : SimpleGraph (Fin t)} {x : BinaryTree Unit}
    (φ : binaryTreeNodeGraph x ≃g G) (u : NodeIdx x) (w : Fin t) :
    ((childOpt false u).map φ = some w ∨ (childOpt true u).map φ = some w) ↔
      G.Adj (φ u) w ∧ (parentOpt u).map φ ≠ some w := by
  have hadj_iso : G.Adj (φ u) w ↔ (binaryTreeNodeGraph x).Adj u (φ.symm w) := by
    have h1 : G.Adj (φ u) w ↔ G.Adj (φ u) (φ (φ.symm w)) := by rw [φ.apply_symm_apply]
    exact h1.trans φ.map_rel_iff
  rw [hadj_iso, adj_binaryTreeNodeGraph_iff_parent_or_child]
  have opt_iff : ∀ o : Option (NodeIdx x), o = some (φ.symm w) ↔ o.map φ = some w := by
    rintro (_ | z)
    · simp
    · simp only [Option.some.injEq, Option.map_some]
      exact ⟨fun h ↦ by rw [h, φ.apply_symm_apply], fun h ↦ by rw [← h, φ.symm_apply_apply]⟩
  rw [opt_iff (parentOpt u), opt_iff (childOpt false u), opt_iff (childOpt true u)]
  constructor
  · intro hchild
    refine ⟨Or.inr hchild, fun hpar ↦ ?_⟩
    rw [Option.map_eq_some_iff] at hpar
    rcases hpar with ⟨p, hp, rfl⟩
    have hdp := nodeDepth_parentOpt hp
    rcases hchild with hL | hR
    · rw [Option.map_eq_some_iff] at hL
      rcases hL with ⟨c, hc, hpc⟩
      have hdc := nodeDepth_childOpt false hc
      have hcp : c = p := φ.injective hpc
      subst hcp
      omega
    · rw [Option.map_eq_some_iff] at hR
      rcases hR with ⟨c, hc, hpc⟩
      have hdc := nodeDepth_childOpt true hc
      have hcp : c = p := φ.injective hpc
      subst hcp
      omega
  · rintro ⟨hpar | hchild, hnotpar⟩
    · exact absurd hpar hnotpar
    · exact hchild

private lemma pair_eq_of_set_eq_of_decide_lt_eq {α : Type*} [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂)
    (hset : ∀ w, (w = a₁ ∨ w = b₁) ↔ (w = a₂ ∨ w = b₂))
    (hbit : decide (a₁ < b₁) = decide (a₂ < b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rw [decide_eq_decide] at hbit
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := (hset a₁).mp (Or.inl rfl)
  have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := (hset b₁).mp (Or.inr rfl)
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with hba | hbb
  · exact absurd hba.symm hne₁
  · exact ⟨rfl, hbb⟩
  · subst hba
    exfalso
    rcases lt_trichotomy b₁ a₁ with hlt | heq | hgt
    · exact lt_asymm hlt (hbit.mpr hlt)
    · exact hne₂ heq
    · exact lt_asymm hgt (hbit.mp hgt)
  · exact absurd hbb.symm hne₁

private lemma subtreeAt_eq_of_iso_data :
    ∀ (k : ℕ) {t : ℕ} {G : SimpleGraph (Fin t)} {x₁ x₂ : BinaryTree Unit}
      (φ₁ : binaryTreeNodeGraph x₁ ≃g G) (φ₂ : binaryTreeNodeGraph x₂ ≃g G)
      (_hbits : childOrientBit x₁ φ₁ = childOrientBit x₂ φ₂)
      (u₁ : NodeIdx x₁) (u₂ : NodeIdx x₂)
      (_hk : (subtreeAt u₁).numNodes ≤ k)
      (_hu : φ₁ u₁ = φ₂ u₂)
      (_hpar : (parentOpt u₁).map φ₁ = (parentOpt u₂).map φ₂),
      subtreeAt u₁ = subtreeAt u₂
  | 0, _, _, _, _, _, _, _, u₁, _, hk, _, _ => by
    rw [subtreeAt_eq_node u₁] at hk; simp at hk
  | k + 1, _, _, x₁, x₂, φ₁, φ₂, hbits, u₁, u₂, hk, hu, hpar => by
    have hchild_eq : ∀ w : Fin _,
        ((childOpt false u₁).map φ₁ = some w ∨ (childOpt true u₁).map φ₁ = some w) ↔
          ((childOpt false u₂).map φ₂ = some w ∨ (childOpt true u₂).map φ₂ = some w) :=
      fun w ↦ by rw [child_image_iff φ₁ u₁ w, child_image_iff φ₂ u₂ w, hu, hpar]
    have hbit_u : childOrientBit x₁ φ₁ (φ₁ u₁) = childOrientBit x₂ φ₂ (φ₂ u₂) := by
      rw [← hu, congrFun hbits (φ₁ u₁)]
    simp only [childOrientBit, RelIso.symm_apply_apply] at hbit_u
    have hsub₁ := subtreeAt_eq_node u₁
    rw [hsub₁, subtreeAt_eq_node u₂]
    cases hL₁ : childOpt false u₁ <;> cases hR₁ : childOpt true u₁ <;>
      cases hL₂ : childOpt false u₂ <;> cases hR₂ : childOpt true u₂
    · rfl
    · exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₂ ‹_›)).mpr (by simp [hR₂])
    · exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₂ ‹_›)).mpr (by simp [hL₂])
    · exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₂ ‹NodeIdx x₂›)).mpr (by simp [hR₂])
    · exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₁ ‹_›)).mp (by simp [hR₁])
    · rename_i cR₁ cR₂
      have hc : φ₁ cR₁ = φ₂ cR₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cR₁)).mp (by simp [hR₁])
      have hpar_c : (parentOpt cR₁).map φ₁ = (parentOpt cR₂).map φ₂ := by
        rw [parentOpt_of_childOpt true hR₁, parentOpt_of_childOpt true hR₂]; simp [hu]
      have hk_c : (subtreeAt cR₁).numNodes ≤ k := by rw [hsub₁, hL₁, hR₁] at hk; simp at hk; omega
      dsimp only
      rw [subtreeAt_eq_of_iso_data k φ₁ φ₂ hbits cR₁ cR₂ hk_c hc hpar_c]
    · simp [hL₁, hR₁, hL₂, hR₂] at hbit_u
    · rename_i cR₁ cL₂ cR₂
      have hcL : φ₂ cL₂ = φ₁ cR₁ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₂ cL₂)).mpr (by simp [hL₂])
      have hcR : φ₂ cR₂ = φ₁ cR₁ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₂ cR₂)).mpr (by simp [hR₂])
      exact absurd (hcL.trans hcR.symm) (φ₂.injective.ne (childOpt_false_ne_childOpt_true hL₂ hR₂))
    · exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₁ ‹_›)).mp (by simp [hL₁])
    · simp [hL₁, hR₁, hL₂, hR₂] at hbit_u
    · rename_i cL₁ cL₂
      have hc : φ₁ cL₁ = φ₂ cL₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cL₁)).mp (by simp [hL₁])
      have hpar_c : (parentOpt cL₁).map φ₁ = (parentOpt cL₂).map φ₂ := by
        rw [parentOpt_of_childOpt false hL₁, parentOpt_of_childOpt false hL₂]; simp [hu]
      have hk_c : (subtreeAt cL₁).numNodes ≤ k := by rw [hsub₁, hL₁, hR₁] at hk; simp at hk; omega
      dsimp only
      rw [subtreeAt_eq_of_iso_data k φ₁ φ₂ hbits cL₁ cL₂ hk_c hc hpar_c]
    · rename_i cL₁ cL₂ cR₂
      have hcL : φ₂ cL₂ = φ₁ cL₁ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₂ cL₂)).mpr (by simp [hL₂])
      have hcR : φ₂ cR₂ = φ₁ cL₁ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₂ cR₂)).mpr (by simp [hR₂])
      exact absurd (hcL.trans hcR.symm) (φ₂.injective.ne (childOpt_false_ne_childOpt_true hL₂ hR₂))
    · rename_i cL₁ cR₁
      exfalso; simpa [hL₁, hR₁, hL₂, hR₂] using (hchild_eq (φ₁ cL₁)).mp (by simp [hL₁])
    · rename_i cL₁ cR₁ cR₂
      have hcL : φ₁ cL₁ = φ₂ cR₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cL₁)).mp (by simp [hL₁])
      have hcR : φ₁ cR₁ = φ₂ cR₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cR₁)).mp (by simp [hR₁])
      exact absurd (hcL.trans hcR.symm) (φ₁.injective.ne (childOpt_false_ne_childOpt_true hL₁ hR₁))
    · rename_i cL₁ cR₁ cL₂
      have hcL : φ₁ cL₁ = φ₂ cL₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cL₁)).mp (by simp [hL₁])
      have hcR : φ₁ cR₁ = φ₂ cL₂ := by
        simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using (hchild_eq (φ₁ cR₁)).mp (by simp [hR₁])
      exact absurd (hcL.trans hcR.symm) (φ₁.injective.ne (childOpt_false_ne_childOpt_true hL₁ hR₁))
    · rename_i cL₁ cR₁ cL₂ cR₂
      simp only [hL₁, hR₁, hL₂, hR₂] at hbit_u
      have hset : ∀ w, (w = φ₁ cL₁ ∨ w = φ₁ cR₁) ↔ (w = φ₂ cL₂ ∨ w = φ₂ cR₂) :=
        fun w ↦ by simpa [hL₁, hR₁, hL₂, hR₂, eq_comm] using hchild_eq w
      obtain ⟨hcL, hcR⟩ := pair_eq_of_set_eq_of_decide_lt_eq
        (φ₁.injective.ne (childOpt_false_ne_childOpt_true hL₁ hR₁))
        (φ₂.injective.ne (childOpt_false_ne_childOpt_true hL₂ hR₂)) hset hbit_u
      have hpar_L : (parentOpt cL₁).map φ₁ = (parentOpt cL₂).map φ₂ := by
        rw [parentOpt_of_childOpt false hL₁, parentOpt_of_childOpt false hL₂]; simp [hu]
      have hpar_R : (parentOpt cR₁).map φ₁ = (parentOpt cR₂).map φ₂ := by
        rw [parentOpt_of_childOpt true hR₁, parentOpt_of_childOpt true hR₂]; simp [hu]
      have hk_LR : (subtreeAt cL₁).numNodes ≤ k ∧ (subtreeAt cR₁).numNodes ≤ k := by
        rw [hsub₁, hL₁, hR₁] at hk; simp only [BinaryTree.numNodes] at hk; omega
      dsimp only
      rw [subtreeAt_eq_of_iso_data k φ₁ φ₂ hbits cL₁ cL₂ hk_LR.1 hcL hpar_L,
        subtreeAt_eq_of_iso_data k φ₁ φ₂ hbits cR₁ cR₂ hk_LR.2 hcR hpar_R]

private lemma subtreeAt_rootNodeOfNeNil :
    ∀ {x : BinaryTree Unit} (hx : x ≠ .nil), subtreeAt (rootNodeOfNeNil hx) = x
  | .nil, hx => absurd rfl hx
  | .node () _ _, _ => rfl

private lemma parentOpt_rootNodeOfNeNil :
    ∀ {x : BinaryTree Unit} (hx : x ≠ .nil), parentOpt (rootNodeOfNeNil hx) = none
  | .nil, hx => absurd rfl hx
  | .node _ _ _, _ => rfl

/-- For every `t ≥ 1` and any simple graph `G : SimpleGraph (Fin t)`, at most `t * 2 ^ t` planar
binary trees in `BinaryTree.treesOfNumNodesEq t` have underlying graph `binaryTreeNodeGraph x`
isomorphic to `G`. -/
theorem card_filter_iso_binaryTreeNodeGraph_le {t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin t)) :
    #((BinaryTree.treesOfNumNodesEq t).filter
      (fun x ↦ Nonempty (binaryTreeNodeGraph x ≃g G))) ≤ t * 2 ^ t := by
  let S := (BinaryTree.treesOfNumNodesEq t).filter (fun x ↦ Nonempty (binaryTreeNodeGraph x ≃g G))
  have hx_ne : ∀ x : S, x.1 ≠ .nil := by
    rintro ⟨x, hx⟩ hnil
    have hnodes : x.numNodes = t := BinaryTree.mem_treesOfNumNodesEq.mp (mem_filter.mp hx).1
    change x = .nil at hnil
    subst hnil; simp at hnodes; omega
  let chosenIso : (x : S) → binaryTreeNodeGraph x.1 ≃g G :=
    fun x ↦ Classical.choice (mem_filter.mp x.2).2
  let encode : S → Fin t × (Fin t → Bool) :=
    fun x ↦ (chosenIso x (rootNodeOfNeNil (hx_ne x)), childOrientBit x.1 (chosenIso x))
  have hinj : Function.Injective encode := by
    intro x₁ x₂ heq
    obtain ⟨hroot, hbits⟩ := Prod.mk.inj heq
    apply Subtype.ext
    have hsub := subtreeAt_eq_of_iso_data x₁.1.numNodes (chosenIso x₁) (chosenIso x₂) hbits
      (rootNodeOfNeNil (hx_ne x₁)) (rootNodeOfNeNil (hx_ne x₂))
      (by rw [subtreeAt_rootNodeOfNeNil]) hroot
      (by rw [parentOpt_rootNodeOfNeNil, parentOpt_rootNodeOfNeNil]; rfl)
    rwa [subtreeAt_rootNodeOfNeNil, subtreeAt_rootNodeOfNeNil] at hsub
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin t × (Fin t → Bool)) := Fintype.card_le_of_injective encode hinj
    _ = t * 2 ^ t := by simp

/-! ### Pairwise Non-Isomorphic Bounded-Degree Trees -/

private lemma degree_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (φ v))] :
    H.degree (φ v) = G.degree v := by
  simp_rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun w ↦ ⟨φ.symm w.1, by
        have hw' : H.Adj (φ v) (φ (φ.symm w.1)) := by rw [φ.apply_symm_apply]; exact w.2
        exact φ.map_rel_iff.mp hw'⟩
      invFun := fun u ↦ ⟨φ u.1, φ.map_rel_iff.mpr u.2⟩
      left_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
      right_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1) }

private def graphIsoSetoid (t : ℕ) : Setoid (SimpleGraph (Fin t)) where
  r G₁ G₂ := Nonempty (G₁ ≃g G₂)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩ }

/-- For every `t ≥ 1`, there exists a finite set `𝒯` of pairwise non-isomorphic trees on `Fin t`
with maximum degree at most `3` and cardinality at least `2 ^ (t - 1) / (t ^ (3 / 2) * (t + 1))`. -/
theorem exists_nonIso_trees_degree_le_three {t : ℕ} (ht : 1 ≤ t) :
    ∃ 𝒯 : Finset (SimpleGraph (Fin t)),
      (∀ T ∈ 𝒯, T.IsTree ∧ ∀ v : Fin t, T.degree v ≤ 3) ∧
      (𝒯 : Set (SimpleGraph (Fin t))).Pairwise (fun T₁ T₂ ↦ IsEmpty (T₁ ≃g T₂)) ∧
      (2 : ℝ) ^ (t - 1) / ((t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1)) ≤ (𝒯.card : ℝ) := by
  let B := BinaryTree.treesOfNumNodesEq t
  have hcard_eq : ∀ x ∈ B, Fintype.card (NodeIdx x) = Fintype.card (Fin t) := by
    intro x hx
    rw [card_nodeIdx, Fintype.card_fin, BinaryTree.mem_treesOfNumNodesEq.mp hx]
  let eqvOfMem : (x : B) → NodeIdx x.1 ≃ Fin t :=
    fun x ↦ Fintype.equivOfCardEq (hcard_eq x.1 x.2)
  let graphOfMem : B → SimpleGraph (Fin t) :=
    fun x ↦ (binaryTreeNodeGraph x.1).comap (eqvOfMem x).symm
  have hiso_mem : ∀ x : B, Nonempty (binaryTreeNodeGraph x.1 ≃g graphOfMem x) :=
    fun x ↦ ⟨⟨eqvOfMem x, by simp [graphOfMem]⟩⟩
  have hprop_mem : ∀ x : B, (graphOfMem x).IsTree ∧ ∀ v : Fin t, (graphOfMem x).degree v ≤ 3 := by
    intro x
    obtain ⟨φ⟩ := hiso_mem x
    have hx_ne : x.1 ≠ .nil := by
      have hn := BinaryTree.mem_treesOfNumNodesEq.mp x.2
      intro hnil; rw [hnil] at hn; simp at hn; omega
    refine ⟨φ.isTree_iff.mp (isTree_binaryTreeNodeGraph hx_ne), fun v ↦ ?_⟩
    have hv : v = φ (φ.symm v) := (φ.apply_symm_apply v).symm
    have hdeg_eq : (graphOfMem x).degree v = (binaryTreeNodeGraph x.1).degree (φ.symm v) := by
      conv_lhs => rw [hv]
      exact degree_eq_of_iso φ (φ.symm v)
    exact hdeg_eq.trans_le (degree_binaryTreeNodeGraph_le_three x.1 (φ.symm v))
  let 𝒮 : Finset (SimpleGraph (Fin t)) := B.attach.image graphOfMem
  let q : SimpleGraph (Fin t) → Quotient (graphIsoSetoid t) := Quotient.mk (graphIsoSetoid t)
  let 𝒬 : Finset (Quotient (graphIsoSetoid t)) := 𝒮.image q
  let rep : 𝒬 → SimpleGraph (Fin t) := fun c ↦ Classical.choose (mem_image.mp c.2)
  have hrep_mem : ∀ c : 𝒬, rep c ∈ 𝒮 ∧ q (rep c) = c.1 :=
    fun c ↦ Classical.choose_spec (mem_image.mp c.2)
  let 𝒯 : Finset (SimpleGraph (Fin t)) := 𝒬.attach.image rep
  refine ⟨𝒯, ?_, ?_, ?_⟩
  · intro T hT
    rcases mem_image.mp hT with ⟨c, _, rfl⟩
    rcases mem_image.mp (hrep_mem c).1 with ⟨x, _, hgx⟩
    rw [← hgx]
    exact ⟨(hprop_mem x).1, fun v ↦ by convert (hprop_mem x).2 v⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases mem_image.mp hT₁ with ⟨c₁, _, rfl⟩
    rcases mem_image.mp hT₂ with ⟨c₂, _, rfl⟩
    refine ⟨fun φ ↦ hne ?_⟩
    have hqeq : q (rep c₁) = q (rep c₂) := Quotient.sound ⟨φ⟩
    rw [(hrep_mem c₁).2, (hrep_mem c₂).2] at hqeq
    exact congrArg rep (Subtype.ext hqeq)
  · have hB_sub :
        B ⊆ 𝒯.biUnion (fun T ↦ B.filter (fun x ↦ Nonempty (binaryTreeNodeGraph x ≃g T))) := by
      intro x hx
      rw [mem_biUnion]
      let xb : B := ⟨x, hx⟩
      have hgS : graphOfMem xb ∈ 𝒮 := mem_image_of_mem graphOfMem (mem_attach B xb)
      let c : 𝒬 := ⟨q (graphOfMem xb), mem_image_of_mem q hgS⟩
      refine ⟨rep c, mem_image_of_mem rep (mem_attach 𝒬 c), mem_filter.mpr ⟨hx, ?_⟩⟩
      obtain ⟨ψ⟩ := Quotient.exact (hrep_mem c).2.symm
      obtain ⟨φ⟩ := hiso_mem xb
      exact ⟨φ.trans ψ⟩
    have hcat_le : catalan t ≤ 𝒯.card * (t * 2 ^ t) := by
      calc
        catalan t = #B := (BinaryTree.treesOfNumNodesEq_card_eq_catalan t).symm
        _ ≤ #(𝒯.biUnion (fun T ↦ B.filter (fun x ↦ Nonempty (binaryTreeNodeGraph x ≃g T)))) :=
              card_le_card hB_sub
        _ ≤ ∑ T ∈ 𝒯, #(B.filter (fun x ↦ Nonempty (binaryTreeNodeGraph x ≃g T))) :=
              card_biUnion_le
        _ ≤ ∑ _T ∈ 𝒯, (t * 2 ^ t) :=
              sum_le_sum fun T _ ↦ card_filter_iso_binaryTreeNodeGraph_le ht T
        _ = 𝒯.card * (t * 2 ^ t) := by simp
    have hdenom_pos : (0 : ℝ) < (t : ℝ) * (2 : ℝ) ^ t := by positivity
    have hcat_real : (catalan t : ℝ) / ((t : ℝ) * (2 : ℝ) ^ t) ≤ (𝒯.card : ℝ) := by
      rw [div_le_iff₀ hdenom_pos]
      exact_mod_cast hcat_le
    exact (two_pow_div_rpow_mul_le_catalan_div ht).trans hcat_real

/-! ### Specialization to `t = ⌊3 log₂ n⌋₊` -/

private lemma floor_three_logb_two_aux {n : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ≤ Real.log (n : ℝ) ∧
      4 * Real.log (n : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) ∧
      3 * Real.logb 2 (n : ℝ) ≤ 5 * Real.log (n : ℝ) ∧
      2 ≤ ⌊3 * Real.logb 2 (n : ℝ)⌋₊ := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4div : (4 : ℝ) < 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]; linarith [Real.log_two_lt_d9]
  have h5div : 3 / Real.log 2 < (5 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  have hlog8 : Real.log 8 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog8_val : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_ge : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    linarith [Real.log_two_gt_d9, hlog8, hlog8_val]
  have hlogb_eq : 3 * Real.logb 2 (n : ℝ) = (3 / Real.log 2) * Real.log (n : ℝ) := by
    rw [Real.logb]; ring
  have h4 : 4 * Real.log (n : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by rw [hlogb_eq]; nlinarith
  have h5 : 3 * Real.logb 2 (n : ℝ) ≤ 5 * Real.log (n : ℝ) := by rw [hlogb_eq]; nlinarith
  have ht2 : 2 ≤ ⌊3 * Real.logb 2 (n : ℝ)⌋₊ := by
    have ht_gt : (7 : ℝ) < (⌊3 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (3 * Real.logb 2 (n : ℝ))]
    by_contra hlt
    have : (⌊3 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ 1 := by
      exact_mod_cast (show ⌊3 * Real.logb 2 (n : ℝ)⌋₊ ≤ 1 by omega)
    linarith
  exact ⟨hlog_ge, h4, h5, ht2⟩

/-- Eventually as `n → ∞`, the integer `t = ⌊3 * Real.logb 2 n⌋₊` satisfies both
`(5 / 2) * Real.log n ≤ ((t - 1 : ℕ) : ℝ)` and `(t : ℝ) ≤ 5 * Real.log n`. -/
theorem eventually_floor_three_logb_two_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((⌊3 * Real.logb 2 (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) ∧
        (⌊3 * Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ 5 * Real.log (n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨8, fun n hn ↦ ?_⟩
  obtain ⟨hlog_ge, h4, h5, ht2⟩ := floor_three_logb_two_aux hn
  set t := ⌊3 * Real.logb 2 (n : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := Nat.floor_le (by linarith)
  have ht_gt : 3 * Real.logb 2 (n : ℝ) - 1 < (t : ℝ) := by
    linarith [Nat.lt_floor_add_one (3 * Real.logb 2 (n : ℝ))]
  refine ⟨?_, ht_le.trans h5⟩
  rw [Nat.cast_sub (Nat.one_le_of_lt ht2), Nat.cast_one]
  linarith

private lemma thousand_mul_log_pow_three_le_of_ge {n : ℕ} (hn : 216000 ^ 2 ≤ n) :
    1000 * Real.log (n : ℝ) ^ 3 ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy6 : y ^ (6 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_n : Real.log (n : ℝ) ≤ 6 * y := by
    have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    rw [← hy6, Real.log_pow]; norm_num; linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hy3_sq : (y ^ 3) ^ 2 = (n : ℝ) := by linear_combination hy6
  have hn_cast : (216000 : ℝ) ^ 2 ≤ (y ^ 3) ^ 2 := by rw [hy3_sq]; exact_mod_cast hn
  have hy3_ge : (216000 : ℝ) ≤ y ^ 3 := le_of_sq_le_sq hn_cast (by positivity)
  calc
    1000 * Real.log (n : ℝ) ^ 3 ≤ 1000 * (6 * y) ^ 3 := by gcongr
    _ = 216000 * y ^ 3 := by ring
    _ ≤ y ^ 3 * y ^ 3 := by gcongr
    _ = (n : ℝ) := by linear_combination hy6

/-- Eventually as `n → ∞`, for `t = ⌊3 * Real.logb 2 n⌋₊`, we have `2 ≤ t` and there exists a
family `𝒯` of at least `n ^ 2` pairwise non-isomorphic trees on `Fin t` of maximum degree at most
`3`. -/
theorem eventually_exists_nonIso_trees_card_ge_sq :
    ∀ᶠ n : ℕ in Filter.atTop,
      let t := ⌊3 * Real.logb 2 (n : ℝ)⌋₊
      2 ≤ t ∧
        ∃ 𝒯 : Finset (SimpleGraph (Fin t)),
          (∀ T ∈ 𝒯, T.IsTree ∧ ∀ v : Fin t, T.degree v ≤ 3) ∧
          (𝒯 : Set (SimpleGraph (Fin t))).Pairwise (fun T₁ T₂ ↦ IsEmpty (T₁ ≃g T₂)) ∧
          n ^ 2 ≤ 𝒯.card := by
  rw [Filter.eventually_atTop]
  refine ⟨216000 ^ 2, fun n hn ↦ ?_⟩
  dsimp only
  obtain ⟨hlog_ge, h4, h5, ht2⟩ := floor_three_logb_two_aux (by omega : 8 ≤ n)
  set t := ⌊3 * Real.logb 2 (n : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := Nat.floor_le (by linarith)
  have ht_gt : 3 * Real.logb 2 (n : ℝ) - 1 < (t : ℝ) := by
    linarith [Nat.lt_floor_add_one (3 * Real.logb 2 (n : ℝ))]
  obtain ⟨𝒯, hT_prop, hT_pair, hT_card⟩ :=
    exists_nonIso_trees_degree_le_three (Nat.one_le_of_lt ht2)
  refine ⟨ht2, 𝒯, hT_prop, hT_pair, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_ge : (n : ℝ) ^ 3 / 4 ≤ (2 : ℝ) ^ (t - 1) := by
    have hn3 : (2 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) * Real.logb 2 (n : ℝ) = ((3 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) by norm_num,
        ← Real.logb_pow, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hle_exp : 3 * Real.logb 2 (n : ℝ) - 2 ≤ ((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_of_lt ht2), Nat.cast_one]; linarith
    calc
      (n : ℝ) ^ 3 / 4
          = (2 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) / (2 : ℝ) ^ (2 : ℝ) := by rw [hn3]; norm_num
      _ = (2 : ℝ) ^ (3 * Real.logb 2 (n : ℝ) - 2) := (Real.rpow_sub (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ ((t - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
      _ = (2 : ℝ) ^ (t - 1) := Real.rpow_natCast 2 (t - 1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_of_lt ht2
    exact (Real.sqrt_le_sqrt (by nlinarith : (t : ℝ) ≤ (t : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq ht_pos.le)
  have hdenom_pos : (0 : ℝ) < (t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1) := by positivity
  have hdenom_le :
      (t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1) ≤ 250 * Real.log (n : ℝ) ^ 3 := by
    have hrpow : (t : ℝ) ^ ((3 : ℝ) / 2) = (t : ℝ) * Real.sqrt (t : ℝ) := by
      rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have ht1_le : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have ht_log : (t : ℝ) ≤ 5 * Real.log (n : ℝ) := ht_le.trans h5
    calc
      (t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1)
          = (t : ℝ) * Real.sqrt (t : ℝ) * ((t : ℝ) + 1) := by rw [hrpow]
      _ ≤ (t : ℝ) * (t : ℝ) * (2 * (t : ℝ)) := by gcongr
      _ = 2 * (t : ℝ) ^ 3 := by ring
      _ ≤ 2 * (5 * Real.log (n : ℝ)) ^ 3 := by gcongr
      _ = 250 * Real.log (n : ℝ) ^ 3 := by ring
  have hlog_bound := thousand_mul_log_pow_three_le_of_ge hn
  have hn2_le :
      ((n ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t - 1) / ((t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1)) := by
    rw [Nat.cast_pow, le_div_iff₀ hdenom_pos]
    calc
      (n : ℝ) ^ 2 * ((t : ℝ) ^ ((3 : ℝ) / 2) * ((t : ℝ) + 1))
          ≤ (n : ℝ) ^ 2 * (250 * Real.log (n : ℝ) ^ 3) := by gcongr
      _ = (n : ℝ) ^ 2 * (1000 * Real.log (n : ℝ) ^ 3) / 4 := by ring
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) / 4 := by gcongr
      _ = (n : ℝ) ^ 3 / 4 := by ring
      _ ≤ (2 : ℝ) ^ (t - 1) := hpow_ge
  exact_mod_cast hn2_le.trans hT_card

/-! ### Prefix-Connected Vertex Ordering of a Finite Tree -/

private def liftFinEquiv {m : ℕ} (u₀ : Fin m ≃ Fin m) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun i := if h : i.val < m then (u₀ ⟨i.val, h⟩).castSucc else Fin.last m
  invFun i := if h : i.val < m then (u₀.symm ⟨i.val, h⟩).castSucc else Fin.last m
  left_inv i := by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      rfl
    · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst hi; simp
  right_inv i := by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      rfl
    · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst hi; simp

@[simp]
private lemma liftFinEquiv_castSucc {m : ℕ} (u₀ : Fin m ≃ Fin m) (x : Fin m) :
    liftFinEquiv u₀ x.castSucc = (u₀ x).castSucc := by simp [liftFinEquiv]

@[simp]
private lemma liftFinEquiv_last {m : ℕ} (u₀ : Fin m ≃ Fin m) :
    liftFinEquiv u₀ (Fin.last m) = Fin.last m := by simp [liftFinEquiv]

private def complSingletonFinEquiv {m : ℕ} (v₀ : Fin (m + 1)) :
    Fin m ≃ ({v₀}ᶜ : Set (Fin (m + 1))) where
  toFun x :=
    ⟨Equiv.swap v₀ (Fin.last m) x.castSucc, fun hEq ↦ by
      have hlast : Equiv.swap v₀ (Fin.last m) (Fin.last m) = v₀ :=
        Equiv.swap_apply_right v₀ (Fin.last m)
      exact Fin.castSucc_ne_last x
        ((Equiv.swap v₀ (Fin.last m)).injective (hEq.trans hlast.symm))⟩
  invFun y :=
    ⟨((Equiv.swap v₀ (Fin.last m)).symm y.1).val, by
      let z := (Equiv.swap v₀ (Fin.last m)).symm y.1
      have hne : z ≠ Fin.last m := fun hEq ↦ by
        have hval := congrArg (Equiv.swap v₀ (Fin.last m)) hEq
        rw [Equiv.apply_symm_apply, Equiv.swap_apply_right] at hval
        exact y.2 hval
      have hlt := z.isLt
      have hnv : z.val ≠ m := fun hv ↦ hne (Fin.ext (by rw [Fin.val_last]; exact hv))
      omega⟩
  left_inv x := by ext; simp
  right_inv y := by
    apply Subtype.ext
    simp only [Fin.castSucc_mk, Fin.eta, Equiv.apply_symm_apply]

private lemma exists_prefix_connected_aux :
    ∀ (d : ℕ) (T : SimpleGraph (Fin (d + 1))), T.IsTree →
      ∃ (u : Fin (d + 1) ≃ Fin (d + 1)) (parent : Fin ((d + 1) - 1) → Fin (d + 1)),
        (∀ k : Fin ((d + 1) - 1), (parent k).val ≤ k.val) ∧
        ∀ i j : Fin (d + 1), i.val < j.val →
          ((T.comap u).Adj i j ↔ ∃ hj : 0 < j.val, i = parent ⟨j.val - 1, by omega⟩)
  | 0, _, _ =>
    ⟨Equiv.refl (Fin 1), Fin.elim0, fun k ↦ Fin.elim0 k, fun _ _ hij ↦ by omega⟩
  | m + 1, T, hT => by
    have hnt : Nontrivial (Fin (m + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨v₀, hv₀⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨w₀, hadj₀, hunique₀⟩ := degree_eq_one_iff_existsUnique_adj.mp hv₀
    have hw₀_ne : w₀ ≠ v₀ := hadj₀.ne.symm
    have htree_compl : (T.induce ({v₀}ᶜ : Set (Fin (m + 2)))).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv₀, hT.isAcyclic.induce {v₀}ᶜ⟩
    let e₀ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap v₀ (Fin.last (m + 1))
    let T₀ : SimpleGraph (Fin (m + 1)) := T.comap (fun x : Fin (m + 1) ↦ e₀ x.castSucc)
    have hiso₀ : T₀ ≃g T.induce ({v₀}ᶜ : Set (Fin (m + 2))) :=
      ⟨complSingletonFinEquiv v₀, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨u₀, parent₀, hparent₀_le, hadj₀_iff⟩ :=
      exists_prefix_connected_aux m T₀ (hiso₀.isTree_iff.mpr htree_compl)
    let u : Fin (m + 2) ≃ Fin (m + 2) := (liftFinEquiv u₀).trans e₀
    have hu_castSucc : ∀ x : Fin (m + 1), u x.castSucc = e₀ (u₀ x).castSucc :=
      fun x ↦ by simp [u]
    have hu_last : u (Fin.last (m + 1)) = v₀ := by simp [u, e₀]
    have hu_symm_w₀_lt : (u.symm w₀).val < m + 1 := by
      have hne : u.symm w₀ ≠ Fin.last (m + 1) := fun hEq ↦ by
        have := congrArg u hEq
        rw [Equiv.apply_symm_apply, hu_last] at this
        exact hw₀_ne this
      have hlt := (u.symm w₀).isLt
      have hnv : (u.symm w₀).val ≠ m + 1 :=
        fun hv ↦ hne (Fin.ext (by rw [Fin.val_last]; exact hv))
      omega
    let parent : Fin ((m + 2) - 1) → Fin (m + 2) := fun k ↦
      if hk : k.val < (m + 1) - 1 then (parent₀ ⟨k.val, hk⟩).castSucc else u.symm w₀
    refine ⟨u, parent, ?_, ?_⟩
    · intro k
      dsimp only [parent]
      split_ifs with hk
      · exact hparent₀_le ⟨k.val, hk⟩
      · omega
    · intro i j hij
      by_cases hj_lt : j.val < m + 1
      · let i₀ : Fin (m + 1) := ⟨i.val, by omega⟩
        let j₀ : Fin (m + 1) := ⟨j.val, hj_lt⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        have hj_eq : j = j₀.castSucc := Fin.ext rfl
        have hij₀ : i₀.val < j₀.val := hij
        have hj_pos : 0 < j₀.val := by change 0 < j.val; omega
        have hk_lt : j₀.val - 1 < (m + 1) - 1 := by change j.val - 1 < (m + 1) - 1; omega
        rw [hi_eq, hj_eq]
        have hL : (T.comap u).Adj i₀.castSucc j₀.castSucc ↔ (T₀.comap u₀).Adj i₀ j₀ := by
          simp [T₀, hu_castSucc]
        rw [hL, hadj₀_iff i₀ j₀ hij₀]
        constructor
        · rintro ⟨_, hi₀_eq⟩
          refine ⟨hj_pos, ?_⟩
          dsimp only [parent, Fin.val_castSucc]
          simp only [hk_lt, ↓reduceDIte]
          exact congrArg Fin.castSucc hi₀_eq
        · rintro ⟨_, hi_parent⟩
          refine ⟨hj_pos, ?_⟩
          dsimp only [parent, Fin.val_castSucc] at hi_parent
          simp only [hk_lt, ↓reduceDIte] at hi_parent
          exact Fin.castSucc_inj.mp hi_parent
      · have hj_eq : j = Fin.last (m + 1) :=
          Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
        subst hj_eq
        have hm_pos : 0 < (Fin.last (m + 1)).val := by rw [Fin.val_last]; omega
        have hk_not_lt : ¬((Fin.last (m + 1)).val - 1 < (m + 1) - 1) := by
          rw [Fin.val_last]; omega
        constructor
        · intro hadj
          refine ⟨hm_pos, ?_⟩
          have hadj' : T.Adj v₀ (u i) := by
            simpa [SimpleGraph.comap_adj, hu_last, adj_comm] using hadj
          have hui : u i = w₀ := hunique₀ (u i) hadj'
          dsimp only [parent]
          simp only [hk_not_lt, ↓reduceDIte, ← hui, Equiv.symm_apply_apply]
        · rintro ⟨_, hi_eq⟩
          dsimp only [parent] at hi_eq
          simp only [hk_not_lt, ↓reduceDIte] at hi_eq
          subst hi_eq
          simpa [SimpleGraph.comap_adj, hu_last, adj_comm] using hadj₀

/-- Every finite tree `T : SimpleGraph (Fin t)` on `t ≥ 1` vertices admits a vertex permutation
`u : Fin t ≃ Fin t` and a parent-index map `parent : Fin (t - 1) → Fin t` with
`(parent k).val ≤ k.val` such that for all `i, j : Fin t` with `i.val < j.val`, `i` and `j` are
adjacent in `T.comap u` if and only if `0 < j.val` and `i = parent ⟨j.val - 1, _⟩`. -/
theorem exists_prefix_connected_equiv_of_isTree {t : ℕ} (ht : 1 ≤ t) {T : SimpleGraph (Fin t)}
    (hT : T.IsTree) :
    ∃ (u : Fin t ≃ Fin t) (parent : Fin (t - 1) → Fin t),
      (∀ k : Fin (t - 1), (parent k).val ≤ k.val) ∧
      ∀ i j : Fin t, i.val < j.val →
        ((T.comap u).Adj i j ↔ ∃ hj : 0 < j.val, i = parent ⟨j.val - 1, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact exists_prefix_connected_aux d T hT

/-- If `(u, parent)` is a prefix-connected ordering of `T : SimpleGraph (Fin t)`, then for every
prefix length `m` with `1 ≤ m ≤ t`, the subgraph of `T.comap u` induced by
`{i : Fin t | i.val < m}` is connected. -/
theorem connected_induce_prefix_of_parent {t : ℕ} {T : SimpleGraph (Fin t)} (u : Fin t ≃ Fin t)
    (parent : Fin (t - 1) → Fin t) (hparent_le : ∀ k : Fin (t - 1), (parent k).val ≤ k.val)
    (hadj_iff : ∀ i j : Fin t, i.val < j.val →
      ((T.comap u).Adj i j ↔ ∃ hj : 0 < j.val, i = parent ⟨j.val - 1, by omega⟩))
    {m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ t) :
    ((T.comap u).induce {i : Fin t | i.val < m}).Connected := by
  let z0 : {i : Fin t | i.val < m} := ⟨⟨0, by omega⟩, hm1⟩
  have hreach0 : ∀ v : {i : Fin t | i.val < m},
      ((T.comap u).induce {i : Fin t | i.val < m}).Reachable z0 v := by
    intro ⟨x, hx⟩
    suffices ∀ r < m, ∀ (y : Fin t) (hy : y.val = r) (hym : y.val < m),
        ((T.comap u).induce {i : Fin t | i.val < m}).Reachable z0 ⟨y, hym⟩ from
      this x.val hx x rfl hx
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrm y hyr hym
      by_cases hr0 : r = 0
      · have hy0 : (⟨y, hym⟩ : {i : Fin t | i.val < m}) = z0 := by ext; simp [z0, hyr, hr0]
        rw [hy0]
      · have hr_pos : 0 < y.val := by omega
        let k : Fin (t - 1) := ⟨y.val - 1, by omega⟩
        let p : Fin t := parent k
        have hp_le : p.val ≤ y.val - 1 := hparent_le k
        have hp_lt_y : p.val < y.val := by omega
        have hp_lt_m : p.val < m := by omega
        have hadj_py : (T.comap u).Adj p y := (hadj_iff p y hp_lt_y).mpr ⟨hr_pos, rfl⟩
        have hreach_p := ih p.val (by omega) hp_lt_m p rfl hp_lt_m
        have hadj_ind :
            ((T.comap u).induce {i : Fin t | i.val < m}).Adj ⟨p, hp_lt_m⟩ ⟨y, hym⟩ := hadj_py
        exact hreach_p.trans hadj_ind.reachable
  have : Nonempty {i : Fin t | i.val < m} := ⟨z0⟩
  exact Connected.mk fun v w ↦ (hreach0 v).symm.trans (hreach0 w)

/-- In any prefix-connected ordering `(u, parent)` of `T : SimpleGraph (Fin t)`, each vertex
`v : Fin t` appears as `parent k` at most `T.degree (u v)` times. -/
theorem card_filter_parent_eq_le_degree {t : ℕ} {T : SimpleGraph (Fin t)} (u : Fin t ≃ Fin t)
    (parent : Fin (t - 1) → Fin t) (hparent_le : ∀ k : Fin (t - 1), (parent k).val ≤ k.val)
    (hadj_iff : ∀ i j : Fin t, i.val < j.val →
      ((T.comap u).Adj i j ↔ ∃ hj : 0 < j.val, i = parent ⟨j.val - 1, by omega⟩))
    (v : Fin t) :
    #((Finset.univ : Finset (Fin (t - 1))).filter (fun k ↦ parent k = v)) ≤
      T.degree (u v) := by
  let succEmb : Fin (t - 1) ↪ Fin t :=
    ⟨fun k ↦ ⟨k.val + 1, by omega⟩, fun k₁ k₂ h ↦ by
      have hv := congrArg Fin.val h
      exact Fin.ext (by dsimp at hv; omega)⟩
  let S := ((Finset.univ : Finset (Fin (t - 1))).filter (fun k ↦ parent k = v)).map succEmb
  have hsub : S ⊆ (T.comap u).neighborFinset v := by
    intro j hj
    rcases mem_map.mp hj with ⟨k, hk, rfl⟩
    have hpk : parent k = v := (mem_filter.mp hk).2
    rw [mem_neighborFinset]
    have hv_lt : v.val < (succEmb k).val := by
      have hle := hparent_le k; rw [hpk] at hle; change v.val < k.val + 1; omega
    exact (hadj_iff v (succEmb k) hv_lt).mpr ⟨by change 0 < k.val + 1; omega, hpk.symm⟩
  let hiso : T.comap u ≃g T := ⟨u, fun {_ _} ↦ Iff.rfl⟩
  have hdeg_eq : (T.comap u).degree v = T.degree (u v) := by
    convert (degree_eq_of_iso hiso v).symm
  calc
    #((Finset.univ : Finset (Fin (t - 1))).filter (fun k ↦ parent k = v))
        = #S := (card_map succEmb).symm
    _ ≤ #((T.comap u).neighborFinset v) := card_le_card hsub
    _ = (T.comap u).degree v := rfl
    _ = T.degree (u v) := hdeg_eq

/-- If every vertex of `T : SimpleGraph (Fin t)` has degree at most `3`, then in any
prefix-connected ordering `(u, parent)` of `T`, each vertex `v : Fin t` appears as `parent k` at
most `3` times. -/
theorem card_filter_parent_eq_le_three {t : ℕ} {T : SimpleGraph (Fin t)}
    (hdeg : ∀ w : Fin t, T.degree w ≤ 3) (u : Fin t ≃ Fin t)
    (parent : Fin (t - 1) → Fin t) (hparent_le : ∀ k : Fin (t - 1), (parent k).val ≤ k.val)
    (hadj_iff : ∀ i j : Fin t, i.val < j.val →
      ((T.comap u).Adj i j ↔ ∃ hj : 0 < j.val, i = parent ⟨j.val - 1, by omega⟩))
    (v : Fin t) :
    #((Finset.univ : Finset (Fin (t - 1))).filter (fun k ↦ parent k = v)) ≤ 3 :=
  (card_filter_parent_eq_le_degree u parent hparent_le hadj_iff v).trans (hdeg (u v))

end Papers.arxiv_2210_02301
