module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07122.HierarchicalCutsets
public import Papers.arxiv_2206_07122.Cifar100Partitions

import Mathlib.Tactic.FinCases

/-!
# Rooted 133-Node CIFAR-100 Taxonomy Tree and Minimal Cutset Correspondence

Formalization of the 133-vertex rooted CIFAR-100 taxonomy tree, its 100 leaves, the four minimal
level cutsets, and the identification of their `cutsetPartition`s with `cifar100S0`–`cifar100S3`
from Section 4.1 of Brian Lucena, *"Loss Functions for Classification
using Structured Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Cifar100Node`, `cifar100NodeEquivSum`, `card_cifar100Node`, `nodeParent`, `cifar100Tree`,
  `cifar100Tree_adj`, `isTree_cifar100Tree`, `treeLeaves_cifar100Tree`.
- `cifar100LevelCutset`, `cifar100LevelCutset_def`, `isMinimalLeafCutset_cifar100LevelCutset`,
  `parts_cutsetPartition_cifar100LevelCutset`.

## Source correspondence

Corresponds to Section 4.1 of `arXiv:2206.07122v1`:
- Rooted tree realization of the CIFAR-100 four-level hierarchy and cutset partition matching:
  `Cifar100Node`, `cifar100Tree`, `isTree_cifar100Tree`, `treeLeaves_cifar100Tree`,
  `cifar100LevelCutset`, `isMinimalLeafCutset_cifar100LevelCutset`,
  `parts_cutsetPartition_cifar100LevelCutset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_07122

/-- Vertices of the rooted 5-layer CIFAR-100 taxonomy tree: root (`1`), supercategories (`4`),
categories (`8`), superclasses (`20`), and fine classes (`100`). -/
inductive Cifar100Node : Type
  | root
  | supercategory (sc : Cifar100Supercategory)
  | category (c : Cifar100Category)
  | superclass (s : Cifar100Superclass)
  | leaf (y : Cifar100Class)
  deriving DecidableEq

/-- Equivalence between `Cifar100Node` and the disjoint sum across the 5 taxonomy layers. -/
def cifar100NodeEquivSum :
    Cifar100Node ≃
      Unit ⊕ Cifar100Supercategory ⊕ Cifar100Category ⊕ Cifar100Superclass ⊕ Cifar100Class where
  toFun
    | .root => Sum.inl ()
    | .supercategory sc => Sum.inr (Sum.inl sc)
    | .category c => Sum.inr (Sum.inr (Sum.inl c))
    | .superclass s => Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
    | .leaf y => Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl sc) => .supercategory sc
    | Sum.inr (Sum.inr (Sum.inl c)) => .category c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => .superclass s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr y))) => .leaf y
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | sc | c | s | y <;> rfl

/-- `Fintype` instance on `Cifar100Node`. -/
instance instFintypeCifar100Node : Fintype Cifar100Node :=
  Fintype.ofEquiv _ cifar100NodeEquivSum.symm

/-- The CIFAR-100 taxonomy tree has `1 + 4 + 8 + 20 + 100 = 133` vertices. -/
@[simp]
theorem card_cifar100Node : Fintype.card Cifar100Node = 133 := by
  rw [Fintype.card_congr cifar100NodeEquivSum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_cifar100Supercategory,
    card_cifar100Category, card_cifar100Superclass, card_cifar100Class]

/-- Parent vertex of each non-root node in the CIFAR-100 taxonomy tree (`none` at `.root`). -/
def nodeParent : Cifar100Node → Option Cifar100Node
  | .root => none
  | .supercategory _ => some .root
  | .category c => some (.supercategory (categoryToSupercategory c))
  | .superclass s => some (.category (superclassToCategory s))
  | .leaf y => some (.superclass (classToSuperclass y))

private def nodeDepth : Cifar100Node → ℕ
  | .root => 0
  | .supercategory _ => 1
  | .category _ => 2
  | .superclass _ => 3
  | .leaf _ => 4

private lemma nodeDepth_parent_add_one {u p : Cifar100Node} (h : nodeParent u = some p) :
    nodeDepth p + 1 = nodeDepth u := by
  cases u with
  | root => simp [nodeParent] at h
  | supercategory _ | category _ | superclass _ | leaf _ =>
    simp only [nodeParent, Option.some.injEq] at h
    cases h
    rfl

private lemma nodeParent_ne_none_of_ne_root {u : Cifar100Node} (hu : u ≠ .root) :
    ∃ p : Cifar100Node, nodeParent u = some p := by
  cases u with
  | root => exact absurd rfl hu
  | supercategory sc => exact ⟨.root, rfl⟩
  | category c => exact ⟨.supercategory (categoryToSupercategory c), rfl⟩
  | superclass s => exact ⟨.category (superclassToCategory s), rfl⟩
  | leaf y => exact ⟨.superclass (classToSuperclass y), rfl⟩

/-- The undirected CIFAR-100 taxonomy tree graph on `Cifar100Node`. -/
def cifar100Tree : SimpleGraph Cifar100Node where
  Adj u v := nodeParent u = some v ∨ nodeParent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h
    · have hd := nodeDepth_parent_add_one h
      omega
    · have hd := nodeDepth_parent_add_one h
      omega⟩

/-- Adjacency characterization for `cifar100Tree`. -/
@[simp]
lemma cifar100Tree_adj (u v : Cifar100Node) :
    cifar100Tree.Adj u v ↔ nodeParent u = some v ∨ nodeParent v = some u := Iff.rfl

/-- Decidable adjacency instance for `cifar100Tree`. -/
instance instDecidableRelCifar100TreeAdj : DecidableRel cifar100Tree.Adj := fun u v ↦
  inferInstanceAs (Decidable (nodeParent u = some v ∨ nodeParent v = some u))

private lemma cifar100Tree_reachable_root (u : Cifar100Node) :
    cifar100Tree.Reachable .root u := by
  cases u with
  | root => exact SimpleGraph.Reachable.rfl
  | supercategory sc =>
    exact SimpleGraph.Adj.reachable (Or.inr rfl)
  | category c =>
    exact (SimpleGraph.Adj.reachable (Or.inr rfl) :
        cifar100Tree.Reachable .root (.supercategory (categoryToSupercategory c))).trans
      (SimpleGraph.Adj.reachable (Or.inr rfl))
  | superclass s =>
    have h1 : cifar100Tree.Reachable .root
        (.category (superclassToCategory s)) := by
      exact (SimpleGraph.Adj.reachable (Or.inr rfl) :
          cifar100Tree.Reachable .root
            (.supercategory (categoryToSupercategory (superclassToCategory s)))).trans
        (SimpleGraph.Adj.reachable (Or.inr rfl))
    exact h1.trans (SimpleGraph.Adj.reachable (Or.inr rfl))
  | leaf y =>
    have h1 : cifar100Tree.Reachable .root (.superclass (classToSuperclass y)) := by
      have h0 : cifar100Tree.Reachable .root (.category (classToCategory y)) :=
        (SimpleGraph.Adj.reachable (Or.inr rfl) :
            cifar100Tree.Reachable .root
              (.supercategory (categoryToSupercategory (classToCategory y)))).trans
          (SimpleGraph.Adj.reachable (Or.inr rfl))
      exact h0.trans (SimpleGraph.Adj.reachable (Or.inr rfl))
    exact h1.trans (SimpleGraph.Adj.reachable (Or.inr rfl))

/-- `cifar100Tree` is a finite tree on 133 vertices. -/
theorem isTree_cifar100Tree : cifar100Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨.root, cifar100Tree_reachable_root⟩
  · let parentEdge (u : Cifar100Node) (hu : u ≠ .root) : Sym2 Cifar100Node :=
      s(u, Classical.choose (nodeParent_ne_none_of_ne_root hu))
    have hcard_edges : cifar100Tree.edgeFinset.card =
        (Finset.univ.erase (Cifar100Node.root)).card := by
      refine (Finset.card_bij (fun u hu ↦ parentEdge u (Finset.mem_erase.1 hu).1) ?_ ?_ ?_).symm
      · intro u hu
        have hu0 : u ≠ .root := (Finset.mem_erase.1 hu).1
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl (Classical.choose_spec (nodeParent_ne_none_of_ne_root hu0))
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁0 : u₁ ≠ .root := (Finset.mem_erase.1 hu₁).1
        have hu₂0 : u₂ ≠ .root := (Finset.mem_erase.1 hu₂).1
        have hp₁ := Classical.choose_spec (nodeParent_ne_none_of_ne_root hu₁0)
        have hp₂ := Classical.choose_spec (nodeParent_ne_none_of_ne_root hu₂0)
        rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨hu1, hu2⟩
        · rfl
        · exfalso
          have hd1 := nodeDepth_parent_add_one hp₁
          have hd2 := nodeDepth_parent_add_one hp₂
          have hdu1 := congrArg nodeDepth hu1
          have hdu2 := congrArg nodeDepth hu2
          omega
      · intro e he
        rcases e with ⟨u, v⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cifar100Tree_adj] at he
        rcases he with hu | hv
        · have hu0 : u ≠ .root := by intro h; rw [h] at hu; simp [nodeParent] at hu
          refine ⟨u, Finset.mem_erase.2 ⟨hu0, Finset.mem_univ _⟩, ?_⟩
          have hp := Classical.choose_spec (nodeParent_ne_none_of_ne_root hu0)
          have hv' : Classical.choose (nodeParent_ne_none_of_ne_root hu0) = v :=
            Option.some.inj (hp.symm.trans hu)
          simp [parentEdge, hv']
        · have hv0 : v ≠ .root := by intro h; rw [h] at hv; simp [nodeParent] at hv
          refine ⟨v, Finset.mem_erase.2 ⟨hv0, Finset.mem_univ _⟩, ?_⟩
          have hp := Classical.choose_spec (nodeParent_ne_none_of_ne_root hv0)
          have hu' : Classical.choose (nodeParent_ne_none_of_ne_root hv0) = u :=
            Option.some.inj (hp.symm.trans hv)
          dsimp [parentEdge]
          change s(v, _) = s(u, v)
          rw [hu', Sym2.eq_swap]
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcard_edges,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card,
      card_cifar100Node]

private lemma adj_root_supercategory (sc : Cifar100Supercategory) :
    cifar100Tree.Adj .root (.supercategory sc) :=
  Or.inr rfl

private lemma adj_supercategory_category (c : Cifar100Category) :
    cifar100Tree.Adj (.supercategory (categoryToSupercategory c)) (.category c) :=
  Or.inr rfl

private lemma adj_category_superclass (s : Cifar100Superclass) :
    cifar100Tree.Adj (.category (superclassToCategory s)) (.superclass s) :=
  Or.inr rfl

private lemma adj_superclass_leaf (y : Cifar100Class) :
    cifar100Tree.Adj (.superclass (classToSuperclass y)) (.leaf y) :=
  Or.inr rfl

private lemma uniquePath_root_supercategory (sc : Cifar100Supercategory) :
    isTree_cifar100Tree.uniquePath .root (.supercategory sc) =
      SimpleGraph.Walk.cons (adj_root_supercategory sc) .nil :=
  (isTree_cifar100Tree.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.cons .nil (by simp))).symm

private lemma uniquePath_root_category (c : Cifar100Category) :
    isTree_cifar100Tree.uniquePath .root (.category c) =
      SimpleGraph.Walk.cons (adj_root_supercategory (categoryToSupercategory c))
        (SimpleGraph.Walk.cons (adj_supercategory_category c) .nil) := by
  refine (isTree_cifar100Tree.uniquePath_eq_of_isPath ?_).symm
  rw [SimpleGraph.Walk.isPath_def]
  simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

private lemma uniquePath_root_superclass (s : Cifar100Superclass) :
    isTree_cifar100Tree.uniquePath .root (.superclass s) =
      SimpleGraph.Walk.cons
          (adj_root_supercategory (categoryToSupercategory (superclassToCategory s)))
        (SimpleGraph.Walk.cons (adj_supercategory_category (superclassToCategory s))
          (SimpleGraph.Walk.cons (adj_category_superclass s) .nil)) := by
  refine (isTree_cifar100Tree.uniquePath_eq_of_isPath ?_).symm
  rw [SimpleGraph.Walk.isPath_def]
  simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

private lemma uniquePath_root_leaf (y : Cifar100Class) :
    isTree_cifar100Tree.uniquePath .root (.leaf y) =
      SimpleGraph.Walk.cons
          (adj_root_supercategory
            (categoryToSupercategory (superclassToCategory (classToSuperclass y))))
        (SimpleGraph.Walk.cons
            (adj_supercategory_category (superclassToCategory (classToSuperclass y)))
          (SimpleGraph.Walk.cons (adj_category_superclass (classToSuperclass y))
            (SimpleGraph.Walk.cons (adj_superclass_leaf y) .nil))) := by
  refine (isTree_cifar100Tree.uniquePath_eq_of_isPath ?_).symm
  rw [SimpleGraph.Walk.isPath_def]
  simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

private lemma isAncestor_root_leaf_iff (u : Cifar100Node) (y : Cifar100Class) :
    isTree_cifar100Tree.IsAncestor .root u (.leaf y) ↔
      u = .root ∨ u = .supercategory (classToSupercategory y) ∨
        u = .category (classToCategory y) ∨ u = .superclass (classToSuperclass y) ∨
        u = .leaf y := by
  rw [SimpleGraph.IsTree.isAncestor_def, uniquePath_root_leaf]
  simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    classToSupercategory_def, classToCategory_def]

/-- Every leaf vertex `Cifar100Node.leaf y` has no children in `(cifar100Tree, .root)`, and every
internal node has at least one child, so the leaf set is exactly the image of `Cifar100Node.leaf`.
-/
@[simp]
theorem treeLeaves_cifar100Tree :
    treeLeaves isTree_cifar100Tree .root = Finset.univ.image Cifar100Node.leaf := by
  ext v
  rw [mem_treeLeaves_iff, Finset.mem_image]
  constructor
  · intro hv
    cases v with
    | root =>
      have hc : (Cifar100Node.supercategory .animals) ∈
          isTree_cifar100Tree.children .root .root := by
        rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_iff_adj_and_dist_eq]
        refine ⟨adj_root_supercategory .animals, ?_⟩
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist,
          ← isTree_cifar100Tree.uniquePath_length_eq_dist, isTree_cifar100Tree.uniquePath_self,
          SimpleGraph.Walk.length_nil, uniquePath_root_supercategory]
        rfl
      rw [hv] at hc
      exact absurd hc (Set.notMem_empty _)
    | supercategory sc =>
      obtain ⟨c, hc0⟩ := categoryToSupercategory_surjective sc
      have hc : Cifar100Node.category c ∈
          isTree_cifar100Tree.children .root (.supercategory sc) := by
        rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_def]
        refine ⟨Or.inr (by rw [nodeParent, hc0]), ?_⟩
        rw [SimpleGraph.IsTree.isAncestor_def, uniquePath_root_category]
        simp [SimpleGraph.Walk.support_cons, hc0]
      rw [hv] at hc
      exact absurd hc (Set.notMem_empty _)
    | category c =>
      obtain ⟨s, hs0⟩ := superclassToCategory_surjective c
      have hc : Cifar100Node.superclass s ∈
          isTree_cifar100Tree.children .root (.category c) := by
        rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_def]
        refine ⟨Or.inr (by rw [nodeParent, hs0]), ?_⟩
        rw [SimpleGraph.IsTree.isAncestor_def, uniquePath_root_superclass]
        simp [SimpleGraph.Walk.support_cons, hs0]
      rw [hv] at hc
      exact absurd hc (Set.notMem_empty _)
    | superclass s =>
      obtain ⟨y, hy0⟩ := classToSuperclass_surjective s
      have hc : Cifar100Node.leaf y ∈
          isTree_cifar100Tree.children .root (.superclass s) := by
        rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_def,
          isAncestor_root_leaf_iff]
        exact ⟨Or.inr (by rw [nodeParent, hy0]), by simp [hy0]⟩
      rw [hv] at hc
      exact absurd hc (Set.notMem_empty _)
    | leaf y =>
      exact ⟨y, Finset.mem_univ y, rfl⟩
  · rintro ⟨y, -, rfl⟩
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_def] at hw
    rcases hw with ⟨hadj, hanc⟩
    rcases hadj with hy_p | hw_p
    · simp only [nodeParent, Option.some.injEq] at hy_p
      subst hy_p
      have hdepth := isTree_cifar100Tree.isAncestor_iff_dist_add_dist_eq.1 hanc
      have hroot_sc : cifar100Tree.dist .root (.superclass (classToSuperclass y)) = 3 := by
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_superclass]
        rfl
      have hroot_leaf : cifar100Tree.dist .root (.leaf y) = 4 := by
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_leaf]
        rfl
      rw [hroot_sc, hroot_leaf] at hdepth
      omega
    · cases w <;> simp [nodeParent] at hw_p

/-- The four minimal leaf cutsets of `cifar100Tree` corresponding to levels `0` (classes), `1`
(superclasses), `2` (categories), and `3` (supercategories). -/
def cifar100LevelCutset : Fin 4 → Finset Cifar100Node
  | 0 => Finset.univ.image Cifar100Node.leaf
  | 1 => Finset.univ.image Cifar100Node.superclass
  | 2 => Finset.univ.image Cifar100Node.category
  | 3 => Finset.univ.image Cifar100Node.supercategory

/-- Definitional unfolding of `cifar100LevelCutset`. -/
lemma cifar100LevelCutset_def (k : Fin 4) :
    cifar100LevelCutset k =
      match k with
      | 0 => Finset.univ.image Cifar100Node.leaf
      | 1 => Finset.univ.image Cifar100Node.superclass
      | 2 => Finset.univ.image Cifar100Node.category
      | 3 => Finset.univ.image Cifar100Node.supercategory := by
  fin_cases k <;> rfl

/-- Each `cifar100LevelCutset k` (`k : Fin 4`) is a minimal leaf cutset of `cifar100Tree` rooted at
`.root`. -/
theorem isMinimalLeafCutset_cifar100LevelCutset (k : Fin 4) :
    IsMinimalLeafCutset isTree_cifar100Tree .root (cifar100LevelCutset k) := by
  rw [isMinimalLeafCutset_iff_isAntichain]
  constructor
  · rw [isLeafCutset_def]
    intro ℓ hℓ
    rw [treeLeaves_cifar100Tree, Finset.mem_image] at hℓ
    obtain ⟨y, -, rfl⟩ := hℓ
    fin_cases k
    · exact ⟨.leaf y, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        isTree_cifar100Tree.isAncestor_refl _ _⟩
    · exact ⟨.superclass (classToSuperclass y), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (isAncestor_root_leaf_iff _ _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨.category (classToCategory y), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (isAncestor_root_leaf_iff _ _).2 (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.supercategory (classToSupercategory y), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (isAncestor_root_leaf_iff _ _).2 (Or.inr (Or.inl rfl))⟩
  · intro u hu v hv huv
    have hd : cifar100Tree.dist .root u + cifar100Tree.dist u v = cifar100Tree.dist .root v :=
      isTree_cifar100Tree.isAncestor_iff_dist_add_dist_eq.1 huv
    have hd_eq : ∀ w ∈ cifar100LevelCutset k, cifar100Tree.dist .root w = 4 - k.1 := by
      intro w hw
      fin_cases k
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_leaf]
        rfl
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_superclass]
        rfl
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_category]
        rfl
      · obtain ⟨sc, -, rfl⟩ := Finset.mem_image.1 hw
        rw [← isTree_cifar100Tree.uniquePath_length_eq_dist, uniquePath_root_supercategory]
        rfl
    have hdu := hd_eq u hu
    have hdv := hd_eq v hv
    have huv0 : cifar100Tree.dist u v = 0 := by omega
    exact isTree_cifar100Tree.connected.dist_eq_zero_iff.1 huv0

private lemma leafSector_cifar100_eq_image (u : Cifar100Node) :
    leafSector isTree_cifar100Tree .root u =
      (@Finset.filter Cifar100Class (fun y ↦ isTree_cifar100Tree.IsAncestor .root u (.leaf y))
        (Classical.decPred _) Finset.univ).image Cifar100Node.leaf := by
  ext v
  simp_rw [mem_leafSector_iff, treeLeaves_cifar100Tree, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨y, rfl⟩, hu⟩
    exact ⟨y, hu, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, hy⟩

private lemma leafSector_cifar100_leaf (y : Cifar100Class) :
    leafSector isTree_cifar100Tree .root (.leaf y) = ({.leaf y} : Finset Cifar100Node) :=
  leafSector_of_mem_treeLeaves
    (by rw [treeLeaves_cifar100Tree]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y))

/-- The `cutsetPartition` of `treeLeaves isTree_cifar100Tree .root` induced by
`cifar100LevelCutset k` coincides (via the leaf embedding `Cifar100Node.leaf`) with `cifar100S0`,
`cifar100S1`, `cifar100S2`, and `cifar100S3` for `k = 0, 1, 2, 3`. -/
theorem parts_cutsetPartition_cifar100LevelCutset (k : Fin 4) :
    (cutsetPartition isTree_cifar100Tree .root (isMinimalLeafCutset_cifar100LevelCutset k)).parts =
      (match k with
        | 0 => cifar100S0.parts
        | 1 => cifar100S1.parts
        | 2 => cifar100S2.parts
        | 3 => cifar100S3.parts).image (Finset.image Cifar100Node.leaf) := by
  rw [parts_cutsetPartition]
  fin_cases k
  · ext S
    simp only [cifar100LevelCutset_def, Finset.mem_image, Finset.mem_univ, true_and,
      cifar100S0_def, Finpartition.mem_bot_iff]
    constructor
    · rintro ⟨v, ⟨y, rfl⟩, rfl⟩
      exact ⟨{y}, ⟨y, rfl⟩, by rw [leafSector_cifar100_leaf, Finset.image_singleton]⟩
    · rintro ⟨B, ⟨y, rfl⟩, rfl⟩
      exact ⟨.leaf y, ⟨y, rfl⟩, by rw [leafSector_cifar100_leaf, Finset.image_singleton]⟩
  · ext S
    simp only [cifar100LevelCutset_def, Finset.mem_image, Finset.mem_univ, true_and,
      cifar100S1_def, Finpartition.mem_parts_ker_iff]
    constructor
    · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := classToSuperclass_surjective s
      refine ⟨Finset.univ.filter fun j ↦ classToSuperclass y = classToSuperclass j,
        ⟨y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff, hy]
    · rintro ⟨B, ⟨y, rfl⟩, rfl⟩
      refine ⟨.superclass (classToSuperclass y), ⟨classToSuperclass y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff]
  · ext S
    simp only [cifar100LevelCutset_def, Finset.mem_image, Finset.mem_univ, true_and,
      cifar100S2_def, Finpartition.mem_parts_ker_iff]
    constructor
    · rintro ⟨v, ⟨c, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := classToCategory_surjective c
      refine ⟨Finset.univ.filter fun j ↦ classToCategory y = classToCategory j,
        ⟨y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff, hy]
    · rintro ⟨B, ⟨y, rfl⟩, rfl⟩
      refine ⟨.category (classToCategory y), ⟨classToCategory y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff]
  · ext S
    simp only [cifar100LevelCutset_def, Finset.mem_image, Finset.mem_univ, true_and,
      cifar100S3_def, Finpartition.mem_parts_ker_iff]
    constructor
    · rintro ⟨v, ⟨sc, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := classToSupercategory_surjective sc
      refine ⟨Finset.univ.filter fun j ↦ classToSupercategory y = classToSupercategory j,
        ⟨y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff, hy]
    · rintro ⟨B, ⟨y, rfl⟩, rfl⟩
      refine ⟨.supercategory (classToSupercategory y), ⟨classToSupercategory y, rfl⟩, ?_⟩
      rw [leafSector_cifar100_eq_image]
      congr 1
      ext z
      simp [isAncestor_root_leaf_iff]

end Papers.arxiv_2206_07122
