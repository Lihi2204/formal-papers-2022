module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.DisjointSet.Potential
public import Papers.arxiv_2202_05536.Splits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Decomposition Trees of Implicational Bases

This module formalizes full rooted binary trees, $\Sigma$-trees, H-decomposability
(`IsHDecomposable`), the premise-connectivity obstruction, hereditary tree pruning, the
premise-component characterization, the recursive `BuildTree` algorithm with Union-Find
connected-component computation and inverse-Ackermann time and polynomial space bounds, and
concrete $\Sigma$-tree examples of Lhouari Nourine and Simon Vilmin, *"Hierarchical decompositions
of implicational bases for the enumeration of meet-irreducible elements"*, `arXiv:2202.05536`
(`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, `arXiv:2202.05536`),
under standard Lean axioms.

## Main declarations

- `FullBinTree`, `SigmaTree`, `ImplicationalBase.IsSigmaTree`, `ImplicationalBase.IsHDecomposable`,
  `ImplicationalBase.isSigmaTree_node_iff`, `ImplicationalBase.IsSigmaTree.isLoopFree`,
  `ImplicationalBase.IsSigmaTree.space_le`, `ImplicationalBase.IsSigmaTree.prune`,
  `ImplicationalBase.IsHDecomposable.not_isPremiseConnected`,
  `ImplicationalBase.IsHDecomposable.restrict`,
  `ImplicationalBase.isHDecomposable_iff_restrict_isPremiseComponent`,
  `ImplicationalBase.premiseComponentUF`, `ImplicationalBase.buildTree`,
  `ImplicationalBase.buildTree_sound`, `ImplicationalBase.buildTree_isSome_iff`,
  `ImplicationalBase.buildTree_steps_le`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):
- `def:trad:is-tree`, `fig:trad:is-tree` (lines 1032–1113): `FullBinTree`, `SigmaTree`,
  `ImplicationalBase.IsSigmaTree`, `ImplicationalBase.isSigmaTree_node_iff`,
  `ImplicationalBase.exampleSplitSigmaTree`,
  `ImplicationalBase.isHDecomposable_of_card_premise_le_one`.
- `prop:trad:H-decomposition`, `prop:trad:hereditary`, `thm:trad:H-decomposability`
  (lines 1118–1239): `ImplicationalBase.IsHDecomposable.not_isPremiseConnected`,
  `ImplicationalBase.not_isHDecomposable_exampleHIndecompBase`,
  `ImplicationalBase.IsHDecomposable.restrict`,
  `ImplicationalBase.isHDecomposable_iff_restrict_isPremiseComponent`.
- `alg:trad:build-tree`, `thm:trad:build-tree`, `ex:trad:multiple-tree` (lines 1241–1411):
  `ImplicationalBase.premiseComponentUF`, `ImplicationalBase.buildTree`,
  `ImplicationalBase.buildTree_sound`, `ImplicationalBase.buildTree_isSome_iff`,
  `ImplicationalBase.buildTree_steps_le`, `ImplicationalBase.exampleMultipleTreeBase`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2202_05536

/-- A full rooted binary tree with leaf values in `L` and interior node labels in `I`. -/
inductive FullBinTree (L I : Type*) : Type _
  /-- A leaf carrying a value of type `L`. -/
  | leaf (val : L) : FullBinTree L I
  /-- An interior node carrying a label of type `I` and left and right subtrees. -/
  | node (label : I) (left right : FullBinTree L I) : FullBinTree L I
deriving DecidableEq

namespace FullBinTree
section Basic
variable {L I : Type*}
/-- Left-to-right list of leaf values of a full rooted binary tree. -/
def leafList : FullBinTree L I → List L
  | .leaf v => [v] | .node _ l r => l.leafList ++ r.leafList
@[simp, grind =] theorem leafList_leaf (v : L) : (leaf v : FullBinTree L I).leafList = [v] := rfl
@[simp, grind =] theorem leafList_node (s : I) (l r : FullBinTree L I) :
    (node s l r).leafList = l.leafList ++ r.leafList := rfl
/-- Finite set of leaf values of a full rooted binary tree. -/
def leaves [DecidableEq L] (t : FullBinTree L I) : Finset L := t.leafList.toFinset
theorem leaves_def [DecidableEq L] (t : FullBinTree L I) : t.leaves = t.leafList.toFinset := rfl
@[simp, grind =] theorem leaves_leaf [DecidableEq L] (v : L) :
    (leaf v : FullBinTree L I).leaves = {v} := by simp [leaves]
@[simp, grind =] theorem leaves_node [DecidableEq L] (s : I) (l r : FullBinTree L I) :
    (node s l r).leaves = l.leaves ∪ r.leaves := by simp [leaves, List.toFinset_append]
@[simp, grind =] theorem mem_leaves_iff [DecidableEq L] {t : FullBinTree L I} {x : L} :
    x ∈ t.leaves ↔ x ∈ t.leafList := List.mem_toFinset
/-- Every full rooted binary tree has at least one leaf. -/
theorem leaves_nonempty [DecidableEq L] : ∀ t : FullBinTree L I, t.leaves.Nonempty
  | .leaf v => ⟨v, by simp⟩
  | .node _ l _ => by rw [leaves_node]; exact (leaves_nonempty l).mono Finset.subset_union_left
/-- Preorder list of interior node labels of a full rooted binary tree. -/
def interiorLabels : FullBinTree L I → List I
  | .leaf _ => [] | .node s l r => s :: (l.interiorLabels ++ r.interiorLabels)
@[simp, grind =] theorem interiorLabels_leaf (v : L) :
    (leaf v : FullBinTree L I).interiorLabels = [] := rfl
@[simp, grind =] theorem interiorLabels_node (s : I) (l r : FullBinTree L I) :
    (node s l r).interiorLabels = s :: (l.interiorLabels ++ r.interiorLabels) := rfl
/-- Number of leaves of a full rooted binary tree. -/
def numLeaves : FullBinTree L I → ℕ
  | .leaf _ => 1 | .node _ l r => l.numLeaves + r.numLeaves
@[simp, grind =] theorem numLeaves_leaf (v : L) : (leaf v : FullBinTree L I).numLeaves = 1 := rfl
@[simp, grind =] theorem numLeaves_node (s : I) (l r : FullBinTree L I) :
    (node s l r).numLeaves = l.numLeaves + r.numLeaves := rfl
theorem one_le_numLeaves : ∀ t : FullBinTree L I, 1 ≤ t.numLeaves
  | .leaf _ => le_rfl
  | .node _ l r => by have := one_le_numLeaves l; have := one_le_numLeaves r; simp; omega
theorem length_leafList : ∀ t : FullBinTree L I, t.leafList.length = t.numLeaves
  | .leaf _ => rfl | .node _ l r => by simp [length_leafList l, length_leafList r]
theorem card_leaves_eq_numLeaves [DecidableEq L] {t : FullBinTree L I} (h : t.leafList.Nodup) :
    t.leaves.card = t.numLeaves := by
  rw [leaves_def, List.toFinset_card_of_nodup h, t.length_leafList]
/-- Total number of nodes (leaves plus interior nodes) of a full rooted binary tree. -/
def numNodes : FullBinTree L I → ℕ
  | .leaf _ => 1 | .node _ l r => 1 + l.numNodes + r.numNodes
@[simp, grind =] theorem numNodes_leaf (v : L) : (leaf v : FullBinTree L I).numNodes = 1 := rfl
@[simp, grind =] theorem numNodes_node (s : I) (l r : FullBinTree L I) :
    (node s l r).numNodes = 1 + l.numNodes + r.numNodes := rfl
/-- A full rooted binary tree with `k` leaves has `2 * k - 1` total nodes. -/
theorem numNodes_eq : ∀ t : FullBinTree L I, t.numNodes = 2 * t.numLeaves - 1
  | .leaf _ => rfl
  | .node _ l r => by
    have := one_le_numLeaves l; have := one_le_numLeaves r
    rw [numNodes_node, numLeaves_node, numNodes_eq l, numNodes_eq r]; omega
end Basic

section ImplicationTree
variable {α : Type*} [DecidableEq α]
/-- Bipartite implication-routing condition at every interior node of a full binary tree. -/
def InteriorBipartite : FullBinTree α (Finset (Implication α)) → Prop
  | .leaf _ => True
  | .node S l r =>
      (∀ imp ∈ S, (imp.premise ⊆ l.leaves ∧ imp.conclusion ∈ r.leaves) ∨
        (imp.premise ⊆ r.leaves ∧ imp.conclusion ∈ l.leaves)) ∧
      l.InteriorBipartite ∧ r.InteriorBipartite
@[simp] theorem interiorBipartite_leaf (v : α) :
    (leaf v : FullBinTree α (Finset (Implication α))).InteriorBipartite := trivial
@[simp, grind =] theorem interiorBipartite_node (S : Finset (Implication α))
    (l r : FullBinTree α (Finset (Implication α))) :
    (node S l r).InteriorBipartite ↔
      (∀ imp ∈ S, (imp.premise ⊆ l.leaves ∧ imp.conclusion ∈ r.leaves) ∨
        (imp.premise ⊆ r.leaves ∧ imp.conclusion ∈ l.leaves)) ∧
      l.InteriorBipartite ∧ r.InteriorBipartite := Iff.rfl
/-- Decidability of `FullBinTree.InteriorBipartite`. -/
instance instDecidableInteriorBipartite :
    (t : FullBinTree α (Finset (Implication α))) → Decidable t.InteriorBipartite
  | .leaf _ => isTrue trivial
  | .node S l r =>
    let _ := instDecidableInteriorBipartite l; let _ := instDecidableInteriorBipartite r
    inferInstanceAs (Decidable ((∀ imp ∈ S,
        (imp.premise ⊆ l.leaves ∧ imp.conclusion ∈ r.leaves) ∨
          (imp.premise ⊆ r.leaves ∧ imp.conclusion ∈ l.leaves)) ∧
      l.InteriorBipartite ∧ r.InteriorBipartite))
theorem InteriorBipartite.subset_leaves :
    ∀ {t : FullBinTree α (Finset (Implication α))}, t.InteriorBipartite →
      ∀ S ∈ t.interiorLabels, ∀ imp ∈ S, imp.premise ⊆ t.leaves ∧ imp.conclusion ∈ t.leaves
  | .leaf _, _, _, hS, _, _ => False.elim (List.not_mem_nil hS)
  | .node _ l r, ⟨hroot, hl, hr⟩, S, hS, imp, himp => by
    rw [interiorLabels_node, List.mem_cons, List.mem_append] at hS; rw [leaves_node]
    rcases hS with rfl | hSl | hSr
    · exact (hroot imp himp).elim
        (fun ⟨hp, hc⟩ ↦ ⟨hp.trans Finset.subset_union_left, Finset.mem_union_right _ hc⟩)
        (fun ⟨hp, hc⟩ ↦ ⟨hp.trans Finset.subset_union_right, Finset.mem_union_left _ hc⟩)
    · exact let ⟨hp, hc⟩ := hl.subset_leaves S hSl imp himp
        ⟨hp.trans Finset.subset_union_left, Finset.mem_union_left _ hc⟩
    · exact let ⟨hp, hc⟩ := hr.subset_leaves S hSr imp himp
        ⟨hp.trans Finset.subset_union_right, Finset.mem_union_right _ hc⟩
/-- Recursive pruning of a labelled full binary tree to leaf subset `X` and rule set `R`. -/
def prune (t : FullBinTree α (Finset (Implication α))) (X : Finset α)
    (R : Finset (Implication α)) : Option (FullBinTree α (Finset (Implication α))) :=
  match t with
  | .leaf v => if v ∈ X then some (.leaf v) else none
  | .node S l r => match l.prune X R, r.prune X R with
      | none, none => none | some l', none => some l'
      | none, some r' => some r' | some l', some r' => some (.node (S ∩ R) l' r')
@[simp, grind =] theorem prune_leaf (v : α) (X : Finset α) (R : Finset (Implication α)) :
    (leaf v).prune X R = if v ∈ X then some (.leaf v) else none := rfl
@[simp, grind =] theorem prune_node (S : Finset (Implication α))
    (l r : FullBinTree α (Finset (Implication α))) (X : Finset α) (R : Finset (Implication α)) :
    (node S l r).prune X R = match l.prune X R, r.prune X R with
      | none, none => none | some l', none => some l'
      | none, some r' => some r' | some l', some r' => some (.node (S ∩ R) l' r') := rfl
end ImplicationTree
end FullBinTree

/-- Possibly empty $\Sigma$-tree over ground elements of type `α`. -/
abbrev SigmaTree (α : Type*) := Option (FullBinTree α (Finset (Implication α)))
namespace SigmaTree
/-- Prune a `SigmaTree α` to a subset `X` and restricted rule family `R`. -/
def prune {α : Type*} [DecidableEq α] (T : SigmaTree α) (X : Finset α)
    (R : Finset (Implication α)) : SigmaTree α := T.bind fun t ↦ t.prune X R
@[simp, grind =] theorem prune_none {α : Type*} [DecidableEq α] (X : Finset α)
    (R : Finset (Implication α)) : SigmaTree.prune (none : SigmaTree α) X R = none := rfl
@[simp, grind =] theorem prune_some {α : Type*} [DecidableEq α]
    (t : FullBinTree α (Finset (Implication α))) (X : Finset α) (R : Finset (Implication α)) :
    SigmaTree.prune (some t : SigmaTree α) X R = t.prune X R := rfl
end SigmaTree

namespace ImplicationalBase
section SigmaTrees
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- Predicate asserting that `T : SigmaTree α` is a valid $\Sigma$-tree of `B` over `V`. -/
def IsSigmaTree (B : ImplicationalBase V) : SigmaTree α → Prop
  | none => V = ∅
  | some t => t.leafList.Nodup ∧ t.leaves = V ∧ (∀ S ∈ t.interiorLabels, S ⊆ B.rules) ∧
      t.interiorLabels.Pairwise Disjoint ∧
      t.interiorLabels.foldr (· ∪ ·) ∅ = B.rules ∧ t.InteriorBipartite
theorem isSigmaTree_def (B : ImplicationalBase V) (T : SigmaTree α) :
    B.IsSigmaTree T = match T with
      | none => V = ∅
      | some t => t.leafList.Nodup ∧ t.leaves = V ∧ (∀ S ∈ t.interiorLabels, S ⊆ B.rules) ∧
          t.interiorLabels.Pairwise Disjoint ∧
          t.interiorLabels.foldr (· ∪ ·) ∅ = B.rules ∧ t.InteriorBipartite := by cases T <;> rfl
@[simp, grind =] theorem isSigmaTree_none_iff (B : ImplicationalBase V) :
    B.IsSigmaTree none ↔ V = ∅ := Iff.rfl
@[simp, grind =] theorem isSigmaTree_some_iff (B : ImplicationalBase V)
    (t : FullBinTree α (Finset (Implication α))) :
    B.IsSigmaTree (some t) ↔ t.leafList.Nodup ∧ t.leaves = V ∧
      (∀ S ∈ t.interiorLabels, S ⊆ B.rules) ∧ t.interiorLabels.Pairwise Disjoint ∧
      t.interiorLabels.foldr (· ∪ ·) ∅ = B.rules ∧ t.InteriorBipartite := Iff.rfl
/-- Decidability of `B.IsSigmaTree T`. -/
instance instDecidableIsSigmaTree (B : ImplicationalBase V) :
    (T : SigmaTree α) → Decidable (B.IsSigmaTree T)
  | none => inferInstanceAs (Decidable (V = ∅))
  | some t => inferInstanceAs (Decidable (t.leafList.Nodup ∧ t.leaves = V ∧
      (∀ S ∈ t.interiorLabels, S ⊆ B.rules) ∧ t.interiorLabels.Pairwise Disjoint ∧
      t.interiorLabels.foldr (· ∪ ·) ∅ = B.rules ∧ t.InteriorBipartite))
/-- An implicational base `B` is hierarchically decomposable if it admits a $\Sigma$-tree. -/
def IsHDecomposable (B : ImplicationalBase V) : Prop := ∃ T, B.IsSigmaTree T
theorem isHDecomposable_def (B : ImplicationalBase V) :
    B.IsHDecomposable = ∃ T, B.IsSigmaTree T := rfl
theorem isHDecomposable_iff (B : ImplicationalBase V) :
    B.IsHDecomposable ↔ ∃ T, B.IsSigmaTree T := Iff.rfl
/-- An implicational base `B` is H-indecomposable if it is not H-decomposable. -/
def IsHIndecomposable (B : ImplicationalBase V) : Prop := ¬ B.IsHDecomposable
theorem isHIndecomposable_def (B : ImplicationalBase V) :
    B.IsHIndecomposable = ¬ B.IsHDecomposable := rfl
theorem isHIndecomposable_iff (B : ImplicationalBase V) :
    B.IsHIndecomposable ↔ ¬ B.IsHDecomposable := Iff.rfl
theorem isHDecomposable_of_ground_eq_empty {B : ImplicationalBase V} (hV : V = ∅) :
    B.IsHDecomposable := ⟨none, hV⟩
/-- Single-leaf characterization of `ImplicationalBase.IsSigmaTree`. -/
theorem isSigmaTree_leaf_iff (B : ImplicationalBase V) (v : α) :
    B.IsSigmaTree (some (.leaf v)) ↔ V = {v} ∧ B.rules = ∅ := by
  simp [isSigmaTree_some_iff, eq_comm]

private lemma mem_foldr_union_iff {β : Type*} [DecidableEq β] {L : List (Finset β)} {x : β} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset β) ↔ ∃ S ∈ L, x ∈ S := by induction L <;> simp [*]
private lemma foldr_union_append {β : Type*} [DecidableEq β] (L₁ L₂ : List (Finset β)) :
    (L₁ ++ L₂).foldr (· ∪ ·) (∅ : Finset β) =
      L₁.foldr (· ∪ ·) (∅ : Finset β) ∪ L₂.foldr (· ∪ ·) (∅ : Finset β) := by
  induction L₁ <;> simp [*, Finset.union_assoc]
private lemma disjoint_foldr_union_right {β : Type*} [DecidableEq β] {A : Finset β}
    {L : List (Finset β)} : Disjoint A (L.foldr (· ∪ ·) (∅ : Finset β)) ↔ ∀ S ∈ L, Disjoint A S :=
  by induction L <;> simp [*]
private lemma disjoint_foldr_union_left {β : Type*} [DecidableEq β] {L : List (Finset β)}
    {A : Finset β} : Disjoint (L.foldr (· ∪ ·) (∅ : Finset β)) A ↔ ∀ S ∈ L, Disjoint S A := by
  induction L <;> simp [*]
private lemma pairwise_disjoint_append_iff {β : Type*} [DecidableEq β] {L₁ L₂ : List (Finset β)} :
    (L₁ ++ L₂).Pairwise Disjoint ↔ L₁.Pairwise Disjoint ∧ L₂.Pairwise Disjoint ∧
      Disjoint (L₁.foldr (· ∪ ·) (∅ : Finset β)) (L₂.foldr (· ∪ ·) (∅ : Finset β)) := by
  rw [List.pairwise_append, disjoint_foldr_union_left]; simp only [disjoint_foldr_union_right]
private lemma card_foldr_union_of_pairwise_disjoint {β : Type*} [DecidableEq β]
    {L : List (Finset β)} (h : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset β)).card = (L.map Finset.card).sum := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    rw [List.pairwise_cons] at h; rw [List.foldr_cons, Finset.card_union_of_disjoint
      (disjoint_foldr_union_right.mpr h.1), List.map_cons, List.sum_cons, ih h.2]
private lemma nodup_append_iff_disjoint_toFinset {β : Type*} [DecidableEq β] {L₁ L₂ : List β} :
    (L₁ ++ L₂).Nodup ↔ L₁.Nodup ∧ L₂.Nodup ∧ Disjoint L₁.toFinset L₂.toFinset := by
  rw [List.nodup_append]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.disjoint_left]; simp only [List.mem_toFinset]
  exact ⟨fun h a ha₁ ha₂ ↦ h a ha₁ a ha₂ rfl, fun h a ha₁ b hb₂ hab ↦ h ha₁ (hab ▸ hb₂)⟩
private lemma eq_of_subset_union3 {β : Type*} [DecidableEq β] {A₁ A₂ A₃ B₁ B₂ B₃ : Finset β}
    (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (h₃ : A₃ ⊆ B₃) (hd₁₂ : Disjoint B₁ B₂)
    (hd₁₃ : Disjoint B₁ B₃) (hd₂₃ : Disjoint B₂ B₃) (hu : A₁ ∪ (A₂ ∪ A₃) = B₁ ∪ (B₂ ∪ B₃)) :
    A₁ = B₁ ∧ A₂ = B₂ ∧ A₃ = B₃ := by
  have m3 {X Y Z : Finset β} {x : β} : x ∈ X ∪ (Y ∪ Z) ↔ x ∈ X ∨ x ∈ Y ∨ x ∈ Z := by
    simp only [Finset.mem_union]
  refine ⟨Finset.Subset.antisymm h₁ fun x hx ↦ ?_, Finset.Subset.antisymm h₂ fun x hx ↦ ?_,
    Finset.Subset.antisymm h₃ fun x hx ↦ ?_⟩
  · exact (m3.mp (hu.symm ▸ m3.mpr (.inl hx))).elim id fun h ↦ h.elim
      (fun ha ↦ (Finset.disjoint_left.mp hd₁₂ hx (h₂ ha)).elim)
      (fun ha ↦ (Finset.disjoint_left.mp hd₁₃ hx (h₃ ha)).elim)
  · exact (m3.mp (hu.symm ▸ m3.mpr (.inr (.inl hx)))).elim
      (fun ha ↦ (Finset.disjoint_right.mp hd₁₂ hx (h₁ ha)).elim) fun h ↦ h.elim id
      (fun ha ↦ (Finset.disjoint_left.mp hd₂₃ hx (h₃ ha)).elim)
  · exact (m3.mp (hu.symm ▸ m3.mpr (.inr (.inr hx)))).elim
      (fun ha ↦ (Finset.disjoint_right.mp hd₁₃ hx (h₁ ha)).elim) fun h ↦ h.elim
      (fun ha ↦ (Finset.disjoint_right.mp hd₂₃ hx (h₂ ha)).elim) id

/-- The root of any interior-node $\Sigma$-tree `some (.node S l r)` induces a split of `B`. -/
theorem IsSigmaTree.isSplit_of_node {B : ImplicationalBase V} {S : Finset (Implication α)}
    {l r : FullBinTree α (Finset (Implication α))}
    (h : B.IsSigmaTree (some (.node S l r))) : B.IsSplit l.leaves r.leaves := by
  rcases h with ⟨hnodup, hleaves, _, _, hfold, hbip, hbl, hbr⟩
  rw [FullBinTree.leafList_node, nodup_append_iff_disjoint_toFinset] at hnodup
  rw [FullBinTree.leaves_node] at hleaves
  refine ⟨⟨hleaves, hnodup.2.2, l.leaves_nonempty, r.leaves_nonempty⟩, fun imp himp ↦ ?_⟩
  rw [← hfold, FullBinTree.interiorLabels_node, List.foldr_cons, foldr_union_append,
    Finset.mem_union, Finset.mem_union, mem_foldr_union_iff, mem_foldr_union_iff] at himp
  rcases himp with himpS | ⟨S', hS', himp'⟩ | ⟨S', hS', himp'⟩
  · exact (hbip imp himpS).imp And.left And.left
  · exact Or.inl (hbl.subset_leaves S' hS' imp himp').1
  · exact Or.inr (hbr.subset_leaves S' hS' imp himp').1

/-- Recursive characterization of `IsSigmaTree` at an interior node for a standard base `B`. -/
theorem isSigmaTree_node_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (S : Finset (Implication α)) (l r : FullBinTree α (Finset (Implication α))) :
    B.IsSigmaTree (some (.node S l r)) ↔ B.IsSplit l.leaves r.leaves ∧
      S = B.rules \ ((B.restrict l.leaves).rules ∪ (B.restrict r.leaves).rules) ∧
      (B.restrict l.leaves).IsSigmaTree (some l) ∧ (B.restrict r.leaves).IsSigmaTree (some r) := by
  constructor
  · intro h; have hsplit : B.IsSplit l.leaves r.leaves := h.isSplit_of_node
    rcases h with ⟨hnodup, _, hsub, hpw, hfold, hbip, hbl, hbr⟩
    rw [FullBinTree.leafList_node, nodup_append_iff_disjoint_toFinset] at hnodup
    rw [FullBinTree.interiorLabels_node, List.pairwise_cons, pairwise_disjoint_append_iff] at hpw
    rcases hpw with ⟨_, hpL, hpR, _⟩
    rw [FullBinTree.interiorLabels_node, List.foldr_cons, foldr_union_append] at hfold
    rcases eq_of_subset_union3
      (fun imp himp ↦ mem_bipartite_iff.mpr ⟨hsub S (by simp) himp, hbip imp himp⟩)
      (fun imp himp ↦ let ⟨S', hS', hi⟩ := mem_foldr_union_iff.mp himp
        mem_restrict_rules_iff.mpr ⟨hsub S' (by simp [hS']) hi, hbl.subset_leaves S' hS' imp hi⟩)
      (fun imp himp ↦ let ⟨S', hS', hi⟩ := mem_foldr_union_iff.mp himp
        mem_restrict_rules_iff.mpr ⟨hsub S' (by simp [hS']) hi, hbr.subset_leaves S' hS' imp hi⟩)
      (hsplit.disjoint_restrict_left_bipartite hstd).symm
      (hsplit.disjoint_restrict_right_bipartite hstd).symm hsplit.disjoint_restrict_rules
      (by rw [hfold, hsplit.rules_eq_union, Finset.union_comm]) with ⟨hS_eq, hRL_eq, hRR_eq⟩
    rw [hsplit.bipartite_eq_sdiff hstd] at hS_eq
    exact ⟨hsplit, hS_eq,
      ⟨hnodup.1, rfl, fun S' hS' imp himp ↦ hRL_eq ▸ mem_foldr_union_iff.mpr ⟨S', hS', himp⟩,
        hpL, hRL_eq, hbl⟩,
      ⟨hnodup.2.1, rfl, fun S' hS' imp himp ↦ hRR_eq ▸ mem_foldr_union_iff.mpr ⟨S', hS', himp⟩,
        hpR, hRR_eq, hbr⟩⟩
  · rintro ⟨hsplit, rfl, ⟨hnL, _, hsubL, hpL, hfoldL, hbL⟩, ⟨hnR, _, hsubR, hpR, hfoldR, hbR⟩⟩
    rw [← hsplit.bipartite_eq_sdiff hstd]
    refine ⟨?_, by rw [FullBinTree.leaves_node]; exact hsplit.isBipartition.union_eq, ?_, ?_, ?_,
      ⟨fun imp himp ↦ (mem_bipartite_iff.mp himp).2, hbL, hbR⟩⟩
    · rw [FullBinTree.leafList_node, nodup_append_iff_disjoint_toFinset]
      exact ⟨hnL, hnR, hsplit.isBipartition.disjoint⟩
    · intro S' hS'; rw [FullBinTree.interiorLabels_node, List.mem_cons, List.mem_append] at hS'
      rcases hS' with rfl | hSL | hSR
      · exact B.bipartite_subset_rules _ _
      · exact (hsubL S' hSL).trans (B.restrict_rules_subset _)
      · exact (hsubR S' hSR).trans (B.restrict_rules_subset _)
    · rw [FullBinTree.interiorLabels_node, List.pairwise_cons, pairwise_disjoint_append_iff,
        hfoldL, hfoldR]
      exact ⟨fun S' hS' ↦ (List.mem_append.mp hS').elim
        (fun hSL ↦ Disjoint.mono_right (hsubL S' hSL)
          (hsplit.disjoint_restrict_left_bipartite hstd).symm)
        (fun hSR ↦ Disjoint.mono_right (hsubR S' hSR)
          (hsplit.disjoint_restrict_right_bipartite hstd).symm),
        hpL, hpR, hsplit.disjoint_restrict_rules⟩
    · rw [FullBinTree.interiorLabels_node, List.foldr_cons, foldr_union_append, hfoldL, hfoldR,
        Finset.union_comm (B.bipartite _ _)]; exact hsplit.rules_eq_union.symm
private lemma not_conclusion_mem_premise_of_tree :
    ∀ {t : FullBinTree α (Finset (Implication α))}, t.leafList.Nodup → t.InteriorBipartite →
      ∀ S ∈ t.interiorLabels, ∀ imp ∈ S, imp.conclusion ∉ imp.premise
  | .leaf _, _, _, _, hS, _, _ => False.elim (List.not_mem_nil hS)
  | .node _ l r, hnodup, ⟨hbip, hbl, hbr⟩, S, hS, imp, himp => by
    rw [FullBinTree.leafList_node, nodup_append_iff_disjoint_toFinset] at hnodup
    rw [FullBinTree.interiorLabels_node, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hSL | hSR
    · exact fun hmem ↦ (hbip imp himp).elim
        (fun ⟨hp, hc⟩ ↦ Finset.disjoint_left.mp hnodup.2.2 (hp hmem) hc)
        (fun ⟨hp, hc⟩ ↦ Finset.disjoint_right.mp hnodup.2.2 (hp hmem) hc)
    · exact not_conclusion_mem_premise_of_tree hnodup.1 hbl S hSL imp himp
    · exact not_conclusion_mem_premise_of_tree hnodup.2.1 hbr S hSR imp himp
/-- Every implicational base admitting a $\Sigma$-tree is loop-free. -/
theorem IsSigmaTree.isLoopFree {B : ImplicationalBase V} {T : SigmaTree α}
    (h : B.IsSigmaTree T) : B.IsLoopFree := by
  cases T with
  | none => exact fun imp himp ↦ False.elim (Finset.notMem_empty imp.conclusion
      ((isSigmaTree_none_iff B).mp h ▸ (B.subset_ground imp himp).2))
  | some t =>
    rcases h with ⟨hnodup, _, _, _, hfold, hbip⟩
    exact fun imp himp ↦ let ⟨S, hS, himpS⟩ := mem_foldr_union_iff.mp (hfold ▸ himp)
      not_conclusion_mem_premise_of_tree hnodup hbip S hS imp himpS
/-- Every H-decomposable implicational base is loop-free. -/
theorem IsHDecomposable.isLoopFree {B : ImplicationalBase V} (h : B.IsHDecomposable) :
    B.IsLoopFree := let ⟨_, hT⟩ := h; hT.isLoopFree
/-- In any non-empty $\Sigma$-tree `some t` of `B`, `t.numLeaves = V.card`. -/
theorem IsSigmaTree.numLeaves_eq {B : ImplicationalBase V}
    {t : FullBinTree α (Finset (Implication α))} (h : B.IsSigmaTree (some t)) :
    t.numLeaves = V.card := by rw [← t.card_leaves_eq_numLeaves h.1, h.2.1]
/-- In any non-empty $\Sigma$-tree `some t` of `B`, `t.numNodes ≤ 2 * V.card`. -/
theorem IsSigmaTree.numNodes_le {B : ImplicationalBase V}
    {t : FullBinTree α (Finset (Implication α))} (h : B.IsSigmaTree (some t)) :
    t.numNodes ≤ 2 * V.card := by rw [t.numNodes_eq, h.numLeaves_eq]; omega
/-- Total stored leaf and implication items in `some t` equals `V.card + B.rules.card`. -/
theorem IsSigmaTree.leaves_card_add_interior_card_sum {B : ImplicationalBase V}
    {t : FullBinTree α (Finset (Implication α))} (h : B.IsSigmaTree (some t)) :
    t.leaves.card + (t.interiorLabels.map Finset.card).sum = V.card + B.rules.card := by
  rcases h with ⟨_, hleaves, _, hpw, hfold, _⟩
  rw [hleaves, ← card_foldr_union_of_pairwise_disjoint hpw, hfold]
/-- Space bound for any non-empty $\Sigma$-tree `some t` of `B`. -/
theorem IsSigmaTree.space_le {B : ImplicationalBase V}
    {t : FullBinTree α (Finset (Implication α))} (h : B.IsSigmaTree (some t)) :
    t.leaves.card + (t.interiorLabels.map Finset.card).sum ≤ (B.rules.card + 1) * V.card := by
  rw [h.leaves_card_add_interior_card_sum, add_mul, one_mul]
  have := Nat.le_mul_of_pos_right B.rules.card (Finset.card_pos.mpr (h.2.1 ▸ t.leaves_nonempty))
  omega
/-- When `B.rules = ∅`, every full binary tree with deduplicated leaves `V` and empty interior
labels is a $\Sigma$-tree of `B`. -/
theorem isSigmaTree_of_rules_eq_empty {B : ImplicationalBase V} (hemp : B.rules = ∅)
    {t : FullBinTree α (Finset (Implication α))} (hnodup : t.leafList.Nodup)
    (hleaves : t.leaves = V) (hempty : ∀ S ∈ t.interiorLabels, S = ∅) :
    B.IsSigmaTree (some t) := by
  refine ⟨hnodup, hleaves, fun S hS ↦ by simp [hempty S hS], ?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi _ _; rw [hempty _ (List.getElem_mem hi)]; exact Finset.disjoint_empty_left _
  · rw [hemp, Finset.eq_empty_iff_forall_notMem]
    exact fun imp himp ↦ let ⟨S, hS, himpS⟩ := mem_foldr_union_iff.mp himp
      Finset.notMem_empty imp (hempty S hS ▸ himpS)
  · clear hleaves hnodup; induction t with
    | leaf _ => trivial
    | node S l r ihl ihr =>
      have hS0 : S = ∅ := hempty S (by simp)
      exact ⟨fun imp himp ↦ False.elim (Finset.notMem_empty imp (hS0 ▸ himp)),
        ihl fun S' hS' ↦ hempty S' (by simp [hS']), ihr fun S' hS' ↦ hempty S' (by simp [hS'])⟩
/-- Every standard, loop-free base whose premises have size at most `1` is H-decomposable. -/
theorem isHDecomposable_of_card_premise_le_one {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) (hlf : B.IsLoopFree)
    (hcard : ∀ r ∈ B.rules, r.premise.card ≤ 1) : B.IsHDecomposable := by
  suffices ∀ n (U : Finset α) (B' : ImplicationalBase U), U.card = n → B'.IsStandardBase →
      B'.IsLoopFree → (∀ r ∈ B'.rules, r.premise.card ≤ 1) → B'.IsHDecomposable from
    this V.card V B rfl hstd hlf hcard
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U B' hn hstd' hlf' hcard'; rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨none, rfl⟩
    · by_cases h1 : U.card ≤ 1
      · exact ⟨some (.leaf v), (B'.isSigmaTree_leaf_iff v).mpr
          ⟨Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hv, fun x hx ↦ Finset.card_le_one.mp h1 x hx v hv⟩,
           B'.empty_rules_of_card_le_one hstd' hlf' h1⟩⟩
      · have hdiff_ne : (U \ {v}).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
          h1 (le_trans (Finset.card_le_card hsub) (by simp))
        have hsplit : B'.IsSplit {v} (U \ {v}) := B'.isSplit_of_card_premise_le_one
          ⟨Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv),
            Finset.disjoint_sdiff, ⟨v, Finset.mem_singleton_self v⟩, hdiff_ne⟩ hcard'
        have hltL : ({v} : Finset α).card < n := by rw [Finset.card_singleton]; omega
        have hltR : (U \ {v}).card < n := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv),
            Finset.card_singleton]; omega
        rcases ih _ hltL {v} (B'.restrict {v}) rfl (hstd'.restrict _) (hlf'.restrict _)
          (fun r hr ↦ hcard' r (B'.restrict_rules_subset _ hr)) with ⟨_ | l, hTL⟩
        · exact False.elim (Finset.singleton_ne_empty v hTL)
        · rcases ih _ hltR (U \ {v}) (B'.restrict (U \ {v})) rfl (hstd'.restrict _)
            (hlf'.restrict _) (fun r hr ↦ hcard' r (B'.restrict_rules_subset _ hr)) with
            ⟨_ | r, hTR⟩
          · exact False.elim (hdiff_ne.ne_empty hTR)
          · have hlV : l.leaves = {v} := hTL.2.1; have hrV : r.leaves = U \ {v} := hTR.2.1
            exact ⟨some (.node (B'.rules \ ((B'.restrict l.leaves).rules ∪
                (B'.restrict r.leaves).rules)) l r), (isSigmaTree_node_iff hstd' _ l r).mpr
              ⟨hlV.symm ▸ hrV.symm ▸ hsplit, rfl, hlV.symm ▸ hTL, hrV.symm ▸ hTR⟩⟩
/-- Every implicational base with empty rule set is H-decomposable. -/
theorem isHDecomposable_of_rules_eq_empty {B : ImplicationalBase V} (hemp : B.rules = ∅) :
    B.IsHDecomposable := isHDecomposable_of_card_premise_le_one
  (fun _ hr ↦ (Finset.notMem_empty _ (hemp ▸ hr)).elim)
  (fun _ hr ↦ (Finset.notMem_empty _ (hemp ▸ hr)).elim)
  (fun _ hr ↦ (Finset.notMem_empty _ (hemp ▸ hr)).elim)
/-- Every loop-free unary implicational base is H-decomposable. -/
theorem isHDecomposable_of_card_premise_eq_one {B : ImplicationalBase V} (hlf : B.IsLoopFree)
    (hcard : ∀ r ∈ B.rules, r.premise.card = 1) : B.IsHDecomposable :=
  isHDecomposable_of_card_premise_le_one
    (fun r hr ↦ Finset.card_pos.mp (by rw [hcard r hr]; omega)) hlf fun r hr ↦ le_of_eq (hcard r hr)
end SigmaTrees

section Characterization
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- Every H-decomposable implicational base over `V` with `2 ≤ V.card` admits a split. -/
theorem IsHDecomposable.hasSplit {B : ImplicationalBase V} (hV : 2 ≤ V.card)
    (h : B.IsHDecomposable) : B.HasSplit := by
  rcases h with ⟨none | t, hT⟩
  · rw [isSigmaTree_none_iff] at hT; subst hT; simp at hV
  · cases t with
    | leaf v => rcases (isSigmaTree_leaf_iff B v).mp hT with ⟨rfl, _⟩; simp at hV
    | node S l r => exact ⟨l.leaves, r.leaves, hT.isSplit_of_node⟩
/-- Every H-decomposable implicational base over `V` with `2 ≤ V.card` is not premise-connected. -/
theorem IsHDecomposable.not_isPremiseConnected {B : ImplicationalBase V} (hV : 2 ≤ V.card)
    (h : B.IsHDecomposable) : ¬ B.IsPremiseConnected := (h.hasSplit hV).not_isPremiseConnected
private lemma prune_eq_none_iff (t : FullBinTree α (Finset (Implication α)))
    (X : Finset α) (R : Finset (Implication α)) : t.prune X R = none ↔ Disjoint t.leaves X := by
  induction t with
  | leaf v => rw [FullBinTree.prune_leaf, FullBinTree.leaves_leaf, Finset.disjoint_singleton_left]
              split_ifs with hv <;> simp [hv]
  | node _ l r ihl ihr =>
    rw [FullBinTree.prune_node, FullBinTree.leaves_node, Finset.disjoint_union_left, ← ihl, ← ihr]
    cases l.prune X R <;> cases r.prune X R <;> simp
private lemma prune_some_spec {t t' : FullBinTree α (Finset (Implication α))}
    {X : Finset α} {R : Finset (Implication α)}
    (hR : ∀ imp ∈ R, imp.premise ⊆ X ∧ imp.conclusion ∈ X) (hp : t.prune X R = some t') :
    t'.leafList = t.leafList.filter (· ∈ X) ∧ t'.leaves = t.leaves ∩ X ∧
      List.Sublist t'.interiorLabels (t.interiorLabels.map (· ∩ R)) ∧
      (t.InteriorBipartite → t'.InteriorBipartite) := by
  have hlv_of : ∀ {u v : FullBinTree α (Finset (Implication α))},
      u.leafList = v.leafList.filter (· ∈ X) → u.leaves = v.leaves ∩ X := fun hlist ↦ by
    ext a; rw [FullBinTree.mem_leaves_iff, hlist, List.mem_filter, decide_eq_true_eq,
      Finset.mem_inter, FullBinTree.mem_leaves_iff]
  induction t generalizing t' with
  | leaf v =>
    rw [FullBinTree.prune_leaf] at hp; split_ifs at hp with hv
    rw [Option.some.injEq] at hp; subst hp; have hlist : [v] = [v].filter (· ∈ X) := by simp [hv]
    exact ⟨hlist, hlv_of hlist, by simp, fun _ ↦ trivial⟩
  | node S l r ihl ihr =>
    rw [FullBinTree.prune_node] at hp
    have hnil : ∀ u : FullBinTree α (Finset (Implication α)),
        u.prune X R = none → u.leafList.filter (· ∈ X) = [] := fun u hu ↦
      List.filter_eq_nil_iff.mpr fun a ha ↦ by
        simp only [decide_eq_true_eq]; exact Finset.disjoint_left.mp
          ((prune_eq_none_iff u X R).mp hu) (FullBinTree.mem_leaves_iff.mpr ha)
    cases hpl : l.prune X R with
    | none => cases hpr : r.prune X R with
      | none => simp [hpl, hpr] at hp
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases ihr hpr with ⟨hlR, _, hsR, hbR⟩
        have hlist : r'.leafList = (l.leafList ++ r.leafList).filter (· ∈ X) := by
          rw [List.filter_append, hnil l hpl, List.nil_append, hlR]
        exact ⟨hlist, hlv_of hlist, by
          rw [FullBinTree.interiorLabels_node, List.map_cons, List.map_append]
          exact .cons _ (hsR.trans (List.sublist_append_right _ _)), fun hb ↦ hbR hb.2.2⟩
    | some l' => cases hpr : r.prune X R with
      | none =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases ihl hpl with ⟨hlL, _, hsL, hbL⟩
        have hlist : l'.leafList = (l.leafList ++ r.leafList).filter (· ∈ X) := by
          rw [List.filter_append, hnil r hpr, List.append_nil, hlL]
        exact ⟨hlist, hlv_of hlist, by
          rw [FullBinTree.interiorLabels_node, List.map_cons, List.map_append]
          exact .cons _ (hsL.trans (List.sublist_append_left _ _)), fun hb ↦ hbL hb.2.1⟩
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases ihl hpl with ⟨hlL, hlvL, hsL, hbL⟩; rcases ihr hpr with ⟨hlR, hlvR, hsR, hbR⟩
        have hlist : (FullBinTree.node (S ∩ R) l' r').leafList =
            (l.leafList ++ r.leafList).filter (· ∈ X) := by simp [List.filter_append, hlL, hlR]
        refine ⟨hlist, hlv_of hlist, ?_, fun ⟨hbip, hbl, hbr⟩ ↦ ⟨?_, hbL hbl, hbR hbr⟩⟩
        · simp only [FullBinTree.interiorLabels_node, List.map_cons, List.map_append]
          exact List.Sublist.cons_cons _ (hsL.append hsR)
        · intro imp himp
          rcases Finset.mem_inter.mp himp with ⟨hS, hRi⟩; rcases hR imp hRi with ⟨hpX, hcX⟩
          rw [hlvL, hlvR]; exact (hbip imp hS).imp
            (fun ⟨hpL, hcR⟩ ↦ ⟨Finset.subset_inter hpL hpX, Finset.mem_inter.mpr ⟨hcR, hcX⟩⟩)
            (fun ⟨hpR, hcL⟩ ↦ ⟨Finset.subset_inter hpR hpX, Finset.mem_inter.mpr ⟨hcL, hcX⟩⟩)
private def optInteriorUnion (o : Option (FullBinTree α (Finset (Implication α)))) :
    Finset (Implication α) := match o with | none => ∅ | some t => t.interiorLabels.foldr (· ∪ ·) ∅
private lemma prune_foldr_eq_inter {t : FullBinTree α (Finset (Implication α))}
    {X : Finset α} {R : Finset (Implication α)} (hnonempty : ∀ imp ∈ R, imp.premise.Nonempty)
    (hR : ∀ imp ∈ R, imp.premise ⊆ X ∧ imp.conclusion ∈ X) (hb : t.InteriorBipartite) :
    optInteriorUnion (t.prune X R) = (t.interiorLabels.foldr (· ∪ ·) ∅) ∩ R := by
  induction t with
  | leaf v => rw [FullBinTree.prune_leaf]; split_ifs <;> simp [optInteriorUnion]
  | node S l r ihl ihr =>
    rcases hb with ⟨hbip, hbl, hbr⟩; have hl_eq := ihl hbl; have hr_eq := ihr hbr
    have hd_S : (Disjoint l.leaves X ∨ Disjoint r.leaves X) → S ∩ R = ∅ := fun hd ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun imp himp ↦ by
        rcases Finset.mem_inter.mp himp with ⟨hS, hRi⟩
        obtain ⟨x, hx⟩ := hnonempty imp hRi; rcases hR imp hRi with ⟨hpX, hcX⟩
        rcases hd with hdL | hdR <;> rcases hbip imp hS with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · exact Finset.disjoint_left.mp hdL (hp hx) (hpX hx)
        · exact Finset.disjoint_left.mp hdL hc hcX
        · exact Finset.disjoint_left.mp hdR hc hcX
        · exact Finset.disjoint_left.mp hdR (hp hx) (hpX hx)
    have hsub_empty : ∀ u : FullBinTree α (Finset (Implication α)), u.InteriorBipartite →
        Disjoint u.leaves X → (u.interiorLabels.foldr (· ∪ ·) ∅) ∩ R = ∅ := fun u hbu hdu ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun imp himp ↦
        let ⟨hf, hRi⟩ := Finset.mem_inter.mp himp; let ⟨S', hS', hi'⟩ := mem_foldr_union_iff.mp hf
        Finset.disjoint_left.mp hdu (hbu.subset_leaves S' hS' imp hi').2 (hR imp hRi).2
    rw [FullBinTree.prune_node, FullBinTree.interiorLabels_node, List.foldr_cons,
      foldr_union_append, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
    cases hpl : l.prune X R <;> cases hpr : r.prune X R <;>
      simp only [hpl, hpr, optInteriorUnion] at hl_eq hr_eq ⊢
    · simp [hd_S (Or.inl ((prune_eq_none_iff l X R).mp hpl)),
        hsub_empty l hbl ((prune_eq_none_iff l X R).mp hpl),
        hsub_empty r hbr ((prune_eq_none_iff r X R).mp hpr)]
    · rw [hr_eq, hd_S (Or.inl ((prune_eq_none_iff l X R).mp hpl)),
        hsub_empty l hbl ((prune_eq_none_iff l X R).mp hpl)]; simp
    · rw [hl_eq, hd_S (Or.inr ((prune_eq_none_iff r X R).mp hpr)),
        hsub_empty r hbr ((prune_eq_none_iff r X R).mp hpr)]; simp
    · rw [FullBinTree.interiorLabels_node, List.foldr_cons, foldr_union_append, hl_eq, hr_eq]
/-- Tree-pruning preservation: pruning a $\Sigma$-tree of standard `B` yields one for `restrict`. -/
theorem IsSigmaTree.prune {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    {T : SigmaTree α} (hT : B.IsSigmaTree T) {X : Finset α} (hX : X ⊆ V) :
    (B.restrict X).IsSigmaTree (SigmaTree.prune T X (B.restrict X).rules) := by
  cases T with
  | none => rw [isSigmaTree_none_iff] at hT; subst hT; rw [Finset.subset_empty.mp hX]; rfl
  | some t =>
    rcases hT with ⟨hnodup, hleaves, _, hpw, hfold, hbip⟩; set R := (B.restrict X).rules
    have hR : ∀ imp ∈ R, imp.premise ⊆ X ∧ imp.conclusion ∈ X :=
      fun imp himp ↦ (mem_restrict_rules_iff.mp himp).2
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [SigmaTree.prune, (prune_eq_none_iff t ∅ R).mpr (Finset.disjoint_empty_right _)]
    · cases hpt : t.prune X R with
      | none => exact False.elim (Finset.disjoint_left.mp ((prune_eq_none_iff t X R).mp hpt)
          (hleaves.symm ▸ hX hx) hx)
      | some t' =>
        rw [SigmaTree.prune_some, hpt, isSigmaTree_some_iff]
        rcases prune_some_spec hR hpt with ⟨hlist, hlv, hsubl, hbt⟩
        have hpw_map : (t.interiorLabels.map (· ∩ R)).Pairwise Disjoint := List.pairwise_map.mpr
          (hpw.imp fun hd ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd)
        have hfold_eq := prune_foldr_eq_inter (hstd.restrict X) hR hbip
        rw [hpt, optInteriorUnion, hfold,
          Finset.inter_eq_right.mpr (B.restrict_rules_subset X)] at hfold_eq
        refine ⟨hlist ▸ hnodup.filter _, by rw [hlv, hleaves, Finset.inter_eq_right.mpr hX], ?_,
          hpw_map.sublist hsubl, hfold_eq, hbt hbip⟩
        intro S' hS'; rcases List.mem_map.mp (hsubl.subset hS') with ⟨_, _, rfl⟩
        exact Finset.inter_subset_right
/-- Hereditary property of H-decomposability under ground-set restriction. -/
theorem IsHDecomposable.restrict {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    {X : Finset α} (hX : X ⊆ V) (h : B.IsHDecomposable) : (B.restrict X).IsHDecomposable :=
  let ⟨T, hT⟩ := h; ⟨SigmaTree.prune T X (B.restrict X).rules, hT.prune hstd hX⟩
/-- Premise-component characterization of H-decomposability. -/
theorem isHDecomposable_iff_restrict_isPremiseComponent {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) (hnpc : ¬ B.IsPremiseConnected) {C : Finset α}
    (hC : B.IsPremiseComponent C) :
    B.IsHDecomposable ↔ (B.restrict C).IsHDecomposable ∧ (B.restrict (V \ C)).IsHDecomposable := by
  refine ⟨fun h ↦ ⟨h.restrict hstd hC.2.1, h.restrict hstd Finset.sdiff_subset⟩, ?_⟩
  rintro ⟨⟨_ | l, hT₁⟩, ⟨_ | r, hT₂⟩⟩
  all_goals
    have hne : C ≠ V := by
      rcases isPremiseComponent_iff_exists_premiseComponentOf.mp hC with ⟨u, hu, rfl⟩
      exact fun hEq ↦ hnpc ((B.premiseComponentOf_eq_ground_iff hu).mp hEq)
    have hsplit : B.IsSplit C (V \ C) := B.isSplit_of_isPremiseComponent_ne hC hne
  · exact False.elim (hsplit.isBipartition.left_nonempty.ne_empty hT₁)
  · exact False.elim (hsplit.isBipartition.left_nonempty.ne_empty hT₁)
  · exact False.elim (hsplit.isBipartition.right_nonempty.ne_empty hT₂)
  · have hlC : l.leaves = C := hT₁.2.1; have hrC : r.leaves = V \ C := hT₂.2.1
    exact ⟨some (.node (B.rules \ ((B.restrict l.leaves).rules ∪ (B.restrict r.leaves).rules)) l r),
      (isSigmaTree_node_iff hstd _ l r).mpr
        ⟨hlC.symm ▸ hrC.symm ▸ hsplit, rfl, hlC.symm ▸ hT₁, hrC.symm ▸ hT₂⟩⟩
end Characterization

section CounterexampleConverse
/-- Ground set `V = {1, 2, 3, 4} ⊂ ℕ` of the non-premise-connected H-indecomposable example. -/
def exampleHIndecompGround : Finset ℕ := {1, 2, 3, 4}
theorem exampleHIndecompGround_def : exampleHIndecompGround = ({1, 2, 3, 4} : Finset ℕ) := rfl
/-- Rule set `{12 → 3, 13 → 2, 23 → 4}` of the non-premise-connected H-indecomposable example. -/
def exampleHIndecompRules : Finset (Implication ℕ) := {⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 4⟩}
theorem exampleHIndecompRules_def :
    exampleHIndecompRules = ({⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 4⟩} : Finset (Implication ℕ)) :=
  rfl
/-- Implicational base `Σ = {12 → 3, 13 → 2, 23 → 4}` over `V = {1, 2, 3, 4}`. -/
def exampleHIndecompBase : ImplicationalBase exampleHIndecompGround where
  rules := exampleHIndecompRules
  subset_ground := by decide
theorem exampleHIndecompBase_def : exampleHIndecompBase.rules = exampleHIndecompRules := rfl
theorem exampleHIndecompBase_isStandardBase : exampleHIndecompBase.IsStandardBase := by decide
theorem exampleHIndecompBase_isLoopFree : exampleHIndecompBase.IsLoopFree := by decide
theorem isSplit_exampleHIndecompBase : exampleHIndecompBase.IsSplit {1, 2, 3} {4} := by decide
/-- Uniqueness of the split of `exampleHIndecompBase` up to symmetry. -/
theorem exampleHIndecompBase_isSplit_iff (V₁ V₂ : Finset ℕ) :
    exampleHIndecompBase.IsSplit V₁ V₂ ↔
      (V₁ = {1, 2, 3} ∧ V₂ = {4}) ∨ (V₁ = {4} ∧ V₂ = {1, 2, 3}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ isSplit_exampleHIndecompBase)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ isSplit_exampleHIndecompBase.symm)⟩
  have hmem : V₁ ∈ exampleHIndecompGround.powerset :=
    Finset.mem_powerset.mpr h.isBipartition.subset_left
  have hV₂ : V₂ = exampleHIndecompGround \ V₁ := by
    rw [← h.isBipartition.union_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun hx₂ ↦ ⟨Or.inr hx₂, Finset.disjoint_right.mp h.isBipartition.disjoint hx₂⟩,
      fun ⟨hx, hx₁⟩ ↦ hx.resolve_left hx₁⟩
  subst hV₂; revert hmem h; decide +revert
theorem not_isPremiseConnected_exampleHIndecompBase :
    ¬ exampleHIndecompBase.IsPremiseConnected := by decide
theorem exampleHIndecompBase_restrict_left :
    exampleHIndecompBase.restrict exampleFailSplitGround = exampleFailSplitBase := by decide
theorem exampleHIndecompBase_restrict_right_rules :
    (exampleHIndecompBase.restrict {4}).rules = ∅ := by decide
theorem exampleHIndecompBase_bipartite :
    exampleHIndecompBase.bipartite {1, 2, 3} {4} = {⟨{2, 3}, 4⟩} := by decide
theorem not_isHDecomposable_exampleFailSplitBase : ¬ exampleFailSplitBase.IsHDecomposable :=
  fun h ↦ h.not_isPremiseConnected (by decide) isPremiseConnected_exampleFailSplitBase
/-- `exampleHIndecompBase` is not H-decomposable, refuting the converse of premise disconnection. -/
theorem not_isHDecomposable_exampleHIndecompBase : ¬ exampleHIndecompBase.IsHDecomposable :=
  fun h ↦ not_isHDecomposable_exampleFailSplitBase <|
    exampleHIndecompBase_restrict_left ▸ h.restrict exampleHIndecompBase_isStandardBase (by decide)
theorem isHIndecomposable_exampleHIndecompBase : exampleHIndecompBase.IsHIndecomposable :=
  not_isHDecomposable_exampleHIndecompBase
end CounterexampleConverse

section BuildTreeAlgorithm
variable {α : Type*} [DecidableEq α] {V : Finset α}
open PaperLib
private lemma componentsOfEdges_steps_le_of_le {n' M N : ℕ} (hn : n' ≤ N)
    {edges : List (Fin n' × Fin n')} (hm : edges.length ≤ M) :
    (DisjointSet.Forest.componentsOfEdges n' edges).2 ≤
      12 * (M + N) * DisjointSet.invAckermann M N := by
  set d := max 1 (M / max 1 N); set α := DisjointSet.invAckermann M N
  have hd : 1 ≤ d := le_max_left 1 _; have hα : 1 ≤ α := DisjointSet.one_le_invAckermann M N
  have hlog : Nat.log 2 n' < DisjointSet.fastGrow d α 1 :=
    lt_of_le_of_lt (Nat.log_mono_right hn) (DisjointSet.log_lt_fastGrow_invAckermann M N)
  have hrun : ∀ (es : List (Fin n' × Fin n')) (ds : DisjointSet.Forest n'), ds.HasExpSubtree →
      (ds.runOps (es.map fun e ↦ DisjointSet.Forest.Op.union e.1 e.2)).2 + DisjointSet.potential d α
        (ds.runOps (es.map fun e ↦ DisjointSet.Forest.Op.union e.1 e.2)).1 ≤
      DisjointSet.potential d α ds + es.length * (3 * α + 8) := by
    intro es; induction es with
    | nil => intro ds _; simp
    | cons e es ih =>
      intro ds hds
      simp only [List.map_cons, DisjointSet.Forest.runOps_cons_union, List.length_cons]
      have := DisjointSet.union_amortized hd hds hlog e.1 e.2
      have := ih (ds.union e.1 e.2).1 (DisjointSet.Forest.hasExpSubtree_union hds e.1 e.2)
      nlinarith
  have hinit := hrun edges (DisjointSet.Forest.init n') (DisjointSet.Forest.hasExpSubtree_init n')
  rw [DisjointSet.potential_init, ← DisjointSet.Forest.componentsOfEdges_def] at hinit
  have hnd : n' * d ≤ M + N := by
    refine le_trans (Nat.mul_le_mul_right d hn) ?_; by_cases hN0 : N = 0
    · subst hN0; simp
    · have hmax : max 1 N = N := max_eq_right (Nat.pos_of_ne_zero hN0)
      have hd_le : d ≤ 1 + M / N := by
        simp only [d, hmax]; exact max_le (Nat.le_add_right 1 _) (Nat.le_add_left _ 1)
      calc N * d ≤ N * (1 + M / N) := Nat.mul_le_mul_left N hd_le
        _ = N + N * (M / N) := by rw [mul_add, mul_one]
        _ ≤ M + N := by have := Nat.mul_div_le M N; omega
  have : edges.length * (3 * α + 8) ≤ M * (11 * α) := Nat.mul_le_mul hm (by omega)
  have : M + N ≤ (M + N) * α := Nat.le_mul_of_pos_right _ hα; nlinarith
/-- Canonical bijection between `↥V` and `Fin V.card`. -/
noncomputable def groundEquivFin (V : Finset α) : ↥V ≃ Fin V.card :=
  (Fintype.equivFin ↥V).trans (finCongr (Fintype.card_coe V))
/-- Star-shaped edge list on `Fin V.card` for `r.1.premise`. -/
noncomputable def premiseRuleEdges (B : ImplicationalBase V) (r : {r // r ∈ B.rules}) :
    List (Fin V.card × Fin V.card) :=
  match r.1.premise.attach.toList with
  | [] => []
  | x₀ :: rest => rest.map fun x ↦
      (groundEquivFin V ⟨x₀.1, (B.subset_ground r.1 r.2).1 x₀.2⟩,
       groundEquivFin V ⟨x.1, (B.subset_ground r.1 r.2).1 x.2⟩)
theorem premiseRuleEdges_length_le (B : ImplicationalBase V) (r : {r // r ∈ B.rules}) :
    (B.premiseRuleEdges r).length ≤ V.card := by
  have hcard : r.1.premise.card ≤ V.card := Finset.card_le_card (B.subset_ground r.1 r.2).1
  have hlen : r.1.premise.attach.toList.length = r.1.premise.card := by
    rw [Finset.length_toList, Finset.card_attach]
  unfold premiseRuleEdges; cases hps : r.1.premise.attach.toList with
  | nil => simp
  | cons _ rest => rw [hps, List.length_cons] at hlen; simp only [List.length_map]; omega
/-- Full undirected edge list on `Fin V.card` generated across all rules of `B`. -/
noncomputable def premiseEdges (B : ImplicationalBase V) : List (Fin V.card × Fin V.card) :=
  B.rules.attach.toList.flatMap B.premiseRuleEdges
theorem premiseEdges_def (B : ImplicationalBase V) :
    B.premiseEdges = B.rules.attach.toList.flatMap B.premiseRuleEdges := rfl
/-- The premise-edge list of `B` contains at most `B.rules.card * V.card` edges. -/
theorem length_premiseEdges_le (B : ImplicationalBase V) :
    B.premiseEdges.length ≤ B.rules.card * V.card := by
  have hbound : ∀ L : List {r // r ∈ B.rules},
      (L.flatMap B.premiseRuleEdges).length ≤ L.length * V.card := fun L ↦ by
    induction L with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := B.premiseRuleEdges_length_le r; omega
  simpa [premiseEdges_def, Finset.length_toList] using hbound B.rules.attach.toList
private lemma premiseConnected_of_mem_premiseEdges {B : ImplicationalBase V}
    {a b : Fin V.card} (h : (a, b) ∈ B.premiseEdges) :
    B.PremiseConnected ((groundEquivFin V).symm a).1 ((groundEquivFin V).symm b).1 := by
  rcases List.mem_flatMap.mp h with ⟨r, _, hr_mem⟩; unfold premiseRuleEdges at hr_mem
  cases hps : r.1.premise.attach.toList with
  | nil => rw [hps] at hr_mem; cases hr_mem
  | cons x₀ rest =>
    rw [hps, List.mem_map] at hr_mem; rcases hr_mem with ⟨x, _, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp only [Equiv.symm_apply_apply]
    have hx₀V := (B.subset_ground r.1 r.2).1 x₀.2; have hxV := (B.subset_ground r.1 r.2).1 x.2
    by_cases hEq_val : x₀.1 = x.1
    · rw [hEq_val]; exact PremiseConnected.refl hxV
    · exact PremiseConnected.of_step ⟨hx₀V, hxV, hEq_val, r.1, r.2, x₀.2, x.2⟩
private lemma eqvGen_premiseEdges_of_isPremiseStep {B : ImplicationalBase V} {x y : α}
    (hstep : B.IsPremiseStep x y) :
    Relation.EqvGen (fun a b ↦ (a, b) ∈ B.premiseEdges)
      (groundEquivFin V ⟨x, hstep.left_mem_ground⟩)
      (groundEquivFin V ⟨y, hstep.right_mem_ground⟩) := by
  rcases hstep with ⟨hxV, hyV, _, r, hr, hxP, hyP⟩; let rSub : {r // r ∈ B.rules} := ⟨r, hr⟩
  have hr_list : rSub ∈ B.rules.attach.toList := Finset.mem_toList.mpr (Finset.mem_attach _ rSub)
  have hx_att : (⟨x, hxP⟩ : {z // z ∈ rSub.1.premise}) ∈ rSub.1.premise.attach.toList :=
    Finset.mem_toList.mpr (Finset.mem_attach _ _)
  have hy_att : (⟨y, hyP⟩ : {z // z ∈ rSub.1.premise}) ∈ rSub.1.premise.attach.toList :=
    Finset.mem_toList.mpr (Finset.mem_attach _ _)
  cases hps : rSub.1.premise.attach.toList with
  | nil => rw [hps] at hx_att; cases hx_att
  | cons x₀ rest =>
    rw [hps] at hx_att hy_att
    have hconn : ∀ w ∈ x₀ :: rest, Relation.EqvGen (fun a b ↦ (a, b) ∈ B.premiseEdges)
        (groundEquivFin V ⟨x₀.1, (B.subset_ground r hr).1 x₀.2⟩)
        (groundEquivFin V ⟨w.1, (B.subset_ground r hr).1 w.2⟩) := fun w hw ↦
      (List.mem_cons.mp hw).elim (fun hEq ↦ hEq ▸ Relation.EqvGen.refl _) fun hw_rest ↦
        Relation.EqvGen.rel _ _ (List.mem_flatMap.mpr ⟨rSub, hr_list, by
          unfold premiseRuleEdges; rw [hps]; exact List.mem_map_of_mem hw_rest⟩)
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hconn ⟨x, hxP⟩ hx_att)) (hconn ⟨y, hyP⟩ hy_att)
/-- Correspondence between Union-Find equivalence on `B.premiseEdges` and `B.PremiseConnected`. -/
theorem componentsOfEdges_premiseEdges_equivRel_iff (B : ImplicationalBase V) (u v : ↥V) :
    (DisjointSet.Forest.componentsOfEdges V.card B.premiseEdges).1.equivRel
      (groundEquivFin V u) (groundEquivFin V v) ↔ B.PremiseConnected u.1 v.1 := by
  rw [DisjointSet.Forest.equivRel_componentsOfEdges]; constructor
  · intro h
    have hgen : ∀ a b : Fin V.card, Relation.EqvGen (fun x y ↦ (x, y) ∈ B.premiseEdges) a b →
        B.PremiseConnected ((groundEquivFin V).symm a).1 ((groundEquivFin V).symm b).1 := by
      intro a b hab; induction hab with
      | rel _ _ hm => exact premiseConnected_of_mem_premiseEdges hm
      | refl c => exact PremiseConnected.refl ((groundEquivFin V).symm c).2
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    simpa only [Equiv.symm_apply_apply] using hgen _ _ h
  · rintro ⟨_, _, hrt⟩
    have hgen : ∀ {x y : α} (hx : x ∈ V) (hy : y ∈ V),
        Relation.ReflTransGen B.IsPremiseStep x y →
        Relation.EqvGen (fun a b ↦ (a, b) ∈ B.premiseEdges)
          (groundEquivFin V ⟨x, hx⟩) (groundEquivFin V ⟨y, hy⟩) := by
      intro x y hx hy hxy; induction hxy with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih =>
        exact Relation.EqvGen.trans _ _ _ (ih hstep.left_mem_ground)
          (eqvGen_premiseEdges_of_isPremiseStep hstep)
    exact hgen u.2 v.2 hrt
/-- Compute a premise-connected component of `B` (for `V.Nonempty`) and its Union-Find steps. -/
noncomputable def premiseComponentUF (B : ImplicationalBase V) (hV : V.Nonempty) :
    Finset α × ℕ :=
  let res := DisjointSet.Forest.componentsOfEdges V.card B.premiseEdges
  let i₀ : Fin V.card := ⟨0, Finset.card_pos.mpr hV⟩
  ((Finset.univ.filter fun i ↦ res.1.root i = res.1.root i₀).image
    fun i ↦ ((groundEquivFin V).symm i).1, res.2)
/-- The subset returned by `B.premiseComponentUF hV` equals `B.premiseComponentOf v₀`. -/
theorem premiseComponentUF_fst (B : ImplicationalBase V) (hV : V.Nonempty) :
    (B.premiseComponentUF hV).1 =
      B.premiseComponentOf ((groundEquivFin V).symm ⟨0, Finset.card_pos.mpr hV⟩).1 := by
  let i₀ : Fin V.card := ⟨0, Finset.card_pos.mpr hV⟩; let v₀ : ↥V := (groundEquivFin V).symm i₀
  ext x; simp only [premiseComponentUF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_premiseComponentOf_iff]
  refine ⟨fun ⟨i, hroot, hEq⟩ ↦ ?_,
    fun hconn ↦ ⟨groundEquivFin V ⟨x, hconn.right_mem_ground⟩, ?_, by simp⟩⟩
  · subst hEq
    have heqv : (DisjointSet.Forest.componentsOfEdges V.card B.premiseEdges).1.equivRel
        (groundEquivFin V v₀) (groundEquivFin V ((groundEquivFin V).symm i)) := by
      simp only [v₀, Equiv.apply_symm_apply, DisjointSet.Forest.equivRel_iff]; exact hroot.symm
    exact (B.componentsOfEdges_premiseEdges_equivRel_iff v₀ ((groundEquivFin V).symm i)).mp heqv
  · have heqv := (B.componentsOfEdges_premiseEdges_equivRel_iff v₀ ⟨x, hconn.right_mem_ground⟩).mpr
      hconn
    rw [Equiv.apply_symm_apply, DisjointSet.Forest.equivRel_iff] at heqv; exact heqv.symm
theorem isPremiseComponent_premiseComponentUF (B : ImplicationalBase V) (hV : V.Nonempty) :
    B.IsPremiseComponent (B.premiseComponentUF hV).1 := by
  rw [B.premiseComponentUF_fst hV]
  exact B.isPremiseComponent_premiseComponentOf
    ((groundEquivFin V).symm ⟨0, Finset.card_pos.mpr hV⟩).2
theorem premiseComponentUF_steps_le_edges (B : ImplicationalBase V) (hV : V.Nonempty) :
    (B.premiseComponentUF hV).2 ≤ 12 * (B.premiseEdges.length + V.card) *
        DisjointSet.invAckermann B.premiseEdges.length V.card :=
  DisjointSet.componentsOfEdges_steps_le V.card B.premiseEdges
theorem premiseComponentUF_steps_le (B : ImplicationalBase V) (hV : V.Nonempty) :
    (B.premiseComponentUF hV).2 ≤ 12 * (B.rules.card * V.card + V.card) *
        DisjointSet.invAckermann (B.rules.card * V.card) V.card :=
  componentsOfEdges_steps_le_of_le le_rfl B.length_premiseEdges_le
private lemma card_premiseComponentUF_lt {B : ImplicationalBase V} (hV : V.Nonempty)
    (hfull : (B.premiseComponentUF hV).1.card ≠ V.card) :
    (B.premiseComponentUF hV).1.card < V.card :=
  lt_of_le_of_ne (Finset.card_le_card (B.isPremiseComponent_premiseComponentUF hV).2.1) hfull
private lemma card_sdiff_premiseComponentUF_lt {B : ImplicationalBase V} (hV : V.Nonempty) :
    (V \ (B.premiseComponentUF hV).1).card < V.card := by
  have hC := B.isPremiseComponent_premiseComponentUF hV
  have := Finset.card_pos.mpr hC.1; have := Finset.card_pos.mpr hV
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC.2.1]; omega
/-- Recursive `BuildTree` algorithm returning `(some T, totalSteps)` or `(none, totalSteps)`. -/
noncomputable def buildTree {V : Finset α} (B : ImplicationalBase V) :
    Option (SigmaTree α) × ℕ :=
  if h0 : V = ∅ then (some none, 0)
  else if h1 : V.card = 1 then
    (some (some (.leaf ((groundEquivFin V).symm ⟨0, by omega⟩).1)), 0)
  else
    let compRes := B.premiseComponentUF (Finset.nonempty_iff_ne_empty.mpr h0); let C := compRes.1
    if hfull : C.card = V.card then (none, compRes.2)
    else
      let S := B.rules \ ((B.restrict C).rules ∪ (B.restrict (V \ C)).rules)
      let leftRes := (B.restrict C).buildTree
      match leftRes.1 with
      | none | some none => (none, compRes.2 + leftRes.2)
      | some (some l) =>
          let rightRes := (B.restrict (V \ C)).buildTree
          match rightRes.1 with
          | none | some none => (none, compRes.2 + leftRes.2 + rightRes.2)
          | some (some r) => (some (some (.node S l r)), compRes.2 + leftRes.2 + rightRes.2)
termination_by V.card
decreasing_by
  · exact card_premiseComponentUF_lt (Finset.nonempty_iff_ne_empty.mpr h0) hfull
  · exact card_sdiff_premiseComponentUF_lt (Finset.nonempty_iff_ne_empty.mpr h0)
private lemma buildTree_spec {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) :
    (∀ {T : SigmaTree α}, (B.buildTree).1 = some T → B.IsSigmaTree T) ∧
      (B.IsHDecomposable → (B.buildTree).1.isSome) := by
  suffices ∀ n (U : Finset α) (B' : ImplicationalBase U), U.card = n → B'.IsStandardBase →
      B'.IsLoopFree → (∀ {T' : SigmaTree α}, (B'.buildTree).1 = some T' → B'.IsSigmaTree T') ∧
        (B'.IsHDecomposable → (B'.buildTree).1.isSome) from this V.card V B rfl hstd hlf
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U B' hn hstd' hlf'; rw [buildTree]; dsimp only; split_ifs with h0 h1 hfull
    · exact ⟨fun hres ↦ by simp only [Option.some.injEq] at hres; subst hres; exact h0,
        fun _ ↦ by simp⟩
    · refine ⟨fun hres ↦ ?_, fun _ ↦ by simp⟩
      simp only [Option.some.injEq] at hres; subst hres
      set v := (groundEquivFin U).symm ⟨0, by omega⟩
      exact (B'.isSigmaTree_leaf_iff v.1).mpr ⟨Finset.eq_singleton_iff_unique_mem.mpr
        ⟨v.2, fun x hx ↦ Finset.card_le_one.mp (le_of_eq h1) x hx v.1 v.2⟩,
        B'.empty_rules_of_card_le_one hstd' hlf' (le_of_eq h1)⟩
    · refine ⟨fun hres ↦ by simp at hres, fun hdec ↦ ?_⟩
      have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      have h2 : 2 ≤ U.card := by have := Finset.card_pos.mpr hU; omega
      have hEq : (B'.premiseComponentUF hU).1 = U := Finset.eq_of_subset_of_card_le
        (B'.isPremiseComponent_premiseComponentUF hU).2.1 (le_of_eq hfull.symm)
      rw [B'.premiseComponentUF_fst hU, B'.premiseComponentOf_eq_ground_iff
        ((groundEquivFin U).symm ⟨0, Finset.card_pos.mpr hU⟩).2] at hEq
      exact False.elim (hdec.not_isPremiseConnected h2 hEq)
    · have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      set compRes := B'.premiseComponentUF hU; set C := compRes.1
      have hC : B'.IsPremiseComponent C := B'.isPremiseComponent_premiseComponentUF hU
      have hsplit : B'.IsSplit C (U \ C) :=
        B'.isSplit_of_isPremiseComponent_ne hC fun hEq ↦ hfull (congrArg Finset.card hEq)
      rcases ih C.card (hn ▸ card_premiseComponentUF_lt hU hfull) C (B'.restrict C) rfl
        (hstd'.restrict C) (hlf'.restrict C) with ⟨ihLs, ihLc⟩
      rcases ih (U \ C).card (hn ▸ card_sdiff_premiseComponentUF_lt hU) (U \ C)
        (B'.restrict (U \ C)) rfl (hstd'.restrict (U \ C)) (hlf'.restrict (U \ C)) with ⟨ihRs, ihRc⟩
      refine ⟨fun hres ↦ ?_, fun hdec ↦ ?_⟩
      · rcases hL : ((B'.restrict C).buildTree).1 with _ | _ | l
        · simp [compRes, C, hL] at hres
        · simp [compRes, C, hL] at hres
        · rcases hR : ((B'.restrict (U \ C)).buildTree).1 with _ | _ | r
          · simp [compRes, C, hL, hR] at hres
          · simp [compRes, C, hL, hR] at hres
          · simp only [compRes, C, hL, hR, Option.some.injEq] at hres; subst hres
            have hTL := ihLs hL; have hTR := ihRs hR
            have hlC : l.leaves = C := hTL.2.1; have hrC : r.leaves = U \ C := hTR.2.1
            refine (isSigmaTree_node_iff hstd' _ l r).mpr ⟨hlC.symm ▸ hrC.symm ▸ hsplit, ?_,
              hlC.symm ▸ hTL, hrC.symm ▸ hTR⟩; rw [hlC, hrC]
      · have h2 : 2 ≤ U.card := by have := Finset.card_pos.mpr hU; omega
        rcases (B'.isHDecomposable_iff_restrict_isPremiseComponent hstd'
          (hdec.not_isPremiseConnected h2) hC).mp hdec with ⟨hdecL, hdecR⟩
        obtain ⟨_ | l, hL⟩ := Option.isSome_iff_exists.mp (ihLc hdecL)
        · exact False.elim (hsplit.isBipartition.left_nonempty.ne_empty (ihLs hL))
        · obtain ⟨_ | r, hR⟩ := Option.isSome_iff_exists.mp (ihRc hdecR)
          · exact False.elim (hsplit.isBipartition.right_nonempty.ne_empty (ihRs hR))
          · simp [compRes, C, hL, hR]
/-- Soundness of `BuildTree`: whenever `B.buildTree` returns `some T`, `T` is a $\Sigma$-tree. -/
theorem buildTree_sound {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) {T : SigmaTree α} (h : (B.buildTree).1 = some T) :
    B.IsSigmaTree T := (B.buildTree_spec hstd hlf).1 h
/-- Completeness of `BuildTree`: `B.buildTree` succeeds iff `B` is H-decomposable. -/
theorem buildTree_isSome_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) : (B.buildTree).1.isSome ↔ B.IsHDecomposable :=
  ⟨fun h ↦ let ⟨T, hT⟩ := Option.isSome_iff_exists.mp h; ⟨T, B.buildTree_sound hstd hlf hT⟩,
    (B.buildTree_spec hstd hlf).2⟩
/-- `B.buildTree` returns `none` (`FAIL`) if and only if `B` is H-indecomposable. -/
theorem buildTree_eq_none_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) : (B.buildTree).1 = none ↔ B.IsHIndecomposable := by
  rw [isHIndecomposable_iff, ← B.buildTree_isSome_iff hstd hlf]; cases (B.buildTree).1 <;> simp
private lemma buildTree_steps_le_aux (R₀ N : ℕ) :
    ∀ n (U : Finset α) (B' : ImplicationalBase U), U.card = n → B'.rules.card ≤ R₀ → U.card ≤ N →
      (B'.buildTree).2 ≤
        (U.card - 1) * (12 * (R₀ * N + N) * DisjointSet.invAckermann (R₀ * N) N) := by
  set K := 12 * (R₀ * N + N) * DisjointSet.invAckermann (R₀ * N) N
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U B' hn hR hN; rw [buildTree]; dsimp only; split_ifs with h0 h1 hfull
    · simp
    · simp
    · have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      have : 2 ≤ U.card := by have := Finset.card_pos.mpr hU; omega
      exact le_trans (componentsOfEdges_steps_le_of_le hN
        (le_trans B'.length_premiseEdges_le (Nat.mul_le_mul hR hN)))
        (Nat.le_mul_of_pos_left K (by omega))
    · have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      set compRes := B'.premiseComponentUF hU; set C := compRes.1
      have hC : B'.IsPremiseComponent C := B'.isPremiseComponent_premiseComponentUF hU
      have hltC : C.card < U.card := card_premiseComponentUF_lt hU hfull
      have hstep0 : compRes.2 ≤ K := componentsOfEdges_steps_le_of_le hN
        (le_trans B'.length_premiseEdges_le (Nat.mul_le_mul hR hN))
      have hstepL := ih C.card (hn ▸ hltC) C (B'.restrict C) rfl
        (le_trans (Finset.card_le_card (B'.restrict_rules_subset C)) hR)
        (le_trans (Finset.card_le_card hC.2.1) hN)
      have hstepR := ih (U \ C).card (hn ▸ card_sdiff_premiseComponentUF_lt hU) (U \ C)
        (B'.restrict (U \ C)) rfl (le_trans (Finset.card_le_card (B'.restrict_rules_subset _)) hR)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) hN)
      have hposL : 1 ≤ C.card := Finset.card_pos.mpr hC.1
      have hposR : 1 ≤ (U \ C).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC.2.1]; omega
      have hsum_card : C.card + (U \ C).card = U.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hC.2.1]
      have htot : compRes.2 + ((B'.restrict C).buildTree).2 +
          ((B'.restrict (U \ C)).buildTree).2 ≤ (U.card - 1) * K := by
        calc compRes.2 + ((B'.restrict C).buildTree).2 + ((B'.restrict (U \ C)).buildTree).2
            ≤ K + (C.card - 1) * K + ((U \ C).card - 1) * K :=
              Nat.add_le_add (Nat.add_le_add hstep0 hstepL) hstepR
          _ = (1 + (C.card - 1) + ((U \ C).card - 1)) * K := by ring
          _ = (U.card - 1) * K := by
              rw [show 1 + (C.card - 1) + ((U \ C).card - 1) = U.card - 1 by omega]
      rcases ((B'.restrict C).buildTree).1 with _ | _ | _
      · exact le_trans (Nat.le_add_right _ _) htot
      · exact le_trans (Nat.le_add_right _ _) htot
      · rcases ((B'.restrict (U \ C)).buildTree).1 with _ | _ | _ <;> exact htot
/-- Total Union-Find step complexity of `B.buildTree`. -/
theorem buildTree_steps_le (B : ImplicationalBase V) :
    (B.buildTree).2 ≤ 12 * V.card ^ 2 * (B.rules.card + 1) *
        DisjointSet.invAckermann (B.rules.card * V.card) V.card := by
  calc (B.buildTree).2
      ≤ (V.card - 1) * (12 * (B.rules.card * V.card + V.card) *
          DisjointSet.invAckermann (B.rules.card * V.card) V.card) :=
        buildTree_steps_le_aux B.rules.card V.card V.card V B rfl le_rfl le_rfl
    _ ≤ V.card * (12 * (B.rules.card * V.card + V.card) *
          DisjointSet.invAckermann (B.rules.card * V.card) V.card) :=
        Nat.mul_le_mul_right _ (Nat.sub_le V.card 1)
    _ = 12 * V.card ^ 2 * (B.rules.card + 1) *
          DisjointSet.invAckermann (B.rules.card * V.card) V.card := by ring
end BuildTreeAlgorithm
section ExamplesSection2_2
/-- Explicit $\Sigma$-tree for `exampleSplitBase` over `{1, 2, 3, 4, 5, 6, 7}`. -/
def exampleSplitSigmaTree : SigmaTree ℕ :=
  some (.node {⟨{5, 6}, 2⟩, ⟨{2, 3}, 7⟩}
    (.node {⟨{1, 2}, 3⟩, ⟨{3}, 1⟩} (.node ∅ (.leaf 1) (.leaf 2)) (.leaf 3))
    (.node {⟨{4, 5}, 6⟩, ⟨{5}, 7⟩} (.node ∅ (.leaf 4) (.leaf 5)) (.node ∅ (.leaf 6) (.leaf 7))))
theorem exampleSplitSigmaTree_def :
    exampleSplitSigmaTree = some (.node {⟨{5, 6}, 2⟩, ⟨{2, 3}, 7⟩}
      (.node {⟨{1, 2}, 3⟩, ⟨{3}, 1⟩} (.node ∅ (.leaf 1) (.leaf 2)) (.leaf 3))
      (.node {⟨{4, 5}, 6⟩, ⟨{5}, 7⟩}
        (.node ∅ (.leaf 4) (.leaf 5)) (.node ∅ (.leaf 6) (.leaf 7)))) := rfl
theorem isSigmaTree_exampleSplitSigmaTree :
    exampleSplitBase.IsSigmaTree exampleSplitSigmaTree := by decide
theorem isHDecomposable_exampleSplitBase : exampleSplitBase.IsHDecomposable :=
  ⟨exampleSplitSigmaTree, isSigmaTree_exampleSplitSigmaTree⟩
/-- Ground set `V = {1, 2, 3, 4, 5, 6, 7, 8} ⊂ ℕ` of the multiple $\Sigma$-tree example. -/
def exampleMultipleTreeGround : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8}
theorem exampleMultipleTreeGround_def :
    exampleMultipleTreeGround = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := rfl
/-- Rule set `{12 → 3, 23 → 4, 34 → 5, 56 → 7, 67 → 8}` of the multiple $\Sigma$-tree example. -/
def exampleMultipleTreeRules : Finset (Implication ℕ) :=
  {⟨{1, 2}, 3⟩, ⟨{2, 3}, 4⟩, ⟨{3, 4}, 5⟩, ⟨{5, 6}, 7⟩, ⟨{6, 7}, 8⟩}
theorem exampleMultipleTreeRules_def :
    exampleMultipleTreeRules = ({⟨{1, 2}, 3⟩, ⟨{2, 3}, 4⟩, ⟨{3, 4}, 5⟩, ⟨{5, 6}, 7⟩,
      ⟨{6, 7}, 8⟩} : Finset (Implication ℕ)) := rfl
/-- Implicational base `Σ = {12 → 3, 23 → 4, 34 → 5, 56 → 7, 67 → 8}` over `{1..8}`. -/
def exampleMultipleTreeBase : ImplicationalBase exampleMultipleTreeGround where
  rules := exampleMultipleTreeRules
  subset_ground := by decide
theorem exampleMultipleTreeBase_def : exampleMultipleTreeBase.rules = exampleMultipleTreeRules :=
  rfl
theorem exampleMultipleTreeBase_isStandardBase : exampleMultipleTreeBase.IsStandardBase := by decide
theorem exampleMultipleTreeBase_isLoopFree : exampleMultipleTreeBase.IsLoopFree := by decide
theorem exampleMultipleTreeBase_premiseComponents :
    exampleMultipleTreeBase.premiseComponents = {{1, 2, 3, 4}, {5, 6, 7}, {8}} := by decide
/-- First $\Sigma$-tree for `exampleMultipleTreeBase` (splitting off component `{8}`). -/
def exampleMultipleTreeLeft : SigmaTree ℕ :=
  some (.node {⟨{6, 7}, 8⟩} (.leaf 8) (.node {⟨{3, 4}, 5⟩}
    (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6)))
    (.node {⟨{2, 3}, 4⟩} (.leaf 4) (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2))))))
theorem exampleMultipleTreeLeft_def :
    exampleMultipleTreeLeft = some (.node {⟨{6, 7}, 8⟩} (.leaf 8) (.node {⟨{3, 4}, 5⟩}
      (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6)))
      (.node {⟨{2, 3}, 4⟩} (.leaf 4)
        (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2)))))) := rfl
/-- Second $\Sigma$-tree for `exampleMultipleTreeBase` (splitting off component `{1, 2, 3, 4}`). -/
def exampleMultipleTreeRight : SigmaTree ℕ :=
  some (.node {⟨{3, 4}, 5⟩}
    (.node {⟨{6, 7}, 8⟩} (.leaf 8) (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6))))
    (.node {⟨{2, 3}, 4⟩} (.leaf 4) (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2)))))
theorem exampleMultipleTreeRight_def :
    exampleMultipleTreeRight = some (.node {⟨{3, 4}, 5⟩}
      (.node {⟨{6, 7}, 8⟩} (.leaf 8) (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6))))
      (.node {⟨{2, 3}, 4⟩} (.leaf 4)
        (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2))))) := rfl
/-- Third $\Sigma$-tree for `exampleMultipleTreeBase` (splitting off component `{5, 6, 7}`). -/
def exampleMultipleTreeThird : SigmaTree ℕ :=
  some (.node {⟨{3, 4}, 5⟩, ⟨{6, 7}, 8⟩}
    (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6)))
    (.node ∅ (.leaf 8) (.node {⟨{2, 3}, 4⟩} (.leaf 4)
      (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2))))))
theorem exampleMultipleTreeThird_def :
    exampleMultipleTreeThird = some (.node {⟨{3, 4}, 5⟩, ⟨{6, 7}, 8⟩}
      (.node {⟨{5, 6}, 7⟩} (.leaf 7) (.node ∅ (.leaf 5) (.leaf 6)))
      (.node ∅ (.leaf 8) (.node {⟨{2, 3}, 4⟩} (.leaf 4)
        (.node {⟨{1, 2}, 3⟩} (.leaf 3) (.node ∅ (.leaf 1) (.leaf 2)))))) := rfl
theorem isSigmaTree_exampleMultipleTreeLeft :
    exampleMultipleTreeBase.IsSigmaTree exampleMultipleTreeLeft := by decide
theorem isSigmaTree_exampleMultipleTreeRight :
    exampleMultipleTreeBase.IsSigmaTree exampleMultipleTreeRight := by decide
theorem isSigmaTree_exampleMultipleTreeThird :
    exampleMultipleTreeBase.IsSigmaTree exampleMultipleTreeThird := by decide
theorem exampleMultipleTree_pairwise_ne :
    exampleMultipleTreeLeft ≠ exampleMultipleTreeRight ∧
      exampleMultipleTreeLeft ≠ exampleMultipleTreeThird ∧
      exampleMultipleTreeRight ≠ exampleMultipleTreeThird := by decide
theorem isHDecomposable_exampleMultipleTreeBase : exampleMultipleTreeBase.IsHDecomposable :=
  ⟨exampleMultipleTreeLeft, isSigmaTree_exampleMultipleTreeLeft⟩
end ExamplesSection2_2
end ImplicationalBase
end Papers.arxiv_2202_05536
