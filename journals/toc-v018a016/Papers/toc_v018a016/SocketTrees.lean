module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.Realization

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tree Orientation, `BinTree` ↔ `SocketTree` Correspondence, and Partition Trees

This module proves the general tree and socket-tree lemmas underlying branchwidth and
socket-width in Per Austrin, Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of
Multilinear Maps* (Theory of Computing, 2022, doi:10.4086/toc.2022.v018a016):

* **Unique-crossing-edge characterization** (`treeSide_eq_of_unique_crossing_edge`).
* **Tree orientation sink lemma** (`exists_sink_of_tree_orientation`).
* **Optional partition trees** (`treeJoinOpt_spec`, `treeOfSet`, `treeOfSet_spec`).
* **`BinTree` → `SocketTree` realization** (`BinTree.exists_socketTree_of_treePartition`), giving
  nonemptiness of `SocketTree α (Fin n)` (`exists_socketTree_of_finite_nonempty`).
* **`SocketTree` → `BinTree` realization** (`exists_treePartition_of_socketTree`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open Cslib.Circuits.Frontier.Carving

/-! ### Tree utilities: unique-crossing-edge characterization and orientation sink lemma -/

/-- If `S` contains `u`, avoids `v`, and `(u, v)` is the unique edge of a tree `T` crossing from
`S` to `Sᶜ`, then `S = hT.treeSide u v`. -/
theorem treeSide_eq_of_unique_crossing_edge {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {u v : ι} (huv : T.Adj u v) {S : Set ι} (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ p q, T.Adj p q → p ∈ S → q ∉ S → p = u ∧ q = v) :
    hT.treeSide u v = S := by
  classical
  have hstay : ∀ {a b : ι} (p : T.Walk a b),
      (∀ x y, (x, y) ∈ p.darts.map (fun d => (d.fst, d.snd)) →
        ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) → (a ∈ S ↔ b ∈ S) := by
    intro a b p
    induction p with
    | nil => intro _; exact Iff.rfl
    | @cons x y z hxy rest ih =>
      intro hno
      have hhead : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) :=
        hno x y (by simp)
      have htail : y ∈ S ↔ z ∈ S :=
        ih fun a' b' hm => hno a' b' (List.mem_cons_of_mem _ hm)
      have hstep : x ∈ S ↔ y ∈ S := by
        constructor
        · intro hx
          by_contra hy
          exact hhead (Or.inl (hcross x y hxy hx hy))
        · intro hy
          by_contra hx
          have h := hcross y x hxy.symm hy hx
          exact hhead (Or.inr ⟨h.2, h.1⟩)
      exact hstep.trans htail
  ext w
  constructor
  · intro hw
    let hpath := hT.pathTo w u
    have hno : ∀ x y, (x, y) ∈ hpath.darts.map (fun d => (d.fst, d.snd)) →
        ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
      intro x y hmem hbad
      have hsub : ∀ z ∈ hpath.support, z ∈ hT.treeSide u v := by
        intro z hz
        by_contra hzn
        have hv_mem : v ∈ hpath.support := by
          let htake_z := hpath.takeUntil z hz
          have hcross_take : ∀ {a b : ι} (q : T.Walk a b),
              a ∈ hT.treeSide u v → b ∉ hT.treeSide u v → v ∈ q.support := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact absurd ha hb
            | @cons p' q' r' hpq' rest' ihq =>
              intro hp' hr'
              by_cases hq' : q' ∈ hT.treeSide u v
              · exact List.mem_cons_of_mem _ (ihq hq' hr')
              · have heq := hT.eq_of_mem_treeSide_of_adj_notMem huv hp' hq' hpq'
                exact List.mem_cons_of_mem _ (heq.2 ▸ SimpleGraph.Walk.start_mem_support rest')
          exact hpath.support_takeUntil_subset_support hz
            (hcross_take htake_z (hT.self_mem_treeSide_of_adj huv) hzn)
        let htake := hpath.takeUntil v hv_mem
        let hdrop := hpath.dropUntil v hv_mem
        have hlen_eq := congrArg SimpleGraph.Walk.length (hpath.take_spec hv_mem)
        rw [SimpleGraph.Walk.length_append] at hlen_eq
        have hdrop_eq : hdrop = hT.pathTo w v :=
          hT.eq_pathTo w ((hT.isPath_pathTo w u).dropUntil hv_mem)
        have htake_pos : 0 < htake.length := by
          cases htake with
          | nil => exact absurd rfl huv.ne
          | cons _ _ => exact Nat.succ_pos _
        change htake.length + hdrop.length = (hT.pathTo w u).length at hlen_eq
        rw [hdrop_eq] at hlen_eq
        change (hT.pathTo w u).length < (hT.pathTo w v).length at hw
        omega
      rcases List.mem_map.mp hmem with ⟨d, hd, hdeq⟩
      have hx_mem : x ∈ hpath.support := by
        have h1 : d.fst = x := congrArg Prod.fst hdeq
        rw [← h1]
        exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts hpath hd
      have hy_mem : y ∈ hpath.support := by
        have h2 : d.snd = y := congrArg Prod.snd hdeq
        rw [← h2]
        exact SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts hpath hd
      have hv_not : v ∉ hT.treeSide u v := by
        rw [← Set.mem_compl_iff, ← hT.treeSide_compl_of_adj huv]
        exact hT.self_mem_treeSide_of_adj huv.symm
      rcases hbad with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hv_not (hsub y hy_mem)
      · exact hv_not (hsub x hx_mem)
    exact (hstay hpath hno).mp hu
  · intro hw
    by_contra hwn
    have hwv : w ∈ hT.treeSide v u := by
      rw [hT.treeSide_compl_of_adj huv]
      exact hwn
    let hpath := hT.pathTo w v
    have hno : ∀ x y, (x, y) ∈ hpath.darts.map (fun d => (d.fst, d.snd)) →
        ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
      intro x y hmem hbad
      have hsub : ∀ z ∈ hpath.support, z ∈ hT.treeSide v u := by
        intro z hz
        by_contra hzn
        have hu_mem : u ∈ hpath.support := by
          let htake_z := hpath.takeUntil z hz
          have hcross_take : ∀ {a b : ι} (q : T.Walk a b),
              a ∈ hT.treeSide v u → b ∉ hT.treeSide v u → u ∈ q.support := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact absurd ha hb
            | @cons p' q' r' hpq' rest' ihq =>
              intro hp' hr'
              by_cases hq' : q' ∈ hT.treeSide v u
              · exact List.mem_cons_of_mem _ (ihq hq' hr')
              · have heq := hT.eq_of_mem_treeSide_of_adj_notMem huv.symm hp' hq' hpq'
                exact List.mem_cons_of_mem _ (heq.2 ▸ SimpleGraph.Walk.start_mem_support rest')
          exact hpath.support_takeUntil_subset_support hz
            (hcross_take htake_z (hT.self_mem_treeSide_of_adj huv.symm) hzn)
        let htake := hpath.takeUntil u hu_mem
        let hdrop := hpath.dropUntil u hu_mem
        have hlen_eq := congrArg SimpleGraph.Walk.length (hpath.take_spec hu_mem)
        rw [SimpleGraph.Walk.length_append] at hlen_eq
        have hdrop_eq : hdrop = hT.pathTo w u :=
          hT.eq_pathTo w ((hT.isPath_pathTo w v).dropUntil hu_mem)
        have htake_pos : 0 < htake.length := by
          cases htake with
          | nil => exact absurd rfl huv.ne'
          | cons _ _ => exact Nat.succ_pos _
        change htake.length + hdrop.length = (hT.pathTo w v).length at hlen_eq
        rw [hdrop_eq] at hlen_eq
        change (hT.pathTo w v).length < (hT.pathTo w u).length at hwv
        omega
      rcases List.mem_map.mp hmem with ⟨d, hd, hdeq⟩
      have hx_mem : x ∈ hpath.support := by
        have h1 : d.fst = x := congrArg Prod.fst hdeq
        rw [← h1]
        exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts hpath hd
      have hy_mem : y ∈ hpath.support := by
        have h2 : d.snd = y := congrArg Prod.snd hdeq
        rw [← h2]
        exact SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts hpath hd
      have hu_not : u ∉ hT.treeSide v u := by
        rw [← Set.mem_compl_iff, ← hT.treeSide_compl_of_adj huv.symm]
        exact hT.self_mem_treeSide_of_adj huv
      rcases hbad with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu_not (hsub x hx_mem)
      · exact hu_not (hsub y hy_mem)
    exact hv ((hstay hpath hno).mpr hw)

/-- **Tree orientation sink lemma**: Every orientation of the edges of a finite nonempty tree has a
sink (a vertex towards which every incident edge is directed). -/
theorem exists_sink_of_tree_orientation {ι : Type*} [Finite ι]
    {T : SimpleGraph ι} (hT : T.IsTree) (dir : ι → ι → Prop)
    (hanti : ∀ u v, T.Adj u v → (dir u v ↔ ¬ dir v u)) :
    ∃ x : ι, ∀ y : ι, T.Adj x y → dir y x := by
  classical
  have := Fintype.ofFinite ι
  by_contra hno
  push Not at hno
  let outDeg : ι → ℕ := fun x => (Finset.univ.filter fun y => T.Adj x y ∧ dir x y).card
  have hout_pos : ∀ x : ι, 1 ≤ outDeg x := by
    intro x
    rcases hno x with ⟨y, hxy, hnyx⟩
    have hdir : dir x y := (hanti x y hxy).mpr hnyx
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy, hdir⟩⟩
  have hsum_ge : Fintype.card ι ≤ ∑ x : ι, outDeg x := by
    calc Fintype.card ι = ∑ _x : ι, 1 := by simp
      _ ≤ ∑ x : ι, outDeg x := Finset.sum_le_sum fun x _ => hout_pos x
  let directedEdges : Finset (ι × ι) := Finset.univ.filter fun p => T.Adj p.1 p.2 ∧ dir p.1 p.2
  have hsum_eq : ∑ x : ι, outDeg x = directedEdges.card := by
    simp only [outDeg, directedEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  have hbij : directedEdges.card = T.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact SimpleGraph.mem_edgeFinset.mpr hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        rw [h1, h2] at hp₁
        exact ((hanti p₂.2 p₂.1 hp₁.1).mp hp₁.2) hp₂.2
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        by_cases h : dir u v
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h⟩, rfl⟩
        · have hvu : dir v u := by
            by_contra h'
            exact h ((hanti u v huv).mpr h')
          exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hvu⟩, Sym2.eq_swap⟩
  have htree_card : T.edgeFinset.card + 1 = Fintype.card ι := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    simpa [SimpleGraph.edgeFinset] using hcard
  omega

/-! ### Locally exposed `treeJoinOpt` and `treeOfSet` specifications -/

/-- Specification of `treeJoinOpt` for `IsTreePartition`. -/
theorem treeJoinOpt_spec {α : Type*} {o₁ o₂ : Option (BinTree α)} {X₁ X₂ : Set α}
    (hd : Disjoint X₁ X₂)
    (h₁ : match o₁ with | none => X₁ = ∅ | some t₁ => IsTreePartition t₁ X₁)
    (h₂ : match o₂ with | none => X₂ = ∅ | some t₂ => IsTreePartition t₂ X₂) :
    match treeJoinOpt o₁ o₂ with
    | none => X₁ ∪ X₂ = ∅
    | some t => IsTreePartition t (X₁ ∪ X₂) ∧ ∀ S, t.IsSubtreeSet S →
        S = X₁ ∪ X₂ ∨ (∃ t₁, o₁ = some t₁ ∧ t₁.IsSubtreeSet S) ∨
          (∃ t₂, o₂ = some t₂ ∧ t₂.IsSubtreeSet S) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [h₁, h₂]
    | some t₂ =>
      simp only [treeJoinOpt_none_left, h₁, Set.empty_union]
      exact ⟨h₂, fun S hS => Or.inr (Or.inr ⟨t₂, rfl, hS⟩)⟩
  | some t₁ =>
    cases o₂ with
    | none =>
      simp only [treeJoinOpt_some_none, h₂, Set.union_empty]
      exact ⟨h₁, fun S hS => Or.inr (Or.inl ⟨t₁, rfl, hS⟩)⟩
    | some t₂ =>
      simp only [treeJoinOpt_some_some]
      refine ⟨isTreePartition_node h₁ h₂ hd, fun S hS => ?_⟩
      cases hS with
      | here _ =>
        left
        rw [BinTree.leafSet_node, h₁.2, h₂.2]
      | left hs => exact Or.inr (Or.inl ⟨t₁, rfl, hs⟩)
      | right hs => exact Or.inr (Or.inr ⟨t₂, rfl, hs⟩)

/-- Build a caterpillar `BinTree` from a nonempty list. -/
private def treeOfNonemptyList {α : Type*} : (l : List α) → l ≠ [] → BinTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ => .node (.leaf a) (treeOfNonemptyList (b :: rest) (List.cons_ne_nil b rest))

private theorem isTreePartition_treeOfNonemptyList {α : Type*} (l : List α) (hne : l ≠ [])
    (hnodup : l.Nodup) :
    IsTreePartition (treeOfNonemptyList l hne) {x | x ∈ l} := by
  induction l with
  | nil => contradiction
  | cons a tail ih =>
    cases tail with
    | nil =>
      simpa [treeOfNonemptyList] using isTreePartition_leaf a
    | cons b rest =>
      simp only [treeOfNonemptyList]
      have hnd := List.nodup_cons.mp hnodup
      have hsub := ih (List.cons_ne_nil b rest) hnd.2
      have hdisj : Disjoint ({a} : Set α) {x | x ∈ b :: rest} := by
        rw [Set.disjoint_singleton_left]
        exact hnd.1
      have heq : ({a} : Set α) ∪ {x | x ∈ b :: rest} = {x | x ∈ a :: b :: rest} := by
        ext x; simp
      rw [← heq]
      exact isTreePartition_node (isTreePartition_leaf a) hsub hdisj

/-- Build an optional caterpillar `BinTree` on any finite set `X : Set α`. -/
noncomputable def treeOfSet {α : Type*} (X : Set α) (hX : X.Finite) : Option (BinTree α) :=
  let l := hX.toFinset.toList
  if h : l = [] then none else some (treeOfNonemptyList l h)

/-- Specification of `treeOfSet` for `IsTreePartition`. -/
theorem treeOfSet_spec {α : Type*} (X : Set α) (hX : X.Finite) :
    match treeOfSet X hX with
    | none => X = ∅
    | some t => IsTreePartition t X := by
  dsimp only [treeOfSet]
  split_ifs with h
  · ext x
    have hx : x ∉ hX.toFinset.toList := by rw [h]; simp
    simpa using hx
  · have hp := isTreePartition_treeOfNonemptyList hX.toFinset.toList h (Finset.nodup_toList _)
    have hset : {x | x ∈ hX.toFinset.toList} = X := by
      ext x; simp
    rwa [hset] at hp

/-! ### Direct `BinTree` → `SocketTree` realization (zero degree-2 nodes) -/

/-- Node type of a rooted binary tree `s : BinTree α`. -/
private abbrev BNode {α : Type*} : BinTree α → Type
  | .leaf _ => Unit
  | .node l r => Unit ⊕ BNode l ⊕ BNode r

private instance instFintypeBNode {α : Type*} : (s : BinTree α) → Fintype (BNode s)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r =>
    let _ := instFintypeBNode l
    let _ := instFintypeBNode r
    inferInstanceAs (Fintype (Unit ⊕ BNode l ⊕ BNode r))

private instance instDecEqBNode {α : Type*} : (s : BinTree α) → DecidableEq (BNode s)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
    let _ := instDecEqBNode l
    let _ := instDecEqBNode r
    inferInstanceAs (DecidableEq (Unit ⊕ BNode l ⊕ BNode r))

private instance instNonemptyBNode {α : Type*} : (s : BinTree α) → Nonempty (BNode s)
  | .leaf _ => ⟨()⟩
  | .node _ _ => ⟨.inl ()⟩

private def bRoot {α : Type*} : (s : BinTree α) → BNode s
  | .leaf _ => ()
  | .node _ _ => .inl ()

private def bIsLeaf {α : Type*} : (s : BinTree α) → BNode s → Prop
  | .leaf _, () => True
  | .node _ _, .inl () => False
  | .node l _, .inr (.inl x) => bIsLeaf l x
  | .node _ r, .inr (.inr y) => bIsLeaf r y

private def bAdj {α : Type*} : (s : BinTree α) → BNode s → BNode s → Prop
  | .leaf _, _, _ => False
  | .node l _, .inl (), .inr (.inl x) => x = bRoot l
  | .node l _, .inr (.inl x), .inl () => x = bRoot l
  | .node _ r, .inl (), .inr (.inr y) => y = bRoot r
  | .node _ r, .inr (.inr y), .inl () => y = bRoot r
  | .node l _, .inr (.inl x₁), .inr (.inl x₂) => bAdj l x₁ x₂
  | .node _ r, .inr (.inr y₁), .inr (.inr y₂) => bAdj r y₁ y₂
  | .node _ _, _, _ => False

private theorem bAdj_symm {α : Type*} (s : BinTree α) : Std.Symm (bAdj s) := by
  refine ⟨fun u v h => ?_⟩
  induction s with
  | leaf _ => exact h
  | node l r ihl ihr =>
    rcases u with ⟨⟩ | x₁ | y₁ <;> rcases v with ⟨⟩ | x₂ | y₂ <;> simp only [bAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ihl _ _ h
    · exact h
    · exact ihr _ _ h

private theorem bAdj_loopless {α : Type*} (s : BinTree α) : Std.Irrefl (bAdj s) := by
  refine ⟨fun x => ?_⟩
  induction s with
  | leaf _ => simp [bAdj]
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · simp [bAdj]
    · exact ihl x
    · exact ihr y

private def bGraph {α : Type*} (s : BinTree α) : SimpleGraph (BNode s) where
  Adj := bAdj s
  symm := bAdj_symm s
  loopless := bAdj_loopless s

private theorem bGraph_reachable_root {α : Type*} (s : BinTree α) (x : BNode s) :
    (bGraph s).Reachable x (bRoot s) := by
  induction s with
  | leaf _ =>
    rcases x with ⟨⟩
    exact SimpleGraph.Reachable.refl _
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · exact SimpleGraph.Reachable.refl _
    · let f : bGraph l →g bGraph (.node l r) :=
        ⟨fun a => .inr (.inl a), fun h => h⟩
      have h1 : (bGraph (.node l r)).Reachable (.inr (.inl x)) (.inr (.inl (bRoot l))) :=
        (ihl x).map f
      have h2 : (bGraph (.node l r)).Adj (.inr (.inl (bRoot l))) (bRoot (.node l r)) := rfl
      exact h1.trans h2.reachable
    · let f : bGraph r →g bGraph (.node l r) :=
        ⟨fun a => .inr (.inr a), fun h => h⟩
      have h1 : (bGraph (.node l r)).Reachable (.inr (.inr y)) (.inr (.inr (bRoot r))) :=
        (ihr y).map f
      have h2 : (bGraph (.node l r)).Adj (.inr (.inr (bRoot r))) (bRoot (.node l r)) := rfl
      exact h1.trans h2.reachable

private theorem bGraph_connected {α : Type*} (s : BinTree α) : (bGraph s).Connected :=
  SimpleGraph.Connected.mk fun u v =>
    (bGraph_reachable_root s u).trans (bGraph_reachable_root s v).symm

private theorem bGraph_edgeFinset_card {α : Type*} (s : BinTree α) :
    by classical exact (bGraph s).edgeFinset.card + 1 = Fintype.card (BNode s) := by
  classical
  induction s with
  | leaf a =>
    have hemp : (bGraph (BinTree.leaf a)).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with ⟨⟩; rcases v with ⟨⟩
        rw [SimpleGraph.mem_edgeFinset]
        simp [bGraph, bAdj]
    rw [hemp, Finset.card_empty]
    change 0 + 1 = Fintype.card Unit
    simp [Fintype.card_unique]
  | node l r ihl ihr =>
    let eL : Sym2 (BNode (.node l r)) := s(.inl (), .inr (.inl (bRoot l)))
    let eR : Sym2 (BNode (.node l r)) := s(.inl (), .inr (.inr (bRoot r)))
    let embL : Sym2 (BNode l) ↪ Sym2 (BNode (.node l r)) :=
      ⟨Sym2.map (Sum.inr ∘ Sum.inl), Sym2.map.injective (Sum.inr_injective.comp Sum.inl_injective)⟩
    let embR : Sym2 (BNode r) ↪ Sym2 (BNode (.node l r)) :=
      ⟨Sym2.map (Sum.inr ∘ Sum.inr), Sym2.map.injective (Sum.inr_injective.comp Sum.inr_injective)⟩
    have hdecomp : (bGraph (.node l r)).edgeFinset =
        insert eL (insert eR
          ((bGraph l).edgeFinset.map embL ∪ (bGraph r).edgeFinset.map embR)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
          Finset.mem_map, Finset.mem_map]
        constructor
        · intro huv
          rcases u with ⟨⟩ | x₁ | y₁ <;> rcases v with ⟨⟩ | x₂ | y₂ <;>
            change bAdj (.node l r) _ _ at huv
          · exact huv.elim
          · exact Or.inl (by rw [show x₂ = bRoot l from huv])
          · exact Or.inr (Or.inl (by rw [show y₂ = bRoot r from huv]))
          · exact Or.inl (by rw [show x₁ = bRoot l from huv, Sym2.eq_swap])
          · exact Or.inr (Or.inr (Or.inl ⟨s(x₁, x₂),
              SimpleGraph.mem_edgeFinset.mpr (show (bGraph l).Adj x₁ x₂ from huv), rfl⟩))
          · exact huv.elim
          · exact Or.inr (Or.inl (by rw [show y₁ = bRoot r from huv, Sym2.eq_swap]))
          · exact huv.elim
          · exact Or.inr (Or.inr (Or.inr ⟨s(y₁, y₂),
              SimpleGraph.mem_edgeFinset.mpr (show (bGraph r).Adj y₁ y₂ from huv), rfl⟩))
        · rintro (h | h | ⟨s', hs', h⟩ | ⟨s', hs', h⟩)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · induction s' using Sym2.ind with
            | _ a b =>
              change s(Sum.inr (Sum.inl a), Sum.inr (Sum.inl b)) = s(u, v) at h
              rw [Sym2.eq_iff] at h
              have hab : bAdj l a b := SimpleGraph.mem_edgeFinset.mp hs'
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hab
              · exact (bAdj_symm l).symm _ _ hab
          · induction s' using Sym2.ind with
            | _ a b =>
              change s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) = s(u, v) at h
              rw [Sym2.eq_iff] at h
              have hab : bAdj r a b := SimpleGraph.mem_edgeFinset.mp hs'
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hab
              · exact (bAdj_symm r).symm _ _ hab
    have hneLR : eL ≠ eR := by
      simp [eL, eR]
    have hnotL : eL ∉ (bGraph l).edgeFinset.map embL ∪ (bGraph r).edgeFinset.map embR := by
      simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun s' _ hs' => ?_, fun s' _ hs' => ?_⟩ <;>
        · induction s' using Sym2.ind with
          | _ a b => simp [embL, embR, eL] at hs'
    have hnotR : eR ∉ (bGraph l).edgeFinset.map embL ∪ (bGraph r).edgeFinset.map embR := by
      simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun s' _ hs' => ?_, fun s' _ hs' => ?_⟩ <;>
        · induction s' using Sym2.ind with
          | _ a b => simp [embL, embR, eR] at hs'
    have hdisj : Disjoint ((bGraph l).edgeFinset.map embL) ((bGraph r).edgeFinset.map embR) := by
      rw [Finset.disjoint_left]
      intro e heL heR
      rcases Finset.mem_map.mp heL with ⟨s₁, _, rfl⟩
      rcases Finset.mem_map.mp heR with ⟨s₂, _, heq⟩
      induction s₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with
        | _ a₂ b₂ => simp [embL, embR] at heq
    rw [hdecomp, Finset.card_insert_of_notMem (by simp [hneLR, hnotL]),
      Finset.card_insert_of_notMem hnotR, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map]
    have hcardV : Fintype.card (BNode (.node l r)) =
        1 + Fintype.card (BNode l) + Fintype.card (BNode r) := by
      change Fintype.card (Unit ⊕ BNode l ⊕ BNode r) = _
      simp [Fintype.card_sum, add_assoc]
    omega

private theorem bGraph_deg {α : Type*} (s : BinTree α) (x : BNode s) :
    ((bGraph s).neighborSet x).ncard =
      by classical exact
        if x = bRoot s then (if bIsLeaf s x then 0 else 2)
        else (if bIsLeaf s x then 1 else 3) := by
  classical
  induction s with
  | leaf a =>
    rcases x with ⟨⟩
    have hemp : (bGraph (BinTree.leaf a)).neighborSet () = ∅ := by
      ext y; simp [bGraph, bAdj]
    rw [hemp, Set.ncard_empty]
    simp [bRoot, bIsLeaf]
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · have hset : (bGraph (.node l r)).neighborSet (.inl ()) =
          {Sum.inr (Sum.inl (bRoot l)), Sum.inr (Sum.inr (bRoot r))} := by
        ext z
        rcases z with ⟨⟩ | a | b <;>
          simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
      rw [hset, Set.ncard_pair (by simp)]
      simp [bRoot, bIsLeaf]
    · by_cases hxr : x = bRoot l
      · have hset : (bGraph (.node l r)).neighborSet (.inr (.inl x)) =
            insert (.inl ()) ((Sum.inr ∘ Sum.inl) '' (bGraph l).neighborSet x) := by
          ext z
          rcases z with ⟨⟩ | a | b
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj, hxr]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
        rw [hset, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective), ihl x]
        simp only [hxr, ↓reduceIte, bRoot, reduceCtorEq, bIsLeaf]
        split_ifs <;> omega
      · have hset : (bGraph (.node l r)).neighborSet (.inr (.inl x)) =
            (Sum.inr ∘ Sum.inl) '' (bGraph l).neighborSet x := by
          ext z
          rcases z with ⟨⟩ | a | b
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj, hxr]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
        rw [hset, Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective), ihl x]
        simp only [hxr, ↓reduceIte]
        simp only [bRoot, reduceCtorEq, ↓reduceIte, bIsLeaf]
        split_ifs <;> simp_all
    · by_cases hyr : y = bRoot r
      · have hset : (bGraph (.node l r)).neighborSet (.inr (.inr y)) =
            insert (.inl ()) ((Sum.inr ∘ Sum.inr) '' (bGraph r).neighborSet y) := by
          ext z
          rcases z with ⟨⟩ | a | b
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj, hyr]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
        rw [hset, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective), ihr y]
        simp only [hyr, ↓reduceIte, bRoot, reduceCtorEq, bIsLeaf]
        split_ifs <;> omega
      · have hset : (bGraph (.node l r)).neighborSet (.inr (.inr y)) =
            (Sum.inr ∘ Sum.inr) '' (bGraph r).neighborSet y := by
          ext z
          rcases z with ⟨⟩ | a | b
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj, hyr]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
          · simp [SimpleGraph.mem_neighborSet, bGraph, bAdj]
        rw [hset, Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective), ihr y]
        simp only [hyr, ↓reduceIte]
        simp only [bRoot, reduceCtorEq, ↓reduceIte, bIsLeaf]
        split_ifs <;> simp_all

private def bLeafLabel {α : Type*} : (s : BinTree α) → {x : BNode s // bIsLeaf s x} → α
  | .leaf a, ⟨(), _⟩ => a
  | .node _ _, ⟨.inl (), h⟩ => h.elim
  | .node l _, ⟨.inr (.inl x), hx⟩ => bLeafLabel l ⟨x, hx⟩
  | .node _ r, ⟨.inr (.inr y), hy⟩ => bLeafLabel r ⟨y, hy⟩

private theorem bLeafLabel_range {α : Type*} (s : BinTree α) :
    Set.range (bLeafLabel s) = s.leafSet := by
  induction s with
  | leaf a =>
    ext x
    simp only [Set.mem_range, BinTree.leafSet_leaf, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨(), _⟩, h⟩ => h.symm, fun h => ⟨⟨(), trivial⟩, h.symm⟩⟩
  | node l r ihl ihr =>
    ext a
    simp only [Set.mem_range, BinTree.leafSet_node, Set.mem_union, ← ihl, ← ihr]
    constructor
    · rintro ⟨⟨⟨⟩ | x | y, h⟩, rfl⟩
      · exact h.elim
      · exact Or.inl ⟨⟨x, h⟩, rfl⟩
      · exact Or.inr ⟨⟨y, h⟩, rfl⟩
    · rintro (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
      · exact ⟨⟨.inr (.inl x), hx⟩, rfl⟩
      · exact ⟨⟨.inr (.inr y), hy⟩, rfl⟩

private theorem bLeafLabel_injective {α : Type*} (s : BinTree α) (hnd : (treeLeaves s).Nodup) :
    Function.Injective (bLeafLabel s) := by
  induction s with
  | leaf a =>
    rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ _
    rfl
  | node l r ihl ihr =>
    rw [treeLeaves_node, List.nodup_append] at hnd
    rintro ⟨⟨⟩ | x₁ | y₁, h₁⟩ ⟨⟨⟩ | x₂ | y₂, h₂⟩ heq
    · exact h₁.elim
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · have := ihl hnd.1 heq
      exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inl) (congrArg Subtype.val this))
    · exfalso
      have h1m : bLeafLabel l ⟨x₁, h₁⟩ ∈ treeLeaves l :=
        (mem_treeLeaves_iff_mem_leafSet l _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
      have h2m : bLeafLabel r ⟨y₂, h₂⟩ ∈ treeLeaves r :=
        (mem_treeLeaves_iff_mem_leafSet r _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
      exact hnd.2.2 _ h1m _ h2m heq
    · exact h₂.elim
    · exfalso
      have h1m : bLeafLabel r ⟨y₁, h₁⟩ ∈ treeLeaves r :=
        (mem_treeLeaves_iff_mem_leafSet r _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
      have h2m : bLeafLabel l ⟨x₂, h₂⟩ ∈ treeLeaves l :=
        (mem_treeLeaves_iff_mem_leafSet l _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
      exact hnd.2.2 _ h2m _ h1m heq.symm
    · have := ihr hnd.2.1 heq
      exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inr) (congrArg Subtype.val this))

private def bSubNodes {α : Type*} : (s : BinTree α) → BNode s → Set (BNode s)
  | .leaf _, () => Set.univ
  | .node _ _, .inl () => Set.univ
  | .node l _, .inr (.inl x) => (Sum.inr ∘ Sum.inl) '' bSubNodes l x
  | .node _ r, .inr (.inr y) => (Sum.inr ∘ Sum.inr) '' bSubNodes r y

private def bSubTree {α : Type*} : (s : BinTree α) → BNode s → BinTree α
  | .leaf a, () => .leaf a
  | .node l r, .inl () => .node l r
  | .node l _, .inr (.inl x) => bSubTree l x
  | .node _ r, .inr (.inr y) => bSubTree r y

private theorem bSelf_mem_bSubNodes {α : Type*} (s : BinTree α) (w : BNode s) :
    w ∈ bSubNodes s w := by
  induction s with
  | leaf _ => rcases w with ⟨⟩; trivial
  | node l r ihl ihr =>
    rcases w with ⟨⟩ | x | y
    · trivial
    · exact ⟨x, ihl x, rfl⟩
    · exact ⟨y, ihr y, rfl⟩

private theorem bRoot_notMem_bSubNodes {α : Type*} (s : BinTree α) {w : BNode s}
    (hw : w ≠ bRoot s) : bRoot s ∉ bSubNodes s w := by
  cases s with
  | leaf _ => rcases w with ⟨⟩; exact absurd rfl hw
  | node l r =>
    rcases w with ⟨⟩ | x | y
    · exact absurd rfl hw
    · simp [bRoot, bSubNodes]
    · simp [bRoot, bSubNodes]

private theorem bSubTree_isSubtreeSet {α : Type*} (s : BinTree α) (w : BNode s) :
    s.IsSubtreeSet (bSubTree s w).leafSet := by
  induction s with
  | leaf a => rcases w with ⟨⟩; exact BinTree.IsSubtreeSet.here _
  | node l r ihl ihr =>
    rcases w with ⟨⟩ | x | y
    · exact BinTree.IsSubtreeSet.here _
    · exact BinTree.IsSubtreeSet.left (ihl x)
    · exact BinTree.IsSubtreeSet.right (ihr y)

private theorem bLeafLabel_bSubNodes {α : Type*} (s : BinTree α) (w : BNode s) :
    {a : α | ∃ x : {x : BNode s // bIsLeaf s x}, bLeafLabel s x = a ∧ x.1 ∈ bSubNodes s w} =
      (bSubTree s w).leafSet := by
  induction s with
  | leaf a =>
    rcases w with ⟨⟩
    ext b
    simp only [Set.mem_ofPred_eq, bSubNodes, Set.mem_univ, and_true, bSubTree, BinTree.leafSet_leaf,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨(), _⟩, h⟩ => h.symm, fun h => ⟨⟨(), trivial⟩, h.symm⟩⟩
  | node l r ihl ihr =>
    rcases w with ⟨⟩ | x | y
    · simp only [bSubNodes, Set.mem_univ, and_true, bSubTree]
      exact bLeafLabel_range (.node l r)
    · dsimp only [bSubTree]
      rw [← ihl x]
      ext a
      simp only [Set.mem_ofPred_eq, bSubNodes, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨⟨⟨⟩ | u | v, hu⟩, rfl, w', hw', heq⟩
        · exact hu.elim
        · cases Sum.inl.inj (Sum.inr.inj heq)
          exact ⟨⟨u, hu⟩, rfl, hw'⟩
        · cases Sum.inr.inj heq
      · rintro ⟨⟨u, hu⟩, rfl, hw'⟩
        exact ⟨⟨.inr (.inl u), hu⟩, rfl, u, hw', rfl⟩
    · dsimp only [bSubTree]
      rw [← ihr y]
      ext a
      simp only [Set.mem_ofPred_eq, bSubNodes, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨⟨⟨⟩ | u | v, hu⟩, rfl, w', hw', heq⟩
        · exact hu.elim
        · cases Sum.inr.inj heq
        · cases Sum.inr.inj (Sum.inr.inj heq)
          exact ⟨⟨v, hu⟩, rfl, hw'⟩
      · rintro ⟨⟨v, hv⟩, rfl, hw'⟩
        exact ⟨⟨.inr (.inr v), hv⟩, rfl, v, hw', rfl⟩

private theorem bAdj_crossing {α : Type*} (s : BinTree α) {u v : BNode s} (huv : bAdj s u v) :
    (u ≠ bRoot s ∧ v ∉ bSubNodes s u ∧
      ∀ p q, bAdj s p q → p ∈ bSubNodes s u → q ∉ bSubNodes s u → p = u ∧ q = v) ∨
    (v ≠ bRoot s ∧ u ∉ bSubNodes s v ∧
      ∀ p q, bAdj s p q → p ∈ bSubNodes s v → q ∉ bSubNodes s v → p = v ∧ q = u) := by
  induction s with
  | leaf _ => exact huv.elim
  | node l r ihl ihr =>
    rcases u with ⟨⟩ | x₁ | y₁ <;> rcases v with ⟨⟩ | x₂ | y₂
    · exact huv.elim
    · right
      dsimp only [bAdj] at huv
      subst huv
      refine ⟨by simp [bRoot], by simp [bSubNodes], fun p q hpq hp hq => ?_⟩
      rcases p with ⟨⟩ | px | py
      · simp [bSubNodes] at hp
      · rcases q with ⟨⟩ | qx | qy
        · dsimp only [bAdj] at hpq
          exact ⟨by rw [hpq], rfl⟩
        · exfalso
          apply hq
          have hsub : bSubNodes l (bRoot l) = Set.univ := by
            cases l <;> rfl
          exact ⟨qx, by rw [hsub]; trivial, rfl⟩
        · exact hpq.elim
      · simp [bSubNodes] at hp
    · right
      dsimp only [bAdj] at huv
      subst huv
      refine ⟨by simp [bRoot], by simp [bSubNodes], fun p q hpq hp hq => ?_⟩
      rcases p with ⟨⟩ | px | py
      · simp [bSubNodes] at hp
      · simp [bSubNodes] at hp
      · rcases q with ⟨⟩ | qx | qy
        · dsimp only [bAdj] at hpq
          exact ⟨by rw [hpq], rfl⟩
        · exact hpq.elim
        · exfalso
          apply hq
          have hsub : bSubNodes r (bRoot r) = Set.univ := by
            cases r <;> rfl
          exact ⟨qy, by rw [hsub]; trivial, rfl⟩
    · left
      dsimp only [bAdj] at huv
      subst huv
      refine ⟨by simp [bRoot], by simp [bSubNodes], fun p q hpq hp hq => ?_⟩
      rcases p with ⟨⟩ | px | py
      · simp [bSubNodes] at hp
      · rcases q with ⟨⟩ | qx | qy
        · dsimp only [bAdj] at hpq
          exact ⟨by rw [hpq], rfl⟩
        · exfalso
          apply hq
          have hsub : bSubNodes l (bRoot l) = Set.univ := by
            cases l <;> rfl
          exact ⟨qx, by rw [hsub]; trivial, rfl⟩
        · exact hpq.elim
      · simp [bSubNodes] at hp
    · rcases ihl huv with ⟨hne, hvnot, hcr⟩ | ⟨hne, hunot, hcr⟩
      · left
        refine ⟨by simp [bRoot], ?_, fun p q hpq hp hq => ?_⟩
        · simp only [bSubNodes, Set.mem_image, Function.comp_apply, Sum.inr.injEq, Sum.inl.injEq,
            exists_eq_right]
          exact hvnot
        · rcases hp with ⟨px, hpx, rfl⟩
          rcases q with ⟨⟩ | qx | qy
          · exfalso
            change px = bRoot l at hpq
            rw [hpq] at hpx
            exact bRoot_notMem_bSubNodes l hne hpx
          · have hqx : qx ∉ bSubNodes l x₁ := fun h => hq ⟨qx, h, rfl⟩
            obtain ⟨rfl, rfl⟩ := hcr px qx hpq hpx hqx
            exact ⟨rfl, rfl⟩
          · exact hpq.elim
      · right
        refine ⟨by simp [bRoot], ?_, fun p q hpq hp hq => ?_⟩
        · simp only [bSubNodes, Set.mem_image, Function.comp_apply, Sum.inr.injEq, Sum.inl.injEq,
            exists_eq_right]
          exact hunot
        · rcases hp with ⟨px, hpx, rfl⟩
          rcases q with ⟨⟩ | qx | qy
          · exfalso
            change px = bRoot l at hpq
            rw [hpq] at hpx
            exact bRoot_notMem_bSubNodes l hne hpx
          · have hqx : qx ∉ bSubNodes l x₂ := fun h => hq ⟨qx, h, rfl⟩
            obtain ⟨rfl, rfl⟩ := hcr px qx hpq hpx hqx
            exact ⟨rfl, rfl⟩
          · exact hpq.elim
    · exact huv.elim
    · left
      dsimp only [bAdj] at huv
      subst huv
      refine ⟨by simp [bRoot], by simp [bSubNodes], fun p q hpq hp hq => ?_⟩
      rcases p with ⟨⟩ | px | py
      · simp [bSubNodes] at hp
      · simp [bSubNodes] at hp
      · rcases q with ⟨⟩ | qx | qy
        · dsimp only [bAdj] at hpq
          exact ⟨by rw [hpq], rfl⟩
        · exact hpq.elim
        · exfalso
          apply hq
          have hsub : bSubNodes r (bRoot r) = Set.univ := by
            cases r <;> rfl
          exact ⟨qy, by rw [hsub]; trivial, rfl⟩
    · exact huv.elim
    · rcases ihr huv with ⟨hne, hvnot, hcr⟩ | ⟨hne, hunot, hcr⟩
      · left
        refine ⟨by simp [bRoot], ?_, fun p q hpq hp hq => ?_⟩
        · simp only [bSubNodes, Set.mem_image, Function.comp_apply, Sum.inr.injEq, exists_eq_right]
          exact hvnot
        · rcases hp with ⟨py, hpy, rfl⟩
          rcases q with ⟨⟩ | qx | qy
          · exfalso
            change py = bRoot r at hpq
            rw [hpq] at hpy
            exact bRoot_notMem_bSubNodes r hne hpy
          · exact hpq.elim
          · have hqy : qy ∉ bSubNodes r y₁ := fun h => hq ⟨qy, h, rfl⟩
            obtain ⟨rfl, rfl⟩ := hcr py qy hpq hpy hqy
            exact ⟨rfl, rfl⟩
      · right
        refine ⟨by simp [bRoot], ?_, fun p q hpq hp hq => ?_⟩
        · simp only [bSubNodes, Set.mem_image, Function.comp_apply, Sum.inr.injEq, exists_eq_right]
          exact hunot
        · rcases hp with ⟨py, hpy, rfl⟩
          rcases q with ⟨⟩ | qx | qy
          · exfalso
            change py = bRoot r at hpq
            rw [hpq] at hpy
            exact bRoot_notMem_bSubNodes r hne hpy
          · exact hpq.elim
          · have hqy : qy ∉ bSubNodes r y₂ := fun h => hq ⟨qy, h, rfl⟩
            obtain ⟨rfl, rfl⟩ := hcr py qy hpq hpy hqy
            exact ⟨rfl, rfl⟩

/-- Every `BinTree α` with `IsTreePartition t Set.univ` realizes a `SocketTree α (Fin n)` whose
every edge cut is a subtree set of `t` (or its complement). -/
theorem BinTree.exists_socketTree_of_treePartition {α : Type*} (t : BinTree α)
    (hp : IsTreePartition t Set.univ) :
    ∃ (n : ℕ) (T : SocketTree α (Fin n)),
      ∀ u v, T.tree.Adj u v → t.IsSubtreeSet (T.cutSet u v) ∨ t.IsSubtreeSet (T.cutSet u v)ᶜ := by
  classical
  cases t with
  | leaf a =>
    have huniq : ∀ b : α, b = a := fun b => by
      have : b ∈ (BinTree.leaf a).leafSet := hp.2 ▸ Set.mem_univ b
      rwa [BinTree.leafSet_leaf, Set.mem_singleton_iff] at this
    let T : SocketTree α (Fin 1) :=
      { tree := ⊥
        isTree := SimpleGraph.isTree_iff_connected_and_card.mpr
          ⟨SimpleGraph.Connected.mk fun u v => by
              rw [Subsingleton.elim u v],
            by
              have hemp : (⊥ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
                ext e; induction e using Sym2.ind; simp
              simp [hemp]⟩
        degree_le_three := fun x => by
          have : (⊥ : SimpleGraph (Fin 1)).neighborSet x = ∅ := by ext y; simp
          rw [this, Set.ncard_empty]; omega
        leaf :=
          { toFun := fun _ => ⟨0, by
              have : (⊥ : SimpleGraph (Fin 1)).neighborSet 0 = ∅ := by ext y; simp
              rw [this, Set.ncard_empty]; omega⟩
            invFun := fun _ => a
            left_inv := fun b => (huniq b).symm
            right_inv := fun x => Subtype.ext (Subsingleton.elim _ _) }
        internal_deg_three := fun x hx => by
          have : (⊥ : SimpleGraph (Fin 1)).neighborSet x = ∅ := by ext y; simp
          rw [this, Set.ncard_empty] at hx; omega }
    exact ⟨1, T, fun _ _ huv => huv.elim⟩
  | node l r =>
    let adj : (BNode l ⊕ BNode r) → (BNode l ⊕ BNode r) → Prop := fun u v =>
      match u, v with
      | .inl x₁, .inl x₂ => bAdj l x₁ x₂
      | .inr y₁, .inr y₂ => bAdj r y₁ y₂
      | .inl x, .inr y => x = bRoot l ∧ y = bRoot r
      | .inr y, .inl x => y = bRoot r ∧ x = bRoot l
    let G : SimpleGraph (BNode l ⊕ BNode r) :=
      { Adj := adj
        symm := ⟨fun u v h => by
          rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
          · exact (bAdj_symm l).symm _ _ h
          · exact ⟨h.2, h.1⟩
          · exact ⟨h.2, h.1⟩
          · exact (bAdj_symm r).symm _ _ h⟩
        loopless := ⟨fun z => by
          rcases z with x | y
          · exact (bAdj_loopless l).irrefl x
          · exact (bAdj_loopless r).irrefl y⟩ }
    have hconn : G.Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hreachL : ∀ x : BNode l, G.Reachable (.inl x) (.inl (bRoot l)) := fun x =>
        (bGraph_reachable_root l x).map ⟨Sum.inl, fun h => h⟩
      have hreachR : ∀ y : BNode r, G.Reachable (.inr y) (.inr (bRoot r)) := fun y =>
        (bGraph_reachable_root r y).map ⟨Sum.inr, fun h => h⟩
      have hbridge : G.Adj (.inl (bRoot l)) (.inr (bRoot r)) := ⟨rfl, rfl⟩
      rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
      · exact (hreachL x₁).trans (hreachL x₂).symm
      · exact ((hreachL x₁).trans hbridge.reachable).trans (hreachR y₂).symm
      · exact ((hreachR y₁).trans hbridge.symm.reachable).trans (hreachL x₂).symm
      · exact (hreachR y₁).trans (hreachR y₂).symm
    have hedge : G.edgeFinset.card + 1 = Fintype.card (BNode l ⊕ BNode r) := by
      let eB : Sym2 (BNode l ⊕ BNode r) := s(.inl (bRoot l), .inr (bRoot r))
      let embL : Sym2 (BNode l) ↪ Sym2 (BNode l ⊕ BNode r) :=
        ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
      let embR : Sym2 (BNode r) ↪ Sym2 (BNode l ⊕ BNode r) :=
        ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
      have hdecomp : G.edgeFinset =
          insert eB ((bGraph l).edgeFinset.map embL ∪ (bGraph r).edgeFinset.map embR) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_union,
            Finset.mem_map, Finset.mem_map]
          constructor
          · intro huv
            rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
            · exact Or.inr (Or.inl ⟨s(x₁, x₂),
                SimpleGraph.mem_edgeFinset.mpr (show (bGraph l).Adj x₁ x₂ from huv), rfl⟩)
            · exact Or.inl (by rw [huv.1, huv.2])
            · exact Or.inl (by rw [huv.1, huv.2, Sym2.eq_swap])
            · exact Or.inr (Or.inr ⟨s(y₁, y₂),
                SimpleGraph.mem_edgeFinset.mpr (show (bGraph r).Adj y₁ y₂ from huv), rfl⟩)
          · rintro (h | ⟨s', hs', h⟩ | ⟨s', hs', h⟩)
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
            · induction s' using Sym2.ind with
              | _ a b =>
                change s(Sum.inl a, Sum.inl b) = s(u, v) at h
                rw [Sym2.eq_iff] at h
                have hab : bAdj l a b := SimpleGraph.mem_edgeFinset.mp hs'
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hab
                · exact (bAdj_symm l).symm _ _ hab
            · induction s' using Sym2.ind with
              | _ a b =>
                change s(Sum.inr a, Sum.inr b) = s(u, v) at h
                rw [Sym2.eq_iff] at h
                have hab : bAdj r a b := SimpleGraph.mem_edgeFinset.mp hs'
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hab
                · exact (bAdj_symm r).symm _ _ hab
      have hnotB : eB ∉ (bGraph l).edgeFinset.map embL ∪ (bGraph r).edgeFinset.map embR := by
        simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
        refine ⟨fun s' _ hs' => ?_, fun s' _ hs' => ?_⟩ <;>
          · induction s' using Sym2.ind with
            | _ a b => simp [embL, embR, eB] at hs'
      have hdisj : Disjoint ((bGraph l).edgeFinset.map embL) ((bGraph r).edgeFinset.map embR) := by
        rw [Finset.disjoint_left]
        intro e heL heR
        rcases Finset.mem_map.mp heL with ⟨s₁, _, rfl⟩
        rcases Finset.mem_map.mp heR with ⟨s₂, _, heq⟩
        induction s₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction s₂ using Sym2.ind with
          | _ a₂ b₂ => simp [embL, embR] at heq
      rw [hdecomp, Finset.card_insert_of_notMem hnotB, Finset.card_union_of_disjoint hdisj,
        Finset.card_map, Finset.card_map]
      have hL := bGraph_edgeFinset_card l
      have hR := bGraph_edgeFinset_card r
      have hV : Fintype.card (BNode l ⊕ BNode r) =
          Fintype.card (BNode l) + Fintype.card (BNode r) :=
        Fintype.card_sum
      omega
    have hT : G.IsTree := by
      refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simpa [SimpleGraph.edgeFinset] using hedge
    let isLeafTop : (BNode l ⊕ BNode r) → Prop := Sum.elim (bIsLeaf l) (bIsLeaf r)
    have hdeg : ∀ z : BNode l ⊕ BNode r,
        (G.neighborSet z).ncard = if isLeafTop z then 1 else 3 := by
      rintro (x | y)
      · by_cases hxr : x = bRoot l
        · have hset : G.neighborSet (.inl x) =
              insert (.inr (bRoot r)) (Sum.inl '' (bGraph l).neighborSet x) := by
            ext z
            rcases z with a | b
            · simp only [Set.mem_insert_iff, Set.mem_image, SimpleGraph.mem_neighborSet,
                reduceCtorEq, false_or]
              exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a', ha', heq⟩ => Sum.inl.inj heq ▸ ha'⟩
            · simp only [Set.mem_insert_iff, Set.mem_image, SimpleGraph.mem_neighborSet,
                reduceCtorEq, and_false, exists_false, or_false]
              change (x = bRoot l ∧ b = bRoot r) ↔ Sum.inr b = Sum.inr (bRoot r)
              simp [hxr]
          rw [hset, Set.ncard_insert_of_notMem (by simp),
            Set.ncard_image_of_injective _ Sum.inl_injective, bGraph_deg l x]
          simp only [hxr, ↓reduceIte, isLeafTop, Sum.elim_inl]
          split_ifs <;> omega
        · have hset : G.neighborSet (.inl x) = Sum.inl '' (bGraph l).neighborSet x := by
            ext z
            rcases z with a | b
            · simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
              exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a', ha', heq⟩ => Sum.inl.inj heq ▸ ha'⟩
            · simp only [Set.mem_image, SimpleGraph.mem_neighborSet, reduceCtorEq, and_false,
                exists_false, iff_false]
              change ¬ (x = bRoot l ∧ b = bRoot r)
              simp [hxr]
          rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, bGraph_deg l x]
          simp only [hxr, ↓reduceIte, isLeafTop, Sum.elim_inl]
          split_ifs <;> simp_all
      · by_cases hyr : y = bRoot r
        · have hset : G.neighborSet (.inr y) =
              insert (.inl (bRoot l)) (Sum.inr '' (bGraph r).neighborSet y) := by
            ext z
            rcases z with a | b
            · simp only [Set.mem_insert_iff, Set.mem_image, SimpleGraph.mem_neighborSet,
                reduceCtorEq, and_false, exists_false, or_false]
              change (y = bRoot r ∧ a = bRoot l) ↔ Sum.inl a = Sum.inl (bRoot l)
              simp [hyr]
            · simp only [Set.mem_insert_iff, Set.mem_image, SimpleGraph.mem_neighborSet,
                reduceCtorEq, false_or]
              exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨b', hb', heq⟩ => Sum.inr.inj heq ▸ hb'⟩
          rw [hset, Set.ncard_insert_of_notMem (by simp),
            Set.ncard_image_of_injective _ Sum.inr_injective, bGraph_deg r y]
          simp only [hyr, ↓reduceIte, isLeafTop, Sum.elim_inr]
          split_ifs <;> omega
        · have hset : G.neighborSet (.inr y) = Sum.inr '' (bGraph r).neighborSet y := by
            ext z
            rcases z with a | b
            · simp only [Set.mem_image, SimpleGraph.mem_neighborSet, reduceCtorEq, and_false,
                exists_false, iff_false]
              change ¬ (y = bRoot r ∧ a = bRoot l)
              simp [hyr]
            · simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
              exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨b', hb', heq⟩ => Sum.inr.inj heq ▸ hb'⟩
          rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, bGraph_deg r y]
          simp only [hyr, ↓reduceIte, isLeafTop, Sum.elim_inr]
          split_ifs <;> simp_all
    have hdeg_le1 : ∀ z : (BNode l ⊕ BNode r),
        (G.neighborSet z).ncard ≤ 1 ↔ isLeafTop z := fun z => by
      rw [hdeg z]; split_ifs with h <;> simp [h]
    let toLabel : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1} → α := fun z =>
      match z with
      | ⟨.inl x, hx⟩ => bLeafLabel l ⟨x, (hdeg_le1 (.inl x)).mp hx⟩
      | ⟨.inr y, hy⟩ => bLeafLabel r ⟨y, (hdeg_le1 (.inr y)).mp hy⟩
    have htoLabel_bij : Function.Bijective toLabel := by
      have hnd := hp.1
      rw [treeLeaves_node, List.nodup_append] at hnd
      refine ⟨?_, ?_⟩
      · rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩ heq
        · have := bLeafLabel_injective l hnd.1 heq
          exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val this))
        · exfalso
          have h1m : bLeafLabel l ⟨x₁, (hdeg_le1 _).mp h₁⟩ ∈ treeLeaves l :=
            (mem_treeLeaves_iff_mem_leafSet l _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
          have h2m : bLeafLabel r ⟨y₂, (hdeg_le1 _).mp h₂⟩ ∈ treeLeaves r :=
            (mem_treeLeaves_iff_mem_leafSet r _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
          exact hnd.2.2 _ h1m _ h2m heq
        · exfalso
          have h1m : bLeafLabel r ⟨y₁, (hdeg_le1 _).mp h₁⟩ ∈ treeLeaves r :=
            (mem_treeLeaves_iff_mem_leafSet r _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
          have h2m : bLeafLabel l ⟨x₂, (hdeg_le1 _).mp h₂⟩ ∈ treeLeaves l :=
            (mem_treeLeaves_iff_mem_leafSet l _).mpr (by rw [← bLeafLabel_range]; exact ⟨_, rfl⟩)
          exact hnd.2.2 _ h2m _ h1m heq.symm
        · have := bLeafLabel_injective r hnd.2.1 heq
          exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val this))
      · intro a
        have ha : a ∈ l.leafSet ∪ r.leafSet := by
          rw [← BinTree.leafSet_node, hp.2]; trivial
        rcases ha with hl | hr
        · rw [← bLeafLabel_range] at hl
          rcases hl with ⟨⟨x, hx⟩, rfl⟩
          exact ⟨⟨.inl x, (hdeg_le1 (.inl x)).mpr hx⟩, rfl⟩
        · rw [← bLeafLabel_range] at hr
          rcases hr with ⟨⟨y, hy⟩, rfl⟩
          exact ⟨⟨.inr y, (hdeg_le1 (.inr y)).mpr hy⟩, rfl⟩
    let T₀ : SocketTree α (BNode l ⊕ BNode r) :=
      { tree := G
        isTree := hT
        degree_le_three := fun z => by rw [hdeg z]; split_ifs <;> omega
        leaf := (Equiv.ofBijective toLabel htoLabel_bij).symm
        internal_deg_three := fun z hz => by rw [hdeg z] at hz ⊢; split_ifs at hz ⊢ <;> omega }
    have hT₀_cuts : ∀ u v : (BNode l ⊕ BNode r), G.Adj u v →
        (BinTree.node l r).IsSubtreeSet (T₀.cutSet u v) ∨
        (BinTree.node l r).IsSubtreeSet (T₀.cutSet u v)ᶜ := by
      have hcut_of_side : ∀ {u v : (BNode l ⊕ BNode r)} {S : Set (BNode l ⊕ BNode r)},
          hT.treeSide u v = S →
          T₀.cutSet u v = {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
            toLabel z = a ∧ z.1 ∈ S} := by
        intro u v S hS
        ext a
        simp only [SocketTree.mem_cutSet_iff, hS]
        constructor
        · intro ha
          refine ⟨T₀.leaf a, ?_, ha⟩
          exact (Equiv.ofBijective toLabel htoLabel_bij).apply_symm_apply a
        · rintro ⟨z, rfl, hz⟩
          have heq : T₀.leaf (toLabel z) = z :=
            (Equiv.ofBijective toLabel htoLabel_bij).symm_apply_apply z
          rwa [heq]
      intro u v huv
      rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
      · rcases bAdj_crossing l huv with ⟨hne, hvnot, hcr⟩ | ⟨hne, hunot, hcr⟩
        · left
          have hside : hT.treeSide (.inl x₁) (.inl x₂) = Sum.inl '' bSubNodes l x₁ := by
            refine treeSide_eq_of_unique_crossing_edge hT huv ⟨x₁, bSelf_mem_bSubNodes l x₁, rfl⟩
              (by rintro ⟨w, hw, heq⟩; exact hvnot (Sum.inl.inj heq ▸ hw)) fun p q hpq hp hq => ?_
            rcases hp with ⟨px, hpx, rfl⟩
            rcases q with qx | qy
            · have hqx : qx ∉ bSubNodes l x₁ := fun h => hq ⟨qx, h, rfl⟩
              obtain ⟨rfl, rfl⟩ := hcr px qx hpq hpx hqx
              exact ⟨rfl, rfl⟩
            · exfalso
              exact bRoot_notMem_bSubNodes l hne (hpq.1 ▸ hpx)
          rw [hcut_of_side hside]
          have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
              toLabel z = a ∧ z.1 ∈ Sum.inl '' bSubNodes l x₁} = (bSubTree l x₁).leafSet := by
            rw [← bLeafLabel_bSubNodes l x₁]
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · rintro ⟨⟨x | y, hx⟩, rfl, w, hw, heq⟩
              · cases Sum.inl.inj heq
                exact ⟨⟨x, (hdeg_le1 (.inl x)).mp hx⟩, rfl, hw⟩
              · cases heq
            · rintro ⟨⟨x, hx⟩, rfl, hw⟩
              exact ⟨⟨.inl x, (hdeg_le1 (.inl x)).mpr hx⟩, rfl, x, hw, rfl⟩
          rw [hset]
          exact BinTree.IsSubtreeSet.left (bSubTree_isSubtreeSet l x₁)
        · right
          rw [← T₀.cutSet_compl_of_adj huv]
          have hside : hT.treeSide (.inl x₂) (.inl x₁) = Sum.inl '' bSubNodes l x₂ := by
            refine treeSide_eq_of_unique_crossing_edge hT huv.symm
              ⟨x₂, bSelf_mem_bSubNodes l x₂, rfl⟩
              (by rintro ⟨w, hw, heq⟩; exact hunot (Sum.inl.inj heq ▸ hw)) fun p q hpq hp hq => ?_
            rcases hp with ⟨px, hpx, rfl⟩
            rcases q with qx | qy
            · have hqx : qx ∉ bSubNodes l x₂ := fun h => hq ⟨qx, h, rfl⟩
              obtain ⟨rfl, rfl⟩ := hcr px qx hpq hpx hqx
              exact ⟨rfl, rfl⟩
            · exfalso
              exact bRoot_notMem_bSubNodes l hne (hpq.1 ▸ hpx)
          rw [hcut_of_side hside]
          have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
              toLabel z = a ∧ z.1 ∈ Sum.inl '' bSubNodes l x₂} = (bSubTree l x₂).leafSet := by
            rw [← bLeafLabel_bSubNodes l x₂]
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · rintro ⟨⟨x | y, hx⟩, rfl, w, hw, heq⟩
              · cases Sum.inl.inj heq
                exact ⟨⟨x, (hdeg_le1 (.inl x)).mp hx⟩, rfl, hw⟩
              · cases heq
            · rintro ⟨⟨x, hx⟩, rfl, hw⟩
              exact ⟨⟨.inl x, (hdeg_le1 (.inl x)).mpr hx⟩, rfl, x, hw, rfl⟩
          rw [hset]
          exact BinTree.IsSubtreeSet.left (bSubTree_isSubtreeSet l x₂)
      · left
        rcases huv with ⟨rfl, rfl⟩
        have hside : hT.treeSide (.inl (bRoot l)) (.inr (bRoot r)) = Set.range Sum.inl := by
          refine treeSide_eq_of_unique_crossing_edge hT (u := .inl (bRoot l)) (v := .inr (bRoot r))
            ⟨rfl, rfl⟩ ⟨bRoot l, rfl⟩ (by simp) fun p q hpq hp hq => ?_
          rcases hp with ⟨px, rfl⟩
          rcases q with qx | qy
          · exact absurd ⟨qx, rfl⟩ hq
          · exact ⟨congrArg Sum.inl hpq.1, congrArg Sum.inr hpq.2⟩
        rw [hcut_of_side hside]
        have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
            toLabel z = a ∧ z.1 ∈ Set.range Sum.inl} = l.leafSet := by
          rw [← bLeafLabel_range l]
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨⟨x | y, hx⟩, rfl, w, hw⟩
            · exact ⟨⟨x, (hdeg_le1 (.inl x)).mp hx⟩, rfl⟩
            · cases hw
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact ⟨⟨.inl x, (hdeg_le1 (.inl x)).mpr hx⟩, rfl, x, rfl⟩
        rw [hset]
        exact BinTree.IsSubtreeSet.left (BinTree.IsSubtreeSet.here l)
      · right
        rw [← T₀.cutSet_compl_of_adj huv]
        rcases huv with ⟨rfl, rfl⟩
        have hside : hT.treeSide (.inl (bRoot l)) (.inr (bRoot r)) = Set.range Sum.inl := by
          refine treeSide_eq_of_unique_crossing_edge hT (u := .inl (bRoot l)) (v := .inr (bRoot r))
            ⟨rfl, rfl⟩ ⟨bRoot l, rfl⟩ (by simp) fun p q hpq hp hq => ?_
          rcases hp with ⟨px, rfl⟩
          rcases q with qx | qy
          · exact absurd ⟨qx, rfl⟩ hq
          · exact ⟨congrArg Sum.inl hpq.1, congrArg Sum.inr hpq.2⟩
        rw [hcut_of_side hside]
        have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
            toLabel z = a ∧ z.1 ∈ Set.range Sum.inl} = l.leafSet := by
          rw [← bLeafLabel_range l]
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨⟨x | y, hx⟩, rfl, w, hw⟩
            · exact ⟨⟨x, (hdeg_le1 (.inl x)).mp hx⟩, rfl⟩
            · cases hw
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact ⟨⟨.inl x, (hdeg_le1 (.inl x)).mpr hx⟩, rfl, x, rfl⟩
        rw [hset]
        exact BinTree.IsSubtreeSet.left (BinTree.IsSubtreeSet.here l)
      · rcases bAdj_crossing r huv with ⟨hne, hvnot, hcr⟩ | ⟨hne, hunot, hcr⟩
        · left
          have hside : hT.treeSide (.inr y₁) (.inr y₂) = Sum.inr '' bSubNodes r y₁ := by
            refine treeSide_eq_of_unique_crossing_edge hT huv ⟨y₁, bSelf_mem_bSubNodes r y₁, rfl⟩
              (by rintro ⟨w, hw, heq⟩; exact hvnot (Sum.inr.inj heq ▸ hw)) fun p q hpq hp hq => ?_
            rcases hp with ⟨py, hpy, rfl⟩
            rcases q with qx | qy
            · exfalso
              exact bRoot_notMem_bSubNodes r hne (hpq.1 ▸ hpy)
            · have hqy : qy ∉ bSubNodes r y₁ := fun h => hq ⟨qy, h, rfl⟩
              obtain ⟨rfl, rfl⟩ := hcr py qy hpq hpy hqy
              exact ⟨rfl, rfl⟩
          rw [hcut_of_side hside]
          have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
              toLabel z = a ∧ z.1 ∈ Sum.inr '' bSubNodes r y₁} = (bSubTree r y₁).leafSet := by
            rw [← bLeafLabel_bSubNodes r y₁]
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · rintro ⟨⟨x | y, hy⟩, rfl, w, hw, heq⟩
              · cases heq
              · cases Sum.inr.inj heq
                exact ⟨⟨y, (hdeg_le1 (.inr y)).mp hy⟩, rfl, hw⟩
            · rintro ⟨⟨y, hy⟩, rfl, hw⟩
              exact ⟨⟨.inr y, (hdeg_le1 (.inr y)).mpr hy⟩, rfl, y, hw, rfl⟩
          rw [hset]
          exact BinTree.IsSubtreeSet.right (bSubTree_isSubtreeSet r y₁)
        · right
          rw [← T₀.cutSet_compl_of_adj huv]
          have hside : hT.treeSide (.inr y₂) (.inr y₁) = Sum.inr '' bSubNodes r y₂ := by
            refine treeSide_eq_of_unique_crossing_edge hT huv.symm
              ⟨y₂, bSelf_mem_bSubNodes r y₂, rfl⟩
              (by rintro ⟨w, hw, heq⟩; exact hunot (Sum.inr.inj heq ▸ hw)) fun p q hpq hp hq => ?_
            rcases hp with ⟨py, hpy, rfl⟩
            rcases q with qx | qy
            · exfalso
              exact bRoot_notMem_bSubNodes r hne (hpq.1 ▸ hpy)
            · have hqy : qy ∉ bSubNodes r y₂ := fun h => hq ⟨qy, h, rfl⟩
              obtain ⟨rfl, rfl⟩ := hcr py qy hpq hpy hqy
              exact ⟨rfl, rfl⟩
          rw [hcut_of_side hside]
          have hset : {a : α | ∃ z : {z : (BNode l ⊕ BNode r) // (G.neighborSet z).ncard ≤ 1},
              toLabel z = a ∧ z.1 ∈ Sum.inr '' bSubNodes r y₂} = (bSubTree r y₂).leafSet := by
            rw [← bLeafLabel_bSubNodes r y₂]
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · rintro ⟨⟨x | y, hy⟩, rfl, w, hw, heq⟩
              · cases heq
              · cases Sum.inr.inj heq
                exact ⟨⟨y, (hdeg_le1 (.inr y)).mp hy⟩, rfl, hw⟩
            · rintro ⟨⟨y, hy⟩, rfl, hw⟩
              exact ⟨⟨.inr y, (hdeg_le1 (.inr y)).mpr hy⟩, rfl, y, hw, rfl⟩
          rw [hset]
          exact BinTree.IsSubtreeSet.right (bSubTree_isSubtreeSet r y₂)
    let e := Fintype.equivFin (BNode l ⊕ BNode r)
    refine ⟨Fintype.card (BNode l ⊕ BNode r), T₀.reindex e, fun u v huv => ?_⟩
    rw [T₀.cutSet_reindex e u v]
    exact hT₀_cuts (e.symm u) (e.symm v) ((T₀.reindex_adj e u v).mp huv)

/-- Every finite `SocketTree α` with `Nonempty α` yields a `BinTree α` with exposed
`IsTreePartition t Set.univ` whose subtree sets are either `Set.univ` or edge cuts of `D`. -/
theorem exists_treePartition_of_socketTree {α ι : Type*} [Finite ι] [Nonempty α]
    (D : SocketTree α ι) :
    ∃ t : BinTree α, IsTreePartition t Set.univ ∧
      ∀ S, t.IsSubtreeSet S → S = Set.univ ∨ ∃ u v, D.tree.Adj u v ∧ D.cutSet u v = S := by
  classical
  have := Fintype.ofFinite ι
  let a₀ : α := Classical.arbitrary α
  by_cases hcard : Fintype.card ι ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have : Subsingleton {x : ι // (D.tree.neighborSet x).ncard ≤ 1} := inferInstance
    have hsub : Subsingleton α := D.leaf.injective.subsingleton
    refine ⟨.leaf a₀, ⟨List.nodup_singleton a₀, ?_⟩, fun S hS => ?_⟩
    · ext a
      simp [BinTree.leafSet_leaf, Subsingleton.elim a a₀]
    · cases hS
      left
      ext a
      simp [BinTree.leafSet_leaf, Subsingleton.elim a a₀]
  · have hcard' : 1 < Fintype.card ι := not_le.mp hcard
    let r₀ : ι := (D.leaf a₀).1
    have hr₀_le : (D.tree.neighborSet r₀).ncard ≤ 1 := (D.leaf a₀).2
    obtain ⟨w₀, hw₀⟩ : ∃ w : ι, w ≠ r₀ := Fintype.exists_ne_of_one_lt_card hcard' r₀
    have hwalk := SimpleGraph.Walk.not_nil_of_ne (p := D.isTree.pathTo w₀ r₀) hw₀.symm
    let c₀ : ι := (D.isTree.pathTo w₀ r₀).snd
    have hc₀_adj : D.tree.Adj r₀ c₀ := SimpleGraph.Walk.adj_snd hwalk
    have hc₀_uniq : ∀ c, D.tree.Adj r₀ c → c = c₀ := by
      intro c hc
      have hsub : ({c, c₀} : Set ι) ⊆ D.tree.neighborSet r₀ := by
        rintro x (rfl | rfl) <;> exact (SimpleGraph.mem_neighborSet _ _ _).mpr ‹_›
      have hnc := (Set.ncard_le_ncard hsub).trans hr₀_le
      by_contra hne
      rw [Set.ncard_pair hne] at hnc
      omega
    have hrec (t : ι) : t ≠ r₀ →
        ∃ bt : BinTree α, IsTreePartition bt (D.cutSet t (D.isTree.parent r₀ t)) ∧
          ∀ S, bt.IsSubtreeSet S → ∃ u v, D.tree.Adj u v ∧ D.cutSet u v = S := by
      intro ht
      induction t using
        (measure fun t => Fintype.card ι - (D.isTree.pathTo r₀ t).length).wf.induction with
      | h t ih =>
        let p := D.isTree.parent r₀ t
        have htp : D.tree.Adj t p := D.isTree.adj_parent r₀ ht
        let ch : Finset ι := (D.tree.neighborFinset t).erase p
        have hp_mem : p ∈ D.tree.neighborFinset t :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr htp
        have hch_card_add : ch.card + 1 = (D.tree.neighborSet t).ncard := by
          rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
          exact Finset.card_erase_add_one hp_mem
        have hch_le : ch.card ≤ 2 := by
          have := D.degree_le_three t
          omega
        have hch_mem {c : ι} : c ∈ ch ↔ D.tree.Adj t c ∧ c ≠ p := by
          simp [ch, SimpleGraph.mem_neighborFinset, and_comm]
        have hch_parent {c : ι} (hc : c ∈ ch) : c ≠ r₀ ∧ D.isTree.parent r₀ c = t := by
          obtain ⟨htc, hcp⟩ := hch_mem.mp hc
          rcases (D.isTree.adj_iff_parent r₀).mp htc with ⟨_, hpt⟩ | hcr
          · exact absurd hpt.symm hcp
          · exact hcr
        have hch_fuel {c : ι} (hc : c ∈ ch) :
            Fintype.card ι - (D.isTree.pathTo r₀ c).length <
              Fintype.card ι - (D.isTree.pathTo r₀ t).length := by
          obtain ⟨hcr, hpct⟩ := hch_parent hc
          have hlen := D.isTree.length_pathTo_parent r₀ hcr
          rw [hpct] at hlen
          have hnd := (D.isTree.isPath_pathTo r₀ c).support_nodup
          have hle := hnd.length_le_card
          rw [SimpleGraph.Walk.length_support] at hle
          omega
        have hdecomp := D.isTree.treeSide_eq_insert_biUnion htp
        have hcut_decomp : D.cutSet t p =
            {a : α | (D.leaf a).1 = t} ∪
              ⋃ c ∈ ch, D.cutSet c t := by
          ext a
          simp only [SocketTree.mem_cutSet_iff, Set.mem_ofPred_eq, hdecomp, Set.mem_insert_iff,
            Set.mem_iUnion, Set.mem_union, hch_mem]
        have hnotleaf (hpos : 1 ≤ ch.card) : {a : α | (D.leaf a).1 = t} = ∅ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hat
          have hle1 := (D.leaf a).2
          rw [hat] at hle1
          omega
        interval_cases hcard_ch : ch.card
        · have hdeg1 : (D.tree.neighborSet t).ncard ≤ 1 := by omega
          let a := D.leaf.symm ⟨t, hdeg1⟩
          have hch_empty : ch = ∅ := Finset.card_eq_zero.mp hcard_ch
          have hcut_eq : D.cutSet t p = {a} := by
            rw [hcut_decomp, hch_empty]
            ext b
            simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
              Set.union_empty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun hb => D.leaf.injective (Subtype.ext (hb.trans
                (congrArg Subtype.val (D.leaf.apply_symm_apply ⟨t, hdeg1⟩)).symm)),
              by rintro rfl; exact congrArg Subtype.val (D.leaf.apply_symm_apply ⟨t, hdeg1⟩)⟩
          refine ⟨.leaf a, hcut_eq ▸ isTreePartition_leaf a, fun S hS => ?_⟩
          cases hS
          exact ⟨t, p, htp, by rw [hcut_eq, BinTree.leafSet_leaf]⟩
        · obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hcard_ch
          have hc₁ : c₁ ∈ ch := hc₁_eq ▸ Finset.mem_singleton_self c₁
          obtain ⟨hc₁r, hpc₁⟩ := hch_parent hc₁
          obtain ⟨bt, hbt_part, hbt_sub⟩ := ih c₁ (hch_fuel hc₁) hc₁r
          rw [hpc₁] at hbt_part
          have hcut_eq : D.cutSet t p = D.cutSet c₁ t := by
            rw [hcut_decomp, hnotleaf (by omega), Set.empty_union, hc₁_eq]
            simp
          exact ⟨bt, hcut_eq ▸ hbt_part, hbt_sub⟩
        · obtain ⟨c₁, c₂, hc₁₂, hc_eq⟩ := Finset.card_eq_two.mp hcard_ch
          have hc₁ : c₁ ∈ ch := by rw [hc_eq]; simp
          have hc₂ : c₂ ∈ ch := by rw [hc_eq]; simp
          obtain ⟨hc₁r, hpc₁⟩ := hch_parent hc₁
          obtain ⟨hc₂r, hpc₂⟩ := hch_parent hc₂
          obtain ⟨bt₁, hbt₁_part, hbt₁_sub⟩ := ih c₁ (hch_fuel hc₁) hc₁r
          obtain ⟨bt₂, hbt₂_part, hbt₂_sub⟩ := ih c₂ (hch_fuel hc₂) hc₂r
          rw [hpc₁] at hbt₁_part
          rw [hpc₂] at hbt₂_part
          have hdisj_side := D.isTree.disjoint_treeSide_of_adj (hch_mem.mp hc₁).1
            (hch_mem.mp hc₂).1 hc₁₂
          have hdisj : Disjoint (D.cutSet c₁ t) (D.cutSet c₂ t) :=
            Set.disjoint_left.mpr fun a ha₁ ha₂ => Set.disjoint_left.mp hdisj_side ha₁ ha₂
          have hcut_eq : D.cutSet t p = D.cutSet c₁ t ∪ D.cutSet c₂ t := by
            rw [hcut_decomp, hnotleaf (by omega), Set.empty_union, hc_eq]
            simp
          refine ⟨.node bt₁ bt₂, hcut_eq ▸ isTreePartition_node hbt₁_part hbt₂_part hdisj,
            fun S hS => ?_⟩
          cases hS with
          | here _ =>
            rw [BinTree.leafSet_node, hbt₁_part.2, hbt₂_part.2, ← hcut_eq]
            exact ⟨t, p, htp, rfl⟩
          | left hs => exact hbt₁_sub S hs
          | right hs => exact hbt₂_sub S hs
    have hc₀_ne : c₀ ≠ r₀ := hc₀_adj.ne'
    have hpc₀ : D.isTree.parent r₀ c₀ = r₀ :=
      (((D.isTree.adj_iff_parent r₀).mp hc₀_adj).resolve_left fun h => h.1 rfl).2
    obtain ⟨bt₀, hbt₀_part, hbt₀_sub⟩ := hrec c₀ hc₀_ne
    rw [hpc₀] at hbt₀_part
    have hr₀_side : D.isTree.treeSide r₀ c₀ = {r₀} := by
      rw [D.isTree.treeSide_eq_insert_biUnion hc₀_adj]
      have hemp : {c : ι | D.tree.Adj r₀ c ∧ c ≠ c₀} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hrc hne => hne (hc₀_uniq c hrc)
      simp [hemp]
    have hcut_r₀ : D.cutSet r₀ c₀ = {a₀} := by
      ext a
      simp only [SocketTree.mem_cutSet_iff, hr₀_side, Set.mem_singleton_iff]
      exact ⟨fun h => D.leaf.injective (Subtype.ext h), fun h => congrArg (fun x => (D.leaf x).1) h⟩
    have hcut_c₀ : D.cutSet c₀ r₀ = ({a₀} : Set α)ᶜ := by
      rw [D.cutSet_compl_of_adj hc₀_adj, hcut_r₀]
    rw [hcut_c₀] at hbt₀_part
    have hdisj : Disjoint ({a₀} : Set α) ({a₀} : Set α)ᶜ := disjoint_compl_right
    have hunion : ({a₀} : Set α) ∪ ({a₀} : Set α)ᶜ = Set.univ := Set.union_compl_self _
    refine ⟨.node (.leaf a₀) bt₀,
      hunion ▸ isTreePartition_node (isTreePartition_leaf a₀) hbt₀_part hdisj,
      fun S hS => ?_⟩
    cases hS with
    | here _ =>
      left
      rw [BinTree.leafSet_node, BinTree.leafSet_leaf, hbt₀_part.2, hunion]
    | left hs =>
      cases hs
      exact Or.inr ⟨r₀, c₀, hc₀_adj, by rw [hcut_r₀, BinTree.leafSet_leaf]⟩
    | right hs =>
      exact Or.inr (hbt₀_sub S hs)

/-- Every finite nonempty type `α` admits a `SocketTree α (Fin n)`. -/
theorem exists_socketTree_of_finite_nonempty (α : Type*) [Finite α] [Nonempty α] :
    ∃ (n : ℕ), Nonempty (SocketTree α (Fin n)) := by
  have hfin : (Set.univ : Set α).Finite := Set.finite_univ
  cases h : treeOfSet (Set.univ : Set α) hfin with
  | none =>
    have := treeOfSet_spec (Set.univ : Set α) hfin
    rw [h] at this
    exact False.elim (Set.univ_nonempty.ne_empty this)
  | some t =>
    have hp := treeOfSet_spec (Set.univ : Set α) hfin
    rw [h] at hp
    obtain ⟨n, T, _⟩ := BinTree.exists_socketTree_of_treePartition t hp
    exact ⟨n, ⟨T⟩⟩

end Papers.toc_v018a016
