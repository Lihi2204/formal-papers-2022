module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PQ-Trees, Allowed Permutations, and Structural Counting Identities

This module defines PQ-trees `PQTree α`, their represented permutation sets `PQTree.perms`
($\Pi(T)$), graph-theoretic maximum degree `PQTree.maxDegree`, the augmentation construction
`augmentPQTree` from Theorem 2 (`arXiv:2206.08631`, Section 4.4, lines 384–421), open-walk costs
for bottom-up dynamic programming, and the exact LCA cross-pair counting identity `sumCrossPairs`.

## Main definitions
- `PQTree`: rooted ordered tree with leaf labels in `α` and internal P-nodes / Q-nodes.
- `PQTree.leavesList`, `PQTree.Proper`, `PQTree.Valid`, `PQTree.maxDegree`: structural invariants.
- `PQTree.MemPerms`, `PQTree.perms`: the set $\Pi(T)$ of permutations represented by `T`.
- `openWalkCost`: open-path cost along a list of vertices, bridged to `cycleCost`.
- `PQTree.sumCrossPairs`: sum of ordered cross-child leaf pairs over all internal nodes.
- `augmentPQTree`: P-node joining the dummy column `Fin.last n` with `T.map Fin.castSucc`.

## Main results
- `PQTree.sumCrossPairs_add_length`: `T.sumCrossPairs + |leaf(T)| = |leaf(T)| ^ 2`.
- `cycleCost_eq_openWalkCost_add`: exact decomposition of `Cslib.Algorithms.Lean.TSP.cycleCost`.
- `openWalkCost_append`: additive decomposition of `openWalkCost` across list concatenation.
- `augmentPQTree_valid`, `augmentPQTree_maxDegree_le`, `augmentPQTree_memPerms_iff`: structural
  and permutation-set properties of `T'` in Theorem 2.
-/

public section

namespace Papers.arxiv_2206_08631

open scoped BigOperators

/-! ### Open-walk costs and decomposition of `cycleCost` -/

/-- Open-walk cost `D x₀ x₁ + D x₁ x₂ + ⋯ + D x_{k-1} x_k` along a list of vertices. -/
@[expose] def openWalkCost {α : Type*} (D : α → α → ℕ) : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: L => D a b + openWalkCost D (b :: L)

theorem openWalkCost_nil {α : Type*} (D : α → α → ℕ) : openWalkCost D [] = 0 := rfl

theorem openWalkCost_singleton {α : Type*} (D : α → α → ℕ) (a : α) :
    openWalkCost D [a] = 0 := rfl

theorem openWalkCost_cons_cons {α : Type*} (D : α → α → ℕ) (a b : α) (L : List α) :
    openWalkCost D (a :: b :: L) = D a b + openWalkCost D (b :: L) := rfl

theorem openWalkCost_append {α : Type*} (D : α → α → ℕ) {L₁ L₂ : List α}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    openWalkCost D (L₁ ++ L₂) =
      openWalkCost D L₁ + D (L₁.getLast h₁) (L₂.head h₂) + openWalkCost D L₂ := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons b rest => simp [openWalkCost]
    | cons b rest =>
      have ht : b :: rest ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, openWalkCost, List.getLast_cons ht]
      rw [← List.cons_append, ih ht]
      omega

theorem walkCost_eq_openWalkCost_add {α : Type*} (D : α → α → ℕ) (a : α) (L : List α) (t : α) :
    Cslib.Algorithms.Lean.TSP.walkCost D a L t =
      openWalkCost D (a :: L) + D ((a :: L).getLast (List.cons_ne_nil _ _)) t := by
  induction L generalizing a with
  | nil => simp [Cslib.Algorithms.Lean.TSP.walkCost, openWalkCost]
  | cons b rest ih =>
    simp only [Cslib.Algorithms.Lean.TSP.walkCost, openWalkCost,
      List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih b]
    omega

/-- Decomposition of a closed-tour cost `cycleCost D L` into open-walk cost plus closing edge. -/
theorem cycleCost_eq_openWalkCost_add {α : Type*} (D : α → α → ℕ) {L : List α} (h : L ≠ []) :
    Cslib.Algorithms.Lean.TSP.cycleCost D L =
      openWalkCost D L + D (L.getLast h) (L.head h) := by
  cases L with
  | nil => exact absurd rfl h
  | cons a rest =>
    rw [Cslib.Algorithms.Lean.TSP.cycleCost_cons, walkCost_eq_openWalkCost_add]
    rfl

/-! ### PQ-trees and their structural invariants -/

/-- A rooted, ordered PQ-tree over a leaf label type `α` (`arXiv:2206.08631`, Section 4.4,
following Burkard, Deineko, and Woeginger 1996). Internal nodes are distinguished as P-nodes
(arbitrary child permutations) or Q-nodes (child order fixed up to reversal). -/
inductive PQTree (α : Type*) : Type _
  /-- A leaf carrying label `a : α`. -/
  | leaf : α → PQTree α
  /-- An internal P-node whose ordered list of child subtrees may be permuted arbitrarily. -/
  | pNode : List (PQTree α) → PQTree α
  /-- An internal Q-node whose ordered list of child subtrees may only be kept or reversed. -/
  | qNode : List (PQTree α) → PQTree α

namespace PQTree

variable {α β : Type*}

/-- Left-to-right list of leaf labels of a PQ-tree (`\textsc{leaf}(T)`). -/
@[expose] def leavesList : PQTree α → List α
  | .leaf a => [a]
  | .pNode cs => leavesListAll cs
  | .qNode cs => leavesListAll cs
where
  /-- Helper collecting leaves across a list of child subtrees. -/
  leavesListAll : List (PQTree α) → List α
    | [] => []
    | c :: cs => c.leavesList ++ leavesListAll cs

theorem leavesListAll_eq_flatMap (cs : List (PQTree α)) :
    leavesList.leavesListAll cs = cs.flatMap leavesList := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [leavesList.leavesListAll, ih]

@[simp]
theorem leavesList_leaf (a : α) : (leaf a).leavesList = [a] := rfl

theorem leavesList_pNode (cs : List (PQTree α)) :
    (pNode cs).leavesList = cs.flatMap leavesList :=
  leavesListAll_eq_flatMap cs

theorem leavesList_qNode (cs : List (PQTree α)) :
    (qNode cs).leavesList = cs.flatMap leavesList :=
  leavesListAll_eq_flatMap cs

/-- Relabel every leaf of a PQ-tree by a function `f : α → β`. -/
@[expose] def map (f : α → β) : PQTree α → PQTree β
  | .leaf a => .leaf (f a)
  | .pNode cs => .pNode (mapList f cs)
  | .qNode cs => .qNode (mapList f cs)
where
  /-- Helper mapping `f` over a list of child subtrees. -/
  mapList (f : α → β) : List (PQTree α) → List (PQTree β)
    | [] => []
    | c :: cs => c.map f :: mapList f cs

theorem mapList_eq_map (f : α → β) (cs : List (PQTree α)) :
    map.mapList f cs = cs.map (map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [map.mapList, ih]

@[simp]
theorem map_leaf (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := rfl

theorem map_pNode (f : α → β) (cs : List (PQTree α)) :
    (pNode cs).map f = pNode (cs.map (map f)) := by
  simp [map, mapList_eq_map]

theorem map_qNode (f : α → β) (cs : List (PQTree α)) :
    (qNode cs).map f = qNode (cs.map (map f)) := by
  simp [map, mapList_eq_map]

theorem leavesList_map (f : α → β) : ∀ T : PQTree α, (T.map f).leavesList = T.leavesList.map f
  | .leaf a => rfl
  | .pNode cs => by
    rw [map_pNode, leavesList_pNode, leavesList_pNode, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun c hc ↦ leavesList_map f c
  | .qNode cs => by
    rw [map_qNode, leavesList_qNode, leavesList_qNode, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun c hc ↦ leavesList_map f c
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic

/-- A PQ-tree is proper when every internal P-node or Q-node has at least 2 children (standard
PQ-tree contraction condition ensuring no empty or unary internal nodes). -/
@[expose] def Proper : PQTree α → Prop
  | .leaf _ => True
  | .pNode cs => 2 ≤ cs.length ∧ ProperAll cs
  | .qNode cs => 2 ≤ cs.length ∧ ProperAll cs
where
  /-- Helper requiring `Proper` for every child in a list. -/
  ProperAll : List (PQTree α) → Prop
    | [] => True
    | c :: cs => c.Proper ∧ ProperAll cs

theorem properAll_iff (cs : List (PQTree α)) :
    Proper.ProperAll cs ↔ ∀ c ∈ cs, c.Proper := by
  induction cs with
  | nil => simp [Proper.ProperAll]
  | cons c cs ih => simp [Proper.ProperAll, ih]

theorem proper_pNode_iff (cs : List (PQTree α)) :
    (pNode cs).Proper ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.Proper := by
  simp [Proper, properAll_iff]

theorem proper_qNode_iff (cs : List (PQTree α)) :
    (qNode cs).Proper ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.Proper := by
  simp [Proper, properAll_iff]

/-- A PQ-tree is valid when it is proper and its leaves are pairwise distinct
(`arXiv:2206.08631`, Section 4.4, line 384). -/
@[expose] def Valid (T : PQTree α) : Prop :=
  T.Proper ∧ T.leavesList.Nodup

theorem Proper.leavesList_nonempty : ∀ {T : PQTree α}, T.Proper → T.leavesList ≠ []
  | .leaf _, _ => List.cons_ne_nil _ _
  | .pNode [], h => by simp [Proper] at h
  | .pNode (c :: rest), h => by
    rw [proper_pNode_iff] at h
    rw [leavesList_pNode, List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Proper.leavesList_nonempty (h.2 c (by simp))) _
  | .qNode [], h => by simp [Proper] at h
  | .qNode (c :: rest), h => by
    rw [proper_qNode_iff] at h
    rw [leavesList_qNode, List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Proper.leavesList_nonempty (h.2 c (by simp))) _
termination_by T => sizeOf T
decreasing_by
  all_goals decreasing_tactic

theorem Proper.leavesList_length_pos {T : PQTree α} (h : T.Proper) :
    0 < T.leavesList.length :=
  List.length_pos_iff.2 h.leavesList_nonempty

theorem Proper.map {f : α → β} : ∀ {T : PQTree α}, T.Proper → (T.map f).Proper
  | .leaf _, _ => trivial
  | .pNode cs, h => by
    rw [proper_pNode_iff] at h
    rw [map_pNode, proper_pNode_iff]
    refine ⟨by simpa using h.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact Proper.map (h.2 c hc)
  | .qNode cs, h => by
    rw [proper_qNode_iff] at h
    rw [map_qNode, proper_qNode_iff]
    refine ⟨by simpa using h.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact Proper.map (h.2 c hc)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic

theorem Valid.map_of_injective {f : α → β} (hf : Function.Injective f) {T : PQTree α}
    (h : T.Valid) : (T.map f).Valid :=
  ⟨h.1.map, by rw [leavesList_map]; exact h.2.map hf⟩

theorem Valid.child_valid_of_pNode {cs : List (PQTree α)} (h : (pNode cs).Valid)
    {c : PQTree α} (hc : c ∈ cs) : c.Valid := by
  refine ⟨((proper_pNode_iff cs).1 h.1).2 c hc, ?_⟩
  have hnd := h.2
  rw [leavesList_pNode] at hnd
  exact (List.nodup_flatMap.1 hnd).1 c hc

theorem Valid.child_valid_of_qNode {cs : List (PQTree α)} (h : (qNode cs).Valid)
    {c : PQTree α} (hc : c ∈ cs) : c.Valid := by
  refine ⟨((proper_qNode_iff cs).1 h.1).2 c hc, ?_⟩
  have hnd := h.2
  rw [leavesList_qNode] at hnd
  exact (List.nodup_flatMap.1 hnd).1 c hc

theorem Valid.disjoint_children_pNode {cs : List (PQTree α)} (h : (pNode cs).Valid)
    {i j : Fin cs.length} (hne : i ≠ j) {a : α}
    (hi : a ∈ cs[i.val].leavesList) (hj : a ∈ cs[j.val].leavesList) : False := by
  have hnd := h.2
  rw [leavesList_pNode] at hnd
  have hpw := (List.nodup_flatMap.1 hnd).2
  have hdisj : List.Disjoint cs[i.val].leavesList cs[j.val].leavesList := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (List.pairwise_iff_getElem.1 hpw) i.val j.val i.isLt j.isLt hlt
    · exact ((List.pairwise_iff_getElem.1 hpw) j.val i.val j.isLt i.isLt hgt).symm
  exact hdisj hi hj

theorem Valid.disjoint_children_qNode {cs : List (PQTree α)} (h : (qNode cs).Valid)
    {i j : Fin cs.length} (hne : i ≠ j) {a : α}
    (hi : a ∈ cs[i.val].leavesList) (hj : a ∈ cs[j.val].leavesList) : False := by
  have hnd := h.2
  rw [leavesList_qNode] at hnd
  have hpw := (List.nodup_flatMap.1 hnd).2
  have hdisj : List.Disjoint cs[i.val].leavesList cs[j.val].leavesList := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (List.pairwise_iff_getElem.1 hpw) i.val j.val i.isLt j.isLt hlt
    · exact ((List.pairwise_iff_getElem.1 hpw) j.val i.val j.isLt i.isLt hgt).symm
  exact hdisj hi hj

/-! ### Maximum graph-theoretic tree degree -/

/-- Maximum degree of any node inside a non-root subtree `T` (counting the parent edge of `T`'s
root as well as all children edges). -/
@[expose] def maxSubtreeDegree : PQTree α → ℕ
  | .leaf _ => 1
  | .pNode cs => max (cs.length + 1) (maxList cs)
  | .qNode cs => max (cs.length + 1) (maxList cs)
where
  /-- Helper computing the maximum of `maxSubtreeDegree` over a list of children. -/
  maxList : List (PQTree α) → ℕ
    | [] => 0
    | c :: cs => max c.maxSubtreeDegree (maxList cs)

/-- Maximum graph-theoretic degree of a rooted PQ-tree `T` (`arXiv:2206.08631`, Section 4.4):
the root has degree `cs.length` (or `0` for a single leaf), and every non-root node has degree
`1 + (number of children)`. -/
@[expose] def maxDegree : PQTree α → ℕ
  | .leaf _ => 0
  | .pNode cs => max cs.length (maxSubtreeDegree.maxList cs)
  | .qNode cs => max cs.length (maxSubtreeDegree.maxList cs)

theorem maxList_ge_of_mem {cs : List (PQTree α)} {c : PQTree α} (hc : c ∈ cs) :
    c.maxSubtreeDegree ≤ maxSubtreeDegree.maxList cs := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [maxSubtreeDegree.maxList]
    rcases List.mem_cons.1 hc with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

theorem maxDegree_le_maxSubtreeDegree : ∀ T : PQTree α, T.maxDegree ≤ T.maxSubtreeDegree
  | .leaf _ => Nat.zero_le 1
  | .pNode _ => max_le_max (Nat.le_succ _) le_rfl
  | .qNode _ => max_le_max (Nat.le_succ _) le_rfl

theorem maxSubtreeDegree_le_maxDegree_add_one :
    ∀ T : PQTree α, T.maxSubtreeDegree ≤ T.maxDegree + 1
  | .leaf _ => le_rfl
  | .pNode _ => max_le (Nat.add_le_add_right (le_max_left _ _) 1)
      ((le_max_right _ _).trans (Nat.le_succ _))
  | .qNode _ => max_le (Nat.add_le_add_right (le_max_left _ _) 1)
      ((le_max_right _ _).trans (Nat.le_succ _))

theorem maxSubtreeDegree_map (f : α → β) :
    ∀ T : PQTree α, (T.map f).maxSubtreeDegree = T.maxSubtreeDegree
  | .leaf _ => rfl
  | .pNode cs => by
    rw [map_pNode, maxSubtreeDegree, maxSubtreeDegree, List.length_map]
    congr 1
    exact maxList_map f cs fun c hc ↦ maxSubtreeDegree_map f c
  | .qNode cs => by
    rw [map_qNode, maxSubtreeDegree, maxSubtreeDegree, List.length_map]
    congr 1
    exact maxList_map f cs fun c hc ↦ maxSubtreeDegree_map f c
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic
where
  maxList_map (f : α → β) (cs : List (PQTree α))
      (h : ∀ c ∈ cs, (c.map f).maxSubtreeDegree = c.maxSubtreeDegree) :
      maxSubtreeDegree.maxList (cs.map (map f)) = maxSubtreeDegree.maxList cs := by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.map_cons, maxSubtreeDegree.maxList]
      rw [h c (by simp), ih fun x hx ↦ h x (by simp [hx])]

theorem maxDegree_map (f : α → β) :
    ∀ T : PQTree α, (T.map f).maxDegree = T.maxDegree
  | .leaf _ => rfl
  | .pNode cs => by
    rw [map_pNode, maxDegree, maxDegree, List.length_map]
    congr 1
    exact maxSubtreeDegree_map.maxList_map f cs fun c _ ↦ maxSubtreeDegree_map f c
  | .qNode cs => by
    rw [map_qNode, maxDegree, maxDegree, List.length_map]
    congr 1
    exact maxSubtreeDegree_map.maxList_map f cs fun c _ ↦ maxSubtreeDegree_map f c

/-! ### Represented permutation set `Π(T)` -/

/-- Inductive membership in the permutation set `Π(T)` represented by a PQ-tree `T`
(`arXiv:2206.08631`, Section 4.4, lines 387–394):
- `leaf a` yields `{[a]}`;
- `pNode cs` allows any permutation `σ` of its children `cs`;
- `qNode cs` allows only the left-to-right or right-to-left child ordering. -/
inductive MemPerms {α : Type*} : PQTree α → List α → Prop
  | leaf (a : α) : MemPerms (.leaf a) [a]
  | pNode (cs : List (PQTree α)) (σ : Equiv.Perm (Fin cs.length))
      (ls : Fin cs.length → List α)
      (hls : ∀ i, MemPerms (cs[i.val]'i.isLt) (ls i)) :
      MemPerms (.pNode cs) ((List.finRange cs.length).flatMap fun i ↦ ls (σ i))
  | qNode_fwd (cs : List (PQTree α)) (ls : Fin cs.length → List α)
      (hls : ∀ i, MemPerms (cs[i.val]'i.isLt) (ls i)) :
      MemPerms (.qNode cs) ((List.finRange cs.length).flatMap ls)
  | qNode_rev (cs : List (PQTree α)) (ls : Fin cs.length → List α)
      (hls : ∀ i, MemPerms (cs[i.val]'i.isLt) (ls i)) :
      MemPerms (.qNode cs) ((List.finRange cs.length).reverse.flatMap ls)

/-- The set `Π(T)` of leaf orderings represented by a PQ-tree `T`. -/
@[expose] def perms (T : PQTree α) : Set (List α) :=
  {L | MemPerms T L}

theorem mem_perms_iff {T : PQTree α} {L : List α} : L ∈ T.perms ↔ MemPerms T L := Iff.rfl

private theorem list_flatMap_finRange {γ : Type*} (cs : List γ) (f : γ → List α) :
    (List.finRange cs.length).flatMap (fun i ↦ f cs[i.val]) = cs.flatMap f := by
  have hmap : (List.finRange cs.length).map (fun i ↦ cs[i.val]) = cs := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  conv_rhs => rw [← hmap]
  rw [List.flatMap_map]

private theorem perm_flatMap_of_perm_indices {k : ℕ} {l₁ l₂ : List (Fin k)}
    (hp : l₁.Perm l₂) (f : Fin k → List α) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right _)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_flatMap_pointwise {γ : Type*} {l : List γ} {f g : γ → List α}
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (ih fun y hy ↦ h y (by simp [hy]))

/-- Every list `L ∈ Π(T)` is a permutation of `T.leavesList`. -/
theorem MemPerms.perm_leavesList {T : PQTree α} {L : List α} (h : MemPerms T L) :
    L.Perm T.leavesList := by
  induction h with
  | leaf a => exact List.Perm.refl _
  | pNode cs σ ls _ ih =>
    rw [leavesList_pNode, ← list_flatMap_finRange cs leavesList]
    have hperm_idx : ((List.finRange cs.length).map σ).Perm (List.finRange cs.length) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
        (List.nodup_finRange _)).2 fun j ↦ ?_
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm j, by simp⟩
    have h1 : ((List.finRange cs.length).flatMap fun i ↦ ls (σ i)).Perm
        ((List.finRange cs.length).flatMap ls) := by
      rw [← List.flatMap_map]
      exact perm_flatMap_of_perm_indices hperm_idx ls
    exact h1.trans (perm_flatMap_pointwise fun i _ ↦ ih i)
  | qNode_fwd cs ls _ ih =>
    rw [leavesList_qNode, ← list_flatMap_finRange cs leavesList]
    exact perm_flatMap_pointwise fun i _ ↦ ih i
  | qNode_rev cs ls _ ih =>
    rw [leavesList_qNode, ← list_flatMap_finRange cs leavesList]
    exact (perm_flatMap_of_perm_indices (List.reverse_perm _) ls).trans
      (perm_flatMap_pointwise fun i _ ↦ ih i)

theorem MemPerms.nonempty {T : PQTree α} {L : List α} (hT : T.Proper) (hL : MemPerms T L) :
    L ≠ [] := by
  intro hnil
  have hp := hL.perm_leavesList
  rw [hnil] at hp
  exact hT.leavesList_nonempty hp.nil_eq.symm

theorem MemPerms.mem_leavesList {T : PQTree α} {L : List α} (hL : MemPerms T L) {a : α}
    (ha : a ∈ L) : a ∈ T.leavesList :=
  hL.perm_leavesList.subset ha

theorem memPerms_leaf_iff {a : α} {L : List α} : MemPerms (.leaf a) L ↔ L = [a] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact MemPerms.leaf a

theorem MemPerms.map (f : α → β) {T : PQTree α} {L : List α} (h : MemPerms T L) :
    MemPerms (T.map f) (L.map f) := by
  induction h with
  | leaf a => exact MemPerms.leaf (f a)
  | pNode cs σ ls _ ih =>
    rw [map_pNode, List.map_flatMap]
    let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length := finCongr (List.length_map _).symm
    let σ' : Equiv.Perm (Fin (cs.map (PQTree.map f)).length) := (e.symm.trans σ).trans e
    let ls' : Fin (cs.map (PQTree.map f)).length → List β := fun i ↦ (ls (e.symm i)).map f
    have hls' : ∀ i, MemPerms ((cs.map (PQTree.map f))[i.val]'i.isLt) (ls' i) := fun i ↦ by
      have hget :
          (cs.map (PQTree.map f))[i.val]'i.isLt = (cs[(e.symm i).val]'(e.symm i).isLt).map f := by
        simp [e]
      rw [hget]
      exact ih (e.symm i)
    have hflat : (List.finRange cs.length).flatMap (fun i ↦ (ls (σ i)).map f) =
        (List.finRange (cs.map (PQTree.map f)).length).flatMap fun i ↦ ls' (σ' i) := by
      have hfr :
          List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
        apply List.ext_getElem (by simp)
        intro k hk _
        apply Fin.ext
        simp [e]
      rw [hfr, List.flatMap_map]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp [ls', σ']
    rw [hflat]
    exact MemPerms.pNode (cs.map (PQTree.map f)) σ' ls' hls'
  | qNode_fwd cs ls _ ih =>
    rw [map_qNode, List.map_flatMap]
    let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length := finCongr (List.length_map _).symm
    let ls' : Fin (cs.map (PQTree.map f)).length → List β := fun i ↦ (ls (e.symm i)).map f
    have hls' : ∀ i, MemPerms ((cs.map (PQTree.map f))[i.val]'i.isLt) (ls' i) := fun i ↦ by
      have hget :
          (cs.map (PQTree.map f))[i.val]'i.isLt = (cs[(e.symm i).val]'(e.symm i).isLt).map f := by
        simp [e]
      rw [hget]
      exact ih (e.symm i)
    have hflat : (List.finRange cs.length).flatMap (fun i ↦ (ls i).map f) =
        (List.finRange (cs.map (PQTree.map f)).length).flatMap ls' := by
      have hfr :
          List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
        apply List.ext_getElem (by simp)
        intro k hk _
        apply Fin.ext
        simp [e]
      rw [hfr, List.flatMap_map]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp [ls']
    rw [hflat]
    exact MemPerms.qNode_fwd (cs.map (PQTree.map f)) ls' hls'
  | qNode_rev cs ls _ ih =>
    rw [map_qNode, List.map_flatMap]
    let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length := finCongr (List.length_map _).symm
    let ls' : Fin (cs.map (PQTree.map f)).length → List β := fun i ↦ (ls (e.symm i)).map f
    have hls' : ∀ i, MemPerms ((cs.map (PQTree.map f))[i.val]'i.isLt) (ls' i) := fun i ↦ by
      have hget :
          (cs.map (PQTree.map f))[i.val]'i.isLt = (cs[(e.symm i).val]'(e.symm i).isLt).map f := by
        simp [e]
      rw [hget]
      exact ih (e.symm i)
    have hflat : (List.finRange cs.length).reverse.flatMap (fun i ↦ (ls i).map f) =
        (List.finRange (cs.map (PQTree.map f)).length).reverse.flatMap ls' := by
      have hfr :
          List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
        apply List.ext_getElem (by simp)
        intro k hk _
        apply Fin.ext
        simp [e]
      rw [hfr, ← List.map_reverse, List.flatMap_map]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp [ls']
    rw [hflat]
    exact MemPerms.qNode_rev (cs.map (PQTree.map f)) ls' hls'

theorem memPerms_map_iff_of_injective {f : α → β} (hf : Function.Injective f) :
    ∀ {T : PQTree α} {L : List β},
      MemPerms (T.map f) L ↔ ∃ L₀ : List α, MemPerms T L₀ ∧ L = L₀.map f
  | .leaf a, L => by
    constructor
    · intro h
      rw [map_leaf, memPerms_leaf_iff] at h
      exact ⟨[a], MemPerms.leaf a, h⟩
    · rintro ⟨L₀, h₀, rfl⟩
      exact h₀.map f
  | .pNode cs, L => by
    constructor
    · intro h
      rw [map_pNode] at h
      cases h with
      | pNode _ σ' ls' hls' =>
        let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length :=
          finCongr (List.length_map _).symm
        have hex : ∀ i : Fin cs.length, ∃ L₀ : List α,
            MemPerms (cs[i.val]'i.isLt) L₀ ∧ ls' (e i) = L₀.map f := fun i ↦ by
          have hi := hls' (e i)
          have hget :
              (cs.map (PQTree.map f))[(e i).val]'(e i).isLt = (cs[i.val]'i.isLt).map f := by
            simp [e]
          rw [hget] at hi
          exact (memPerms_map_iff_of_injective hf).1 hi
        choose ls hls hls_eq using hex
        let σ : Equiv.Perm (Fin cs.length) := (e.trans σ').trans e.symm
        refine ⟨(List.finRange cs.length).flatMap fun i ↦ ls (σ i),
          MemPerms.pNode cs σ ls hls, ?_⟩
        rw [List.map_flatMap]
        have hfr :
            List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
          apply List.ext_getElem (by simp)
          intro k hk _
          apply Fin.ext
          simp [e]
        rw [hfr, List.flatMap_map]
        refine List.flatMap_congr fun i _ ↦ ?_
        have hσ : e (σ i) = σ' (e i) := by simp [σ]
        rw [← hls_eq (σ i), hσ]
    · rintro ⟨L₀, h₀, rfl⟩
      exact h₀.map f
  | .qNode cs, L => by
    constructor
    · intro h
      rw [map_qNode] at h
      cases h with
      | qNode_fwd _ ls' hls' =>
        let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length :=
          finCongr (List.length_map _).symm
        have hex : ∀ i : Fin cs.length, ∃ L₀ : List α,
            MemPerms (cs[i.val]'i.isLt) L₀ ∧ ls' (e i) = L₀.map f := fun i ↦ by
          have hi := hls' (e i)
          have hget :
              (cs.map (PQTree.map f))[(e i).val]'(e i).isLt = (cs[i.val]'i.isLt).map f := by
            simp [e]
          rw [hget] at hi
          exact (memPerms_map_iff_of_injective hf).1 hi
        choose ls hls hls_eq using hex
        refine ⟨(List.finRange cs.length).flatMap ls, MemPerms.qNode_fwd cs ls hls, ?_⟩
        rw [List.map_flatMap]
        have hfr :
            List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
          apply List.ext_getElem (by simp)
          intro k hk _
          apply Fin.ext
          simp [e]
        rw [hfr, List.flatMap_map]
        refine List.flatMap_congr fun i _ ↦ (hls_eq i)
      | qNode_rev _ ls' hls' =>
        let e : Fin cs.length ≃ Fin (cs.map (PQTree.map f)).length :=
          finCongr (List.length_map _).symm
        have hex : ∀ i : Fin cs.length, ∃ L₀ : List α,
            MemPerms (cs[i.val]'i.isLt) L₀ ∧ ls' (e i) = L₀.map f := fun i ↦ by
          have hi := hls' (e i)
          have hget :
              (cs.map (PQTree.map f))[(e i).val]'(e i).isLt = (cs[i.val]'i.isLt).map f := by
            simp [e]
          rw [hget] at hi
          exact (memPerms_map_iff_of_injective hf).1 hi
        choose ls hls hls_eq using hex
        refine ⟨(List.finRange cs.length).reverse.flatMap ls, MemPerms.qNode_rev cs ls hls, ?_⟩
        rw [List.map_flatMap]
        have hfr :
            List.finRange (cs.map (PQTree.map f)).length = (List.finRange cs.length).map e := by
          apply List.ext_getElem (by simp)
          intro k hk _
          apply Fin.ext
          simp [e]
        rw [hfr, ← List.map_reverse, List.flatMap_map]
        refine List.flatMap_congr fun i _ ↦ (hls_eq i)
    · rintro ⟨L₀, h₀, rfl⟩
      exact h₀.map f
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
    decreasing_tactic

/-! ### Exact LCA cross-pair counting identity -/

/-- Number of ordered pairs `(x, y)` of leaves lying in distinct children of `cs`. -/
@[expose] def nodeCrossPairs (cs : List (PQTree α)) : ℕ :=
  (cs.map fun c ↦ c.leavesList.length).sum ^ 2 - (cs.map fun c ↦ c.leavesList.length ^ 2).sum

/-- Sum of `nodeCrossPairs` over all internal nodes of `T`. -/
@[expose] def sumCrossPairs : PQTree α → ℕ
  | .leaf _ => 0
  | .pNode cs => sumCrossPairsAll cs + nodeCrossPairs cs
  | .qNode cs => sumCrossPairsAll cs + nodeCrossPairs cs
where
  /-- Helper summing `sumCrossPairs` across a list of child subtrees. -/
  sumCrossPairsAll : List (PQTree α) → ℕ
    | [] => 0
    | c :: cs => c.sumCrossPairs + sumCrossPairsAll cs

theorem sumCrossPairsAll_eq_sum (cs : List (PQTree α)) :
    sumCrossPairs.sumCrossPairsAll cs = (cs.map sumCrossPairs).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [sumCrossPairs.sumCrossPairsAll, ih]

theorem list_sum_sq_le_sq_sum : ∀ l : List ℕ, (l.map (· ^ 2)).sum ≤ l.sum ^ 2
  | [] => by simp
  | a :: t => by
    have ih := list_sum_sq_le_sq_sum t
    have hsq : (a + t.sum) ^ 2 = a ^ 2 + 2 * a * t.sum + t.sum ^ 2 := by ring
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sumCrossPairs_add_length_aux :
    ∀ T : PQTree α, T.sumCrossPairs + T.leavesList.length = T.leavesList.length ^ 2
  | .leaf _ => by simp [sumCrossPairs]
  | .pNode cs => by
    have hlen : (pNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
      rw [leavesList_pNode, List.length_flatMap]
    have hsub : (cs.map sumCrossPairs).sum + (cs.map fun c ↦ c.leavesList.length).sum =
        (cs.map fun c ↦ c.leavesList.length ^ 2).sum := by
      exact list_aux cs fun c hc ↦ sumCrossPairs_add_length_aux c
    have hle : (cs.map fun c ↦ c.leavesList.length ^ 2).sum ≤
        (cs.map fun c ↦ c.leavesList.length).sum ^ 2 := by
      have := list_sum_sq_le_sq_sum (cs.map fun c ↦ c.leavesList.length)
      simpa [List.map_map, Function.comp_def] using this
    rw [sumCrossPairs, sumCrossPairsAll_eq_sum, nodeCrossPairs, hlen]
    omega
  | .qNode cs => by
    have hlen : (qNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
      rw [leavesList_qNode, List.length_flatMap]
    have hsub : (cs.map sumCrossPairs).sum + (cs.map fun c ↦ c.leavesList.length).sum =
        (cs.map fun c ↦ c.leavesList.length ^ 2).sum := by
      exact list_aux cs fun c hc ↦ sumCrossPairs_add_length_aux c
    have hle : (cs.map fun c ↦ c.leavesList.length ^ 2).sum ≤
        (cs.map fun c ↦ c.leavesList.length).sum ^ 2 := by
      have := list_sum_sq_le_sq_sum (cs.map fun c ↦ c.leavesList.length)
      simpa [List.map_map, Function.comp_def] using this
    rw [sumCrossPairs, sumCrossPairsAll_eq_sum, nodeCrossPairs, hlen]
    omega
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic
where
  list_aux (cs : List (PQTree α))
      (h : ∀ c ∈ cs, c.sumCrossPairs + c.leavesList.length = c.leavesList.length ^ 2) :
      (cs.map sumCrossPairs).sum + (cs.map fun c ↦ c.leavesList.length).sum =
        (cs.map fun c ↦ c.leavesList.length ^ 2).sum := by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hc := h c (by simp)
      have hr := ih fun x hx ↦ h x (by simp [hx])
      omega

/-- Exact LCA pair-counting identity: summing ordered cross-child leaf pairs over all internal
nodes of a PQ-tree `T` yields `|leaf(T)| * (|leaf(T)| - 1)`. -/
theorem sumCrossPairs_add_length (T : PQTree α) :
    T.sumCrossPairs + T.leavesList.length = T.leavesList.length ^ 2 :=
  sumCrossPairs_add_length_aux T

theorem sumCrossPairs_le_sq (T : PQTree α) :
    T.sumCrossPairs ≤ T.leavesList.length ^ 2 := by
  have := sumCrossPairs_add_length T
  omega

/-- Reversing the child list preserves `nodeCrossPairs`. -/
theorem nodeCrossPairs_reverse (cs : List (PQTree α)) :
    nodeCrossPairs cs.reverse = nodeCrossPairs cs := by
  simp [nodeCrossPairs, List.map_reverse, List.sum_reverse]

/-- Recursive expansion of `sumCrossPairs` on a Q-node. -/
theorem sumCrossPairs_qNode (cs : List (PQTree α)) :
    (qNode cs).sumCrossPairs = nodeCrossPairs cs + (cs.map sumCrossPairs).sum := by
  simp [sumCrossPairs, sumCrossPairsAll_eq_sum, Nat.add_comm]

/-- Recursive expansion of `sumCrossPairs` on a P-node. -/
theorem sumCrossPairs_pNode (cs : List (PQTree α)) :
    (pNode cs).sumCrossPairs = nodeCrossPairs cs + (cs.map sumCrossPairs).sum := by
  simp [sumCrossPairs, sumCrossPairsAll_eq_sum, Nat.add_comm]

/-- Algebraic expression of `nodeCrossPairs cs` as a Finset double sum over distinct children. -/
theorem nodeCrossPairs_eq_fin_sum (cs : List (PQTree α)) :
    nodeCrossPairs cs =
      ∑ i : Fin cs.length, ∑ j ∈ Finset.univ.erase i,
        cs[i.val].leavesList.length * cs[j.val].leavesList.length := by
  have hsum_list : ∀ f : PQTree α → ℕ,
      (cs.map f).sum = ∑ i : Fin cs.length, f cs[i.val] := fun f ↦ by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]
  rw [nodeCrossPairs, hsum_list (fun c ↦ c.leavesList.length),
    hsum_list (fun c ↦ c.leavesList.length ^ 2)]
  have hexpand :
      (∑ i : Fin cs.length, cs[i.val].leavesList.length) ^ 2 =
        (∑ i : Fin cs.length, cs[i.val].leavesList.length ^ 2) +
          ∑ i : Fin cs.length, ∑ j ∈ Finset.univ.erase i,
            cs[i.val].leavesList.length * cs[j.val].leavesList.length := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  omega

theorem length_le_nodeCrossPairs {cs : List (PQTree α)} (hlen : 2 ≤ cs.length)
    (hprop : ∀ c ∈ cs, c.Proper) : cs.length ≤ nodeCrossPairs cs := by
  rw [nodeCrossPairs_eq_fin_sum]
  have hterm : ∀ i : Fin cs.length,
      1 ≤ ∑ j ∈ Finset.univ.erase i, cs[i.val].leavesList.length * cs[j.val].leavesList.length := by
    intro i
    have hne : (Finset.univ.erase i : Finset (Fin cs.length)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard := congrArg Finset.card hempty
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at hcard
      omega
    obtain ⟨j, hj⟩ := hne
    have h1 : 1 ≤ cs[i.val].leavesList.length :=
      (hprop _ (List.getElem_mem i.isLt)).leavesList_length_pos
    have h2 : 1 ≤ cs[j.val].leavesList.length :=
      (hprop _ (List.getElem_mem j.isLt)).leavesList_length_pos
    have hmul : 1 ≤ cs[i.val].leavesList.length * cs[j.val].leavesList.length := by nlinarith
    exact hmul.trans (Finset.single_le_sum
      (f := fun k : Fin cs.length ↦ cs[i.val].leavesList.length * cs[k.val].leavesList.length)
      (fun _ _ ↦ Nat.zero_le _) hj)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simpa using hsum

/-! ### Theorem 2 augmentation `T'` (`arXiv:2206.08631`, Section 4.4, lines 415–418) -/

/-- The augmented PQ-tree `T'` of Theorem 2 (`arXiv:2206.08631`, Section 4.4, line 416):
a P-node with two children, the dummy zero-column leaf `Fin.last n` and `T` embedded into
`Fin (n + 1)` via `Fin.castSucc`. -/
@[expose] def augmentPQTree {n : ℕ} (T : PQTree (Fin n)) : PQTree (Fin (n + 1)) :=
  .pNode [.leaf (Fin.last n), T.map Fin.castSucc]

theorem augmentPQTree_valid {n : ℕ} {T : PQTree (Fin n)} (hT : T.Valid) :
    (augmentPQTree T).Valid := by
  refine ⟨?_, ?_⟩
  · rw [augmentPQTree, proper_pNode_iff]
    refine ⟨by simp, fun c hc ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact hT.1.map
  · rw [augmentPQTree, leavesList_pNode]
    simp only [List.flatMap_cons, List.flatMap_nil, leavesList_leaf, List.append_nil,
      List.singleton_append, List.nodup_cons, leavesList_map, List.mem_map]
    refine ⟨?_, hT.2.map (Fin.castSucc_injective n)⟩
    rintro ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx

theorem augmentPQTree_leavesList_perm {n : ℕ} {T : PQTree (Fin n)}
    (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) :
    (augmentPQTree T).leavesList.Perm (List.finRange (n + 1)) := by
  have hnd := (augmentPQTree_valid hT).2
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange (n + 1))).2 fun y ↦ ?_
  simp only [List.mem_finRange, iff_true, augmentPQTree, leavesList_pNode, List.flatMap_cons,
    List.flatMap_nil, leavesList_leaf, List.append_nil, List.singleton_append, List.mem_cons,
    leavesList_map, List.mem_map]
  refine Fin.lastCases (Or.inl rfl) (fun x ↦ Or.inr ⟨x, hcov x, rfl⟩) y

theorem augmentPQTree_maxDegree_le {n : ℕ} (T : PQTree (Fin n)) :
    (augmentPQTree T).maxDegree ≤ max 2 (T.maxDegree + 1) := by
  rw [augmentPQTree, maxDegree]
  simp only [List.length_cons, List.length_nil, maxSubtreeDegree.maxList, maxSubtreeDegree,
    maxSubtreeDegree_map]
  have h1 := maxSubtreeDegree_le_maxDegree_add_one T
  omega

theorem two_pow_augmentPQTree_maxDegree_le {n : ℕ} (T : PQTree (Fin n)) :
    2 ^ (augmentPQTree T).maxDegree ≤ 4 * 2 ^ T.maxDegree := by
  have hdeg := augmentPQTree_maxDegree_le T
  by_cases h0 : T.maxDegree = 0
  · have hle2 : (augmentPQTree T).maxDegree ≤ 2 := by omega
    have hpow : 2 ^ (augmentPQTree T).maxDegree ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle2
    simpa [h0] using hpow
  · have hle : (augmentPQTree T).maxDegree ≤ T.maxDegree + 1 := by omega
    have hpow : 2 ^ (augmentPQTree T).maxDegree ≤ 2 ^ (T.maxDegree + 1) :=
      Nat.pow_le_pow_right (by omega) hle
    rw [pow_succ] at hpow
    omega

/-- Exact characterization of `Π(T')` (`arXiv:2206.08631`, Theorem 2): every leaf ordering in
`Π(augmentPQTree T)` places the dummy column `Fin.last n` either immediately before or immediately
after an ordering in `Π(T)`. -/
theorem augmentPQTree_memPerms_iff {n : ℕ} (T : PQTree (Fin n)) (L : List (Fin (n + 1))) :
    MemPerms (augmentPQTree T) L ↔
      ∃ L₀ : List (Fin n), MemPerms T L₀ ∧
        (L = Fin.last n :: L₀.map Fin.castSucc ∨ L = L₀.map Fin.castSucc ++ [Fin.last n]) := by
  constructor
  · intro h
    unfold augmentPQTree at h
    cases h with
    | pNode _ σ ls hls =>
      have h0 : ls 0 = [Fin.last n] := memPerms_leaf_iff.1 (hls 0)
      have h1_mem : MemPerms (T.map Fin.castSucc) (ls 1) := hls 1
      obtain ⟨L₀, hL₀, h1⟩ := (memPerms_map_iff_of_injective (Fin.castSucc_injective n)).1 h1_mem
      have hfr : List.finRange 2 = [0, 1] := by decide
      have hflat : (List.finRange [leaf (Fin.last n), T.map Fin.castSucc].length).flatMap
          (fun i ↦ ls (σ i)) = ls (σ 0) ++ ls (σ 1) := by
        change (List.finRange 2).flatMap (fun i ↦ ls (σ i)) = _
        rw [hfr]; simp
      rw [hflat]
      refine ⟨L₀, hL₀, ?_⟩
      have hlen2 : [leaf (Fin.last n), T.map Fin.castSucc].length = 2 := rfl
      have hne10 : (1 : Fin [leaf (Fin.last n), T.map Fin.castSucc].length) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      by_cases hσ0 : σ 0 = 0
      · have hσ1 : σ 1 = 1 := by
          have hne : σ 1 ≠ 0 := fun h ↦ hne10 (σ.injective (h.trans hσ0.symm))
          have hlt : (σ 1).val < 2 := hlen2 ▸ (σ 1).isLt
          have hne' : (σ 1).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
          exact Fin.ext (by change (σ 1).val = 1; omega)
        rw [hσ0, hσ1, h0, h1]
        exact Or.inl rfl
      · have hσ0' : σ 0 = 1 := by
          have hlt : (σ 0).val < 2 := hlen2 ▸ (σ 0).isLt
          have hne' : (σ 0).val ≠ 0 := fun hv ↦ hσ0 (Fin.ext hv)
          exact Fin.ext (by change (σ 0).val = 1; omega)
        have hσ1 : σ 1 = 0 := by
          have hne : σ 1 ≠ 1 := fun h ↦ hne10 (σ.injective (h.trans hσ0'.symm))
          have hlt : (σ 1).val < 2 := hlen2 ▸ (σ 1).isLt
          have hne' : (σ 1).val ≠ 1 := fun hv ↦ hne (Fin.ext hv)
          exact Fin.ext (by change (σ 1).val = 0; omega)
        rw [hσ0', hσ1, h0, h1]
        exact Or.inr rfl
  · rintro ⟨L₀, hL₀, rfl | rfl⟩
    · let ls : Fin 2 → List (Fin (n + 1)) := ![ [Fin.last n], L₀.map Fin.castSucc ]
      have hls : ∀ i : Fin 2, MemPerms ([leaf (Fin.last n), T.map Fin.castSucc][i.val]'i.isLt)
          (ls i) := fun i ↦ by
        fin_cases i
        · exact MemPerms.leaf (Fin.last n)
        · exact hL₀.map Fin.castSucc
      have h := MemPerms.pNode [leaf (Fin.last n), T.map Fin.castSucc] 1 ls hls
      have hfr : List.finRange 2 = [0, 1] := by decide
      simpa [augmentPQTree, hfr, ls] using h
    · let ls : Fin 2 → List (Fin (n + 1)) := ![ [Fin.last n], L₀.map Fin.castSucc ]
      have hls : ∀ i : Fin 2, MemPerms ([leaf (Fin.last n), T.map Fin.castSucc][i.val]'i.isLt)
          (ls i) := fun i ↦ by
        fin_cases i
        · exact MemPerms.leaf (Fin.last n)
        · exact hL₀.map Fin.castSucc
      have h := MemPerms.pNode [leaf (Fin.last n), T.map Fin.castSucc] (Equiv.swap 0 1) ls hls
      have hfr : List.finRange 2 = [0, 1] := by decide
      simpa [augmentPQTree, hfr, ls] using h

end PQTree

end Papers.arxiv_2206_08631
