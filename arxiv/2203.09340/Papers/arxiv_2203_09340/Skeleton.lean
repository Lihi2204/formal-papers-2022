module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2203_09340.FiniteTrees

import Mathlib.Data.List.OfFn

/-!
# Infinite Skeleton `T`, Node Classification, Pruning, and Pre-Order Traversal

Lean 4 formalization of the infinite skeleton `T[a]`, node types, special nodes, sub-skeletons,
perfection, leaf-recursive pruning, child counts, and pre-order traversal (`def:type`,
`def:special`, `def:subtree`, `def:stree`, `def:t`, `prop:tperf`, `prop:tlr`, `prop:tchildcount`,
and Subsection 1.1 preorder enumeration) from `TreeStuff.tex` (lines 183–250 and 392–491) of
Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
(`arXiv:2203.09340v2`).

## Main declarations

* `SkeletonNode`, `SkeletonNode.special`,
  `SkeletonNode.subskeletonIndex`, `SkeletonNode.level`,
  `SkeletonNode.isLeaf`, `SkeletonNode.isSpecial`,
  `SkeletonNode.isSupernode`, `SkeletonNode.isRegular`,
  `SkeletonNode.nodeType`, `SkeletonNode.parent`,
  `SkeletonNode.children`, `SkeletonNode.IsAncestor`:
  infinite skeleton `T[a]`, node classification, types, special nodes, sub-skeletons, and
  ancestry.
* `SkeletonNode.isLeaf_iff_level_eq_zero`,
  `SkeletonNode.supernode_children_length`,
  `SkeletonNode.regular_children_length`,
  `SkeletonNode.pruneSkeletonEquiv`: perfection (`prop:tperf`), child counts
  (`prop:tchildcount`), and leaf-recursive pruning equivalence (`prop:tlr`).
* `SkeletonNode.preOrderCmp`, `SkeletonNode.instLinearOrder`,
  `SkeletonNode.subskeletonNodes`, `SkeletonNode.prefixNodes`:
  computable pre-order traversal and sub-skeleton enumeration on `SkeletonNode a`.

## Source correspondence

* Subsection 1.1 (`ss:tree`, lines 183–250): `SkeletonNode.nodeType` (`def:type`),
  `SkeletonNode.isSpecial` (`def:special`),
  `SkeletonNode.IsAncestor` (`def:subtree`),
  `SkeletonNode.subskeletonIndex` (`def:stree`),
  `SkeletonNode.instLinearOrder`,
  `SkeletonNode.subskeletonNodes`.
* Subsection 2.2 (`ss:treerec`, lines 392–491): `SkeletonNode` (`def:t`),
  `SkeletonNode.isLeaf_iff_level_eq_zero` (`prop:tperf`),
  `SkeletonNode.pruneSkeletonEquiv` (`prop:tlr`),
  `SkeletonNode.supernode_children_length`,
  `SkeletonNode.regular_children_length` (`prop:tchildcount`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

/-! ### 1. Infinite Skeleton `T` (`def:type`, `def:special`, `def:stree`, `def:t`) -/

/-- A vertex of the infinite skeleton `T[a]` (`def:t`): either the leftmost leaf `leaf0` at
level `0`, the `(m + 1)`-th supernode `supernode m` at level `m + 1`, or a vertex at `path` inside
the `r`-th copy (`0 ≤ r < Λ - 1`) of `T_m` attached below `supernode m`. -/
inductive SkeletonNode (a : LinearRecSpec) : Type
  | leaf0 : SkeletonNode a
  | supernode (m : ℕ) : SkeletonNode a
  | copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (path : List ℕ)
      (hpath : IsPath (finiteTree a m) path) : SkeletonNode a

namespace SkeletonNode

section StructureAndClass

variable {a : LinearRecSpec}

/-- Computable boolean equality on `SkeletonNode a`. -/
def beq : SkeletonNode a → SkeletonNode a → Bool
  | .leaf0, .leaf0 => true
  | .supernode m₁, .supernode m₂ => m₁ == m₂
  | .copy m₁ r₁ p₁ _, .copy m₂ r₂ p₂ _ => m₁ == m₂ && r₁.1 == r₂.1 && p₁ == p₂
  | _, _ => false

/-- Boolean equality on `SkeletonNode a` coincides with propositional equality. -/
theorem beq_eq_true_iff (u v : SkeletonNode a) : beq u v = true ↔ u = v := by
  cases u <;> cases v <;> simp only [beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq,
    Bool.false_eq_true]
  · exact ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  · constructor
    · rintro ⟨⟨rfl, hr⟩, rfl⟩; congr; exact Fin.ext hr
    · intro h; cases h; simp

/-- Decidable structural equality on `SkeletonNode a`. -/
instance instDecidableEq : DecidableEq (SkeletonNode a) :=
  fun u v ↦ decidable_of_iff (beq u v = true) (beq_eq_true_iff u v)

/-- The `i`-th special node of `T[a]` (`def:special`): `leaf0` for `i = 0` and `supernode (i - 1)`
for `i ≥ 1`. -/
def special (a : LinearRecSpec) : ℕ → SkeletonNode a
  | 0 => .leaf0
  | m + 1 => .supernode m

@[simp] theorem special_zero (a : LinearRecSpec) : special a 0 = .leaf0 := rfl
@[simp] theorem special_succ (a : LinearRecSpec) (m : ℕ) : special a (m + 1) = .supernode m := rfl

/-- Sub-skeleton index of a node (`def:stree`): `0` for `leaf0`, and `m + 1` for `supernode m`
and all nodes inside its attached copies of `T_m`. -/
def subskeletonIndex : SkeletonNode a → ℕ
  | .leaf0 => 0
  | .supernode m => m + 1
  | .copy m _ _ _ => m + 1

@[simp] theorem subskeletonIndex_leaf0 : (leaf0 : SkeletonNode a).subskeletonIndex = 0 := rfl
@[simp] theorem subskeletonIndex_supernode (m : ℕ) :
    (supernode m : SkeletonNode a).subskeletonIndex = m + 1 := rfl
@[simp] theorem subskeletonIndex_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) : (copy m r p hp).subskeletonIndex = m + 1 := rfl
@[simp] theorem subskeletonIndex_special (a : LinearRecSpec) :
    ∀ i : ℕ, (special a i).subskeletonIndex = i
  | 0 => rfl
  | _ + 1 => rfl

/-- Level of a node above the bottom leaf level (`prop:tperf`). -/
def level : SkeletonNode a → ℕ
  | .leaf0 => 0
  | .supernode m => m + 1
  | .copy m _ p _ => m - p.length

@[simp] theorem level_leaf0 : (leaf0 : SkeletonNode a).level = 0 := rfl
@[simp] theorem level_supernode (m : ℕ) : (supernode m : SkeletonNode a).level = m + 1 := rfl
@[simp] theorem level_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) : (copy m r p hp).level = m - p.length := rfl
@[simp] theorem level_special (a : LinearRecSpec) : ∀ i : ℕ, (special a i).level = i
  | 0 => rfl
  | _ + 1 => rfl

/-- Leaf predicate on `SkeletonNode a`: `leaf0`, or a leaf inside a copy of `T_m`. -/
def isLeaf : SkeletonNode a → Prop
  | .leaf0 => True
  | .supernode _ => False
  | .copy m _ p _ => p.length = m

/-- Computable decidability of `SkeletonNode.isLeaf`. -/
instance instDecidablePredIsLeaf : DecidablePred (isLeaf (a := a))
  | .leaf0 => isTrue trivial
  | .supernode _ => isFalse id
  | .copy m _ p _ => inferInstanceAs (Decidable (p.length = m))

@[simp] theorem isLeaf_leaf0 : (leaf0 : SkeletonNode a).isLeaf ↔ True := Iff.rfl
@[simp] theorem isLeaf_supernode (m : ℕ) : (supernode m : SkeletonNode a).isLeaf ↔ False := Iff.rfl
@[simp] theorem isLeaf_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) : (copy m r p hp).isLeaf ↔ p.length = m := Iff.rfl

/-- Every leaf of `T[a]` lies at level `0`, and conversely (`prop:tperf`). -/
theorem isLeaf_iff_level_eq_zero (v : SkeletonNode a) : v.isLeaf ↔ v.level = 0 := by
  cases v with
  | leaf0 => simp
  | supernode m => simp
  | copy m r p hp =>
    have hle := length_le_height_of_isPath hp
    rw [height_finiteTree] at hle
    simp only [isLeaf_copy, level_copy]
    omega

/-- Special-node predicate (`def:special`): `leaf0` and every `supernode m`. -/
def isSpecial : SkeletonNode a → Prop
  | .leaf0 => True
  | .supernode _ => True
  | .copy _ _ _ _ => False

/-- Computable decidability of `SkeletonNode.isSpecial`. -/
instance instDecidablePredIsSpecial : DecidablePred (isSpecial (a := a))
  | .leaf0 => isTrue trivial
  | .supernode _ => isTrue trivial
  | .copy _ _ _ _ => isFalse id

@[simp] theorem isSpecial_leaf0 : (leaf0 : SkeletonNode a).isSpecial ↔ True := Iff.rfl
@[simp] theorem isSpecial_supernode (m : ℕ) :
    (supernode m : SkeletonNode a).isSpecial ↔ True := Iff.rfl
@[simp] theorem isSpecial_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) : (copy m r p hp).isSpecial ↔ False := Iff.rfl

/-- Characterization of `isSpecial`: `v` is special iff `v = special a i` for some `i`. -/
theorem isSpecial_iff_exists_special (v : SkeletonNode a) :
    v.isSpecial ↔ ∃ i : ℕ, v = special a i := by
  cases v with
  | leaf0 => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ trivial⟩
  | supernode m => exact ⟨fun _ ↦ ⟨m + 1, rfl⟩, fun _ ↦ trivial⟩
  | copy m r p hp =>
    refine ⟨False.elim, ?_⟩
    rintro ⟨i, hi⟩
    cases i <;> cases hi

/-- Supernode predicate: non-leaf special nodes (`supernode m`). -/
def isSupernode : SkeletonNode a → Prop
  | .supernode _ => True
  | _ => False

/-- Computable decidability of `SkeletonNode.isSupernode`. -/
instance instDecidablePredIsSupernode : DecidablePred (isSupernode (a := a))
  | .leaf0 => isFalse id
  | .supernode _ => isTrue trivial
  | .copy _ _ _ _ => isFalse id

@[simp] theorem isSupernode_leaf0 : (leaf0 : SkeletonNode a).isSupernode ↔ False := Iff.rfl
@[simp] theorem isSupernode_supernode (m : ℕ) :
    (supernode m : SkeletonNode a).isSupernode ↔ True := Iff.rfl
@[simp] theorem isSupernode_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) : (copy m r p hp).isSupernode ↔ False := Iff.rfl

/-- Regular-node predicate: neither a leaf nor a supernode. -/
def isRegular (v : SkeletonNode a) : Prop := ¬ v.isLeaf ∧ ¬ v.isSupernode

/-- Definitional characterization of `SkeletonNode.isRegular`. -/
theorem isRegular_iff (v : SkeletonNode a) : v.isRegular ↔ ¬ v.isLeaf ∧ ¬ v.isSupernode :=
  Iff.rfl

/-- Computable decidability of `SkeletonNode.isRegular`. -/
instance instDecidablePredIsRegular : DecidablePred (isRegular (a := a)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Disjoint three-way partition of `SkeletonNode a` into leaves, supernodes, and regular nodes. -/
theorem nodeCategory_trichotomy (v : SkeletonNode a) :
    (v.isLeaf ∧ ¬ v.isSupernode ∧ ¬ v.isRegular) ∨
      (¬ v.isLeaf ∧ v.isSupernode ∧ ¬ v.isRegular) ∨
      (¬ v.isLeaf ∧ ¬ v.isSupernode ∧ v.isRegular) := by
  by_cases hl : v.isLeaf <;> by_cases hs : v.isSupernode
  · cases v <;> simp at hl hs
  · exact Or.inl ⟨hl, hs, fun hr ↦ hr.1 hl⟩
  · exact Or.inr (Or.inl ⟨hl, hs, fun hr ↦ hr.2 hs⟩)
  · exact Or.inr (Or.inr ⟨hl, hs, ⟨hl, hs⟩⟩)

/-- Type of a node (`def:type`), i.e., its number of left siblings. -/
def nodeType : SkeletonNode a → ℕ
  | .leaf0 => 0
  | .supernode _ => 0
  | .copy _ r p _ =>
    match p.getLast? with
    | none => r.1 + 1
    | some idx => idx

@[simp] theorem nodeType_leaf0 : (leaf0 : SkeletonNode a).nodeType = 0 := rfl
@[simp] theorem nodeType_supernode (m : ℕ) : (supernode m : SkeletonNode a).nodeType = 0 := rfl
@[simp] theorem nodeType_copy_nil (m : ℕ) (r : Fin (a.totalLambda - 1)) :
    (copy m r [] (isPath_nil _)).nodeType = r.1 + 1 := rfl
@[simp] theorem nodeType_copy_append (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ) (i : ℕ)
    (hp : IsPath (finiteTree a m) (p ++ [i])) :
    (copy m r (p ++ [i]) hp).nodeType = i := by simp [nodeType]

/-- Parent of a node in the infinite skeleton `T[a]`. -/
def parent (a : LinearRecSpec) : SkeletonNode a → SkeletonNode a
  | .leaf0 => .supernode 0
  | .supernode m => .supernode (m + 1)
  | .copy m r p hp =>
    if p.isEmpty then .supernode m else .copy m r p.dropLast (isPath_dropLast hp)

@[simp] theorem parent_leaf0 : parent a .leaf0 = .supernode 0 := rfl
@[simp] theorem parent_supernode (m : ℕ) : parent a (.supernode m) = .supernode (m + 1) := rfl
@[simp] theorem parent_copy_nil (m : ℕ) (r : Fin (a.totalLambda - 1)) :
    parent a (.copy m r [] (isPath_nil _)) = .supernode m := rfl
@[simp] theorem parent_copy_append (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ) (i : ℕ)
    (hp : IsPath (finiteTree a m) (p ++ [i])) :
    parent a (.copy m r (p ++ [i]) hp) = .copy m r p (isPath_prefix hp) := by simp [parent]

/-- Moving to the parent increases `level` by `1`. -/
theorem level_parent (v : SkeletonNode a) : (parent a v).level = v.level + 1 := by
  cases v with
  | leaf0 => rfl
  | supernode m => rfl
  | copy m r p hp =>
    cases p with
    | nil => simp
    | cons x xs =>
      have hle := length_le_height_of_isPath hp
      rw [height_finiteTree, List.length_cons] at hle
      simp only [parent, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, level_copy,
        List.length_dropLast, List.length_cons]
      omega

/-- Ancestor relation (`def:subtree`): `u` is an ancestor of `v` if iterating `parent` reaches
`u`. -/
def IsAncestor (a : LinearRecSpec) (u v : SkeletonNode a) : Prop :=
  ∃ k : ℕ, (parent a)^[k] v = u

private theorem parent_iterate_special (a : LinearRecSpec) (i k : ℕ) :
    (parent a)^[k] (special a i) = special a (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show (parent a (special a i)) = special a (i + 1) by
      cases i <;> rfl, ih]
    congr 1; omega

private theorem subskeletonIndex_le_of_isAncestor {u v : SkeletonNode a}
    (h : IsAncestor a u v) : v.subskeletonIndex ≤ u.subskeletonIndex := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ w : SkeletonNode a, w.subskeletonIndex ≤ (parent a w).subskeletonIndex := by
      intro w; cases w with
      | leaf0 => simp
      | supernode => simp
      | copy m r p hp => cases p <;> simp [parent]
    exact ih.trans (hstep _)

private theorem isAncestor_self_copy_nil (a : LinearRecSpec) (m : ℕ)
    (r : Fin (a.totalLambda - 1)) :
    ∀ (p : List ℕ) (hp : IsPath (finiteTree a m) p),
      (parent a)^[p.length] (copy m r p hp) = copy m r [] (isPath_nil _) := by
  intro p hp
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q idx ih =>
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
      parent_copy_append]
    exact ih (isPath_prefix hp)

/-- The left subtree rooted at `special a i` consists precisely of nodes in sub-skeletons `≤ i`
(`def:subtree` and `def:stree`). -/
theorem isAncestor_special_iff_subskeletonIndex_le (a : LinearRecSpec) (i : ℕ)
    (v : SkeletonNode a) :
    IsAncestor a (special a i) v ↔ v.subskeletonIndex ≤ i := by
  constructor
  · intro h
    simpa [subskeletonIndex_special] using subskeletonIndex_le_of_isAncestor h
  · intro hle
    cases v with
    | leaf0 =>
      exact ⟨i, by simpa [special_zero] using parent_iterate_special a 0 i⟩
    | supernode m =>
      simp only [subskeletonIndex_supernode] at hle
      refine ⟨i - (m + 1), ?_⟩
      rw [← special_succ, parent_iterate_special]
      congr 1; omega
    | copy m r p hp =>
      simp only [subskeletonIndex_copy] at hle
      refine ⟨(i - (m + 1)) + (1 + p.length), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        isAncestor_self_copy_nil, parent_copy_nil, ← special_succ, parent_iterate_special]
      congr 1; omega

/-- A node is special iff it and all of its ancestors are Type `0` (`def:special`). -/
theorem isSpecial_iff_forall_parent_nodeType (v : SkeletonNode a) :
    v.isSpecial ↔ ∀ k : ℕ, ((parent a)^[k] v).nodeType = 0 := by
  constructor
  · intro hv k
    obtain ⟨i, rfl⟩ := (isSpecial_iff_exists_special v).mp hv
    rw [parent_iterate_special]
    cases (i + k) <;> rfl
  · intro h
    cases v with
    | leaf0 => trivial
    | supernode => trivial
    | copy m r p hp =>
      have h0 := h p.length
      rw [isAncestor_self_copy_nil] at h0
      simp at h0

/-- Direct children of a node in `T[a]`, ordered left to right. -/
def children (a : LinearRecSpec) : SkeletonNode a → List (SkeletonNode a)
  | .leaf0 => []
  | .supernode m =>
    special a m ::
      List.ofFn (fun r : Fin (a.totalLambda - 1) ↦ .copy m r [] (isPath_nil _))
  | .copy m r p hp =>
    let s := subtreeAt (finiteTree a m) p hp
    List.ofFn (fun i : Fin s.children.length ↦
      .copy m r (p ++ [i.1]) (isPath_append_singleton hp i.2))

@[simp] theorem children_leaf0 : (leaf0 : SkeletonNode a).children = [] := rfl

@[simp] theorem children_length_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) :
    (copy m r p hp).children.length = (subtreeAt (finiteTree a m) p hp).children.length := by
  simp [children]

/-- Every supernode has `Λ` children (`prop:tchildcount` part 1). -/
theorem supernode_children_length (a : LinearRecSpec) (m : ℕ) :
    (supernode m : SkeletonNode a).children.length = a.totalLambda := by
  have h2 := a.two_le_totalLambda
  simp only [children, List.length_cons, List.length_ofFn]
  omega

/-- Every supernode has `Λ` children (`prop:tchildcount` part 1, predicate form). -/
theorem isSupernode_children_length {v : SkeletonNode a} (hv : v.isSupernode) :
    v.children.length = a.totalLambda := by
  cases v with
  | leaf0 => simp at hv
  | supernode m => exact supernode_children_length a m
  | copy => simp at hv

/-- A node `u` appears in `v.children` iff `u.parent = v`. -/
theorem mem_children_iff_parent_eq (u v : SkeletonNode a) :
    u ∈ v.children ↔ parent a u = v := by
  constructor
  · intro hu
    cases v with
    | leaf0 => simp at hu
    | supernode m =>
      simp only [children, List.mem_cons, List.mem_ofFn] at hu
      rcases hu with rfl | ⟨r, rfl⟩
      · cases m <;> rfl
      · rfl
    | copy m r p hp =>
      simp only [children, List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      exact parent_copy_append m r p i.1 _
  · rintro rfl
    cases u with
    | leaf0 => simp [children]
    | supernode m => simp [children]
    | copy m r p hp =>
      induction p using List.reverseRecOn with
      | nil =>
        simp only [parent_copy_nil, children, List.mem_cons, List.mem_ofFn]
        exact Or.inr ⟨r, rfl⟩
      | append_singleton q idx _ =>
        obtain ⟨hq, hidx⟩ := lt_children_length_of_isPath_append_singleton hp
        rw [parent_copy_append]
        simp only [children, List.mem_ofFn]
        exact ⟨⟨idx, hidx⟩, rfl⟩

/-- Distance from a non-special node to its most recent non-Type-`0` ancestor
(`prop:tchildcount`). -/
def nonTypeZeroDist : SkeletonNode a → ℕ
  | .copy _ _ p _ => zeroTailLength p
  | _ => 0

@[simp]
theorem nonTypeZeroDist_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) :
    (copy m r p hp).nonTypeZeroDist = zeroTailLength p := rfl

private theorem nonTypeZeroDist_spec_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) :
    ∀ (p : List ℕ) (hp : IsPath (finiteTree a m) p),
      ((parent a)^[zeroTailLength p] (copy m r p hp)).nodeType ≠ 0 ∧
        ∀ k < zeroTailLength p, ((parent a)^[k] (copy m r p hp)).nodeType = 0 := by
  intro p hp
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton q idx ih =>
    cases idx with
    | zero =>
      rw [zeroTailLength_append_zero q]
      obtain ⟨ih_ne, ih_eq⟩ := ih (isPath_prefix hp)
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [Function.iterate_succ_apply, parent_copy_append]
        exact ih_ne
      · cases k with
        | zero => simp
        | succ k' =>
          rw [Function.iterate_succ_apply, parent_copy_append]
          exact ih_eq k' (by omega)
    | succ j =>
      rw [zeroTailLength_append_succ q j]
      simp

/-- For any non-special node `v`, `v.nonTypeZeroDist` is the exact minimal distance along `parent`
to a non-Type-`0` ancestor (`prop:tchildcount`). -/
theorem nonTypeZeroDist_spec {v : SkeletonNode a} (hv : ¬ v.isSpecial) :
    ((parent a)^[v.nonTypeZeroDist] v).nodeType ≠ 0 ∧
      ∀ k < v.nonTypeZeroDist, ((parent a)^[k] v).nodeType = 0 := by
  cases v with
  | leaf0 => exact absurd trivial hv
  | supernode => exact absurd trivial hv
  | copy m r p hp => exact nonTypeZeroDist_spec_copy m r p hp

/-- Every regular (non-leaf, non-supernode) node has `Λ_{j + 1}` children, where `j` is the
distance to its most recent non-Type-`0` ancestor (`prop:tchildcount` part 2). -/
theorem regular_children_length {v : SkeletonNode a} (hv : v.isRegular) :
    v.children.length = a.bigLambda (v.nonTypeZeroDist + 1) := by
  cases v with
  | leaf0 => exact absurd trivial hv.1
  | supernode => exact absurd trivial hv.2
  | copy m r p hp =>
    have hnl : ¬ (subtreeAt (finiteTree a m) p hp).IsLeaf := by
      rw [isLeaf_subtreeAt_finiteTree_iff]
      exact hv.1
    rw [children, List.length_ofFn, nonTypeZeroDist_copy]
    exact children_length_subtreeAt_finiteTree a m hp hnl

/-- Every node `u` is the `u.nodeType`-th child of `parent a u` (`def:type`). -/
theorem children_getElem_nodeType (u : SkeletonNode a) :
    (parent a u).children[u.nodeType]? = some u := by
  cases u with
  | leaf0 => simp [children]
  | supernode m => simp [children]
  | copy m r p hp =>
    induction p using List.reverseRecOn with
    | nil =>
      simp only [parent_copy_nil, nodeType_copy_nil, children, List.getElem?_cons_succ,
        List.getElem?_ofFn, r.2, ↓reduceDIte]
    | append_singleton q idx _ =>
      obtain ⟨hq, hidx⟩ := lt_children_length_of_isPath_append_singleton hp
      rw [parent_copy_append, nodeType_copy_append]
      simp only [children, List.getElem?_ofFn, hidx, ↓reduceDIte]

/-- Every node in `T[a]` has `nodeType < Λ`. -/
theorem nodeType_lt_totalLambda (u : SkeletonNode a) : u.nodeType < a.totalLambda := by
  have h2 := a.two_le_totalLambda
  cases u with
  | leaf0 => simpa using (by omega : 0 < a.totalLambda)
  | supernode => simpa using (by omega : 0 < a.totalLambda)
  | copy m r p hp =>
    induction p using List.reverseRecOn with
    | nil =>
      have := r.2
      simp only [nodeType_copy_nil]
      omega
    | append_singleton q idx _ =>
      obtain ⟨hq, hidx⟩ := lt_children_length_of_isPath_append_singleton hp
      rw [nodeType_copy_append]
      have hpar_reg : (copy m r q hq).isRegular := by
        refine ⟨?_, id⟩
        simp only [isLeaf_copy]
        have hle := length_le_height_of_isPath hp
        rw [height_finiteTree, List.length_append, List.length_singleton] at hle
        omega
      have hlen := regular_children_length hpar_reg
      rw [children, List.length_ofFn] at hlen
      have hle_tot : a.bigLambda ((copy m r q hq).nonTypeZeroDist + 1) ≤ a.totalLambda := by
        by_cases ho : (copy m r q hq).nonTypeZeroDist + 1 ≤ a.order
        · exact a.bigLambda_mono ho
        · rw [a.bigLambda_eq_totalLambda_of_le (by omega)]
      omega

end StructureAndClass

section Pruning

variable {a : LinearRecSpec}

/-- Inverse of leaf pruning on `T[a]` (`prop:tlr`): lifts each node up one level. -/
def unpruneNode (a : LinearRecSpec) : SkeletonNode a → SkeletonNode a
  | .leaf0 => .supernode 0
  | .supernode m => .supernode (m + 1)
  | .copy m r p hp => .copy (m + 1) r p (isPath_finiteTree_succ hp)

/-- Leaf-pruning map on non-leaf nodes of `T[a]` (`prop:tlr`), mapping leaves to `leaf0`. -/
def pruneNode (a : LinearRecSpec) : SkeletonNode a → SkeletonNode a
  | .leaf0 => .leaf0
  | .supernode 0 => .leaf0
  | .supernode (m + 1) => .supernode m
  | .copy 0 _ _ _ => .leaf0
  | .copy (m + 1) r p _hp =>
    if h : IsPath (finiteTree a m) p then .copy m r p h else .leaf0

@[simp] theorem unpruneNode_leaf0 (a : LinearRecSpec) :
    unpruneNode a .leaf0 = .supernode 0 := rfl
@[simp] theorem unpruneNode_supernode (a : LinearRecSpec) (m : ℕ) :
    unpruneNode a (.supernode m) = .supernode (m + 1) := rfl
@[simp] theorem unpruneNode_copy (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1))
    (p : List ℕ) (hp : IsPath (finiteTree a m) p) :
    unpruneNode a (.copy m r p hp) = .copy (m + 1) r p (isPath_finiteTree_succ hp) := rfl
@[simp] theorem pruneNode_leaf0 (a : LinearRecSpec) : pruneNode a .leaf0 = .leaf0 := rfl
@[simp] theorem pruneNode_supernode_zero (a : LinearRecSpec) :
    pruneNode a (.supernode 0) = .leaf0 := rfl
@[simp] theorem pruneNode_supernode_succ (a : LinearRecSpec) (m : ℕ) :
    pruneNode a (.supernode (m + 1)) = .supernode m := rfl
@[simp] theorem pruneNode_copy_succ_of_isPath (a : LinearRecSpec) {m : ℕ}
    {r : Fin (a.totalLambda - 1)} {p : List ℕ} (hp : IsPath (finiteTree a (m + 1)) p)
    (hp' : IsPath (finiteTree a m) p) :
    pruneNode a (.copy (m + 1) r p hp) = .copy m r p hp' := by simp [pruneNode, hp']

@[simp]
theorem not_isLeaf_unpruneNode (a : LinearRecSpec) (w : SkeletonNode a) :
    ¬ (unpruneNode a w).isLeaf := by
  cases w with
  | leaf0 => simp [unpruneNode]
  | supernode m => simp [unpruneNode]
  | copy m r p hp =>
    have hle := length_le_height_of_isPath hp
    rw [height_finiteTree] at hle
    simp only [unpruneNode, isLeaf_copy]
    omega

@[simp]
theorem pruneNode_unpruneNode (a : LinearRecSpec) (w : SkeletonNode a) :
    pruneNode a (unpruneNode a w) = w := by
  cases w with
  | leaf0 => rfl
  | supernode m => rfl
  | copy m r p hp => simp [unpruneNode, pruneNode, hp]

@[simp]
theorem unpruneNode_pruneNode {v : SkeletonNode a} (hv : ¬ v.isLeaf) :
    unpruneNode a (pruneNode a v) = v := by
  cases v with
  | leaf0 => exact absurd trivial hv
  | supernode m => cases m <;> rfl
  | copy m r p hp =>
    cases m with
    | zero =>
      have hle := length_le_height_of_isPath hp
      rw [height_finiteTree] at hle
      simp only [isLeaf_copy] at hv
      omega
    | succ m' =>
      have hp' : IsPath (finiteTree a m') p :=
        (isPath_finiteTree_iff_succ_length_lt p).mpr ⟨hp, by
          have hle := length_le_height_of_isPath hp
          rw [height_finiteTree] at hle
          simp only [isLeaf_copy] at hv
          omega⟩
      simp [pruneNode, hp', unpruneNode]

/-- Deleting all leaves from `T[a]` gives a bijection between non-leaf nodes and `T[a]`
(`prop:tlr`). -/
def pruneSkeletonEquiv (a : LinearRecSpec) :
    { v : SkeletonNode a // ¬ v.isLeaf } ≃ SkeletonNode a where
  toFun v := pruneNode a v.1
  invFun w := ⟨unpruneNode a w, not_isLeaf_unpruneNode a w⟩
  left_inv v := Subtype.ext (unpruneNode_pruneNode v.2)
  right_inv w := pruneNode_unpruneNode a w

@[simp]
theorem level_unpruneNode (a : LinearRecSpec) (w : SkeletonNode a) :
    (unpruneNode a w).level = w.level + 1 := by
  cases w with
  | leaf0 => rfl
  | supernode m => rfl
  | copy m r p hp =>
    have hle := length_le_height_of_isPath hp
    rw [height_finiteTree] at hle
    simp only [unpruneNode, level_copy]
    omega

@[simp]
theorem parent_unpruneNode (a : LinearRecSpec) (w : SkeletonNode a) :
    parent a (unpruneNode a w) = unpruneNode a (parent a w) := by
  cases w with
  | leaf0 => rfl
  | supernode m => rfl
  | copy m r p _ =>
    cases p with
    | nil => rfl
    | cons x xs => rfl

@[simp]
theorem nodeType_unpruneNode (a : LinearRecSpec) (w : SkeletonNode a) :
    (unpruneNode a w).nodeType = w.nodeType := by
  cases w with
  | leaf0 => rfl
  | supernode m => rfl
  | copy m r p _ => cases p <;> rfl

@[simp]
theorem isSupernode_unpruneNode_of_ne (a : LinearRecSpec) {w : SkeletonNode a}
    (hw : w ≠ .leaf0) : (unpruneNode a w).isSupernode ↔ w.isSupernode := by
  cases w with
  | leaf0 => exact absurd rfl hw
  | supernode => simp [unpruneNode]
  | copy => simp [unpruneNode]

/-- For every non-leaf node `w`, `unpruneNode` preserves the ordered list of children
(`prop:tlr`). -/
theorem children_unpruneNode_of_not_isLeaf (a : LinearRecSpec) {w : SkeletonNode a}
    (hw : ¬ w.isLeaf) :
    (unpruneNode a w).children = w.children.map (unpruneNode a) := by
  cases w with
  | leaf0 => exact absurd trivial hw
  | supernode m =>
    have hsp : special a (m + 1) = unpruneNode a (special a m) := by cases m <;> rfl
    simp only [unpruneNode, children, List.map_cons, List.map_ofFn, Function.comp_def, hsp]
  | copy m r p hp =>
    have hle := length_le_height_of_isPath hp
    rw [height_finiteTree] at hle
    simp only [isLeaf_copy] at hw
    have hnl : ¬ (subtreeAt (finiteTree a m) p hp).IsLeaf := by
      rw [isLeaf_subtreeAt_finiteTree_iff]; exact hw
    have hnl' : ¬ (subtreeAt (finiteTree a (m + 1)) p (isPath_finiteTree_succ hp)).IsLeaf := by
      rw [isLeaf_subtreeAt_finiteTree_iff]; omega
    have hlen : (subtreeAt (finiteTree a (m + 1)) p (isPath_finiteTree_succ hp)).children.length =
        (subtreeAt (finiteTree a m) p hp).children.length := by
      rw [children_length_subtreeAt_finiteTree a (m + 1) _ hnl',
        children_length_subtreeAt_finiteTree a m _ hnl]
    simp only [unpruneNode, children, List.map_ofFn, Function.comp_def]
    refine List.ext_getElem (by simpa using hlen) fun i hi₁ hi₂ ↦ ?_
    simp [List.getElem_ofFn]

end Pruning

/-! ### 2. Pre-Order Traversal, `LinearOrder`, and Sub-Skeleton Enumeration -/

section PreOrder

variable {a : LinearRecSpec}

/-- Lexicographic key `(subskeletonIndex, specialFlag, copyIndex, path)` of a skeleton node. -/
def preOrderKey : SkeletonNode a → ℕ × ℕ × ℕ × List ℕ
  | .leaf0 => (0, 0, 0, [])
  | .supernode m => (m + 1, 0, 0, [])
  | .copy m r p _ => (m + 1, 1, r.1, p)

private theorem preOrderKey_injective : Function.Injective (preOrderKey (a := a)) := by
  intro u v h
  cases u <;> cases v <;> simp only [preOrderKey, Prod.mk.injEq, Nat.succ.injEq,
    Nat.zero_ne_add_one, Nat.add_one_ne_zero, false_and, and_false] at h
  · rfl
  · rcases h with ⟨hm, _⟩; subst hm; rfl
  · rcases h with ⟨rfl, _, hr, rfl⟩; congr; exact Fin.ext hr

/-- Lexicographic extension of an `Ordering`-valued comparator by a leading `ℕ` coordinate. -/
def lexNatCmp {β : Type*} (cmp : β → β → Ordering) (x y : ℕ × β) : Ordering :=
  match compare x.1 y.1 with
  | .eq => cmp x.2 y.2
  | o => o

private theorem lexNatCmp_eq_iff {β : Type*} {cmp : β → β → Ordering}
    (heq : ∀ x y, cmp x y = .eq ↔ x = y) (x y : ℕ × β) :
    lexNatCmp cmp x y = .eq ↔ x = y := by
  simp only [lexNatCmp]
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · simp [Nat.compare_eq_lt.mpr h, Prod.ext_iff, h.ne]
  · rw [Nat.compare_eq_eq.mpr h]; simp [heq, Prod.ext_iff, h]
  · simp [Nat.compare_eq_gt.mpr h, Prod.ext_iff, h.ne']

private theorem lexNatCmp_swap {β : Type*} {cmp : β → β → Ordering}
    (hsw : ∀ x y, (cmp x y).swap = cmp y x) (x y : ℕ × β) :
    (lexNatCmp cmp x y).swap = lexNatCmp cmp y x := by
  simp only [lexNatCmp]
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_gt.mpr h]; rfl
  · rw [Nat.compare_eq_eq.mpr h, Nat.compare_eq_eq.mpr h.symm]; exact hsw x.2 y.2
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_lt.mpr h]; rfl

private theorem lexNatCmp_lt_trans {β : Type*} {cmp : β → β → Ordering}
    (htr : ∀ x y z, cmp x y = .lt → cmp y z = .lt → cmp x z = .lt)
    (x y z : ℕ × β) (h1 : lexNatCmp cmp x y = .lt) (h2 : lexNatCmp cmp y z = .lt) :
    lexNatCmp cmp x z = .lt := by
  simp only [lexNatCmp] at h1 h2 ⊢
  rcases lt_trichotomy x.1 y.1 with hxy | hxy | hxy
  · rcases lt_trichotomy y.1 z.1 with hyz | hyz | hyz
    · rw [Nat.compare_eq_lt.mpr (lt_trans hxy hyz)]
    · rw [Nat.compare_eq_lt.mpr (hyz ▸ hxy)]
    · rw [Nat.compare_eq_gt.mpr hyz] at h2; simp at h2
  · rw [Nat.compare_eq_eq.mpr hxy] at h1
    rcases lt_trichotomy y.1 z.1 with hyz | hyz | hyz
    · rw [Nat.compare_eq_lt.mpr (hxy ▸ hyz)]
    · rw [Nat.compare_eq_eq.mpr hyz] at h2
      rw [Nat.compare_eq_eq.mpr (hxy.trans hyz)]
      exact htr _ _ _ h1 h2
    · rw [Nat.compare_eq_gt.mpr hyz] at h2; simp at h2
  · rw [Nat.compare_eq_gt.mpr hxy] at h1; simp at h1

/-- Pre-order comparison on `SkeletonNode a`, ordering sub-skeletons `0, 1, ...` in increasing
order and each sub-skeleton in depth-first pre-order. -/
def preOrderCmp (a : LinearRecSpec) (u v : SkeletonNode a) : Ordering :=
  lexNatCmp (lexNatCmp (lexNatCmp compareList)) (preOrderKey u) (preOrderKey v)

private theorem preOrderCmp_eq_iff (u v : SkeletonNode a) : preOrderCmp a u v = .eq ↔ u = v := by
  rw [preOrderCmp, lexNatCmp_eq_iff (lexNatCmp_eq_iff (lexNatCmp_eq_iff compareList_eq_eq_iff))]
  exact preOrderKey_injective.eq_iff

private theorem preOrderCmp_swap (u v : SkeletonNode a) :
    (preOrderCmp a u v).swap = preOrderCmp a v u :=
  lexNatCmp_swap (lexNatCmp_swap (lexNatCmp_swap compareList_swap))
    (preOrderKey u) (preOrderKey v)

private theorem preOrderCmp_lt_trans {u v w : SkeletonNode a}
    (h1 : preOrderCmp a u v = .lt) (h2 : preOrderCmp a v w = .lt) :
    preOrderCmp a u w = .lt := by
  rw [preOrderCmp] at h1 h2 ⊢
  exact lexNatCmp_lt_trans
    (lexNatCmp_lt_trans
      (lexNatCmp_lt_trans (cmp := compareList) (fun _ _ _ ha hb ↦ compareList_lt_trans ha hb)))
    (preOrderKey u) (preOrderKey v) (preOrderKey w) h1 h2

/-- Pre-order `LE` relation on `SkeletonNode a`. -/
instance instLE : LE (SkeletonNode a) := ⟨fun u v ↦ preOrderCmp a u v ≠ .gt⟩
/-- Pre-order `LT` relation on `SkeletonNode a`. -/
instance instLT : LT (SkeletonNode a) := ⟨fun u v ↦ preOrderCmp a u v = .lt⟩
/-- Decidable `≤` on `SkeletonNode a`. -/
instance instDecidableLE (u v : SkeletonNode a) : Decidable (u ≤ v) :=
  inferInstanceAs (Decidable (preOrderCmp a u v ≠ .gt))
/-- Decidable `<` on `SkeletonNode a`. -/
instance instDecidableLT (u v : SkeletonNode a) : Decidable (u < v) :=
  inferInstanceAs (Decidable (preOrderCmp a u v = .lt))

/-- Computable pre-order linear order on `SkeletonNode a`. -/
instance instLinearOrder : LinearOrder (SkeletonNode a) where
  le_refl u := by
    change preOrderCmp a u u ≠ .gt
    rw [(preOrderCmp_eq_iff u u).mpr rfl]; decide
  le_trans u v w h1 h2 := by
    change preOrderCmp a u w ≠ .gt
    change preOrderCmp a u v ≠ .gt at h1; change preOrderCmp a v w ≠ .gt at h2
    cases hu : preOrderCmp a u v
    · cases hv : preOrderCmp a v w
      · rw [preOrderCmp_lt_trans hu hv]; decide
      · obtain rfl := (preOrderCmp_eq_iff v w).mp hv; rw [hu]; decide
      · exact absurd hv h2
    · obtain rfl := (preOrderCmp_eq_iff u v).mp hu; exact h2
    · exact absurd hu h1
  lt_iff_le_not_ge u v := by
    change preOrderCmp a u v = .lt ↔ preOrderCmp a u v ≠ .gt ∧ ¬ preOrderCmp a v u ≠ .gt
    rw [← preOrderCmp_swap u v]; cases preOrderCmp a u v <;> decide
  le_antisymm u v h1 h2 := by
    change preOrderCmp a u v ≠ .gt at h1; change preOrderCmp a v u ≠ .gt at h2
    rw [← preOrderCmp_swap u v] at h2
    cases h : preOrderCmp a u v
    · rw [h] at h2; exact absurd rfl h2
    · exact (preOrderCmp_eq_iff u v).mp h
    · exact absurd h h1
  le_total u v := by
    change preOrderCmp a u v ≠ .gt ∨ preOrderCmp a v u ≠ .gt
    rw [← preOrderCmp_swap u v]; cases preOrderCmp a u v <;> decide
  toDecidableLE := instDecidableLE
  toDecidableEq := instDecidableEq
  toDecidableLT := instDecidableLT
  compare := preOrderCmp a
  compare_eq_compareOfLessAndEq u v := by
    simp only [compareOfLessAndEq]
    cases h : preOrderCmp a u v
    · have hlt : u < v := h; simp only [hlt, ↓reduceIte]
    · obtain rfl := (preOrderCmp_eq_iff u v).mp h
      have hnlt : ¬ u < u := fun hlt ↦ by
        have hlt' : preOrderCmp a u u = .lt := hlt; rw [h] at hlt'; cases hlt'
      simp only [hnlt, ↓reduceIte]
    · have hnlt : ¬ u < v := fun hlt ↦ by
        have hlt' : preOrderCmp a u v = .lt := hlt; rw [h] at hlt'; cases hlt'
      have hne : u ≠ v := fun heq ↦ by
        have heq' := (preOrderCmp_eq_iff u v).mpr heq; rw [h] at heq'; cases heq'
      simp only [hnlt, hne, ↓reduceIte]

private theorem compare_zero_succ (n : ℕ) : compare (0 : ℕ) (n + 1) = .lt :=
  Nat.compare_eq_lt.mpr (Nat.zero_lt_succ n)
private theorem compare_succ_zero (n : ℕ) : compare (n + 1) (0 : ℕ) = .gt :=
  Nat.compare_eq_gt.mpr (Nat.zero_lt_succ n)
private theorem compare_succ_succ (x y : ℕ) : compare (x + 1) (y + 1) = compare x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]
  · rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.succ_lt_succ h)]

@[simp]
theorem leaf0_le (v : SkeletonNode a) : (leaf0 : SkeletonNode a) ≤ v := by
  change preOrderCmp a .leaf0 v ≠ .gt
  cases v <;> simp [preOrderCmp, lexNatCmp, preOrderKey, compare_zero_succ]

/-- `supernode m` strictly precedes every node in its attached copies of `T_m`. -/
@[simp]
theorem supernode_lt_copy (m : ℕ) (r : Fin (a.totalLambda - 1)) (p : List ℕ)
    (hp : IsPath (finiteTree a m) p) :
    (supernode m : SkeletonNode a) < copy m r p hp := by
  change preOrderCmp a (.supernode m) (.copy m r p hp) = .lt
  simp [preOrderCmp, lexNatCmp, preOrderKey, compare_zero_succ]

/-- Strictly smaller sub-skeleton index implies strict pre-order precedence. -/
theorem lt_of_subskeletonIndex_lt {u v : SkeletonNode a}
    (h : u.subskeletonIndex < v.subskeletonIndex) : u < v := by
  change preOrderCmp a u v = .lt
  cases u <;> cases v <;> simp only [subskeletonIndex_leaf0, subskeletonIndex_supernode,
    subskeletonIndex_copy] at h
  · exact absurd h (Nat.lt_irrefl _)
  · simp [preOrderCmp, lexNatCmp, preOrderKey, compare_zero_succ]
  · simp [preOrderCmp, lexNatCmp, preOrderKey, compare_zero_succ]
  · omega
  · simp [preOrderCmp, lexNatCmp, preOrderKey, Nat.compare_eq_lt.mpr h]
  · simp [preOrderCmp, lexNatCmp, preOrderKey, Nat.compare_eq_lt.mpr h]
  · omega
  · simp [preOrderCmp, lexNatCmp, preOrderKey, Nat.compare_eq_lt.mpr h]
  · simp [preOrderCmp, lexNatCmp, preOrderKey, Nat.compare_eq_lt.mpr h]

/-- Pre-order `u ≤ v` implies `u.subskeletonIndex ≤ v.subskeletonIndex`. -/
theorem subskeletonIndex_le_of_le {u v : SkeletonNode a} (h : u ≤ v) :
    u.subskeletonIndex ≤ v.subskeletonIndex := by
  by_contra hlt
  exact not_le_of_gt (lt_of_subskeletonIndex_lt (Nat.lt_of_not_le hlt)) h

/-- `special a i` is the minimum node of sub-skeleton `i` (and of all sub-skeletons `≥ i`). -/
theorem special_le_of_subskeletonIndex_ge {i : ℕ} {v : SkeletonNode a}
    (h : i ≤ v.subskeletonIndex) : special a i ≤ v := by
  rcases eq_or_lt_of_le h with heq | hlt
  · cases i with
    | zero => exact leaf0_le v
    | succ m =>
      cases v with
      | leaf0 => simp at heq
      | supernode m' =>
        have hm : m = m' := by simp at heq; omega
        subst hm; exact le_rfl
      | copy m' r p hp =>
        have hm : m = m' := by simp at heq; omega
        subst hm; exact (supernode_lt_copy m r p hp).le
  · exact (lt_of_subskeletonIndex_lt (by simpa using hlt)).le

/-- `unpruneNode` strictly preserves the pre-order on `SkeletonNode a` (`prop:tlr`). -/
theorem unpruneNode_lt_iff (w₁ w₂ : SkeletonNode a) :
    unpruneNode a w₁ < unpruneNode a w₂ ↔ w₁ < w₂ := by
  change preOrderCmp a (unpruneNode a w₁) (unpruneNode a w₂) = .lt ↔
    preOrderCmp a w₁ w₂ = .lt
  cases w₁ <;> cases w₂ <;> simp [unpruneNode, preOrderCmp, lexNatCmp, preOrderKey,
    compare_zero_succ, compare_succ_zero, compare_succ_succ]

/-- `unpruneNode` preserves `≤` on `SkeletonNode a`. -/
theorem unpruneNode_le_iff (w₁ w₂ : SkeletonNode a) :
    unpruneNode a w₁ ≤ unpruneNode a w₂ ↔ w₁ ≤ w₂ :=
  not_lt.symm.trans ((unpruneNode_lt_iff w₂ w₁).not.trans not_lt)

/-- Pre-order comparison between two nodes in copies of the same `T_m`. -/
theorem lt_copy_iff_of_eq {m : ℕ} {r₁ r₂ : Fin (a.totalLambda - 1)} {p₁ p₂ : List ℕ}
    {hp₁ : IsPath (finiteTree a m) p₁} {hp₂ : IsPath (finiteTree a m) p₂} :
    copy m r₁ p₁ hp₁ < copy m r₂ p₂ hp₂ ↔
      r₁.1 < r₂.1 ∨ (r₁ = r₂ ∧ compareList p₁ p₂ = .lt) := by
  change preOrderCmp a (copy m r₁ p₁ hp₁) (copy m r₂ p₂ hp₂) = .lt ↔ _
  simp only [preOrderCmp, lexNatCmp, preOrderKey, Nat.compare_eq_eq.mpr rfl]
  rcases lt_trichotomy r₁.1 r₂.1 with hr | hr | hr
  · simp [Nat.compare_eq_lt.mpr hr, hr]
  · have hre : r₁ = r₂ := Fin.ext hr
    subst hre; simp
  · simp [Nat.compare_eq_gt.mpr hr, Nat.not_lt_of_gt hr, Fin.ext_iff, hr.ne']

/-- List of all nodes in the `r`-th copy of `T_m` under `supernode m`, in pre-order. -/
def copyNodes (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1)) : List (SkeletonNode a) :=
  (allPaths (finiteTree a m)).pmap (fun p hp ↦ copy m r p ((mem_allPaths_iff _ p).mp hp))
    (fun _ h ↦ h)

/-- List of all nodes in the `i`-th sub-skeleton (`def:stree`), in pre-order. -/
def subskeletonNodes (a : LinearRecSpec) : ℕ → List (SkeletonNode a)
  | 0 => [.leaf0]
  | m + 1 =>
    .supernode m :: ((List.finRange (a.totalLambda - 1)).map (copyNodes a m)).flatten

/-- List of all nodes in sub-skeletons `0` through `N`, in pre-order. -/
def prefixNodes (a : LinearRecSpec) (N : ℕ) : List (SkeletonNode a) :=
  ((List.range (N + 1)).map (subskeletonNodes a)).flatten

private theorem mem_copyNodes_iff (m : ℕ) (r : Fin (a.totalLambda - 1)) (v : SkeletonNode a) :
    v ∈ copyNodes a m r ↔ ∃ p hp, v = copy m r p hp := by
  simp only [copyNodes, List.mem_pmap]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (mem_allPaths_iff _ p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (mem_allPaths_iff _ p).mpr hp, rfl⟩

/-- A node `v` belongs to `subskeletonNodes a i` iff `v.subskeletonIndex = i`. -/
theorem mem_subskeletonNodes_iff (i : ℕ) (v : SkeletonNode a) :
    v ∈ subskeletonNodes a i ↔ v.subskeletonIndex = i := by
  cases i with
  | zero => cases v <;> simp [subskeletonNodes]
  | succ m =>
    cases v with
    | leaf0 =>
      simp only [subskeletonNodes, List.mem_cons, reduceCtorEq, false_or, List.mem_flatten,
        List.mem_map, List.mem_finRange, true_and, subskeletonIndex_leaf0, Nat.zero_ne_add_one,
        iff_false, not_exists, not_and]
      rintro _ ⟨r, rfl⟩ hv
      obtain ⟨_, _, h⟩ := (mem_copyNodes_iff m r .leaf0).mp hv; cases h
    | supernode m' =>
      simp only [subskeletonNodes, List.mem_cons, supernode.injEq, List.mem_flatten,
        List.mem_map, List.mem_finRange, true_and, subskeletonIndex_supernode, Nat.succ.injEq]
      constructor
      · rintro (rfl | ⟨_, ⟨r, rfl⟩, hv⟩)
        · rfl
        · obtain ⟨_, _, h⟩ := (mem_copyNodes_iff m r (.supernode m')).mp hv; cases h
      · rintro rfl; exact Or.inl rfl
    | copy m' r p hp =>
      simp only [subskeletonNodes, List.mem_cons, reduceCtorEq, false_or, List.mem_flatten,
        List.mem_map, List.mem_finRange, true_and, subskeletonIndex_copy, Nat.succ.injEq]
      constructor
      · rintro ⟨_, ⟨r', rfl⟩, hv⟩
        obtain ⟨_, _, heq⟩ := (mem_copyNodes_iff m r' _).mp hv; cases heq; rfl
      · rintro rfl
        exact ⟨copyNodes a m' r, ⟨r, rfl⟩, (mem_copyNodes_iff m' r _).mpr ⟨p, hp, rfl⟩⟩

private theorem pairwise_finRange_lt (k : ℕ) :
    (List.finRange k).Pairwise (fun x y : Fin k ↦ x.1 < y.1) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij

private theorem pairwise_range_lt (k : ℕ) : (List.range k).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij

/-- Every sub-skeleton list `subskeletonNodes a i` is strictly increasing in pre-order. -/
theorem pairwise_lt_subskeletonNodes (a : LinearRecSpec) (i : ℕ) :
    (subskeletonNodes a i).Pairwise (· < ·) := by
  cases i with
  | zero => simp [subskeletonNodes]
  | succ m =>
    rw [subskeletonNodes, List.pairwise_cons]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · rw [List.mem_flatten] at hv
      rcases hv with ⟨l, hl, hvl⟩
      rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (mem_copyNodes_iff m r v).mp hvl
      exact supernode_lt_copy m r p hp
    · rw [List.pairwise_flatten]
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
        rw [copyNodes, List.pairwise_pmap]
        exact (pairwise_compareList_allPaths (finiteTree a m)).imp fun h _ _ ↦
          lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, h⟩)
      · rw [List.pairwise_map]
        refine (pairwise_finRange_lt (a.totalLambda - 1)).imp fun {r₁ r₂} hr u hu v hv ↦ ?_
        obtain ⟨p₁, hp₁, rfl⟩ := (mem_copyNodes_iff m r₁ u).mp hu
        obtain ⟨p₂, hp₂, rfl⟩ := (mem_copyNodes_iff m r₂ v).mp hv
        exact lt_copy_iff_of_eq.mpr (Or.inl hr)

/-- `v ∈ prefixNodes a N` iff `v.subskeletonIndex ≤ N`. -/
theorem mem_prefixNodes_iff (N : ℕ) (v : SkeletonNode a) :
    v ∈ prefixNodes a N ↔ v.subskeletonIndex ≤ N := by
  simp only [prefixNodes, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩; rw [(mem_subskeletonNodes_iff i v).mp hv]; omega
  · intro hle
    exact ⟨subskeletonNodes a v.subskeletonIndex,
      ⟨v.subskeletonIndex, by omega, rfl⟩, (mem_subskeletonNodes_iff _ v).mpr rfl⟩

/-- `prefixNodes a N` is strictly increasing in pre-order. -/
theorem pairwise_lt_prefixNodes (a : LinearRecSpec) (N : ℕ) :
    (prefixNodes a N).Pairwise (· < ·) := by
  rw [prefixNodes, List.pairwise_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hl with ⟨i, _, rfl⟩; exact pairwise_lt_subskeletonNodes a i
  · rw [List.pairwise_map]
    refine (pairwise_range_lt (N + 1)).imp fun {i j} hij u hu v hv ↦ ?_
    rw [mem_subskeletonNodes_iff] at hu hv
    exact lt_of_subskeletonIndex_lt (hu ▸ hv ▸ hij)

/-- `prefixNodes a N` has no duplicate nodes. -/
theorem nodup_prefixNodes (a : LinearRecSpec) (N : ℕ) : (prefixNodes a N).Nodup :=
  (pairwise_lt_prefixNodes a N).imp (fun h ↦ ne_of_lt h)

end PreOrder

end SkeletonNode

end Papers.arxiv_2203_09340

end
