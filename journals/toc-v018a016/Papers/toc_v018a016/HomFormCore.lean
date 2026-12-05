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

public import Papers.toc_v018a016.CliqueUpperBound

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-Decomposition Base Realization for `P`-Linear Forms (§5.3, Lemma 5.6)

This module builds the constant-size base realization `homCrossBaseRealization` of the
crossing-projected homomorphism form `homCrossMap` along an optimal binary branch decomposition
tree `T₀`, together with its looplessness and amortized-cost execution tree:

* `TreeNode`, `IntNode`: indexed positions of all nodes and internal nodes of a `BinTree`.
* `rank_mm_pow_le`: derives `Rank (c ^ (sa + sb + se) * d ^ s) (mm (c ^ a) (c ^ b) (c ^ e))` from
  a base square matrix multiplication decomposition `Rank d (mm c c c)`.
* `homCrossMap`, `homCrossBaseCore`, `homCrossBaseRealization`, `homCrossBase_execTree`: realizes
  the crossing-projected form with every internal contraction having amortized cost at most
  `max (c ^ w) (sup_p (c ^ (m_p + sa_p + sb_p + se_p) * d ^ s_p))`.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Indexed positions of nodes and internal nodes in a `BinTree` -/

/-- Position of any node (root, internal, or leaf) inside a binary tree `t`. -/
inductive TreeNode {α : Type} : BinTree α → Type
  | here {t : BinTree α} : TreeNode t
  | goLeft {l r : BinTree α} : TreeNode l → TreeNode (.node l r)
  | goRight {l r : BinTree α} : TreeNode r → TreeNode (.node l r)
  deriving DecidableEq

/-- Position of any internal node (`BinTree.node l r`) inside a binary tree `t`. -/
inductive IntNode {α : Type} : BinTree α → Type
  | here {l r : BinTree α} : IntNode (.node l r)
  | goLeft {l r : BinTree α} : IntNode l → IntNode (.node l r)
  | goRight {l r : BinTree α} : IntNode r → IntNode (.node l r)
  deriving DecidableEq

/-- Plain sum-type code for `TreeNode t` (gives a `Fintype` instance without dependent matching). -/
@[expose] def TreeNodeCode {α : Type} : BinTree α → Type
  | .leaf _ => PUnit
  | .node l r => PUnit ⊕ (TreeNodeCode l ⊕ TreeNodeCode r)

/-- Finiteness of `TreeNodeCode t`. -/
scoped instance instFintypeTreeNodeCode {α : Type} : ∀ t : BinTree α, Fintype (TreeNodeCode t)
  | .leaf _ => inferInstanceAs (Fintype PUnit)
  | .node l r =>
    let _ := instFintypeTreeNodeCode l
    let _ := instFintypeTreeNodeCode r
    inferInstanceAs (Fintype (PUnit ⊕ (TreeNodeCode l ⊕ TreeNodeCode r)))

/-- Equivalence between `TreeNode t` and its plain sum-type code `TreeNodeCode t`. -/
@[expose] def treeNodeCodeEquiv {α : Type} : ∀ t : BinTree α, TreeNode t ≃ TreeNodeCode t
  | .leaf _ =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => .here
      left_inv := fun p => by cases p; rfl
      right_inv := fun u => by cases u; rfl }
  | .node l r =>
    let eL := treeNodeCodeEquiv l
    let eR := treeNodeCodeEquiv r
    { toFun := fun p =>
        match p with
        | .here => .inl PUnit.unit
        | .goLeft p' => .inr (.inl (eL p'))
        | .goRight p' => .inr (.inr (eR p'))
      invFun := fun x =>
        match x with
        | .inl _ => .here
        | .inr (.inl y) => .goLeft (eL.symm y)
        | .inr (.inr y) => .goRight (eR.symm y)
      left_inv := fun p => by
        cases p with
        | here => rfl
        | goLeft p' => exact congrArg TreeNode.goLeft (eL.left_inv p')
        | goRight p' => exact congrArg TreeNode.goRight (eR.left_inv p')
      right_inv := fun x => by
        rcases x with u | (y | y)
        · cases u; rfl
        · exact congrArg (fun z => Sum.inr (Sum.inl z)) (eL.right_inv y)
        · exact congrArg (fun z => Sum.inr (Sum.inr z)) (eR.right_inv y) }

/-- `Fintype` instance for `TreeNode t`. -/
scoped instance instFintypeTreeNode {α : Type} (t : BinTree α) : Fintype (TreeNode t) :=
  Fintype.ofEquiv (TreeNodeCode t) (treeNodeCodeEquiv t).symm

/-- Plain sum-type code for `IntNode t`. -/
@[expose] def IntNodeCode {α : Type} : BinTree α → Type
  | .leaf _ => PEmpty
  | .node l r => PUnit ⊕ (IntNodeCode l ⊕ IntNodeCode r)

/-- Finiteness of `IntNodeCode t`. -/
scoped instance instFintypeIntNodeCode {α : Type} : ∀ t : BinTree α, Fintype (IntNodeCode t)
  | .leaf _ => inferInstanceAs (Fintype PEmpty)
  | .node l r =>
    let _ := instFintypeIntNodeCode l
    let _ := instFintypeIntNodeCode r
    inferInstanceAs (Fintype (PUnit ⊕ (IntNodeCode l ⊕ IntNodeCode r)))

/-- Equivalence between `IntNode t` and its plain sum-type code `IntNodeCode t`. -/
@[expose] def intNodeCodeEquiv {α : Type} : ∀ t : BinTree α, IntNode t ≃ IntNodeCode t
  | .leaf _ =>
    { toFun := fun p => nomatch p
      invFun := fun x => x.elim
      left_inv := fun p => nomatch p
      right_inv := fun x => x.elim }
  | .node l r =>
    let eL := intNodeCodeEquiv l
    let eR := intNodeCodeEquiv r
    { toFun := fun p =>
        match p with
        | .here => .inl PUnit.unit
        | .goLeft p' => .inr (.inl (eL p'))
        | .goRight p' => .inr (.inr (eR p'))
      invFun := fun x =>
        match x with
        | .inl _ => .here
        | .inr (.inl y) => .goLeft (eL.symm y)
        | .inr (.inr y) => .goRight (eR.symm y)
      left_inv := fun p => by
        cases p with
        | here => rfl
        | goLeft p' => exact congrArg IntNode.goLeft (eL.left_inv p')
        | goRight p' => exact congrArg IntNode.goRight (eR.left_inv p')
      right_inv := fun x => by
        rcases x with u | (y | y)
        · cases u; rfl
        · exact congrArg (fun z => Sum.inr (Sum.inl z)) (eL.right_inv y)
        · exact congrArg (fun z => Sum.inr (Sum.inr z)) (eR.right_inv y) }

/-- `Fintype` instance for `IntNode t`. -/
scoped instance instFintypeIntNode {α : Type} (t : BinTree α) : Fintype (IntNode t) :=
  Fintype.ofEquiv (IntNodeCode t) (intNodeCodeEquiv t).symm

/-- Subtree rooted at `q : TreeNode t`. -/
@[expose] def TreeNode.subtree {α : Type} : {t : BinTree α} → TreeNode t → BinTree α
  | t, .here => t
  | .node _ _, .goLeft q => q.subtree
  | .node _ _, .goRight q => q.subtree

/-- View an internal node `p : IntNode t` as a `TreeNode t`. -/
@[expose] def IntNode.toTreeNode {α : Type} : {t : BinTree α} → IntNode t → TreeNode t
  | .node _ _, .here => .here
  | .node _ _, .goLeft p => .goLeft p.toTreeNode
  | .node _ _, .goRight p => .goRight p.toTreeNode

/-- Left child of an internal node `p : IntNode t`. -/
@[expose] def IntNode.leftChild {α : Type} : {t : BinTree α} → IntNode t → TreeNode t
  | .node _ _, .here => .goLeft .here
  | .node _ _, .goLeft p => .goLeft p.leftChild
  | .node _ _, .goRight p => .goRight p.leftChild

/-- Right child of an internal node `p : IntNode t`. -/
@[expose] def IntNode.rightChild {α : Type} : {t : BinTree α} → IntNode t → TreeNode t
  | .node _ _, .here => .goRight .here
  | .node _ _, .goLeft p => .goLeft p.rightChild
  | .node _ _, .goRight p => .goRight p.rightChild

/-- Classify every `q : TreeNode t` as either an internal node `p : IntNode t` or a leaf label `a`.
-/
@[expose] def TreeNode.classify {α : Type} : {t : BinTree α} → TreeNode t → IntNode t ⊕ α
  | .leaf a, .here => .inr a
  | .node _ _, .here => .inl .here
  | .node _ _, .goLeft q => q.classify.map IntNode.goLeft id
  | .node _ _, .goRight q => q.classify.map IntNode.goRight id

@[simp] theorem TreeNode.classify_goLeft {α : Type} {l r : BinTree α} (q : TreeNode l) :
    (TreeNode.goLeft (r := r) q).classify = q.classify.map IntNode.goLeft id := rfl

@[simp] theorem TreeNode.classify_goRight {α : Type} {l r : BinTree α} (q : TreeNode r) :
    (TreeNode.goRight (l := l) q).classify = q.classify.map IntNode.goRight id := rfl

/-- Parent of a non-root node `q : TreeNode t`: returns `some (p, false)` if `q = p.leftChild`,
`some (p, true)` if `q = p.rightChild`, and `none` if `q = .here`. -/
@[expose] def TreeNode.parent {α : Type} : {t : BinTree α} → TreeNode t → Option (IntNode t × Bool)
  | _, .here => none
  | .node _ _, .goLeft .here => some (.here, false)
  | .node _ _, .goRight .here => some (.here, true)
  | .node _ _, .goLeft (.goLeft q) =>
    (TreeNode.goLeft q).parent.map fun (p, b) => (.goLeft p, b)
  | .node _ _, .goLeft (.goRight q) =>
    (TreeNode.goRight q).parent.map fun (p, b) => (.goLeft p, b)
  | .node _ _, .goRight (.goLeft q) =>
    (TreeNode.goLeft q).parent.map fun (p, b) => (.goRight p, b)
  | .node _ _, .goRight (.goRight q) =>
    (TreeNode.goRight q).parent.map fun (p, b) => (.goRight p, b)

theorem TreeNode.subtree_isSubtreeSet {α : Type} :
    ∀ {t : BinTree α} (q : TreeNode t), t.IsSubtreeSet q.subtree.leafSet
  | _, .here => .here _
  | .node _ _, .goLeft q => .left (q.subtree_isSubtreeSet)
  | .node _ _, .goRight q => .right (q.subtree_isSubtreeSet)

theorem IntNode.subtree_toTreeNode {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t),
      p.toTreeNode.subtree = .node p.leftChild.subtree p.rightChild.subtree
  | .node _ _, .here => rfl
  | .node _ _, .goLeft p => p.subtree_toTreeNode
  | .node _ _, .goRight p => p.subtree_toTreeNode

theorem TreeNode.classify_toTreeNode {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t), p.toTreeNode.classify = .inl p
  | .node _ _, .here => rfl
  | .node l _, .goLeft p => by
      simp [IntNode.toTreeNode, TreeNode.classify_toTreeNode (t := l) p]
  | .node _ r, .goRight p => by
      simp [IntNode.toTreeNode, TreeNode.classify_toTreeNode (t := r) p]

theorem TreeNode.eq_toTreeNode_of_classify_inl {α : Type} :
    ∀ {t : BinTree α} {q : TreeNode t} {p : IntNode t},
      q.classify = .inl p → q = p.toTreeNode
  | .leaf _, .here, _, h => nomatch h
  | .node _ _, .here, .here, _ => rfl
  | .node _ _, .here, .goLeft _, h => nomatch h
  | .node _ _, .here, .goRight _, h => nomatch h
  | .node l _, .goLeft q, p, h => by
    cases hq : q.classify with
    | inr a => rw [TreeNode.classify, hq] at h; cases h
    | inl p' =>
      rw [TreeNode.classify, hq] at h
      rcases Sum.inl.inj h with rfl
      exact congrArg TreeNode.goLeft (TreeNode.eq_toTreeNode_of_classify_inl (t := l) hq)
  | .node _ r, .goRight q, p, h => by
    cases hq : q.classify with
    | inr a => rw [TreeNode.classify, hq] at h; cases h
    | inl p' =>
      rw [TreeNode.classify, hq] at h
      rcases Sum.inl.inj h with rfl
      exact congrArg TreeNode.goRight (TreeNode.eq_toTreeNode_of_classify_inl (t := r) hq)

theorem TreeNode.subtree_of_classify_inr {α : Type} :
    ∀ {t : BinTree α} {q : TreeNode t} {a : α}, q.classify = .inr a → q.subtree = .leaf a
  | .leaf _, .here, _, h => by cases Sum.inr.inj h; rfl
  | .node _ _, .here, _, h => nomatch h
  | .node l _, .goLeft q, a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      exact TreeNode.subtree_of_classify_inr (t := l) hq
  | .node _ r, .goRight q, a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      exact TreeNode.subtree_of_classify_inr (t := r) hq

theorem TreeNode.parent_leftChild {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t), p.leftChild.parent = some (p, false)
  | .node _ _, .here => rfl
  | .node l _, .goLeft p => by
    have ih := TreeNode.parent_leftChild (t := l) p
    cases h : p.leftChild with
    | here => cases p <;> simp [IntNode.leftChild] at h
    | goLeft q => rw [h] at ih; simp [IntNode.leftChild, h, TreeNode.parent, ih]
    | goRight q => rw [h] at ih; simp [IntNode.leftChild, h, TreeNode.parent, ih]
  | .node _ r, .goRight p => by
    have ih := TreeNode.parent_leftChild (t := r) p
    cases h : p.leftChild with
    | here => cases p <;> simp [IntNode.leftChild] at h
    | goLeft q => rw [h] at ih; simp [IntNode.leftChild, h, TreeNode.parent, ih]
    | goRight q => rw [h] at ih; simp [IntNode.leftChild, h, TreeNode.parent, ih]

theorem TreeNode.parent_rightChild {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t), p.rightChild.parent = some (p, true)
  | .node _ _, .here => rfl
  | .node l _, .goLeft p => by
    have ih := TreeNode.parent_rightChild (t := l) p
    cases h : p.rightChild with
    | here => cases p <;> simp [IntNode.rightChild] at h
    | goLeft q => rw [h] at ih; simp [IntNode.rightChild, h, TreeNode.parent, ih]
    | goRight q => rw [h] at ih; simp [IntNode.rightChild, h, TreeNode.parent, ih]
  | .node _ r, .goRight p => by
    have ih := TreeNode.parent_rightChild (t := r) p
    cases h : p.rightChild with
    | here => cases p <;> simp [IntNode.rightChild] at h
    | goLeft q => rw [h] at ih; simp [IntNode.rightChild, h, TreeNode.parent, ih]
    | goRight q => rw [h] at ih; simp [IntNode.rightChild, h, TreeNode.parent, ih]

theorem TreeNode.parent_eq_some_iff {α : Type} :
    ∀ {t : BinTree α} (q : TreeNode t) (p : IntNode t) (b : Bool),
      q.parent = some (p, b) ↔ (b = false ∧ q = p.leftChild) ∨ (b = true ∧ q = p.rightChild)
  | _, .here, p, b => by
    simp only [TreeNode.parent, reduceCtorEq, false_iff, not_or, not_and]
    constructor <;> intro _ h
    · cases p <;> cases h
    · cases p <;> cases h
  | .node _ _, .goLeft .here, p, b => by
    cases p with
    | here => cases b <;> simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft p' => cases p' <;> simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
  | .node _ _, .goRight .here, p, b => by
    cases p with
    | here => cases b <;> simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight p' => cases p' <;> simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
  | .node (.node l₁ r₁) _, .goLeft (.goLeft q), p, b => by
    have ih := TreeNode.parent_eq_some_iff (t := .node l₁ r₁) (TreeNode.goLeft q)
    cases p with
    | here => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft p' =>
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq, IntNode.goLeft.injEq,
        IntNode.leftChild, IntNode.rightChild, TreeNode.goLeft.injEq]
      constructor
      · rintro ⟨⟨p'', b''⟩, hp'', rfl, rfl⟩; exact (ih p'' b'').mp hp''
      · intro h; exact ⟨(p', b), (ih p' b).mpr h, rfl, rfl⟩
  | .node (.node l₁ r₁) _, .goLeft (.goRight q), p, b => by
    have ih := TreeNode.parent_eq_some_iff (t := .node l₁ r₁) (TreeNode.goRight q)
    cases p with
    | here => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft p' =>
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq, IntNode.goLeft.injEq,
        IntNode.leftChild, IntNode.rightChild, TreeNode.goLeft.injEq]
      constructor
      · rintro ⟨⟨p'', b''⟩, hp'', rfl, rfl⟩; exact (ih p'' b'').mp hp''
      · intro h; exact ⟨(p', b), (ih p' b).mpr h, rfl, rfl⟩
  | .node _ (.node l₂ r₂), .goRight (.goLeft q), p, b => by
    have ih := TreeNode.parent_eq_some_iff (t := .node l₂ r₂) (TreeNode.goLeft q)
    cases p with
    | here => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight p' =>
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq, IntNode.goRight.injEq,
        IntNode.leftChild, IntNode.rightChild, TreeNode.goRight.injEq]
      constructor
      · rintro ⟨⟨p'', b''⟩, hp'', rfl, rfl⟩; exact (ih p'' b'').mp hp''
      · intro h; exact ⟨(p', b), (ih p' b).mpr h, rfl, rfl⟩
  | .node _ (.node l₂ r₂), .goRight (.goRight q), p, b => by
    have ih := TreeNode.parent_eq_some_iff (t := .node l₂ r₂) (TreeNode.goRight q)
    cases p with
    | here => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goLeft _ => simp [TreeNode.parent, IntNode.leftChild, IntNode.rightChild]
    | goRight p' =>
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq, IntNode.goRight.injEq,
        IntNode.leftChild, IntNode.rightChild, TreeNode.goRight.injEq]
      constructor
      · rintro ⟨⟨p'', b''⟩, hp'', rfl, rfl⟩; exact (ih p'' b'').mp hp''
      · intro h; exact ⟨(p', b), (ih p' b).mpr h, rfl, rfl⟩

theorem TreeNode.parent_eq_none_iff {α : Type} :
    ∀ {t : BinTree α} (q : TreeNode t), q.parent = none ↔ q = .here
  | _, .here => by simp [TreeNode.parent]
  | .node _ _, .goLeft .here => by simp [TreeNode.parent]
  | .node _ _, .goRight .here => by simp [TreeNode.parent]
  | .node (.node l₁ r₁) _, .goLeft (.goLeft q) => by
    have ih := TreeNode.parent_eq_none_iff (t := .node l₁ r₁) (TreeNode.goLeft q)
    simp [TreeNode.parent, ih]
  | .node (.node l₁ r₁) _, .goLeft (.goRight q) => by
    have ih := TreeNode.parent_eq_none_iff (t := .node l₁ r₁) (TreeNode.goRight q)
    simp [TreeNode.parent, ih]
  | .node _ (.node l₂ r₂), .goRight (.goLeft q) => by
    have ih := TreeNode.parent_eq_none_iff (t := .node l₂ r₂) (TreeNode.goLeft q)
    simp [TreeNode.parent, ih]
  | .node _ (.node l₂ r₂), .goRight (.goRight q) => by
    have ih := TreeNode.parent_eq_none_iff (t := .node l₂ r₂) (TreeNode.goRight q)
    simp [TreeNode.parent, ih]

theorem TreeNode.exists_leaf_of_mem {α : Type} :
    ∀ {t : BinTree α} {a : α}, a ∈ treeLeaves t → ∃ q : TreeNode t, q.classify = .inr a
  | .leaf b, a, ha => by
    simp only [treeLeaves, List.mem_singleton] at ha; subst ha
    exact ⟨.here, rfl⟩
  | .node l r, a, ha => by
    simp only [treeLeaves, List.mem_append] at ha
    rcases ha with hl | hr
    · obtain ⟨q, hq⟩ := TreeNode.exists_leaf_of_mem hl
      exact ⟨.goLeft q, by simp [hq]⟩
    · obtain ⟨q, hq⟩ := TreeNode.exists_leaf_of_mem hr
      exact ⟨.goRight q, by simp [hq]⟩

theorem TreeNode.mem_leaves_of_classify_inr {α : Type} :
    ∀ {t : BinTree α} {q : TreeNode t} {a : α}, q.classify = .inr a → a ∈ treeLeaves t
  | .leaf _, .here, _, h => by cases Sum.inr.inj h; simp [treeLeaves]
  | .node _ _, .here, _, h => nomatch h
  | .node l r, .goLeft q, a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      exact List.mem_append_left _ (TreeNode.mem_leaves_of_classify_inr hq)
  | .node l r, .goRight q, a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      exact List.mem_append_right _ (TreeNode.mem_leaves_of_classify_inr hq)

theorem TreeNode.classify_inr_unique {α : Type} :
    ∀ {t : BinTree α}, (treeLeaves t).Nodup → ∀ {q₁ q₂ : TreeNode t} {a : α},
      q₁.classify = .inr a → q₂.classify = .inr a → q₁ = q₂
  | .leaf _, _, .here, .here, _, _, _ => rfl
  | .node _ _, _, .here, _, _, h1, _ => nomatch h1
  | .node _ _, _, _, .here, _, _, h2 => nomatch h2
  | .node l r, hnd, .goLeft q₁, .goLeft q₂, a, h1, h2 => by
    rw [treeLeaves, List.nodup_append] at hnd
    cases hq1 : q₁.classify with
    | inl _ => rw [TreeNode.classify, hq1] at h1; cases h1
    | inr a1 =>
      rw [TreeNode.classify, hq1] at h1; rcases Sum.inr.inj h1 with rfl
      cases hq2 : q₂.classify with
      | inl _ => rw [TreeNode.classify, hq2] at h2; cases h2
      | inr a2 =>
        rw [TreeNode.classify, hq2] at h2; rcases Sum.inr.inj h2 with rfl
        exact congrArg TreeNode.goLeft (TreeNode.classify_inr_unique hnd.1 hq1 hq2)
  | .node l r, hnd, .goRight q₁, .goRight q₂, a, h1, h2 => by
    rw [treeLeaves, List.nodup_append] at hnd
    cases hq1 : q₁.classify with
    | inl _ => rw [TreeNode.classify, hq1] at h1; cases h1
    | inr a1 =>
      rw [TreeNode.classify, hq1] at h1; rcases Sum.inr.inj h1 with rfl
      cases hq2 : q₂.classify with
      | inl _ => rw [TreeNode.classify, hq2] at h2; cases h2
      | inr a2 =>
        rw [TreeNode.classify, hq2] at h2; rcases Sum.inr.inj h2 with rfl
        exact congrArg TreeNode.goRight (TreeNode.classify_inr_unique hnd.2.1 hq1 hq2)
  | .node l r, hnd, .goLeft q₁, .goRight q₂, a, h1, h2 => by
    rw [treeLeaves, List.nodup_append] at hnd
    cases hq1 : q₁.classify with
    | inl _ => rw [TreeNode.classify, hq1] at h1; cases h1
    | inr a1 =>
      rw [TreeNode.classify, hq1] at h1; rcases Sum.inr.inj h1 with rfl
      cases hq2 : q₂.classify with
      | inl _ => rw [TreeNode.classify, hq2] at h2; cases h2
      | inr a2 =>
        rw [TreeNode.classify, hq2] at h2; rcases Sum.inr.inj h2 with rfl
        exact False.elim (hnd.2.2 _ (TreeNode.mem_leaves_of_classify_inr hq1)
          _ (TreeNode.mem_leaves_of_classify_inr hq2) rfl)
  | .node l r, hnd, .goRight q₁, .goLeft q₂, a, h1, h2 => by
    rw [treeLeaves, List.nodup_append] at hnd
    cases hq1 : q₁.classify with
    | inl _ => rw [TreeNode.classify, hq1] at h1; cases h1
    | inr a1 =>
      rw [TreeNode.classify, hq1] at h1; rcases Sum.inr.inj h1 with rfl
      cases hq2 : q₂.classify with
      | inl _ => rw [TreeNode.classify, hq2] at h2; cases h2
      | inr a2 =>
        rw [TreeNode.classify, hq2] at h2; rcases Sum.inr.inj h2 with rfl
        exact False.elim (hnd.2.2 _ (TreeNode.mem_leaves_of_classify_inr hq2)
          _ (TreeNode.mem_leaves_of_classify_inr hq1) rfl)

/-- Descendant relation `q.IsDesc q'`: node `q'` lies inside the subtree rooted at `q`. -/
@[expose] def TreeNode.IsDesc {α : Type} : {t : BinTree α} → TreeNode t → TreeNode t → Prop
  | _, .here, _ => True
  | .node _ _, .goLeft q, .goLeft q' => q.IsDesc q'
  | .node _ _, .goRight q, .goRight q' => q.IsDesc q'
  | _, _, _ => False

theorem TreeNode.isDesc_refl {α : Type} :
    ∀ {t : BinTree α} (q : TreeNode t), q.IsDesc q
  | _, .here => True.intro
  | .node _ _, .goLeft q => q.isDesc_refl
  | .node _ _, .goRight q => q.isDesc_refl

theorem TreeNode.isDesc_of_classify_inr {α : Type} :
    ∀ {t : BinTree α} {q q' : TreeNode t} {a : α},
      q.classify = .inr a → (q.IsDesc q' ↔ q' = q)
  | .leaf _, .here, .here, _, _ => by simp [TreeNode.IsDesc]
  | .node _ _, .here, _, _, h => nomatch h
  | .node _ _, .goLeft q, .here, _, _ => by simp [TreeNode.IsDesc]
  | .node _ _, .goLeft q, .goRight _, _, _ => by simp [TreeNode.IsDesc]
  | .node _ _, .goLeft q, .goLeft q', a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      simpa [TreeNode.IsDesc] using TreeNode.isDesc_of_classify_inr (q' := q') hq
  | .node _ _, .goRight q, .here, _, _ => by simp [TreeNode.IsDesc]
  | .node _ _, .goRight q, .goLeft _, _, _ => by simp [TreeNode.IsDesc]
  | .node _ _, .goRight q, .goRight q', a, h => by
    cases hq : q.classify with
    | inl _ => rw [TreeNode.classify, hq] at h; cases h
    | inr a' =>
      rw [TreeNode.classify, hq] at h; rcases Sum.inr.inj h with rfl
      simpa [TreeNode.IsDesc] using TreeNode.isDesc_of_classify_inr (q' := q') hq

theorem TreeNode.isDesc_toTreeNode_iff {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t) (q : TreeNode t),
      p.toTreeNode.IsDesc q ↔ q = p.toTreeNode ∨ p.leftChild.IsDesc q ∨ p.rightChild.IsDesc q
  | .node _ _, .here, .here => by simp [IntNode.toTreeNode, TreeNode.IsDesc]
  | .node _ _, .here, .goLeft _ => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .here, .goRight _ => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .goLeft _, .here => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .goLeft _, .goRight _ => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .goLeft p, .goLeft q => by
      simpa [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc] using
        TreeNode.isDesc_toTreeNode_iff p q
  | .node _ _, .goRight _, .here => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .goRight _, .goLeft _ => by
      simp [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .goRight p, .goRight q => by
      simpa [IntNode.toTreeNode, IntNode.leftChild, IntNode.rightChild, TreeNode.IsDesc] using
        TreeNode.isDesc_toTreeNode_iff p q

theorem TreeNode.not_isDesc_left_right {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t) {q : TreeNode t},
      p.leftChild.IsDesc q → ¬ p.rightChild.IsDesc q
  | .node _ _, .here, .here, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .here, .goLeft _, _ => by simp [IntNode.rightChild, TreeNode.IsDesc]
  | .node _ _, .here, .goRight _, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .goLeft _, .here, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .goLeft _, .goRight _, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .goLeft p, .goLeft q, h => TreeNode.not_isDesc_left_right p h
  | .node _ _, .goRight _, .here, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .goRight _, .goLeft _, h => by simp [IntNode.leftChild, TreeNode.IsDesc] at h
  | .node _ _, .goRight p, .goRight q, h => TreeNode.not_isDesc_left_right p h

theorem TreeNode.not_isDesc_left_self {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t), ¬ p.leftChild.IsDesc p.toTreeNode
  | .node _ _, .here => by simp [IntNode.leftChild, IntNode.toTreeNode, TreeNode.IsDesc]
  | .node _ _, .goLeft p => TreeNode.not_isDesc_left_self p
  | .node _ _, .goRight p => TreeNode.not_isDesc_left_self p

theorem TreeNode.not_isDesc_right_self {α : Type} :
    ∀ {t : BinTree α} (p : IntNode t), ¬ p.rightChild.IsDesc p.toTreeNode
  | .node _ _, .here => by simp [IntNode.rightChild, IntNode.toTreeNode, TreeNode.IsDesc]
  | .node _ _, .goLeft p => TreeNode.not_isDesc_right_self p
  | .node _ _, .goRight p => TreeNode.not_isDesc_right_self p

theorem TreeNode.isDesc_parent_of_ne {α : Type} :
    ∀ {t : BinTree α} {q q' : TreeNode t} {p : IntNode t} {b : Bool},
      q.IsDesc q' → q' ≠ q → q'.parent = some (p, b) → q.IsDesc p.toTreeNode
  | _, .here, _, _, _, _, _, _ => True.intro
  | .node _ _, .goLeft _, .here, _, _, h, _, _ => False.elim h
  | .node _ _, .goLeft _, .goRight _, _, _, h, _, _ => False.elim h
  | .node l _, .goLeft q, .goLeft q', p, b, h, hne, hpar => by
    have hne' : q' ≠ q := fun hEq => hne (congrArg TreeNode.goLeft hEq)
    cases hq' : q' with
    | here =>
      cases hq : q with
      | here => exact absurd (hq'.trans hq.symm) hne'
      | goLeft _ => rw [hq', hq] at h; exact False.elim h
      | goRight _ => rw [hq', hq] at h; exact False.elim h
    | goLeft q'' =>
      rw [hq'] at hpar
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq] at hpar
      rcases hpar with ⟨⟨p', b'⟩, hp', rfl, rfl⟩
      rw [← hq'] at hp'
      exact TreeNode.isDesc_parent_of_ne (q := q) (q' := q') h hne' hp'
    | goRight q'' =>
      rw [hq'] at hpar
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq] at hpar
      rcases hpar with ⟨⟨p', b'⟩, hp', rfl, rfl⟩
      rw [← hq'] at hp'
      exact TreeNode.isDesc_parent_of_ne (q := q) (q' := q') h hne' hp'
  | .node _ _, .goRight _, .here, _, _, h, _, _ => False.elim h
  | .node _ _, .goRight _, .goLeft _, _, _, h, _, _ => False.elim h
  | .node _ _, .goRight q, .goRight q', p, b, h, hne, hpar => by
    have hne' : q' ≠ q := fun hEq => hne (congrArg TreeNode.goRight hEq)
    cases hq' : q' with
    | here =>
      cases hq : q with
      | here => exact absurd (hq'.trans hq.symm) hne'
      | goLeft _ => rw [hq', hq] at h; exact False.elim h
      | goRight _ => rw [hq', hq] at h; exact False.elim h
    | goLeft q'' =>
      rw [hq'] at hpar
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq] at hpar
      rcases hpar with ⟨⟨p', b'⟩, hp', rfl, rfl⟩
      rw [← hq'] at hp'
      exact TreeNode.isDesc_parent_of_ne (q := q) (q' := q') h hne' hp'
    | goRight q'' =>
      rw [hq'] at hpar
      simp only [TreeNode.parent, Option.map_eq_some_iff, Prod.mk.injEq] at hpar
      rcases hpar with ⟨⟨p', b'⟩, hp', rfl, rfl⟩
      rw [← hq'] at hp'
      exact TreeNode.isDesc_parent_of_ne (q := q) (q' := q') h hne' hp'

theorem TreeNode.isDesc_children_of_isDesc {α : Type} :
    ∀ {t : BinTree α} {q : TreeNode t} {p : IntNode t},
      q.IsDesc p.toTreeNode → q.IsDesc p.leftChild ∧ q.IsDesc p.rightChild
  | .leaf _, _, p, _ => nomatch p
  | .node _ _, .here, _, _ => ⟨True.intro, True.intro⟩
  | .node _ _, .goLeft _, .here, h => False.elim h
  | .node _ _, .goLeft _, .goRight _, h => False.elim h
  | .node l _, .goLeft _, .goLeft _, h => TreeNode.isDesc_children_of_isDesc (t := l) h
  | .node _ _, .goRight _, .here, h => False.elim h
  | .node _ _, .goRight _, .goLeft _, h => False.elim h
  | .node _ r, .goRight _, .goRight _, h => TreeNode.isDesc_children_of_isDesc (t := r) h

theorem TreeNode.isDesc_trans {α : Type} :
    ∀ {t : BinTree α} {q₁ q₂ q₃ : TreeNode t},
      q₁.IsDesc q₂ → q₂.IsDesc q₃ → q₁.IsDesc q₃
  | .leaf _, .here, .here, .here, _, _ => True.intro
  | .node _ _, .here, _, _, _, _ => True.intro
  | .node _ _, .goLeft _, .here, _, h1, _ => False.elim h1
  | .node _ _, .goLeft _, .goRight _, _, h1, _ => False.elim h1
  | .node _ _, .goLeft _, .goLeft _, .here, _, h2 => False.elim h2
  | .node _ _, .goLeft _, .goLeft _, .goRight _, _, h2 => False.elim h2
  | .node l _, .goLeft _, .goLeft _, .goLeft _, h1, h2 => TreeNode.isDesc_trans (t := l) h1 h2
  | .node _ _, .goRight _, .here, _, h1, _ => False.elim h1
  | .node _ _, .goRight _, .goLeft _, _, h1, _ => False.elim h1
  | .node _ _, .goRight _, .goRight _, .here, _, h2 => False.elim h2
  | .node _ _, .goRight _, .goRight _, .goLeft _, _, h2 => False.elim h2
  | .node _ r, .goRight _, .goRight _, .goRight _, h1, h2 => TreeNode.isDesc_trans (t := r) h1 h2

/-! ### Rectangular matrix multiplication rank from square rank `Rank d (mm c c c)` -/

/-- From `Rank d (mm c c c)`, deduce `Rank (c ^ (sa + sb + se) * d ^ s)` for
`mm (c ^ a) (c ^ b) (c ^ e)` where `s = min b (max a e)` and
`sa = a - s`, `sb = b - s`, `se = e - s`. -/
theorem rank_mm_pow_le {F : Type*} [CommSemiring F] {c d : ℕ}
    (hc : 1 ≤ c) (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _))
    (a b e : ℕ) :
    let s := min b (max a e)
    let sa := a - s
    let sb := b - s
    let se := e - s
    Cslib.Tensor.Rank (c ^ (sa + sb + se) * d ^ s)
      (Cslib.Tensor.mm (c ^ a) (c ^ b) (c ^ e) : Cslib.Tensor F _ _ _) := by
  intro s sa sb se
  have hdiag : ∀ k : ℕ, Cslib.Tensor.Rank (d ^ k)
      (Cslib.Tensor.mm (c ^ k) (c ^ k) (c ^ k) : Cslib.Tensor F _ _ _) := fun k => by
    induction k with
    | zero => simpa using Cslib.Tensor.rank_mm (R := F) 1 1 1
    | succ k ih =>
      have hmul := rank_mm_mul ih hrank
      rw [← pow_succ d k] at hmul
      exact rank_mm_of_le_triple (by rw [pow_succ]) (by rw [pow_succ]) (by rw [pow_succ]) hmul
  have hsp : Cslib.Tensor.Rank (c ^ (sa + sb + se))
      (Cslib.Tensor.mm (c ^ sa) (c ^ sb) (c ^ se) : Cslib.Tensor F _ _ _) := by
    have h1 := Cslib.Tensor.rank_mm (R := F) (c ^ sa) (c ^ sb) (c ^ se)
    have hpow : c ^ sa * c ^ sb * c ^ se = c ^ (sa + sb + se) := by rw [pow_add, pow_add]
    rwa [hpow] at h1
  have hcomb := rank_mm_mul hsp (hdiag s)
  rw [← pow_add, ← pow_add, ← pow_add] at hcomb
  exact rank_mm_of_le_triple (Nat.pow_le_pow_right hc (by omega))
    (Nat.pow_le_pow_right hc (by omega)) (Nat.pow_le_pow_right hc (by omega)) hcomb

/-! ### Crossing sets and the crossing-projected homomorphism form -/

/-- Crossing vertices of a single hyperedge `idx` of `P`: vertices appearing in edge `idx` and
also in at least one other edge `idx' ≠ idx`. -/
@[expose] noncomputable def leafCrossSet {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (idx : Fin P.edges.card) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V =>
    v ∈ (homFormEdgeEquiv P idx).1 ∧ ∃ idx' : Fin P.edges.card, idx' ≠ idx ∧
      v ∈ (homFormEdgeEquiv P idx').1

/-- Crossing vertex set `C_q ⊆ V` of node `q : TreeNode T₀` in a binary tree `T₀` over the edges
of `P`. -/
@[expose] noncomputable def treeCrossSet {k : ℕ} {V : Type} [Fintype V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card))
    (q : TreeNode T₀) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V =>
    v ∈ hyperMiddleSet P (homFormEdgeEquiv P '' q.subtree.leafSet)

theorem mem_treeCrossSet_iff {k : ℕ} {V : Type} [Fintype V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (q : TreeNode T₀) (v : V) :
    v ∈ treeCrossSet P T₀ q ↔
      (∃ idx ∈ treeLeaves q.subtree, v ∈ (homFormEdgeEquiv P idx).1) ∧
      (∃ idx : Fin P.edges.card, idx ∉ treeLeaves q.subtree ∧ v ∈ (homFormEdgeEquiv P idx).1) := by
  classical
  simp only [treeCrossSet, Finset.mem_filter, Finset.mem_univ, true_and,
    hyperMiddleSet_eq_inter, Set.mem_inter_iff, mem_edgeSideVertices_iff,
    Set.mem_compl_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨e₁, ⟨idx₁, h1, rfl⟩, hv1⟩, ⟨e₂, h2, hv2⟩⟩
    refine ⟨⟨idx₁, (mem_treeLeaves_iff_mem_leafSet _ _).mpr h1, hv1⟩,
      ⟨(homFormEdgeEquiv P).symm e₂, ?_, by simpa using hv2⟩⟩
    intro hmem
    apply h2
    exact ⟨(homFormEdgeEquiv P).symm e₂, (mem_treeLeaves_iff_mem_leafSet _ _).mp hmem,
      Equiv.apply_symm_apply _ _⟩
  · rintro ⟨⟨idx₁, h1, hv1⟩, ⟨idx₂, h2, hv2⟩⟩
    refine ⟨⟨homFormEdgeEquiv P idx₁, ⟨idx₁, (mem_treeLeaves_iff_mem_leafSet _ _).mp h1, rfl⟩, hv1⟩,
      ⟨homFormEdgeEquiv P idx₂, ?_, hv2⟩⟩
    rintro ⟨idx', h', hEq⟩
    exact h2 ((homFormEdgeEquiv P).injective hEq ▸ (mem_treeLeaves_iff_mem_leafSet _ _).mpr h')

theorem treeCrossSet_here {k : ℕ} {V : Type} [Fintype V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (hpart : IsTreePartition T₀ Set.univ) :
    treeCrossSet P T₀ .here = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false, mem_treeCrossSet_iff, TreeNode.subtree]
  rintro ⟨_, idx, hnot, _⟩
  exact hnot ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr (by rw [hpart.2]; trivial))

theorem treeCrossSet_of_classify_inr {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    {q : TreeNode T₀} {idx : Fin P.edges.card} (hq : q.classify = .inr idx) :
    treeCrossSet P T₀ q = leafCrossSet P idx := by
  classical
  ext v
  rw [mem_treeCrossSet_iff, TreeNode.subtree_of_classify_inr hq]
  simp only [leafCrossSet, Finset.mem_filter, Finset.mem_univ, true_and,
    treeLeaves_leaf, List.mem_singleton, exists_eq_left]

/-- Index type family for `homCrossMap`: `none` carries trivial `PUnit` (card `1`) and `some v`
carries `Fin c`. -/
@[expose] def homCrossInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c : ℕ) (idx : Fin P.edges.card)
    (m : Option {v : V // v ∈ leafCrossSet P idx}) : Type :=
  match m with
  | none => PUnit
  | some _ => Fin c

/-- Finiteness of input index sets for `homCrossMap`. -/
scoped instance instFintypeHomCrossInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c : ℕ) :
    ∀ idx m, Fintype (homCrossInIdx P c idx m)
  | _, none => inferInstanceAs (Fintype PUnit)
  | _, some _ => inferInstanceAs (Fintype (Fin c))

/-- Decidable equality on input index sets for `homCrossMap`. -/
scoped instance instDecEqHomCrossInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c : ℕ) :
    ∀ idx m, DecidableEq (homCrossInIdx P c idx m)
  | _, none => inferInstanceAs (DecidableEq PUnit)
  | _, some _ => inferInstanceAs (DecidableEq (Fin c))

theorem nonemptyHomCrossInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) {c : ℕ} (hc : 0 < c) :
    ∀ idx m, Nonempty (homCrossInIdx P c idx m)
  | _, none => ⟨PUnit.unit⟩
  | _, some _ => ⟨⟨0, hc⟩⟩

/-- Crossing-projected `P`-linear form of order `c`: socket `idx` carries only the vertices of
edge `idx` that also appear in another edge (`leafCrossSet P idx`), plus a trivial `PUnit` mode so
every socket is nonempty even for isolated edges. -/
@[expose] noncomputable def homCrossMap (F : Type*) [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hP : P.edges.Nonempty) (c : ℕ) (hc : 0 < c) :
    SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ P.edges.card (Finset.card_pos.mpr hP)
    (fun idx => Option {v : V // v ∈ leafCrossSet P idx})
    inferInstance inferInstance (fun _ => ⟨none⟩)
    PEmpty.{1} inferInstance inferInstance
    (homCrossInIdx P c) (instFintypeHomCrossInIdx P c) (instDecEqHomCrossInIdx P c)
    (nonemptyHomCrossInIdx P hc)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun j _ => by
      classical
      exact
        if ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ leafCrossSet P idx}), j idx (some v) = σ v.1
        then 1 else 0

theorem hatTensor_homCrossMap {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} (hP : P.edges.Nonempty) {c : ℕ} (hc : 0 < c)
    (j : ∀ idx : Fin P.edges.card,
      Position (Option {v : V // v ∈ leafCrossSet P idx}) (homCrossInIdx P c idx))
    (j' : Position PEmpty.{1} (fun e => e.elim)) :
    (homCrossMap F P hP c hc).hatTensor ((homCrossMap F P hP c hc).combinePos j j') =
      by classical exact
        if ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ leafCrossSet P idx}), j idx (some v) = σ v.1
        then 1 else 0 := by
  let _ : ∀ idx, Nonempty (Option {v : V // v ∈ leafCrossSet P idx}) := fun _ => ⟨none⟩
  let _ := nonemptyHomCrossInIdx P hc
  let _ : ∀ e : PEmpty.{1}, Fintype e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, DecidableEq e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, Nonempty e.elim := fun e => e.elim
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-! ### Internal-node partition helpers and rank sizes -/

/-- Vertices shared by all three boundary sets at internal node `p : IntNode T₀`. -/
@[expose] noncomputable def nodeCxyz {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (p : IntNode T₀) :
    Finset V :=
  treeCrossSet P T₀ p.toTreeNode ∩ treeCrossSet P T₀ p.leftChild ∩ treeCrossSet P T₀ p.rightChild

/-- Vertices shared by the parent and left child boundary sets (excluding right child) at `p`. -/
@[expose] noncomputable def nodeCxy {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (p : IntNode T₀) :
    Finset V :=
  (treeCrossSet P T₀ p.toTreeNode ∩ treeCrossSet P T₀ p.leftChild) \ treeCrossSet P T₀ p.rightChild

/-- Vertices shared by the left and right child boundary sets (excluding parent) at `p`. -/
@[expose] noncomputable def nodeCyz {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (p : IntNode T₀) :
    Finset V :=
  (treeCrossSet P T₀ p.leftChild ∩ treeCrossSet P T₀ p.rightChild) \ treeCrossSet P T₀ p.toTreeNode

/-- Vertices shared by the parent and right child boundary sets (excluding left child) at `p`. -/
@[expose] noncomputable def nodeCxz {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (p : IntNode T₀) :
    Finset V :=
  (treeCrossSet P T₀ p.toTreeNode ∩ treeCrossSet P T₀ p.rightChild) \ treeCrossSet P T₀ p.leftChild

theorem mem_nodeCxyz_iff {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)} {p : IntNode T₀} {v : V} :
    v ∈ nodeCxyz P T₀ p ↔ v ∈ treeCrossSet P T₀ p.toTreeNode ∧
      v ∈ treeCrossSet P T₀ p.leftChild ∧ v ∈ treeCrossSet P T₀ p.rightChild := by
  simp [nodeCxyz]

theorem mem_nodeCxy_iff {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)} {p : IntNode T₀} {v : V} :
    v ∈ nodeCxy P T₀ p ↔ (v ∈ treeCrossSet P T₀ p.toTreeNode ∧
      v ∈ treeCrossSet P T₀ p.leftChild) ∧ v ∉ treeCrossSet P T₀ p.rightChild := by simp [nodeCxy]

theorem mem_nodeCyz_iff {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)} {p : IntNode T₀} {v : V} :
    v ∈ nodeCyz P T₀ p ↔ (v ∈ treeCrossSet P T₀ p.leftChild ∧
      v ∈ treeCrossSet P T₀ p.rightChild) ∧ v ∉ treeCrossSet P T₀ p.toTreeNode := by simp [nodeCyz]

theorem mem_nodeCxz_iff {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)} {p : IntNode T₀} {v : V} :
    v ∈ nodeCxz P T₀ p ↔ (v ∈ treeCrossSet P T₀ p.toTreeNode ∧
      v ∈ treeCrossSet P T₀ p.rightChild) ∧ v ∉ treeCrossSet P T₀ p.leftChild := by simp [nodeCxz]

/-- Matrix-multiplication rank used at internal node `p`. -/
@[expose] noncomputable def nodeMMRank {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (c d : ℕ)
    (p : IntNode T₀) : ℕ :=
  let a := (nodeCxy P T₀ p).card
  let b := (nodeCyz P T₀ p).card
  let e := (nodeCxz P T₀ p).card
  let s := min b (max a e)
  c ^ ((a - s) + (b - s) + (e - s)) * d ^ s

/-- Total rank-edge cardinality `c ^ |Cxyz| * nodeMMRank` at internal node `p`. -/
@[expose] noncomputable def nodeTotalRank {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (c d : ℕ)
    (p : IntNode T₀) : ℕ :=
  c ^ (nodeCxyz P T₀ p).card * nodeMMRank P T₀ c d p

theorem nodeTotalRank_eq_pow_mul {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (c d : ℕ)
    (p : IntNode T₀) :
    let m := (nodeCxyz P T₀ p).card
    let a := (nodeCxy P T₀ p).card
    let b := (nodeCyz P T₀ p).card
    let e := (nodeCxz P T₀ p).card
    let s := min b (max a e)
    nodeTotalRank P T₀ c d p = c ^ (m + ((a - s) + (b - s) + (e - s))) * d ^ s := by
  simp only [nodeTotalRank, nodeMMRank, pow_add, mul_assoc]

theorem card_nodeRankProd {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card)) (c d : ℕ)
    (p : IntNode T₀) :
    Fintype.card (({v : V // v ∈ nodeCxyz P T₀ p} → Fin c) × Fin (nodeMMRank P T₀ c d p)) =
      nodeTotalRank P T₀ c d p := by
  simp [nodeTotalRank, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]

/-- Exact base realization of `homCrossMap` along a binary tree `T₀` with `IsTreePartition T₀ univ`.
-/
@[expose] noncomputable def homCrossBaseCore {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (T₀ : BinTree (Fin P.edges.card))
    (hpart : IsTreePartition T₀ Set.univ)
    {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _)) :
    HyperTensorNetwork.{0} F :=
  let hR (p : IntNode T₀) :=
    rank_mm_pow_le hc hrank (nodeCxy P T₀ p).card (nodeCyz P T₀ p).card (nodeCxz P T₀ p).card
  let α (p : IntNode T₀) := (hR p).choose
  let β (p : IntNode T₀) := (hR p).choose_spec.choose
  let γ (p : IntNode T₀) := (hR p).choose_spec.choose_spec.choose
  let eXY (p : IntNode T₀) : ({v : V // v ∈ nodeCxy P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCxy P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eYZ (p : IntNode T₀) : ({v : V // v ∈ nodeCyz P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCyz P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eXZ (p : IntNode T₀) : ({v : V // v ∈ nodeCxz P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCxz P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let leafNode (idx : Fin P.edges.card) : TreeNode T₀ :=
    (TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
      (by rw [hpart.2]; trivial))).choose
  have hleaf_cls : ∀ idx : Fin P.edges.card, (leafNode idx).classify = .inr idx := fun idx =>
    (TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
      (by rw [hpart.2]; trivial))).choose_spec
  { V := (IntNode T₀ × Fin 3) ⊕ Fin P.edges.card
    E := IntNode T₀ ⊕ ((Σ q : TreeNode T₀, {v : V // v ∈ treeCrossSet P T₀ q}) ⊕
      (Σ idx : Fin P.edges.card, Option {v : V // v ∈ leafCrossSet P idx}))
    fintypeV := inferInstance
    decEqV := inferInstance
    fintypeE := inferInstance
    decEqE := inferInstance
    inc := fun u m =>
      match u, m with
      | .inl (p, _), .inl p' => p = p'
      | .inl (p, ⟨0, _⟩), .inr (.inl ⟨q, _⟩) => q = p.leftChild
      | .inl (p, ⟨1, _⟩), .inr (.inl ⟨q, _⟩) => q = p.rightChild
      | .inl (p, ⟨2, _⟩), .inr (.inl ⟨q, _⟩) => q = p.toTreeNode
      | .inl _, .inr (.inr _) => False
      | .inr _, .inl _ => False
      | .inr idx, .inr (.inl ⟨q, _⟩) => q.classify = .inr idx
      | .inr idx, .inr (.inr ⟨idx', _⟩) => idx = idx'
    decInc := fun u m => by
      rcases u with ⟨p, ⟨j, hj⟩⟩ | idx
      · cases m with
        | inl _ => exact inferInstance
        | inr m' =>
          cases m' with
          | inl _ =>
            match j, hj with
            | 0, _ => exact inferInstance
            | 1, _ => exact inferInstance
            | 2, _ => exact inferInstance
            | _ + 3, hlt => exact absurd hlt (by omega)
          | inr _ => exact inferInstance
      · cases m with
        | inl _ => exact inferInstance
        | inr m' => cases m' <;> exact inferInstance
    boundary := fun m => match m with | .inr (.inr _) => True | _ => False
    decBoundary := fun m => by
      cases m with
      | inl _ => exact inferInstance
      | inr m' => cases m' <;> exact inferInstance
    nondeg := fun m => by
      cases m with
      | inl p => exact ⟨.inl (p, 0), rfl⟩
      | inr m' =>
        cases m' with
        | inl qv =>
          rcases qv with ⟨q, v⟩
          cases hcls : q.classify with
          | inl p => exact ⟨.inl (p, 2), TreeNode.eq_toTreeNode_of_classify_inl hcls⟩
          | inr idx => exact ⟨.inr idx, hcls⟩
        | inr q => exact ⟨.inr q.1, rfl⟩
    idx := fun m =>
      match m with
      | .inl p => ({v : V // v ∈ nodeCxyz P T₀ p} → Fin c) × Fin (nodeMMRank P T₀ c d p)
      | .inr (.inl _) => Fin c
      | .inr (.inr ⟨idx, o⟩) => homCrossInIdx P c idx o
    fintypeIdx := fun m => by
      cases m with
      | inl p => exact inferInstance
      | inr m' => cases m' with
        | inl _ => exact inferInstance
        | inr q => exact instFintypeHomCrossInIdx P c q.1 q.2
    decEqIdx := fun m => by
      cases m with
      | inl p => exact inferInstance
      | inr m' => cases m' with
        | inl _ => exact inferInstance
        | inr q => exact instDecEqHomCrossInIdx P c q.1 q.2
    nonemptyIdx := fun m => by
      cases m with
      | inl p =>
        have hpos : 0 < nodeMMRank P T₀ c d p :=
          Nat.mul_pos (pow_pos hc _) (pow_pos hd _)
        exact ⟨(fun _ => ⟨0, hc⟩, ⟨0, hpos⟩)⟩
      | inr m' =>
        cases m' with
        | inl _ => exact ⟨⟨0, hc⟩⟩
        | inr q => exact nonemptyHomCrossInIdx P hc q.1 q.2
    tensor := fun u x => by
      classical
      exact match u with
      | .inl (p, ⟨0, _⟩) =>
          let sr := x ⟨.inl p, rfl⟩
          if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
              x ⟨.inr (.inl ⟨p.leftChild, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).2⟩⟩), rfl⟩ = sr.1 v
          then
            let fXY : {v : V // v ∈ nodeCxy P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.leftChild, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩⟩), rfl⟩
            let fYZ : {v : V // v ∈ nodeCyz P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.leftChild, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩⟩), rfl⟩
            α p sr.2 (eXY p fXY, eYZ p fYZ)
          else 0
      | .inl (p, ⟨1, _⟩) =>
          let sr := x ⟨.inl p, rfl⟩
          if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
              x ⟨.inr (.inl ⟨p.rightChild, ⟨v.1, (Finset.mem_inter.mp v.2).2⟩⟩), rfl⟩ = sr.1 v
          then
            let fYZ : {v : V // v ∈ nodeCyz P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.rightChild, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩⟩), rfl⟩
            let fXZ : {v : V // v ∈ nodeCxz P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.rightChild, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩⟩), rfl⟩
            β p sr.2 (eYZ p fYZ, eXZ p fXZ)
          else 0
      | .inl (p, ⟨2, _⟩) =>
          let sr := x ⟨.inl p, rfl⟩
          if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
              x ⟨.inr (.inl ⟨p.toTreeNode, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).1⟩⟩), rfl⟩ = sr.1 v
          then
            let fXY : {v : V // v ∈ nodeCxy P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.toTreeNode, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩⟩), rfl⟩
            let fXZ : {v : V // v ∈ nodeCxz P T₀ p} → Fin c := fun v =>
              x ⟨.inr (.inl ⟨p.toTreeNode, ⟨v.1,
                (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩⟩), rfl⟩
            γ p (eXY p fXY, eXZ p fXZ) sr.2
          else 0
      | .inr idx =>
          if ∀ v : {v : V // v ∈ leafCrossSet P idx},
              x ⟨.inr (.inl ⟨leafNode idx,
                ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩⟩),
                hleaf_cls idx⟩ =
              x ⟨.inr (.inr ⟨idx, some v⟩), rfl⟩
          then 1 else 0 }

/-- Tree consistency propagation: if node-level assignments `y` satisfy the local equality
constraints at every internal node `p`, then `y q v` is constant across all nodes `q` containing
`v` in their crossing set. -/
private theorem treeCross_const_of_local {k : ℕ} {V : Type} [Fintype V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (hpart : IsTreePartition T₀ Set.univ) {c : ℕ} (hc : 0 < c)
    (y : ∀ q : TreeNode T₀, {v : V // v ∈ treeCrossSet P T₀ q} → Fin c)
    (hloc : ∀ p : IntNode T₀,
      (∀ (v : V) (hx : v ∈ treeCrossSet P T₀ p.toTreeNode)
          (hy : v ∈ treeCrossSet P T₀ p.leftChild),
          y p.leftChild ⟨v, hy⟩ = y p.toTreeNode ⟨v, hx⟩) ∧
      (∀ (v : V) (hx : v ∈ treeCrossSet P T₀ p.toTreeNode)
          (hz : v ∈ treeCrossSet P T₀ p.rightChild),
          y p.rightChild ⟨v, hz⟩ = y p.toTreeNode ⟨v, hx⟩) ∧
      (∀ (v : V) (hy : v ∈ treeCrossSet P T₀ p.leftChild)
          (hz : v ∈ treeCrossSet P T₀ p.rightChild),
          y p.leftChild ⟨v, hy⟩ = y p.rightChild ⟨v, hz⟩)) :
    ∃ σ : V → Fin c, ∀ (q : TreeNode T₀) (v : {v : V // v ∈ treeCrossSet P T₀ q}),
      y q v = σ v.1 := by
  classical
  have hpair : ∀ (v : V) (t : BinTree (Fin P.edges.card)) (hnd : (treeLeaves t).Nodup)
      (f : TreeNode t → TreeNode T₀)
      (hsub : ∀ q : TreeNode t, (f q).subtree = q.subtree)
      (hstep : ∀ (p : IntNode t),
        (∀ (hx : v ∈ treeCrossSet P T₀ (f p.toTreeNode))
            (hy : v ∈ treeCrossSet P T₀ (f p.leftChild)),
            y (f p.leftChild) ⟨v, hy⟩ = y (f p.toTreeNode) ⟨v, hx⟩) ∧
        (∀ (hx : v ∈ treeCrossSet P T₀ (f p.toTreeNode))
            (hz : v ∈ treeCrossSet P T₀ (f p.rightChild)),
            y (f p.rightChild) ⟨v, hz⟩ = y (f p.toTreeNode) ⟨v, hx⟩) ∧
        (∀ (hy : v ∈ treeCrossSet P T₀ (f p.leftChild))
            (hz : v ∈ treeCrossSet P T₀ (f p.rightChild)),
            y (f p.leftChild) ⟨v, hy⟩ = y (f p.rightChild) ⟨v, hz⟩))
      (q₁ q₂ : TreeNode t)
      (h1 : v ∈ treeCrossSet P T₀ (f q₁)) (h2 : v ∈ treeCrossSet P T₀ (f q₂)),
      y (f q₁) ⟨v, h1⟩ = y (f q₂) ⟨v, h2⟩ := by
    intro v t
    induction t with
    | leaf a =>
      intro _ f _ _ q₁ q₂ h1 h2
      cases q₁; cases q₂; rfl
    | node l r ihl ihr =>
      intro hnd f hsub hstep q₁ q₂ h1 h2
      rw [treeLeaves_node, List.nodup_append] at hnd
      have hmem_of_out : ∀ {q : TreeNode (.node l r)},
          v ∈ treeCrossSet P T₀ (f q) →
          ∃ idx ∈ treeLeaves q.subtree, v ∈ (homFormEdgeEquiv P idx).1 := fun hq => by
        have hm := ((mem_treeCrossSet_iff _ v).mp hq).1
        rwa [hsub] at hm
      have hroot_mem_sub : ∀ {s : BinTree (Fin P.edges.card)} (q : TreeNode s),
          ∀ idx ∈ treeLeaves q.subtree, idx ∈ treeLeaves s := by
        intro s q; induction q with
        | here => exact fun _ h => h
        | goLeft _ ih => intro idx h; exact List.mem_append_left _ (ih idx h)
        | goRight _ ih => intro idx h; exact List.mem_append_right _ (ih idx h)
      have hL_cross_of_out : ∀ (q : TreeNode l),
          v ∈ treeCrossSet P T₀ (f (.goLeft q)) →
          (∃ idx : Fin P.edges.card, idx ∉ treeLeaves l ∧ v ∈ (homFormEdgeEquiv P idx).1) →
          v ∈ treeCrossSet P T₀ (f (.goLeft .here)) := fun q hq hout => by
        rw [mem_treeCrossSet_iff, hsub]
        obtain ⟨idx, hidx, hv⟩ := hmem_of_out hq
        exact ⟨⟨idx, hroot_mem_sub q idx hidx, hv⟩, hout⟩
      have hR_cross_of_out : ∀ (q : TreeNode r),
          v ∈ treeCrossSet P T₀ (f (.goRight q)) →
          (∃ idx : Fin P.edges.card, idx ∉ treeLeaves r ∧ v ∈ (homFormEdgeEquiv P idx).1) →
          v ∈ treeCrossSet P T₀ (f (.goRight .here)) := fun q hq hout => by
        rw [mem_treeCrossSet_iff, hsub]
        obtain ⟨idx, hidx, hv⟩ := hmem_of_out hq
        exact ⟨⟨idx, hroot_mem_sub q idx hidx, hv⟩, hout⟩
      have hL_ih := ihl hnd.1 (fun q => f (.goLeft q)) (fun q => hsub (.goLeft q))
        (fun p => hstep (.goLeft p))
      have hR_ih := ihr hnd.2.1 (fun q => f (.goRight q)) (fun q => hsub (.goRight q))
        (fun p => hstep (.goRight p))
      have hstep0 := hstep .here
      cases q₁ with
      | here =>
        cases q₂ with
        | here => rfl
        | goLeft q₂' =>
          have hout : ∃ idx, idx ∉ treeLeaves l ∧ v ∈ (homFormEdgeEquiv P idx).1 := by
            rcases ((mem_treeCrossSet_iff _ v).mp h1).2 with ⟨idx, hni, hv⟩
            rw [hsub, TreeNode.subtree, treeLeaves_node, List.mem_append] at hni
            exact ⟨idx, fun h => hni (Or.inl h), hv⟩
          have hL0 := hL_cross_of_out q₂' h2 hout
          exact (hstep0.1 h1 hL0).symm.trans (hL_ih .here q₂' hL0 h2)
        | goRight q₂' =>
          have hout : ∃ idx, idx ∉ treeLeaves r ∧ v ∈ (homFormEdgeEquiv P idx).1 := by
            rcases ((mem_treeCrossSet_iff _ v).mp h1).2 with ⟨idx, hni, hv⟩
            rw [hsub, TreeNode.subtree, treeLeaves_node, List.mem_append] at hni
            exact ⟨idx, fun h => hni (Or.inr h), hv⟩
          have hR0 := hR_cross_of_out q₂' h2 hout
          exact (hstep0.2.1 h1 hR0).symm.trans (hR_ih .here q₂' hR0 h2)
      | goLeft q₁' =>
        cases q₂ with
        | here =>
          have hout : ∃ idx, idx ∉ treeLeaves l ∧ v ∈ (homFormEdgeEquiv P idx).1 := by
            rcases ((mem_treeCrossSet_iff _ v).mp h2).2 with ⟨idx, hni, hv⟩
            rw [hsub, TreeNode.subtree, treeLeaves_node, List.mem_append] at hni
            exact ⟨idx, fun h => hni (Or.inl h), hv⟩
          have hL0 := hL_cross_of_out q₁' h1 hout
          exact (hL_ih q₁' .here h1 hL0).trans (hstep0.1 h2 hL0)
        | goLeft q₂' => exact hL_ih q₁' q₂' h1 h2
        | goRight q₂' =>
          obtain ⟨idx₁, hidx₁, hv₁⟩ := hmem_of_out h1
          obtain ⟨idx₂, hidx₂, hv₂⟩ := hmem_of_out h2
          have h1L : idx₁ ∈ treeLeaves l := hroot_mem_sub q₁' idx₁ hidx₁
          have h2R : idx₂ ∈ treeLeaves r := hroot_mem_sub q₂' idx₂ hidx₂
          have hL0 := hL_cross_of_out q₁' h1
            ⟨idx₂, fun h2L => hnd.2.2 idx₂ h2L idx₂ h2R rfl, hv₂⟩
          have hR0 := hR_cross_of_out q₂' h2
            ⟨idx₁, fun h1R => hnd.2.2 idx₁ h1L idx₁ h1R rfl, hv₁⟩
          exact (hL_ih q₁' .here h1 hL0).trans ((hstep0.2.2 hL0 hR0).trans (hR_ih .here q₂' hR0 h2))
      | goRight q₁' =>
        cases q₂ with
        | here =>
          have hout : ∃ idx, idx ∉ treeLeaves r ∧ v ∈ (homFormEdgeEquiv P idx).1 := by
            rcases ((mem_treeCrossSet_iff _ v).mp h2).2 with ⟨idx, hni, hv⟩
            rw [hsub, TreeNode.subtree, treeLeaves_node, List.mem_append] at hni
            exact ⟨idx, fun h => hni (Or.inr h), hv⟩
          have hR0 := hR_cross_of_out q₁' h1 hout
          exact (hR_ih q₁' .here h1 hR0).trans (hstep0.2.1 h2 hR0)
        | goLeft q₂' =>
          obtain ⟨idx₁, hidx₁, hv₁⟩ := hmem_of_out h1
          obtain ⟨idx₂, hidx₂, hv₂⟩ := hmem_of_out h2
          have h1R : idx₁ ∈ treeLeaves r := hroot_mem_sub q₁' idx₁ hidx₁
          have h2L : idx₂ ∈ treeLeaves l := hroot_mem_sub q₂' idx₂ hidx₂
          have hR0 := hR_cross_of_out q₁' h1
            ⟨idx₂, fun h2R => hnd.2.2 idx₂ h2L idx₂ h2R rfl, hv₂⟩
          have hL0 := hL_cross_of_out q₂' h2
            ⟨idx₁, fun h1L => hnd.2.2 idx₁ h1L idx₁ h1R rfl, hv₁⟩
          exact (hR_ih q₁' .here h1 hR0).trans
            ((hstep0.2.2 hL0 hR0).symm.trans (hL_ih .here q₂' hL0 h2))
        | goRight q₂' => exact hR_ih q₁' q₂' h1 h2
  refine ⟨fun v => if h : ∃ q : TreeNode T₀, v ∈ treeCrossSet P T₀ q then
      y h.choose ⟨v, h.choose_spec⟩ else ⟨0, hc⟩, fun q ⟨v, hv⟩ => ?_⟩
  have hex : ∃ q' : TreeNode T₀, v ∈ treeCrossSet P T₀ q' := ⟨q, hv⟩
  dsimp only
  rw [dite_eq_left hex]
  exact hpair v T₀ hpart.1 id (fun _ => rfl)
    (fun p => ⟨fun hx hy => (hloc p).1 v hx hy, fun hx hz => (hloc p).2.1 v hx hz,
      fun hy hz => (hloc p).2.2 v hy hz⟩) q hex.choose hv hex.choose_spec

/-- Exact realization of `homCrossMap F P hP c hc` via `homCrossBaseCore`. -/
@[expose] noncomputable def homCrossBaseRealization {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hP : P.edges.Nonempty)
    (T₀ : BinTree (Fin P.edges.card)) (hpart : IsTreePartition T₀ Set.univ)
    {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _)) :
    Realization (homCrossMap F P hP c hc) :=
  let core := homCrossBaseCore P T₀ hpart hc hd hrank
  let hR (p : IntNode T₀) :=
    rank_mm_pow_le hc hrank (nodeCxy P T₀ p).card (nodeCyz P T₀ p).card (nodeCxz P T₀ p).card
  let α (p : IntNode T₀) := (hR p).choose
  let β (p : IntNode T₀) := (hR p).choose_spec.choose
  let γ (p : IntNode T₀) := (hR p).choose_spec.choose_spec.choose
  let eXY (p : IntNode T₀) : ({v : V // v ∈ nodeCxy P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCxy P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eYZ (p : IntNode T₀) : ({v : V // v ∈ nodeCyz P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCyz P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eXZ (p : IntNode T₀) : ({v : V // v ∈ nodeCxz P T₀ p} → Fin c) ≃
      Fin (c ^ (nodeCxz P T₀ p).card) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let leafNode (idx : Fin P.edges.card) : TreeNode T₀ :=
    (TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
      (by rw [hpart.2]; trivial))).choose
  have hleaf_cls : ∀ idx : Fin P.edges.card, (leafNode idx).classify = .inr idx := fun idx =>
    (TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
      (by rw [hpart.2]; trivial))).choose_spec
  { core := core
    boundaryEquiv :=
      { toFun := fun ⟨m, hm⟩ =>
          match m, hm with
          | .inr (.inr q), _ => .inl q
          | .inl _, hm => False.elim hm
          | .inr (.inl _), hm => False.elim hm
        invFun := fun m =>
          match m with
          | .inl q => ⟨.inr (.inr q), True.intro⟩
          | .inr mo => mo.elim
        left_inv := fun ⟨m, hm⟩ => by
          cases m with
          | inl _ => exact False.elim hm
          | inr m' => cases m' with | inl _ => exact False.elim hm | inr _ => rfl
        right_inv := fun m => by
          cases m with | inl _ => rfl | inr mo => exact mo.elim }
    idxEquiv := fun ⟨m, hm⟩ =>
      match m, hm with
      | .inr (.inr _), _ => Equiv.refl _
      | .inl _, hm => False.elim hm
      | .inr (.inl _), hm => False.elim hm
    value_eq := fun x => by
      classical
      have hite_pos : ∀ {Q : Prop} {dQ : Decidable Q} {u w : F} (hQ : Q),
          @ite F Q dQ u w = u := by
        intro Q dQ u w hQ; cases dQ with | isTrue _ => rfl | isFalse hf => exact absurd hQ hf
      have hite_neg : ∀ {Q : Prop} {dQ : Decidable Q} {u w : F} (hQ : ¬Q),
          @ite F Q dQ u w = w := by
        intro Q dQ u w hQ; cases dQ with | isTrue ht => exact absurd ht hQ | isFalse _ => rfl
      let bPos : Position core.BoundaryMode (fun m => core.idx m.1) := fun ⟨m, hm⟩ =>
        match m, hm with
        | .inr (.inr q), _ => x (.inl q)
        | .inl _, hm => False.elim hm
        | .inr (.inl _), hm => False.elim hm
      refine (congrArg core.value (show _ = bPos from funext fun ⟨m, hm⟩ => by
        cases m with
        | inl _ => exact False.elim hm
        | inr m' => cases m' with | inl _ => exact False.elim hm | inr _ => rfl)).trans ?_
      let _ := core.fintypeE; let _ := core.decEqE
      let _ := core.decBoundary; let _ := core.fintypeIdx
      rw [core.value_eq_sum_prod]
      let ZR := ∀ p : IntNode T₀,
        ({v : V // v ∈ nodeCxyz P T₀ p} → Fin c) × Fin (nodeMMRank P T₀ c d p)
      let Y := ∀ q : TreeNode T₀, {v : V // v ∈ treeCrossSet P T₀ q} → Fin c
      let eInt : (ZR × Y) ≃ Position core.InternalMode (fun m => core.idx m.1) :=
        { toFun := fun ⟨zr, y⟩ ⟨m, hm⟩ =>
            match m, hm with
            | .inl p, _ => zr p
            | .inr (.inl ⟨q, v⟩), _ => y q v
            | .inr (.inr _), hm => False.elim (hm True.intro)
          invFun := fun z =>
            (fun p => z ⟨.inl p, fun h => h⟩,
             fun q v => z ⟨.inr (.inl ⟨q, v⟩), fun h => h⟩)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun z => funext fun ⟨m, hm⟩ => by
            cases m with
            | inl _ => rfl
            | inr m' => cases m' with | inl _ => rfl | inr _ => exact False.elim (hm True.intro) }
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl, Fintype.sum_prod_type]
      let fXY_L (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCxy P T₀ p} → Fin c := fun v =>
        y p.leftChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩
      let fXY_X (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCxy P T₀ p} → Fin c := fun v =>
        y p.toTreeNode ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩
      let fYZ_L (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCyz P T₀ p} → Fin c := fun v =>
        y p.leftChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩
      let fYZ_R (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCyz P T₀ p} → Fin c := fun v =>
        y p.rightChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩
      let fXZ_R (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCxz P T₀ p} → Fin c := fun v =>
        y p.rightChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).2⟩
      let fXZ_X (y : Y) (p : IntNode T₀) : {v : V // v ∈ nodeCxz P T₀ p} → Fin c := fun v =>
        y p.toTreeNode ⟨v.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.2).1).1⟩
      let pFac (y : Y) (p : IntNode T₀)
          (sr : ({v : V // v ∈ nodeCxyz P T₀ p} → Fin c) × Fin (nodeMMRank P T₀ c d p)) : F :=
        (if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
            y p.leftChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).2⟩ = sr.1 v
          then α p sr.2 (eXY p (fXY_L y p), eYZ p (fYZ_L y p)) else 0) *
        (if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
            y p.rightChild ⟨v.1, (Finset.mem_inter.mp v.2).2⟩ = sr.1 v
          then β p sr.2 (eYZ p (fYZ_R y p), eXZ p (fXZ_R y p)) else 0) *
        (if ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
            y p.toTreeNode ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).1⟩ = sr.1 v
          then γ p (eXY p (fXY_X y p), eXZ p (fXZ_X y p)) sr.2 else 0)
      have hterm : ∀ (zr : ZR) (y : Y),
          (∏ u : core.V, core.tensor u (fun m => core.combinePos bPos (eInt (zr, y)) m.1)) =
          (∏ p : IntNode T₀, pFac y p (zr p)) *
          (if ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ leafCrossSet P idx}),
              y (leafNode idx) ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩ =
                (x (.inl ⟨idx, some v⟩) : Fin c)
           then 1 else 0) := by
        intro zr y
        let pos := core.combinePos bPos (eInt (zr, y))
        have hpos_r : ∀ p, pos (.inl p) = zr p := fun p => by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inl p) (fun h => h)]; rfl
        have hpos_c : ∀ q v, pos (.inr (.inl ⟨q, v⟩)) = y q v := fun q v => by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inr (.inl ⟨q, v⟩)) (fun h => h)]; rfl
        have hpos_b : ∀ q, pos (.inr (.inr q)) = x (.inl q) := fun q => by
          dsimp only [pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inr (.inr q)) True.intro]
        change (∏ u : (IntNode T₀ × Fin 3) ⊕ Fin P.edges.card,
          core.tensor u (fun m => pos m.1)) = _
        rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
        congr 1
        · refine Finset.prod_congr rfl fun p _ => ?_
          rw [Fin.prod_univ_three]
          dsimp only [core, homCrossBaseCore, pFac, fXY_L, fXY_X, fYZ_L, fYZ_R, fXZ_R, fXZ_X]
          simp only [hpos_r, hpos_c]
          exact congrArg₂ (· * ·)
            (congrArg₂ (· * ·) (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl))
            (if_congr Iff.rfl rfl rfl)
        · have hleaf_eq : ∀ idx : Fin P.edges.card,
              core.tensor (.inr idx) (fun m => pos m.1) =
              if ∀ v : {v : V // v ∈ leafCrossSet P idx},
                  y (leafNode idx)
                    ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩ =
                    (x (.inl ⟨idx, some v⟩) : Fin c)
              then 1 else 0 := fun idx => by
            dsimp only [core, homCrossBaseCore]
            simp only [hpos_c, hpos_b]
            exact if_congr Iff.rfl rfl rfl
          rw [Finset.prod_congr rfl fun idx _ => hleaf_eq idx]
          by_cases hall : ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ leafCrossSet P idx}),
              y (leafNode idx) ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩ =
                (x (.inl ⟨idx, some v⟩) : Fin c)
          · rw [hite_pos hall]
            exact Finset.prod_eq_one fun idx _ => hite_pos (hall idx)
          · rw [hite_neg hall]
            push Not at hall
            rcases hall with ⟨idx, v, hne⟩
            exact Finset.prod_eq_zero (Finset.mem_univ idx) (hite_neg fun h => hne (h v))
      let locProp (y : Y) (p : IntNode T₀) : Prop :=
        (∀ (v : V) (hx : v ∈ treeCrossSet P T₀ p.toTreeNode)
            (hy : v ∈ treeCrossSet P T₀ p.leftChild),
            y p.leftChild ⟨v, hy⟩ = y p.toTreeNode ⟨v, hx⟩) ∧
        (∀ (v : V) (hx : v ∈ treeCrossSet P T₀ p.toTreeNode)
            (hz : v ∈ treeCrossSet P T₀ p.rightChild),
            y p.rightChild ⟨v, hz⟩ = y p.toTreeNode ⟨v, hx⟩) ∧
        (∀ (v : V) (hy : v ∈ treeCrossSet P T₀ p.leftChild)
            (hz : v ∈ treeCrossSet P T₀ p.rightChild),
            y p.leftChild ⟨v, hy⟩ = y p.rightChild ⟨v, hz⟩)
      have hpSum : ∀ (y : Y) (p : IntNode T₀),
          (∑ sr : ({v : V // v ∈ nodeCxyz P T₀ p} → Fin c) × Fin (nodeMMRank P T₀ c d p),
            pFac y p sr) = if locProp y p then 1 else 0 := by
        intro y p
        rw [Fintype.sum_prod_type]
        let zStar : {v : V // v ∈ nodeCxyz P T₀ p} → Fin c :=
          fun v => y p.toTreeNode ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).1⟩
        rw [Finset.sum_eq_single zStar]
        · by_cases hxyz :
              (∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
                y p.leftChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).2⟩ =
                  zStar v) ∧
              (∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
                y p.rightChild ⟨v.1, (Finset.mem_inter.mp v.2).2⟩ = zStar v)
          · have hsum_r : (∑ r : Fin (nodeMMRank P T₀ c d p), pFac y p (zStar, r)) =
                if (∀ v, fXY_L y p v = fXY_X y p v) ∧
                   (∀ v, fYZ_L y p v = fYZ_R y p v) ∧
                   (∀ v, fXZ_R y p v = fXZ_X y p v)
                then 1 else 0 := by
              have hcongr : (∑ r : Fin (nodeMMRank P T₀ c d p), pFac y p (zStar, r)) =
                  ∑ r : Fin (nodeMMRank P T₀ c d p),
                    α p r (eXY p (fXY_L y p), eYZ p (fYZ_L y p)) *
                    β p r (eYZ p (fYZ_R y p), eXZ p (fXZ_R y p)) *
                    γ p (eXY p (fXY_X y p), eXZ p (fXZ_X y p)) r := by
                refine Finset.sum_congr rfl fun r _ => ?_
                dsimp only [pFac]
                rw [hite_pos hxyz.1, hite_pos hxyz.2, hite_pos (fun _ => rfl)]
              rw [hcongr]
              have hmm := congrFun (congrFun (congrFun (hR p).choose_spec.choose_spec.choose_spec
                (eXY p (fXY_L y p), eYZ p (fYZ_L y p)))
                (eYZ p (fYZ_R y p), eXZ p (fXZ_R y p)))
                (eXY p (fXY_X y p), eXZ p (fXZ_X y p))
              rw [Cslib.Tensor.restrict_unit, Cslib.Tensor.mm_apply] at hmm
              refine Eq.trans hmm ?_
              dsimp only
              have hiff : (eXY p (fXY_L y p) = eXY p (fXY_X y p) ∧
                  eYZ p (fYZ_L y p) = eYZ p (fYZ_R y p) ∧ eXZ p (fXZ_R y p) = eXZ p (fXZ_X y p)) ↔
                  ((∀ v, fXY_L y p v = fXY_X y p v) ∧ (∀ v, fYZ_L y p v = fYZ_R y p v) ∧
                  (∀ v, fXZ_R y p v = fXZ_X y p v)) :=
                ⟨fun ⟨h1, h2, h3⟩ => ⟨congrFun ((eXY p).injective h1),
                    congrFun ((eYZ p).injective h2), congrFun ((eXZ p).injective h3)⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨congrArg (eXY p) (funext h1),
                    congrArg (eYZ p) (funext h2), congrArg (eXZ p) (funext h3)⟩⟩
              by_cases hQ : (∀ v, fXY_L y p v = fXY_X y p v) ∧
                  (∀ v, fYZ_L y p v = fYZ_R y p v) ∧ (∀ v, fXZ_R y p v = fXZ_X y p v)
              · exact (hite_pos (hiff.mpr hQ)).trans (hite_pos hQ).symm
              · exact (hite_neg (fun h' => hQ (hiff.mp h'))).trans (hite_neg hQ).symm
            rw [hsum_r]
            have hloc_iff : ((∀ v, fXY_L y p v = fXY_X y p v) ∧
                (∀ v, fYZ_L y p v = fYZ_R y p v) ∧ (∀ v, fXZ_R y p v = fXZ_X y p v)) ↔
                locProp y p := by
              refine ⟨fun ⟨hxy, hyz, hxz⟩ => ⟨fun v hx hy => ?_, fun v hx hz => ?_,
                  fun v hy hz => ?_⟩, fun ⟨h1, h2, h3⟩ =>
                  ⟨fun v => h1 v.1 _ _, fun v => h3 v.1 _ _, fun v => h2 v.1 _ _⟩⟩
              · by_cases hz : v ∈ treeCrossSet P T₀ p.rightChild
                · exact hxyz.1 ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, hy⟩, hz⟩⟩
                · exact hxy ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx, hy⟩, hz⟩⟩
              · by_cases hy : v ∈ treeCrossSet P T₀ p.leftChild
                · exact hxyz.2 ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, hy⟩, hz⟩⟩
                · exact hxz ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx, hz⟩, hy⟩⟩
              · by_cases hx : v ∈ treeCrossSet P T₀ p.toTreeNode
                · exact (hxyz.1 ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, hy⟩, hz⟩⟩).trans
                    (hxyz.2 ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, hy⟩, hz⟩⟩).symm
                · exact hyz ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hy, hz⟩, hx⟩⟩
            by_cases hL : locProp y p
            · exact (hite_pos (hloc_iff.mpr hL)).trans (hite_pos hL).symm
            · exact (hite_neg (fun h' => hL (hloc_iff.mp h'))).trans (hite_neg hL).symm
          · rw [hite_neg (fun ⟨h1, h2, _⟩ => hxyz ⟨fun v => h1 v.1 _ _, fun v => h2 v.1 _ _⟩)]
            refine Finset.sum_eq_zero fun r _ => ?_
            dsimp only [pFac]
            by_cases h1 : ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
                y p.leftChild ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).2⟩ = zStar v
            · rw [hite_neg (fun h => hxyz ⟨h1, h⟩), mul_zero, zero_mul]
            · rw [hite_neg h1, zero_mul, zero_mul]
        · intro z _ hne
          refine Finset.sum_eq_zero fun r _ => ?_
          dsimp only [pFac]
          have hnot : ¬ ∀ v : {v : V // v ∈ nodeCxyz P T₀ p},
              y p.toTreeNode ⟨v.1, (Finset.mem_inter.mp (Finset.mem_inter.mp v.2).1).1⟩ = z v :=
            fun h => hne (funext fun v => (h v).symm)
          rw [hite_neg hnot, mul_zero]
        · exact fun h => False.elim (h (Finset.mem_univ _))
      rw [Finset.sum_comm]
      have hcollapse :
          (∑ y : Y, ∑ zr : ZR, ∏ u : core.V,
            core.tensor u (fun m => core.combinePos bPos (eInt (zr, y)) m.1)) =
          ∑ y : Y,
            (if ∀ p : IntNode T₀, locProp y p then (1 : F) else 0) *
            (if ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ leafCrossSet P idx}),
                y (leafNode idx) ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩ =
                  (x (.inl ⟨idx, some v⟩) : Fin c)
             then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_congr rfl fun zr _ => hterm zr y, ← Finset.sum_mul]
        congr 1
        rw [← Fintype.prod_sum (fun p sr => pFac y p sr),
          Finset.prod_congr rfl fun p _ => hpSum y p]
        by_cases hall : ∀ p : IntNode T₀, locProp y p
        · rw [hite_pos hall]; exact Finset.prod_eq_one fun p _ => hite_pos (hall p)
        · rw [hite_neg hall]; push Not at hall; rcases hall with ⟨p, hp⟩
          exact Finset.prod_eq_zero (Finset.mem_univ p) (hite_neg hp)
      rw [hcollapse]
      let j : ∀ idx : Fin P.edges.card,
          Position (Option {v : V // v ∈ leafCrossSet P idx}) (homCrossInIdx P c idx) :=
        fun idx o => x (.inl ⟨idx, o⟩)
      let j' : Position PEmpty.{1} (fun m => m.elim) := fun m => m.elim
      have hx : x = (homCrossMap F P hP c hc).combinePos j j' := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      have hhat := hatTensor_homCrossMap (F := F) hP hc j j'
      rw [← hx] at hhat; rw [hhat]
      have hcross_has_leaf : ∀ (q : TreeNode T₀) (v : V), v ∈ treeCrossSet P T₀ q →
          ∃ idx : Fin P.edges.card, v ∈ leafCrossSet P idx := fun q v hv => by
        rcases (mem_treeCrossSet_iff q v).mp hv with ⟨⟨idx, hidx, hv1⟩, ⟨idx', hidx', hv2⟩⟩
        exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, idx',
          fun hEq => hidx' (hEq ▸ hidx), hv2⟩⟩
      by_cases hEx : ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
          (v : {v : V // v ∈ leafCrossSet P idx}), j idx (some v) = σ v.1
      · rw [hite_pos hEx]; rcases hEx with ⟨σ, hσ⟩
        let yStar : Y := fun _ v => σ v.1
        rw [Finset.sum_eq_single yStar]
        · have hleaf_star : ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ leafCrossSet P idx}),
              yStar (leafNode idx)
                ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩ =
                (x (.inl ⟨idx, some v⟩) : Fin c) := fun idx v => (hσ idx v).symm
          rw [hite_pos (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩),
            hite_pos hleaf_star, mul_one]
        · intro y _ hne
          by_cases hloc : ∀ p : IntNode T₀, locProp y p
          · rw [hite_pos hloc, hite_neg (fun hleaf => hne (by
              obtain ⟨σ', hσ'⟩ := treeCross_const_of_local hpart hc y hloc
              funext q ⟨v, hv⟩
              obtain ⟨idx, hidx⟩ := hcross_has_leaf q v hv
              exact (hσ' q ⟨v, hv⟩).trans ((hσ' (leafNode idx)
                ⟨v, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ hidx⟩).symm.trans
                ((hleaf idx ⟨v, hidx⟩).trans (hσ idx ⟨v, hidx⟩))))), mul_zero]
          · rw [hite_neg hloc, zero_mul]
        · exact fun h => False.elim (h (Finset.mem_univ _))
      · rw [hite_neg hEx]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hloc : ∀ p : IntNode T₀, locProp y p
        · rw [hite_pos hloc, hite_neg (fun hleaf => hEx (by
            obtain ⟨σ', hσ'⟩ := treeCross_const_of_local hpart hc y hloc
            exact ⟨σ', fun idx v => (hleaf idx v).symm.trans (hσ' (leafNode idx)
              ⟨v.1, (treeCrossSet_of_classify_inr (hleaf_cls idx)).symm ▸ v.2⟩)⟩)), mul_zero]
        · rw [hite_neg hloc, zero_mul] }

end Papers.toc_v018a016
