module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v2),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Lattice

/-!
# Filesystem Namespaces, Commands, Semantics, and Execution Order

This module formalizes Section 3 of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A
Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».Namespace`, `Namespace.Step`, `Namespace.IsAnc`,
  `Namespace.IsAncEq`, `Namespace.Comparable`, `Namespace.Incomp`, `Namespace.toSimpleGraph`,
  `Namespace.isRootedForest`: rooted-forest namespaces and their ancestor partial order.
- `Papers.«arxiv-2210.04565».NodeType`, `NodeVal`, `Filesystem`: node types (`empty`, `file`,
  `dir`), node values, and finite-support filesystems satisfying the tree property.
- `Papers.«arxiv-2210.04565».Cmd`, `Cmd.IsNull`, `Cmd.IsStructural`, `Cmd.IsTransient`,
  `Cmd.IsConstructor`, `Cmd.IsDestructor`, `Cmd.inv`, `invSeq`: internal filesystem commands and
  their classification and inverses.
- `Papers.«arxiv-2210.04565».applyCmd`, `applySeq`, `SemEquiv`, `SemLe`, `NonBreaking`: command
  application, left-to-right sequence execution, semantic equivalence, semantic extension, and
  non-breaking sequences, including `applySeq_inv` and `isNull_iff_semLe_nil`.
- `Papers.«arxiv-2210.04565».ExecOrder`, `ExecChain`: the execution order `≪` and `≪`-chains.

## Source correspondence

- `subsec:filesystem` (`data-sync.tex:493-531`): `Namespace`, `Namespace.IsAnc`,
  `Namespace.IsAncEq`, `Namespace.Comparable`, `Namespace.Incomp`, `NodeType`, `NodeVal`,
  `Filesystem`.
- `subsec:commands` (`data-sync.tex:533-612`): `Cmd`, `Cmd.Applicable`, `applyCmd`, `applySeq`,
  `SemEquiv`, `SemLe`, `NonBreaking`, `Cmd.inv`, `invSeq`, `applySeq_inv`.
- Section 3.3 (`data-sync.tex:614-644`): `Cmd.IsStructural`, `Cmd.IsTransient`, `Cmd.IsNull`,
  `Cmd.IsConstructor`, `Cmd.IsDestructor`, `isNull_iff_semLe_nil`.
- `def:ex-order` (`data-sync.tex:649-656`, `data-sync.tex:663-676`): `ExecOrder`, `ExecChain`,
  `ExecOrder.same_dir_or_destr`, `ExecOrder.not_constructor_destructor`.
-/

namespace Papers.arxiv_2210_04565

/-! ### 0. Exposed Core Data Types -/

section ExposedTypes

@[expose] public section

/-- A filesystem namespace on a node set `N`: a partial parent function returning `none` on roots
and `some p` on non-roots, forming a collection of rooted trees (no cycles or infinite upward
chains). -/
structure Namespace (N : Type*) where
  /-- Partial parent map returning the parent of non-root nodes and `none` on roots. -/
  parent : N → Option N
  /-- Well-foundedness of the parent relation ensures every node lies below a unique root. -/
  wf : WellFounded (fun p c : N ↦ parent c = some p)

/-- The three node content types: empty (`𝕆`), file (`𝔽`), and directory (`𝔻`). -/
inductive NodeType
  | empty
  | file
  | dir
  deriving DecidableEq, Repr

/-- Values stored at filesystem nodes with file content type `F`. -/
inductive NodeVal (F : Type*)
  | empty
  | file (content : F)
  | dir
  deriving DecidableEq, Repr

/-- A filesystem over `ns` populates each node with a `NodeVal F`, satisfies the tree property
(every non-empty node has a directory parent), and has a finite visible (non-empty) part. -/
structure Filesystem {N : Type*} (ns : Namespace N) (F : Type*) where
  /-- Content stored at each node. -/
  val : N → NodeVal F
  /-- Tree property: any non-empty node's parent must be a directory. -/
  tree_prop : ∀ ⦃p c : N⦄, ns.parent c = some p → val c ≠ .empty → val p = .dir
  /-- Finiteness of the visible (non-empty) part of the filesystem. -/
  finite_support : {n : N | val n ≠ .empty}.Finite

/-- An internal filesystem command `⟨n, x, y⟩` acting on node `n` with precondition `x` and
postcondition `y`. -/
structure Cmd (N F : Type*) where
  /-- Target node. -/
  node : N
  /-- Expected value before execution. -/
  pre : NodeVal F
  /-- Resulting value after execution. -/
  post : NodeVal F
  deriving DecidableEq, Repr

end

end ExposedTypes

public section

/-! ### 1. Namespaces and Ancestor Order -/

section Namespace

variable {N : Type*} (ns : Namespace N)

/-- Immediate parent step: `ns.Step p c` holds when `p` is the parent of `c`. -/
def Namespace.Step (p c : N) : Prop := ns.parent c = some p

theorem Namespace.step_def (p c : N) : ns.Step p c ↔ ns.parent c = some p := Iff.rfl

/-- Strict ancestor relation `n ≺ m` (`n` is strictly above `m`). -/
def Namespace.IsAnc (n m : N) : Prop := Relation.TransGen ns.Step n m

theorem Namespace.isAnc_def (n m : N) :
    ns.IsAnc n m ↔ Relation.TransGen ns.Step n m := Iff.rfl

/-- Reflexive-transitive ancestor relation `n ≼ m` (`n ≺ m` or `n = m`). -/
def Namespace.IsAncEq (n m : N) : Prop := Relation.ReflTransGen ns.Step n m

theorem Namespace.isAncEq_def (n m : N) :
    ns.IsAncEq n m ↔ Relation.ReflTransGen ns.Step n m := Iff.rfl

/-- Two nodes are comparable if one is an ancestor of (or equal to) the other. -/
def Namespace.Comparable (n m : N) : Prop := ns.IsAncEq n m ∨ ns.IsAncEq m n

theorem Namespace.comparable_def (n m : N) :
    ns.Comparable n m ↔ ns.IsAncEq n m ∨ ns.IsAncEq m n := Iff.rfl

/-- Two nodes are independent (uncomparable), written `n ∥ m`, if neither is `≼` the other. -/
def Namespace.Incomp (n m : N) : Prop := ¬ ns.Comparable n m

theorem Namespace.incomp_def (n m : N) : ns.Incomp n m ↔ ¬ ns.Comparable n m := Iff.rfl

@[simp] theorem Namespace.isAncEq_refl (n : N) : ns.IsAncEq n n :=
  Relation.ReflTransGen.refl

theorem Namespace.isAnc_wf : WellFounded ns.IsAnc := ns.wf.transGen

theorem Namespace.isAnc_irrefl (n : N) : ¬ ns.IsAnc n n :=
  fun h ↦ @WellFounded.asymmetric N ns.IsAnc (ns.isAnc_wf) n n h h

theorem Namespace.isAnc_trans {a b c : N} (hab : ns.IsAnc a b) (hbc : ns.IsAnc b c) :
    ns.IsAnc a c :=
  Relation.TransGen.trans hab hbc

theorem Namespace.isAnc_of_parent {p c : N} (h : ns.parent c = some p) : ns.IsAnc p c :=
  Relation.TransGen.single h

theorem Namespace.isAncEq_of_parent {p c : N} (h : ns.parent c = some p) : ns.IsAncEq p c :=
  Relation.ReflTransGen.single h

theorem Namespace.isAncEq_of_isAnc {a b : N} (h : ns.IsAnc a b) : ns.IsAncEq a b :=
  Relation.TransGen.to_reflTransGen h

theorem Namespace.isAncEq_trans {a b c : N} (hab : ns.IsAncEq a b) (hbc : ns.IsAncEq b c) :
    ns.IsAncEq a c :=
  Relation.ReflTransGen.trans hab hbc

theorem Namespace.isAnc_iff_isAncEq_and_ne {a b : N} :
    ns.IsAnc a b ↔ ns.IsAncEq a b ∧ a ≠ b := by
  constructor
  · intro h
    refine ⟨ns.isAncEq_of_isAnc h, fun heq ↦ ns.isAnc_irrefl a (heq ▸ h)⟩
  · rintro ⟨h, hne⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
    · exact (hne rfl).elim
    · exact ht

theorem Namespace.isAncEq_antisymm {a b : N} (hab : ns.IsAncEq a b) (hba : ns.IsAncEq b a) :
    a = b := by
  by_contra hne
  have h1 : ns.IsAnc a b := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hab, hne⟩
  have h2 : ns.IsAnc b a := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hba, Ne.symm hne⟩
  exact ns.isAnc_irrefl a (ns.isAnc_trans h1 h2)

theorem Namespace.parent_ne_self {p c : N} (h : ns.parent c = some p) : p ≠ c := by
  intro heq
  rw [heq] at h
  exact ns.isAnc_irrefl c (ns.isAnc_of_parent h)

theorem Namespace.isAnc_of_isAnc_of_isAncEq {a b c : N}
    (hab : ns.IsAnc a b) (hbc : ns.IsAncEq b c) : ns.IsAnc a c := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hbc with rfl | hbc'
  · exact hab
  · exact ns.isAnc_trans hab hbc'

theorem Namespace.isAnc_of_isAncEq_of_isAnc {a b c : N}
    (hab : ns.IsAncEq a b) (hbc : ns.IsAnc b c) : ns.IsAnc a c := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
  · exact hbc
  · exact ns.isAnc_trans hab' hbc

theorem Namespace.isAnc_iff_exists_parent_top {a b : N} :
    ns.IsAnc a b ↔ ∃ c, ns.parent c = some a ∧ ns.IsAncEq c b := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | @single c hcb => exact ⟨b, hcb, ns.isAncEq_refl b⟩
    | @head x y hxy hyb _ => exact ⟨y, hxy, ns.isAncEq_of_isAnc hyb⟩
  · rintro ⟨c, hac, hcb⟩
    exact ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hac) hcb

theorem Namespace.isAnc_iff_exists_parent_bot {a b : N} :
    ns.IsAnc a b ↔ ∃ p, ns.IsAncEq a p ∧ ns.parent b = some p := by
  constructor
  · intro h
    cases h with
    | single hac => exact ⟨a, ns.isAncEq_refl a, hac⟩
    | tail hab hbc => exact ⟨_, ns.isAncEq_of_isAnc hab, hbc⟩
  · rintro ⟨p, hap, hpb⟩
    exact ns.isAnc_of_isAncEq_of_isAnc hap (ns.isAnc_of_parent hpb)

theorem Namespace.comparable_symm {a b : N} (h : ns.Comparable a b) : ns.Comparable b a :=
  h.symm

@[simp] theorem Namespace.comparable_refl (a : N) : ns.Comparable a a :=
  Or.inl (ns.isAncEq_refl a)

theorem Namespace.incomp_symm {a b : N} (h : ns.Incomp a b) : ns.Incomp b a :=
  fun hba ↦ h hba.symm

theorem Namespace.incomp_irrefl (a : N) : ¬ ns.Incomp a a :=
  fun h ↦ h (ns.comparable_refl a)

theorem Namespace.incomp_ne {a b : N} (h : ns.Incomp a b) : a ≠ b :=
  fun heq ↦ h (heq ▸ ns.comparable_refl a)

/-- Ancestors of a common node `c` are comparable: `a ≼ c` and `b ≼ c` imply `a ≼ b ∨ b ≼ a`. -/
theorem Namespace.comparable_of_isAncEq_left {a b c : N}
    (hac : ns.IsAncEq a c) (hbc : ns.IsAncEq b c) : ns.Comparable a b := by
  induction hbc using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hac
  | @head x y hxy hyc ih =>
    rcases ih with hay | hya
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hay with rfl | hay_s
      · exact Or.inr (ns.isAncEq_of_parent hxy)
      · obtain ⟨d, had, hdy⟩ := ns.isAnc_iff_exists_parent_bot.mp hay_s
        have hdx : d = x := Option.some.inj (hdy.symm.trans hxy)
        exact Or.inl (hdx ▸ had)
    · exact Or.inr (ns.isAncEq_trans (ns.isAncEq_of_parent hxy) hya)

/-- If `b` is comparable to `c` and `a ≼ b`, then `a` is comparable to `c`. -/
theorem Namespace.comparable_of_isAncEq_of_comparable {a b c : N}
    (hab : ns.IsAncEq a b) (hbc : ns.Comparable b c) : ns.Comparable a c := by
  rcases hbc with hbc | hcb
  · exact Or.inl (ns.isAncEq_trans hab hbc)
  · exact ns.comparable_of_isAncEq_left hab hcb

/-- If `ns.parent c = some p` and `a` is comparable to `c` with `a ≠ c`, then `a` is comparable
to `p`. -/
theorem Namespace.comparable_parent_of_comparable_ne {a c p : N}
    (hpc : ns.parent c = some p) (hac : ns.Comparable a c) (hne : a ≠ c) :
    ns.Comparable a p := by
  rcases hac with hac | hca
  · obtain ⟨q, haq, hqc⟩ := ns.isAnc_iff_exists_parent_bot.mp
      ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hac, hne⟩)
    have hqp : q = p := Option.some.inj (hqc.symm.trans hpc)
    exact Or.inl (hqp ▸ haq)
  · exact Or.inr (ns.isAncEq_trans (ns.isAncEq_of_parent hpc) hca)

/-- Every node has finitely many ancestors. -/
theorem Namespace.finite_ancestors (m : N) : {n : N | ns.IsAncEq n m}.Finite := by
  induction m using ns.wf.induction with
  | h m ih =>
    cases hm : ns.parent m with
    | none =>
      have hsub : {n : N | ns.IsAncEq n m} ⊆ {m} := by
        intro n hn
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hn with rfl | hnt
        · exact Set.mem_singleton m
        · obtain ⟨p, _, hpm⟩ := ns.isAnc_iff_exists_parent_bot.mp hnt
          simp [hm] at hpm
      exact (Set.finite_singleton m).subset hsub
    | some p =>
      have hp_fin : {n : N | ns.IsAncEq n p}.Finite := ih p hm
      have hsub : {n : N | ns.IsAncEq n m} ⊆ insert m {n : N | ns.IsAncEq n p} := by
        intro n hn
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hn with rfl | hnt
        · exact Set.mem_insert m _
        · obtain ⟨q, hnq, hqm⟩ := ns.isAnc_iff_exists_parent_bot.mp hnt
          have hqp : q = p := Option.some.inj (hqm.symm.trans hm)
          exact Set.mem_insert_of_mem m (hqp ▸ hnq)
      exact (hp_fin.insert m).subset hsub

/-- Set of root nodes of the namespace `ns`. -/
def Namespace.roots : Set N := {n : N | ns.parent n = none}

theorem Namespace.roots_def : ns.roots = {n : N | ns.parent n = none} := by rfl

/-- Undirected forest graph induced by `ns`. -/
def Namespace.toSimpleGraph : SimpleGraph N where
  Adj u v := ns.parent u = some v ∨ ns.parent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;> exact ns.parent_ne_self h rfl⟩

@[simp, grind =] theorem Namespace.toSimpleGraph_adj (u v : N) :
    ns.toSimpleGraph.Adj u v ↔ ns.parent u = some v ∨ ns.parent v = some u := by rfl

private def Namespace.optParent (n : Option N) : Option N :=
  match n with
  | none => none
  | some x => ns.parent x

private theorem Namespace.optParent_none : ns.optParent none = none := by rfl

private theorem Namespace.optParent_reaches_none (x : Option N) :
    ∃ k, (ns.optParent)^[k] x = none := by
  cases x with
  | none => exact ⟨0, rfl⟩
  | some v =>
    induction v using ns.wf.induction with
    | h v ih =>
      cases hv : ns.parent v with
      | none =>
        refine ⟨1, ?_⟩
        simp [Namespace.optParent, hv]
      | some p =>
        obtain ⟨k, hk⟩ := ih p hv
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simpa [Namespace.optParent, hv] using hk

/-- Every namespace induces a `SimpleGraph.IsRootedForest` on `N` with roots
`{n | parent n = none}`. -/
theorem Namespace.isRootedForest : ns.toSimpleGraph.IsRootedForest ns.roots := by
  classical
  have htree := SimpleGraph.isTree_graphOfParentMap (ns.optParent_none) ns.optParent_reaches_none
  have hrf := SimpleGraph.isRootedForest_of_optionTree htree
  have hG : (SimpleGraph.graphOfParentMap ns.optParent).comap Option.some = ns.toSimpleGraph := by
    ext u v
    simp only [SimpleGraph.comap_adj, SimpleGraph.graphOfParentMap_adj,
      Namespace.optParent, Namespace.toSimpleGraph_adj]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      rcases h with huv | hvu
      · exact mt Option.some.inj (Ne.symm (ns.parent_ne_self huv))
      · exact mt Option.some.inj (ns.parent_ne_self hvu)
  have hR : {r : N | (SimpleGraph.graphOfParentMap ns.optParent).Adj none (some r)} = ns.roots := by
    ext r
    simp only [Set.mem_ofPred_eq, SimpleGraph.graphOfParentMap_adj, reduceCtorEq,
      Namespace.optParent, Namespace.roots_def, false_or]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨(fun hc ↦ by cases hc), h⟩
  rw [hG, hR] at hrf
  exact hrf

end Namespace

/-! ### 2. Node Types, Values, and Filesystems -/

/-- Rank of a node type along the constructor order `𝕆 < 𝔽 < 𝔻`. -/
def NodeType.rank : NodeType → Nat
  | .empty => 0
  | .file => 1
  | .dir => 2

@[simp, grind =] theorem NodeType.rank_empty : NodeType.empty.rank = 0 := by rfl
@[simp, grind =] theorem NodeType.rank_file : NodeType.file.rank = 1 := by rfl
@[simp, grind =] theorem NodeType.rank_dir : NodeType.dir.rank = 2 := by rfl

/-- Type (`NodeType`) of a `NodeVal`. -/
def NodeVal.type {F : Type*} : NodeVal F → NodeType
  | .empty => .empty
  | .file _ => .file
  | .dir => .dir

@[simp, grind =] theorem NodeVal.type_empty {F : Type*} :
    (NodeVal.empty : NodeVal F).type = .empty := by rfl
@[simp, grind =] theorem NodeVal.type_file {F : Type*} (f : F) :
    (NodeVal.file f).type = .file := by rfl
@[simp, grind =] theorem NodeVal.type_dir {F : Type*} :
    (NodeVal.dir : NodeVal F).type = .dir := by rfl

section Filesystem

variable {N F : Type*} {ns : Namespace N}

@[ext] theorem Filesystem.ext {Φ Ψ : Filesystem ns F} (h : ∀ n, Φ.val n = Ψ.val n) : Φ = Ψ := by
  cases Φ; cases Ψ
  congr 1
  exact funext h

/-- Along any ancestor chain `a ≺ b` in a filesystem, if `b` is non-empty then `a` is a
directory. -/
theorem Filesystem.val_eq_dir_of_isAnc (Φ : Filesystem ns F) {a b : N}
    (hab : ns.IsAnc a b) (hb : Φ.val b ≠ .empty) : Φ.val a = .dir := by
  induction hab using Relation.TransGen.head_induction_on with
  | single h => exact Φ.tree_prop h hb
  | @head _ x hax _ ih =>
    have hx : Φ.val x ≠ .empty := fun h ↦ by rw [ih] at h; cases h
    exact Φ.tree_prop hax hx

/-- If `Φ.val a ≠ .dir` and `a ≺ b`, then `Φ.val b = .empty`. -/
theorem Filesystem.val_eq_empty_of_isAnc_of_ne_dir (Φ : Filesystem ns F) {a b : N}
    (hab : ns.IsAnc a b) (ha : Φ.val a ≠ .dir) : Φ.val b = .empty := by
  by_contra hb
  exact ha (Φ.val_eq_dir_of_isAnc hab hb)

end Filesystem

/-! ### 3. Internal Commands, Execution, and Inverses -/

section Cmd

variable {N F : Type*}

/-- Input type of a command. -/
def Cmd.typePre (σ : Cmd N F) : NodeType := σ.pre.type

/-- Output type of a command. -/
def Cmd.typePost (σ : Cmd N F) : NodeType := σ.post.type

theorem Cmd.typePre_def (σ : Cmd N F) : σ.typePre = σ.pre.type := by rfl
theorem Cmd.typePost_def (σ : Cmd N F) : σ.typePost = σ.post.type := by rfl

/-- Inverse command `⟨n, x, y⟩⁻¹ = ⟨n, y, x⟩`. -/
def Cmd.inv (σ : Cmd N F) : Cmd N F := ⟨σ.node, σ.post, σ.pre⟩

@[simp, grind =] theorem Cmd.inv_node (σ : Cmd N F) : σ.inv.node = σ.node := by rfl
@[simp, grind =] theorem Cmd.inv_pre (σ : Cmd N F) : σ.inv.pre = σ.post := by rfl
@[simp, grind =] theorem Cmd.inv_post (σ : Cmd N F) : σ.inv.post = σ.pre := by rfl
@[simp, grind =] theorem Cmd.inv_inv (σ : Cmd N F) : σ.inv.inv = σ := by rfl

/-- Inverse of a command sequence `α⁻¹`: inverses of its commands in reverse order. -/
def invSeq (α : List (Cmd N F)) : List (Cmd N F) := α.reverse.map Cmd.inv

theorem invSeq_def (α : List (Cmd N F)) : invSeq α = α.reverse.map Cmd.inv := by rfl

@[simp] theorem invSeq_nil : invSeq ([] : List (Cmd N F)) = [] := by rfl
@[simp] theorem invSeq_cons (σ : Cmd N F) (α : List (Cmd N F)) :
    invSeq (σ :: α) = invSeq α ++ [σ.inv] := by
  simp [invSeq]

@[simp] theorem invSeq_append (α β : List (Cmd N F)) :
    invSeq (α ++ β) = invSeq β ++ invSeq α := by
  simp [invSeq]

@[simp] theorem invSeq_invSeq (α : List (Cmd N F)) : invSeq (invSeq α) = α := by
  simp [invSeq, Function.comp_def]

/-- A null command has identical input and output values. -/
def Cmd.IsNull (σ : Cmd N F) : Prop := σ.pre = σ.post

theorem Cmd.isNull_def (σ : Cmd N F) : σ.IsNull ↔ σ.pre = σ.post := Iff.rfl

/-- A structural command changes the node type. -/
def Cmd.IsStructural (σ : Cmd N F) : Prop := σ.pre.type ≠ σ.post.type

theorem Cmd.isStructural_def (σ : Cmd N F) : σ.IsStructural ↔ σ.pre.type ≠ σ.post.type := Iff.rfl

/-- A transient command preserves the node type. -/
def Cmd.IsTransient (σ : Cmd N F) : Prop := σ.pre.type = σ.post.type

theorem Cmd.isTransient_def (σ : Cmd N F) : σ.IsTransient ↔ σ.pre.type = σ.post.type := Iff.rfl

/-- A constructor command upgrades the node type along `𝕆 < 𝔽 < 𝔻`. -/
def Cmd.IsConstructor (σ : Cmd N F) : Prop := σ.pre.type.rank < σ.post.type.rank

theorem Cmd.isConstructor_def (σ : Cmd N F) :
    σ.IsConstructor ↔ σ.pre.type.rank < σ.post.type.rank := Iff.rfl

/-- A destructor command downgrades the node type along `𝕆 < 𝔽 < 𝔻`. -/
def Cmd.IsDestructor (σ : Cmd N F) : Prop := σ.post.type.rank < σ.pre.type.rank

theorem Cmd.isDestructor_def (σ : Cmd N F) :
    σ.IsDestructor ↔ σ.post.type.rank < σ.pre.type.rank := Iff.rfl

theorem Cmd.isStructural_iff_constructor_or_destructor (σ : Cmd N F) :
    σ.IsStructural ↔ σ.IsConstructor ∨ σ.IsDestructor := by
  simp only [isStructural_def, isConstructor_def, isDestructor_def]
  cases σ.pre.type <;> cases σ.post.type <;> decide

theorem Cmd.isNull_of_isTransient_not_file {σ : Cmd N F}
    (ht : σ.IsTransient) (hf : σ.pre.type ≠ .file) : σ.IsNull := by
  rw [isTransient_def] at ht
  cases hpre : σ.pre <;> cases hpost : σ.post <;>
    simp_all [NodeVal.type, isNull_def]

end Cmd

section Semantics

variable {N F : Type*} (ns : Namespace N)

/-- Applicability of a command `σ = ⟨n, x, y⟩` to a filesystem `Φ`: `Φ(n) = x` and updating `n`
to `y` preserves the tree property. -/
def Cmd.Applicable (σ : Cmd N F) (Φ : Filesystem ns F) : Prop :=
  Φ.val σ.node = σ.pre ∧
    ∀ ⦃p c : N⦄, ns.parent c = some p →
      ((c = σ.node ∧ σ.post ≠ .empty) ∨ (c ≠ σ.node ∧ Φ.val c ≠ .empty)) →
      ((p = σ.node ∧ σ.post = .dir) ∨ (p ≠ σ.node ∧ Φ.val p = .dir))

theorem Cmd.applicable_def (σ : Cmd N F) (Φ : Filesystem ns F) :
    σ.Applicable ns Φ ↔ Φ.val σ.node = σ.pre ∧
      ∀ ⦃p c : N⦄, ns.parent c = some p →
        ((c = σ.node ∧ σ.post ≠ .empty) ∨ (c ≠ σ.node ∧ Φ.val c ≠ .empty)) →
        ((p = σ.node ∧ σ.post = .dir) ∨ (p ≠ σ.node ∧ Φ.val p = .dir)) := Iff.rfl

private theorem Cmd.applicable_iff_ite [DecidableEq N] (σ : Cmd N F) (Φ : Filesystem ns F) :
    σ.Applicable ns Φ ↔ Φ.val σ.node = σ.pre ∧
      ∀ ⦃p c : N⦄, ns.parent c = some p →
        (if c = σ.node then σ.post else Φ.val c) ≠ .empty →
        (if p = σ.node then σ.post else Φ.val p) = .dir := by
  rw [Cmd.applicable_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h p c hpc hc
    by_cases hcn : c = σ.node <;> by_cases hpn : p = σ.node
    · exact (ns.parent_ne_self hpc (hpn.trans hcn.symm)).elim
    · simp only [hcn, ↓reduceIte] at hc
      simp only [hpn, ↓reduceIte]
      rcases h hpc (Or.inl ⟨hcn, hc⟩) with ⟨hp, _⟩ | ⟨_, hp⟩
      · exact (hpn hp).elim
      · exact hp
    · simp only [hcn, ↓reduceIte] at hc
      simp only [hpn, ↓reduceIte]
      rcases h hpc (Or.inr ⟨hcn, hc⟩) with ⟨_, hp⟩ | ⟨hp, _⟩
      · exact hp
      · exact (hp hpn).elim
    · simp only [hcn, ↓reduceIte] at hc
      simp only [hpn, ↓reduceIte]
      rcases h hpc (Or.inr ⟨hcn, hc⟩) with ⟨hp, _⟩ | ⟨_, hp⟩
      · exact (hpn hp).elim
      · exact hp
  · intro h p c hpc hc
    have hc' : (if c = σ.node then σ.post else Φ.val c) ≠ .empty := by
      rcases hc with ⟨hcn, hc0⟩ | ⟨hcn, hc0⟩
      · simpa [hcn] using hc0
      · simpa [hcn] using hc0
    have hp := h hpc hc'
    by_cases hpn : p = σ.node
    · left; refine ⟨hpn, ?_⟩; simpa [hpn] using hp
    · right; refine ⟨hpn, ?_⟩; simpa [hpn] using hp

private theorem update_finite_support [DecidableEq N] {Φ : Filesystem ns F}
    (n : N) (y : NodeVal F) :
    {k : N | (if k = n then y else Φ.val k) ≠ .empty}.Finite := by
  have hsub : {k : N | (if k = n then y else Φ.val k) ≠ .empty} ⊆
      insert n {k : N | Φ.val k ≠ .empty} := by
    intro k hk
    by_cases hkn : k = n
    · rw [hkn]; exact Set.mem_insert n _
    · simp only [Set.mem_ofPred_eq, hkn, ↓reduceIte] at hk
      exact Set.mem_insert_of_mem n hk
  exact (Φ.finite_support.insert n).subset hsub

/-- Apply a single command `σ` to `Φ`, returning `none` (`⊥`) if `σ` breaks `Φ`. -/
noncomputable def applyCmd (σ : Cmd N F) (Φ : Filesystem ns F) : Option (Filesystem ns F) := by
  classical
  exact if h : σ.Applicable ns Φ then
    some ⟨fun k ↦ if k = σ.node then σ.post else Φ.val k,
      ((Cmd.applicable_iff_ite ns σ Φ).mp h).2, update_finite_support ns σ.node σ.post⟩
  else none

theorem applyCmd_eq_some_iff {σ : Cmd N F} {Φ Ψ : Filesystem ns F} :
    applyCmd ns σ Φ = some Ψ ↔
      σ.Applicable ns Φ ∧ Ψ.val σ.node = σ.post ∧ ∀ k ≠ σ.node, Ψ.val k = Φ.val k := by
  classical
  simp only [applyCmd]
  split_ifs with h
  · constructor
    · intro heq
      have hΨ := Option.some.inj heq
      subst hΨ
      refine ⟨h, ?_, fun k hk ↦ ?_⟩ <;> simp [*]
    · rintro ⟨_, hv1, hv2⟩
      congr 1
      apply Filesystem.ext
      intro k
      by_cases hkn : k = σ.node
      · subst hkn; simp [hv1]
      · simp [hkn, hv2 k hkn]
  · constructor
    · intro heq; simp at heq
    · rintro ⟨ha, _⟩; exact (h ha).elim

theorem applyCmd_eq_none_iff {σ : Cmd N F} {Φ : Filesystem ns F} :
    applyCmd ns σ Φ = none ↔ ¬ σ.Applicable ns Φ := by
  classical
  simp only [applyCmd]
  split_ifs with h <;> simp [h]

theorem applyCmd_applicable {σ : Cmd N F} {Φ Ψ : Filesystem ns F}
    (h : applyCmd ns σ Φ = some Ψ) : σ.Applicable ns Φ :=
  ((applyCmd_eq_some_iff ns).mp h).1

theorem applyCmd_val_self {σ : Cmd N F} {Φ Ψ : Filesystem ns F}
    (h : applyCmd ns σ Φ = some Ψ) : Ψ.val σ.node = σ.post :=
  ((applyCmd_eq_some_iff ns).mp h).2.1

theorem applyCmd_val_ne {σ : Cmd N F} {Φ Ψ : Filesystem ns F}
    (h : applyCmd ns σ Φ = some Ψ) {k : N} (hk : k ≠ σ.node) : Ψ.val k = Φ.val k :=
  ((applyCmd_eq_some_iff ns).mp h).2.2 k hk

theorem applyCmd_inv {σ : Cmd N F} {Φ Ψ : Filesystem ns F}
    (h : applyCmd ns σ Φ = some Ψ) : applyCmd ns σ.inv Ψ = some Φ := by
  classical
  obtain ⟨⟨hpre, _⟩, hval1, hval2⟩ := (applyCmd_eq_some_iff ns).mp h
  rw [applyCmd_eq_some_iff]
  refine ⟨(Cmd.applicable_iff_ite ns σ.inv Ψ).mpr ⟨hval1, ?_⟩, ?_, ?_⟩
  · intro p c hpc hc
    have hc' : Φ.val c ≠ .empty := by
      intro h0
      apply hc
      by_cases hcn : c = σ.node
      · subst hcn; simp [← hpre, h0]
      · simp [hcn, hval2 c hcn, h0]
    have hp' := Φ.tree_prop hpc hc'
    by_cases hpn : p = σ.node
    · subst hpn; simp [← hpre, hp']
    · simp [hpn, hval2 p hpn, hp']
  · exact hpre
  · intro k hk; exact (hval2 k hk).symm

/-- Apply a command sequence left-to-right to a filesystem `Φ`. -/
noncomputable def applySeq (α : List (Cmd N F)) (Φ : Filesystem ns F) : Option (Filesystem ns F) :=
  match α with
  | [] => some Φ
  | σ :: rest => (applyCmd ns σ Φ).bind (applySeq rest)

@[simp] theorem applySeq_nil (Φ : Filesystem ns F) :
    applySeq ns [] Φ = some Φ := by rfl

@[simp] theorem applySeq_cons (σ : Cmd N F) (α : List (Cmd N F)) (Φ : Filesystem ns F) :
    applySeq ns (σ :: α) Φ = (applyCmd ns σ Φ).bind (applySeq ns α) := by rfl

theorem applySeq_singleton (σ : Cmd N F) (Φ : Filesystem ns F) :
    applySeq ns [σ] Φ = applyCmd ns σ Φ := by
  rw [applySeq_cons]
  cases applyCmd ns σ Φ <;> simp [applySeq_nil]

theorem applySeq_append (α β : List (Cmd N F)) (Φ : Filesystem ns F) :
    applySeq ns (α ++ β) Φ = (applySeq ns α Φ).bind (applySeq ns β) := by
  induction α generalizing Φ with
  | nil => simp [applySeq_nil]
  | cons σ α ih =>
    simp only [List.cons_append, applySeq_cons]
    cases h : applyCmd ns σ Φ <;> simp [ih]

theorem applySeq_inv {α : List (Cmd N F)} {Φ Ψ : Filesystem ns F}
    (h : applySeq ns α Φ = some Ψ) : applySeq ns (invSeq α) Ψ = some Φ := by
  induction α generalizing Φ Ψ with
  | nil =>
    simp only [applySeq_nil, Option.some.injEq] at h
    subst h
    rfl
  | cons σ α ih =>
    simp only [applySeq_cons, Option.bind_eq_some_iff] at h
    obtain ⟨Φ', hσ, hα⟩ := h
    rw [invSeq_cons, applySeq_append, ih hα, Option.bind_some, applySeq_singleton]
    exact applyCmd_inv ns hσ

theorem applySeq_append_inv {α : List (Cmd N F)} {Φ Ψ : Filesystem ns F}
    (h : applySeq ns α Φ = some Ψ) : applySeq ns (α ++ invSeq α) Φ = some Φ := by
  rw [applySeq_append, h, Option.bind_some]
  exact applySeq_inv ns h

/-- Two command sequences are semantically equivalent (`α ≡ β`) if they yield the exact same
result on every filesystem. -/
def SemEquiv (α β : List (Cmd N F)) : Prop :=
  ∀ Φ : Filesystem ns F, applySeq ns α Φ = applySeq ns β Φ

theorem semEquiv_def (α β : List (Cmd N F)) :
    SemEquiv ns α β ↔ ∀ Φ : Filesystem ns F, applySeq ns α Φ = applySeq ns β Φ := Iff.rfl

/-- `β` semantically extends `α` (`α ⊑ β`) if `α Φ = β Φ` on every filesystem that `α` does not
break. -/
def SemLe (α β : List (Cmd N F)) : Prop :=
  ∀ (Φ : Filesystem ns F) (Ψ : Filesystem ns F),
    applySeq ns α Φ = some Ψ → applySeq ns β Φ = some Ψ

theorem semLe_def (α β : List (Cmd N F)) :
    SemLe ns α β ↔ ∀ Φ Ψ : Filesystem ns F,
      applySeq ns α Φ = some Ψ → applySeq ns β Φ = some Ψ := Iff.rfl

theorem semEquiv_iff_semLe (α β : List (Cmd N F)) :
    SemEquiv ns α β ↔ SemLe ns α β ∧ SemLe ns β α := by
  simp only [semEquiv_def, semLe_def]
  constructor
  · intro h
    exact ⟨fun Φ Ψ hα ↦ (h Φ).symm.trans hα, fun Φ Ψ hβ ↦ (h Φ).trans hβ⟩
  · rintro ⟨h1, h2⟩ Φ
    cases hα : applySeq ns α Φ with
    | none =>
      cases hβ : applySeq ns β Φ with
      | none => rfl
      | some Ψ =>
        have := h2 Φ Ψ hβ
        rw [hα] at this; simp at this
    | some Ψ => exact (h1 Φ Ψ hα).symm

theorem semLe_refl (α : List (Cmd N F)) : SemLe ns α α :=
  fun _ _ h ↦ h

theorem semLe_trans {α β γ : List (Cmd N F)} (h1 : SemLe ns α β) (h2 : SemLe ns β γ) :
    SemLe ns α γ :=
  fun Φ Ψ hα ↦ h2 Φ Ψ (h1 Φ Ψ hα)

theorem semEquiv_refl (α : List (Cmd N F)) : SemEquiv ns α α :=
  fun _ ↦ rfl

theorem semEquiv_symm {α β : List (Cmd N F)} (h : SemEquiv ns α β) : SemEquiv ns β α :=
  fun Φ ↦ (h Φ).symm

theorem semEquiv_trans {α β γ : List (Cmd N F)}
    (h1 : SemEquiv ns α β) (h2 : SemEquiv ns β γ) : SemEquiv ns α γ :=
  fun Φ ↦ (h1 Φ).trans (h2 Φ)

theorem semLe_congr_left {α α' β : List (Cmd N F)}
    (heq : SemEquiv ns α α') (hle : SemLe ns α β) : SemLe ns α' β :=
  fun Φ Ψ h ↦ hle Φ Ψ ((heq Φ).trans h)

theorem semLe_congr_right {α β β' : List (Cmd N F)}
    (heq : SemEquiv ns β β') (hle : SemLe ns α β) : SemLe ns α β' :=
  fun Φ Ψ h ↦ (heq Φ).symm.trans (hle Φ Ψ h)

/-- A command sequence is non-breaking if there exists at least one filesystem it does not break. -/
def NonBreaking (α : List (Cmd N F)) : Prop :=
  ∃ Φ : Filesystem ns F, (applySeq ns α Φ).isSome

theorem nonBreaking_def (α : List (Cmd N F)) :
    NonBreaking ns α ↔ ∃ Φ : Filesystem ns F, (applySeq ns α Φ).isSome := Iff.rfl

theorem nonBreaking_iff_exists_some (α : List (Cmd N F)) :
    NonBreaking ns α ↔ ∃ Φ Ψ : Filesystem ns F, applySeq ns α Φ = some Ψ := by
  simp only [nonBreaking_def, Option.isSome_iff_exists]

theorem semLe_inv_nil (α : List (Cmd N F)) : SemLe ns (α ++ invSeq α) [] := by
  intro Φ Ψ h
  rw [applySeq_append, Option.bind_eq_some_iff] at h
  obtain ⟨Φ', hα, hinv⟩ := h
  have heq : some Ψ = some Φ := by
    rw [← applySeq_append_inv ns hα, applySeq_append, hα, Option.bind_some, hinv]
  exact Option.some.inj heq ▸ applySeq_nil ns Φ

/-- Every single command `σ = ⟨n, x, y⟩` is non-breaking (there exists a filesystem on which `σ`
works: set proper ancestors of `n` to directories, `n` to `x`, and all other nodes to empty). -/
theorem nonBreaking_singleton (σ : Cmd N F) : NonBreaking ns [σ] := by
  classical
  let mkVal (y : NodeVal F) : N → NodeVal F := fun k ↦
    if k = σ.node then y else if ns.IsAnc k σ.node then .dir else .empty
  have htree_mk : ∀ (y : NodeVal F) ⦃p c : N⦄,
      ns.parent c = some p → mkVal y c ≠ .empty → mkVal y p = .dir := by
    intro y p c hpc hc
    have hne : p ≠ σ.node := by
      intro hp
      by_cases hcn : c = σ.node
      · exact ns.parent_ne_self hpc (hp.trans hcn.symm)
      · have hanc : ns.IsAnc σ.node c := hp ▸ ns.isAnc_of_parent hpc
        simp only [mkVal, hcn, ↓reduceIte] at hc
        split_ifs at hc with hca
        · exact ns.isAnc_irrefl σ.node (ns.isAnc_trans hanc hca)
        · exact hc rfl
    have hanc_p : ns.IsAnc p σ.node := by
      by_cases hcn : c = σ.node
      · subst hcn; exact ns.isAnc_of_parent hpc
      · simp only [mkVal, hcn, ↓reduceIte] at hc
        split_ifs at hc with hca
        · exact ns.isAnc_trans (ns.isAnc_of_parent hpc) hca
        · exact (hc rfl).elim
    simp [mkVal, hne, hanc_p]
  have hsupp : {k : N | mkVal σ.pre k ≠ .empty}.Finite := by
    have hsub : {k : N | mkVal σ.pre k ≠ .empty} ⊆ {k : N | ns.IsAncEq k σ.node} := by
      intro k hk
      by_cases hkn : k = σ.node
      · rw [hkn]; exact ns.isAncEq_refl σ.node
      · simp only [Set.mem_ofPred_eq, mkVal, hkn, ↓reduceIte] at hk
        split_ifs at hk with hka
        · exact ns.isAncEq_of_isAnc hka
        · exact (hk rfl).elim
    exact (ns.finite_ancestors σ.node).subset hsub
  let Φ : Filesystem ns F := ⟨mkVal σ.pre, htree_mk σ.pre, hsupp⟩
  refine ⟨Φ, ?_⟩
  rw [Option.isSome_iff_exists, applySeq_singleton]
  have h_ite : (fun k ↦ if k = σ.node then σ.post else Φ.val k) = mkVal σ.post := by
    funext k
    by_cases hkn : k = σ.node <;> simp [mkVal, Φ, hkn]
  have htree_post : ∀ ⦃p c : N⦄, ns.parent c = some p →
      (if c = σ.node then σ.post else Φ.val c) ≠ .empty →
      (if p = σ.node then σ.post else Φ.val p) = .dir := by
    intro p c hpc hc
    have hc' : mkVal σ.post c ≠ .empty := by rwa [← congrFun h_ite c]
    rw [congrFun h_ite p]
    exact htree_mk σ.post hpc hc'
  refine ⟨⟨fun k ↦ if k = σ.node then σ.post else Φ.val k, htree_post,
    update_finite_support ns σ.node σ.post⟩, ?_⟩
  rw [applyCmd_eq_some_iff]
  exact ⟨(Cmd.applicable_iff_ite ns σ Φ).mpr ⟨by simp [Φ, mkVal], htree_post⟩,
    by simp, fun k hk ↦ by simp [hk]⟩

/-- A single command `σ` satisfies `σ ⊑ λ` (it leaves the filesystem unchanged whenever applicable)
if and only if `σ` is a null command. -/
theorem isNull_iff_semLe_nil (σ : Cmd N F) : σ.IsNull ↔ SemLe ns [σ] [] := by
  constructor
  · intro hnull Φ Ψ h
    rw [applySeq_singleton] at h
    obtain ⟨⟨hpre, _⟩, hval1, hval2⟩ := (applyCmd_eq_some_iff ns).mp h
    rw [applySeq_nil]
    congr 1
    apply Filesystem.ext
    intro k
    by_cases hkn : k = σ.node
    · subst hkn; rw [hval1, ← hnull, hpre]
    · exact (hval2 k hkn).symm
  · intro hle
    obtain ⟨Φ, hΦ⟩ := nonBreaking_singleton ns σ
    rw [Option.isSome_iff_exists] at hΦ
    obtain ⟨Ψ, hΨ⟩ := hΦ
    have hΨ' := hle Φ Ψ hΨ
    rw [applySeq_nil, Option.some.injEq] at hΨ'
    subst hΨ'
    rw [applySeq_singleton] at hΨ
    have hpre := (applyCmd_applicable ns hΨ).1
    have hpost := applyCmd_val_self ns hΨ
    exact hpre.symm.trans hpost

end Semantics

/-! ### 4. Execution Order `≪` and `≪`-Chains -/

section ExecOrder

variable {N F : Type*} (ns : Namespace N)

/-- The execution order `σ ≪ τ` (`σ` must precede `τ`): either both are destructors moving up
(`⟨n, 𝔻𝔽, 𝕆⟩ ≪ ⟨↑n, 𝔻, 𝔽𝕆⟩`) or both are constructors moving down
(`⟨↑n, 𝕆𝔽, 𝔻⟩ ≪ ⟨n, 𝕆, 𝔽𝔻⟩`). -/
def ExecOrder (σ τ : Cmd N F) : Prop :=
  (ns.parent σ.node = some τ.node ∧
    (σ.pre.type = .dir ∨ σ.pre.type = .file) ∧ σ.post.type = .empty ∧
    τ.pre.type = .dir ∧ (τ.post.type = .file ∨ τ.post.type = .empty)) ∨
  (ns.parent τ.node = some σ.node ∧
    (σ.pre.type = .empty ∨ σ.pre.type = .file) ∧ σ.post.type = .dir ∧
    τ.pre.type = .empty ∧ (τ.post.type = .file ∨ τ.post.type = .dir))

theorem execOrder_def (σ τ : Cmd N F) :
    ExecOrder ns σ τ ↔
      (ns.parent σ.node = some τ.node ∧
        (σ.pre.type = .dir ∨ σ.pre.type = .file) ∧ σ.post.type = .empty ∧
        τ.pre.type = .dir ∧ (τ.post.type = .file ∨ τ.post.type = .empty)) ∨
      (ns.parent τ.node = some σ.node ∧
        (σ.pre.type = .empty ∨ σ.pre.type = .file) ∧ σ.post.type = .dir ∧
        τ.pre.type = .empty ∧ (τ.post.type = .file ∨ τ.post.type = .dir)) := Iff.rfl

/-- An `≪`-chain is a non-empty list of commands consecutive in `ExecOrder`. -/
def ExecChain (c : List (Cmd N F)) : Prop :=
  c ≠ [] ∧ c.IsChain (ExecOrder ns)

theorem execChain_def (c : List (Cmd N F)) :
    ExecChain ns c ↔ c ≠ [] ∧ c.IsChain (ExecOrder ns) := Iff.rfl

theorem ExecOrder.isStructural_left {σ τ : Cmd N F} (h : ExecOrder ns σ τ) :
    σ.IsStructural := by
  rw [Cmd.isStructural_def]
  rcases h with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
  · rcases h1 with h1 | h1 <;> simp [h1, h2]
  · rcases h1 with h1 | h1 <;> simp [h1, h2]

theorem ExecOrder.isStructural_right {σ τ : Cmd N F} (h : ExecOrder ns σ τ) :
    τ.IsStructural := by
  rw [Cmd.isStructural_def]
  rcases h with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
  · rcases h2 with h2 | h2 <;> simp [h1, h2]
  · rcases h2 with h2 | h2 <;> simp [h1, h2]

theorem ExecOrder.same_dir_or_destr {σ τ : Cmd N F} (h : ExecOrder ns σ τ) :
    (σ.IsDestructor ∧ τ.IsDestructor ∧ ns.parent σ.node = some τ.node) ∨
    (σ.IsConstructor ∧ τ.IsConstructor ∧ ns.parent τ.node = some σ.node) := by
  rcases h with ⟨hp, h1, h2, h3, h4⟩ | ⟨hp, h1, h2, h3, h4⟩
  · left
    refine ⟨?_, ?_, hp⟩
    · rw [Cmd.isDestructor_def, h2]; rcases h1 with h1 | h1 <;> simp [h1]
    · rw [Cmd.isDestructor_def, h3]; rcases h4 with h4 | h4 <;> simp [h4]
  · right
    refine ⟨?_, ?_, hp⟩
    · rw [Cmd.isConstructor_def, h2]; rcases h1 with h1 | h1 <;> simp [h1]
    · rw [Cmd.isConstructor_def, h3]; rcases h4 with h4 | h4 <;> simp [h4]

theorem ExecOrder.comparable {σ τ : Cmd N F} (h : ExecOrder ns σ τ) :
    ns.Comparable σ.node τ.node := by
  rcases h with ⟨hp, _⟩ | ⟨hp, _⟩
  · exact Or.inr (ns.isAncEq_of_parent hp)
  · exact Or.inl (ns.isAncEq_of_parent hp)

theorem ExecOrder.ne_node {σ τ : Cmd N F} (h : ExecOrder ns σ τ) : σ.node ≠ τ.node := by
  rcases h with ⟨hp, _⟩ | ⟨hp, _⟩
  · exact (ns.parent_ne_self hp).symm
  · exact ns.parent_ne_self hp

theorem ExecOrder.irrefl (σ : Cmd N F) : ¬ ExecOrder ns σ σ :=
  fun h ↦ ExecOrder.ne_node ns h rfl

theorem ExecOrder.not_constructor_destructor {σ τ ω : Cmd N F}
    (h1 : ExecOrder ns σ τ) (h2 : ExecOrder ns τ ω) :
    (σ.IsDestructor ∧ τ.IsDestructor ∧ ω.IsDestructor ∧
      ns.parent σ.node = some τ.node ∧ ns.parent τ.node = some ω.node) ∨
    (σ.IsConstructor ∧ τ.IsConstructor ∧ ω.IsConstructor ∧
      ns.parent τ.node = some σ.node ∧ ns.parent ω.node = some τ.node) := by
  rcases ExecOrder.same_dir_or_destr ns h1 with ⟨hs, ht, hst⟩ | ⟨hs, ht, hst⟩ <;>
    rcases ExecOrder.same_dir_or_destr ns h2 with ⟨ht', hw, htw⟩ | ⟨ht', hw, htw⟩
  · exact Or.inl ⟨hs, ht, hw, hst, htw⟩
  · exfalso
    rw [Cmd.isDestructor_def] at ht
    rw [Cmd.isConstructor_def] at ht'
    omega
  · exfalso
    rw [Cmd.isConstructor_def] at ht
    rw [Cmd.isDestructor_def] at ht'
    omega
  · exact Or.inr ⟨hs, ht, hw, hst, htw⟩

end ExecOrder

end

end Papers.arxiv_2210_04565
