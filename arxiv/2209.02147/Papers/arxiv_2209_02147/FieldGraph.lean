module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schöpp, Chuangjie Xu, "Inferring
   Region Types via an Abstract Notion of Environment Transformation", arXiv:2209.02147,
   https://arxiv.org/abs/2209.02147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Relation

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-!
# Field Graphs and Concatenation

This module formalizes the field graphs and their concatenation operation from Section 2.2
(`sec:access:graph`, `main.tex:336-383`) of Ulrich Schöpp and Chuangjie Xu,
*Inferring Region Types via an Abstract Notion of Environment Transformation* (`arXiv:2209.02147`).

## Main definitions

- `Papers.arxiv_2209_02147.EdgeReach`: directed reachability in a finite edge set.
- `Papers.arxiv_2209_02147.NonemptyFieldGraph`: nonempty field graphs `⟨h, E, t⟩` satisfying the
  path-through-every-node well-formedness invariant (`main.tex:341`).
- `Papers.arxiv_2209_02147.FieldGraph`: field graphs (either empty `ε` or nonempty `⟨h, E, t⟩`).
- `Papers.arxiv_2209_02147.FieldGraph.concat`: concatenation `G.G'` (`main.tex:372-379`).

## Main results

- `Papers.arxiv_2209_02147.FieldGraph.concat_assoc`,
  `Papers.arxiv_2209_02147.FieldGraph.empty_concat`,
  `Papers.arxiv_2209_02147.FieldGraph.concat_empty`: monoid laws for field graph concatenation.
- `Papers.arxiv_2209_02147.linkedListGraphs_example`: verification of Example 1
  (`main.tex:345-370`).
-/

public section

namespace Papers.arxiv_2209_02147

/-- Directed edge relation induced by a finite edge set `E`. -/
def edgeRel {Fld : Type*} (E : Finset (Fld × Fld)) (u v : Fld) : Prop :=
  (u, v) ∈ E

/-- Directed reachability in a finite edge set `E` (zero or more steps). -/
def EdgeReach {Fld : Type*} (E : Finset (Fld × Fld)) (u v : Fld) : Prop :=
  Relation.ReflTransGen (edgeRel E) u v

/-- Reflexivity of directed reachability in an edge set. -/
lemma edgeReach_refl {Fld : Type*} (E : Finset (Fld × Fld)) (u : Fld) :
    EdgeReach E u u :=
  Relation.ReflTransGen.refl

/-- Single-edge reachability in an edge set. -/
lemma edgeReach_single {Fld : Type*} {E : Finset (Fld × Fld)} {u v : Fld} (h : (u, v) ∈ E) :
    EdgeReach E u v :=
  Relation.ReflTransGen.single h

/-- Transitivity of directed reachability in an edge set. -/
lemma edgeReach_trans {Fld : Type*} {E : Finset (Fld × Fld)} {u v w : Fld}
    (h1 : EdgeReach E u v) (h2 : EdgeReach E v w) : EdgeReach E u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Monotonicity of directed reachability with respect to edge-set inclusion. -/
lemma edgeReach_mono {Fld : Type*} {E₁ E₂ : Finset (Fld × Fld)} (hsub : E₁ ⊆ E₂)
    {u v : Fld} (h : EdgeReach E₁ u v) : EdgeReach E₂ u v := by
  induction h with
  | refl => exact edgeReach_refl _ _
  | tail _ hstep ih => exact ih.tail (hsub hstep)

/-- A node belongs to the field graph `⟨h, E, t⟩` if it is the head, the tail, or an endpoint of
an edge in `E`. -/
def IsGraphNode {Fld : Type*} (h : Fld) (E : Finset (Fld × Fld)) (t : Fld) (n : Fld) : Prop :=
  n = h ∨ n = t ∨ ∃ m, (n, m) ∈ E ∨ (m, n) ∈ E

/-- Well-formedness condition for a nonempty field graph `⟨h, E, t⟩` (`main.tex:341`):
for every node `n` in the graph, there exists a path from `h` to `t` passing through `n`. -/
def ValidNonemptyFieldGraph {Fld : Type*} (h : Fld) (E : Finset (Fld × Fld)) (t : Fld) : Prop :=
  ∀ n, IsGraphNode h E t n → EdgeReach E h n ∧ EdgeReach E n t

/-- A nonempty field graph `⟨h, E, t⟩` (`main.tex:341`): a directed graph on fields with head `h`,
tail `t`, and finite edge set `E` such that every node lies on a path from `h` to `t`. -/
@[ext]
structure NonemptyFieldGraph (Fld : Type*) where
  /-- Head field of the graph. -/
  head : Fld
  /-- Finite directed edge set on fields. -/
  edges : Finset (Fld × Fld)
  /-- Tail field of the graph. -/
  tail : Fld
  /-- Every node in the graph lies on a directed path from `head` to `tail`. -/
  valid : ValidNonemptyFieldGraph head edges tail

namespace NonemptyFieldGraph

/-- There is always a path from `head` to `tail` in a nonempty field graph. -/
theorem head_reach_tail {Fld : Type*} (g : NonemptyFieldGraph Fld) :
    EdgeReach g.edges g.head g.tail :=
  (g.valid g.head (Or.inl rfl)).2

/-- The singleton field graph `⟨f, ∅, f⟩` representing the single-field access path `f`. -/
def single {Fld : Type*} (f : Fld) : NonemptyFieldGraph Fld where
  head := f
  edges := ∅
  tail := f
  valid := by
    intro n hn
    rcases hn with rfl | rfl | ⟨m, hm | hm⟩
    · exact ⟨edgeReach_refl _ _, edgeReach_refl _ _⟩
    · exact ⟨edgeReach_refl _ _, edgeReach_refl _ _⟩
    · simp at hm
    · simp at hm

@[simp]
lemma single_head {Fld : Type*} (f : Fld) : (single f).head = f := by rfl

@[simp]
lemma single_edges {Fld : Type*} (f : Fld) : (single f).edges = ∅ := by rfl

@[simp]
lemma single_tail {Fld : Type*} (f : Fld) : (single f).tail = f := by rfl

/-- Concatenation of two nonempty field graphs (`main.tex:377`):
`⟨h, E, t⟩.⟨h', E', t'⟩ := ⟨h, E ∪ {(t, h')} ∪ E', t'⟩`. -/
def concat {Fld : Type*} [DecidableEq Fld]
    (g₁ g₂ : NonemptyFieldGraph Fld) : NonemptyFieldGraph Fld where
  head := g₁.head
  edges := insert (g₁.tail, g₂.head) (g₁.edges ∪ g₂.edges)
  tail := g₂.tail
  valid := by
    intro n hn
    set E := insert (g₁.tail, g₂.head) (g₁.edges ∪ g₂.edges)
    have hsub1 : g₁.edges ⊆ E := fun e he ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
    have hsub2 : g₂.edges ⊆ E := fun e he ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    have hbridge : EdgeReach E g₁.tail g₂.head :=
      edgeReach_single (Finset.mem_insert_self _ _)
    have h12 : EdgeReach E g₁.head g₂.head :=
      edgeReach_trans (edgeReach_mono hsub1 g₁.head_reach_tail) hbridge
    have h2t : EdgeReach E g₁.tail g₂.tail :=
      edgeReach_trans hbridge (edgeReach_mono hsub2 g₂.head_reach_tail)
    have from_g1 : IsGraphNode g₁.head g₁.edges g₁.tail n →
        EdgeReach E g₁.head n ∧ EdgeReach E n g₂.tail := fun h1 ↦ by
      obtain ⟨ha, hb⟩ := g₁.valid n h1
      exact ⟨edgeReach_mono hsub1 ha, edgeReach_trans (edgeReach_mono hsub1 hb) h2t⟩
    have from_g2 : IsGraphNode g₂.head g₂.edges g₂.tail n →
        EdgeReach E g₁.head n ∧ EdgeReach E n g₂.tail := fun h2 ↦ by
      obtain ⟨ha, hb⟩ := g₂.valid n h2
      exact ⟨edgeReach_trans h12 (edgeReach_mono hsub2 ha), edgeReach_mono hsub2 hb⟩
    rcases hn with rfl | rfl | ⟨m, hm | hm⟩
    · exact from_g1 (Or.inl rfl)
    · exact from_g2 (Or.inr (Or.inl rfl))
    · rw [Finset.mem_insert, Finset.mem_union] at hm
      rcases hm with hpair | hmem1 | hmem2
      · cases hpair
        exact from_g1 (Or.inr (Or.inl rfl))
      · exact from_g1 (Or.inr (Or.inr ⟨m, Or.inl hmem1⟩))
      · exact from_g2 (Or.inr (Or.inr ⟨m, Or.inl hmem2⟩))
    · rw [Finset.mem_insert, Finset.mem_union] at hm
      rcases hm with hpair | hmem1 | hmem2
      · cases hpair
        exact from_g2 (Or.inl rfl)
      · exact from_g1 (Or.inr (Or.inr ⟨m, Or.inr hmem1⟩))
      · exact from_g2 (Or.inr (Or.inr ⟨m, Or.inr hmem2⟩))

@[simp]
lemma concat_head {Fld : Type*} [DecidableEq Fld] (g₁ g₂ : NonemptyFieldGraph Fld) :
    (g₁.concat g₂).head = g₁.head := by rfl

@[simp]
lemma concat_edges {Fld : Type*} [DecidableEq Fld] (g₁ g₂ : NonemptyFieldGraph Fld) :
    (g₁.concat g₂).edges = insert (g₁.tail, g₂.head) (g₁.edges ∪ g₂.edges) := by rfl

@[simp]
lemma concat_tail {Fld : Type*} [DecidableEq Fld] (g₁ g₂ : NonemptyFieldGraph Fld) :
    (g₁.concat g₂).tail = g₂.tail := by rfl

/-- Concatenation of nonempty field graphs is associative. -/
theorem concat_assoc {Fld : Type*} [DecidableEq Fld]
    (g₁ g₂ g₃ : NonemptyFieldGraph Fld) :
    (g₁.concat g₂).concat g₃ = g₁.concat (g₂.concat g₃) := by
  ext e
  · rfl
  · simp only [concat_edges, concat_tail, concat_head, Finset.mem_insert, Finset.mem_union]
    tauto
  · rfl

/-- Decidable equality on nonempty field graphs via `(head, edges, tail)`. -/
instance instDecidableEq {Fld : Type*} [DecidableEq Fld] :
    DecidableEq (NonemptyFieldGraph Fld) := fun a b ↦
  decidable_of_iff (a.head = b.head ∧ a.edges = b.edges ∧ a.tail = b.tail)
    ⟨fun ⟨h1, h2, h3⟩ ↦ NonemptyFieldGraph.ext h1 h2 h3,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Every nonempty field graph embeds injectively into `Fld × Finset (Fld × Fld) × Fld`. -/
def toTriple {Fld : Type*} (g : NonemptyFieldGraph Fld) :
    Fld × Finset (Fld × Fld) × Fld :=
  (g.head, g.edges, g.tail)

/-- Injectivity of `toTriple`. -/
theorem toTriple_injective {Fld : Type*} :
    Function.Injective (toTriple (Fld := Fld)) := by
  intro a b h
  have h1 : a.head = b.head := congrArg Prod.fst h
  have h2 : a.edges = b.edges := congrArg (fun p ↦ p.2.1) h
  have h3 : a.tail = b.tail := congrArg (fun p ↦ p.2.2) h
  exact NonemptyFieldGraph.ext h1 h2 h3

/-- Finiteness of nonempty field graphs over a finite field alphabet. -/
instance instFinite {Fld : Type*} [Finite Fld] : Finite (NonemptyFieldGraph Fld) := by
  classical
  have : Fintype Fld := Fintype.ofFinite Fld
  exact Finite.of_injective toTriple toTriple_injective

end NonemptyFieldGraph

/-- A field graph (`main.tex:341-343`) is either the empty field graph `ε` or a nonempty
field graph `⟨h, E, t⟩`. -/
inductive FieldGraph (Fld : Type*)
  /-- The empty field graph `ε`. -/
  | empty : FieldGraph Fld
  /-- A nonempty field graph `⟨h, E, t⟩`. -/
  | nonempty : NonemptyFieldGraph Fld → FieldGraph Fld
  deriving DecidableEq

namespace FieldGraph

/-- Singleton field graph `⟨f, ∅, f⟩` representing a single field access `f`. -/
def single {Fld : Type*} (f : Fld) : FieldGraph Fld :=
  .nonempty (NonemptyFieldGraph.single f)

@[simp]
lemma single_eq {Fld : Type*} (f : Fld) :
    single f = .nonempty (NonemptyFieldGraph.single f) := by rfl

/-- Concatenation of field graphs (`main.tex:372-379`). -/
def concat {Fld : Type*} [DecidableEq Fld] :
    FieldGraph Fld → FieldGraph Fld → FieldGraph Fld
  | .empty, G₂ => G₂
  | G₁, .empty => G₁
  | .nonempty g₁, .nonempty g₂ => .nonempty (g₁.concat g₂)

@[simp]
theorem empty_concat {Fld : Type*} [DecidableEq Fld] (G : FieldGraph Fld) :
    FieldGraph.empty.concat G = G := by
  cases G <;> rfl

@[simp]
theorem concat_empty {Fld : Type*} [DecidableEq Fld] (G : FieldGraph Fld) :
    G.concat FieldGraph.empty = G := by
  cases G <;> rfl

@[simp]
theorem nonempty_concat_nonempty {Fld : Type*} [DecidableEq Fld]
    (g₁ g₂ : NonemptyFieldGraph Fld) :
    (FieldGraph.nonempty g₁).concat (.nonempty g₂) = .nonempty (g₁.concat g₂) := by rfl

/-- Concatenation of field graphs is associative. -/
theorem concat_assoc {Fld : Type*} [DecidableEq Fld]
    (G₁ G₂ G₃ : FieldGraph Fld) :
    (G₁.concat G₂).concat G₃ = G₁.concat (G₂.concat G₃) := by
  cases G₁ <;> cases G₂ <;> cases G₃ <;> simp [NonemptyFieldGraph.concat_assoc]

/-- Concatenating any field graph with a nonempty field graph yields a nonempty field graph. -/
def concatNonempty {Fld : Type*} [DecidableEq Fld] :
    FieldGraph Fld → NonemptyFieldGraph Fld → NonemptyFieldGraph Fld
  | .empty, g₂ => g₂
  | .nonempty g₁, g₂ => g₁.concat g₂

@[simp]
lemma concatNonempty_empty {Fld : Type*} [DecidableEq Fld] (g₂ : NonemptyFieldGraph Fld) :
    FieldGraph.empty.concatNonempty g₂ = g₂ := by rfl

@[simp]
lemma concatNonempty_nonempty {Fld : Type*} [DecidableEq Fld]
    (g₁ g₂ : NonemptyFieldGraph Fld) :
    (FieldGraph.nonempty g₁).concatNonempty g₂ = g₁.concat g₂ := by rfl

@[simp]
lemma concatNonempty_tail {Fld : Type*} [DecidableEq Fld]
    (G : FieldGraph Fld) (g : NonemptyFieldGraph Fld) :
    (G.concatNonempty g).tail = g.tail := by
  cases G <;> rfl

@[simp]
theorem nonempty_concatNonempty {Fld : Type*} [DecidableEq Fld]
    (G : FieldGraph Fld) (g : NonemptyFieldGraph Fld) :
    FieldGraph.nonempty (G.concatNonempty g) = G.concat (.nonempty g) := by
  cases G <;> rfl

/-- Finiteness of field graphs over a finite field alphabet. -/
instance instFinite {Fld : Type*} [Finite Fld] : Finite (FieldGraph Fld) := by
  classical
  have : Fintype (NonemptyFieldGraph Fld) := Fintype.ofFinite (NonemptyFieldGraph Fld)
  refine Finite.of_injective
    (fun G : FieldGraph Fld ↦ match G with
      | .empty => (none : Option (NonemptyFieldGraph Fld))
      | .nonempty g => some g) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

end FieldGraph

section LinkedListExample

/-- Field names for Example 1 (`main.tex:345-370`): value `v` and next-node pointer `n`. -/
inductive ListFld
  /-- Value field `v`. -/
  | v
  /-- Next-node pointer field `n`. -/
  | n
  deriving DecidableEq

/-- The cyclic linked-list field graph `⟨n, {(n, n), (n, v)}, v⟩` from Example 1
(`main.tex:368`), representing `n.v`, `n.n.v`, `n.n.n.v`, ... -/
def linkedListCyclicGraph : NonemptyFieldGraph ListFld where
  head := .n
  edges := {(.n, .n), (.n, .v)}
  tail := .v
  valid := by
    intro u _
    cases u with
    | n =>
      exact ⟨edgeReach_refl _ _, edgeReach_single (by simp)⟩
    | v =>
      exact ⟨edgeReach_single (by simp), edgeReach_refl _ _⟩

/-- Verification of Example 1 (`main.tex:345-370`): the three linked-list field graphs `ε`,
`⟨v, ∅, v⟩`, and `⟨n, {(n, n), (n, v)}, v⟩` are well-formed and pairwise distinct, and
concatenating `⟨n, ∅, n⟩` with `⟨n, {(n, n), (n, v)}, v⟩` yields `⟨n, {(n, n), (n, v)}, v⟩`. -/
theorem linkedListGraphs_example :
    (FieldGraph.empty : FieldGraph ListFld) ≠ FieldGraph.single .v ∧
    FieldGraph.single .v ≠ FieldGraph.nonempty linkedListCyclicGraph ∧
    (NonemptyFieldGraph.single .n).concat linkedListCyclicGraph = linkedListCyclicGraph := by
  refine ⟨by decide, by decide, ?_⟩
  ext <;> simp [linkedListCyclicGraph]

end LinkedListExample

end Papers.arxiv_2209_02147

end
