module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2212_01301.Section3

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Parikh's Theorem and Full-Trio Nivat Shortcut

This module provides:
1. A general Nivat shortcut (`isFullTrio_of_weakCoding_interReg`): any language family closed
   under weak-coding images, weak-coding preimages, and regular intersections is a full trio.
2. A self-contained, unconditional proof of Parikh's theorem (`isSemilinear_of_isContextFree`)
   directly for Mathlib's `ContextFreeGrammar`, using non-mutual parse forests and variable-
   preserving pump extraction without CNF conversion.

## Main definitions

- `Papers.arxiv_2212_01301.cflFamily`: the family of context-free languages
  (`Language.IsContextFree`).
- `Papers.arxiv_2212_01301.PForest`, `Papers.arxiv_2212_01301.PTree`: concrete parse forests
  and parse trees for `ContextFreeGrammar`.

## Main results

- `Papers.arxiv_2212_01301.isFullTrio_of_weakCoding_interReg`: Nivat weak-coding criterion for
  full trios.
- `Papers.arxiv_2212_01301.isSemilinear_of_isContextFree`: Parikh's theorem for
  `ContextFreeGrammar`.
- `Papers.arxiv_2212_01301.isSemilinearFamily_cflFamily`: `CFL` is a semilinear family.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Nivat Weak-Coding Criterion for Full Trios -/

/-- Any language family closed under weak-coding images, weak-coding preimages, and intersection
with regular languages is a full trio (immediate from `trioClosure_eq_nivatFamily`). -/
theorem isFullTrio_of_weakCoding_interReg {ℱ : LanguageFamily}
    (himg : ∀ {α β : Type} [Finite α] [Finite β] {L : Language α} {g : Language.Hom α β},
      L ∈ ℱ.mem α → IsWeakCoding g → L.image g ∈ ℱ.mem β)
    (hpre : ∀ {α β : Type} [Finite α] [Finite β] {L : Language α} {g : Language.Hom β α},
      L ∈ ℱ.mem α → IsWeakCoding g → L.preimage g ∈ ℱ.mem β)
    (hinter : ∀ {α : Type} [Finite α] {L R : Language α},
      L ∈ ℱ.mem α → R.IsRegular → L ⊓ R ∈ ℱ.mem α) :
    IsFullTrio ℱ := by
  have hle : trioClosure ℱ ≤ ℱ := by
    rw [trioClosure_eq_nivatFamily]
    intro γ _ L hL
    rcases mem_nivatFamily_iff.mp hL with
      ⟨α, β, _, _, L₀, R, g₁, g₂, hL₀, hR, hg₁, hg₂, rfl⟩
    exact himg (hinter (hpre hL₀ hg₁) hR) hg₂
  have heq : ℱ = trioClosure ℱ := le_antisymm (le_trioClosure ℱ) hle
  exact heq ▸ isFullTrio_trioClosure ℱ

/-! ### The Family of Context-Free Languages -/

/-- The family `CFL` of context-free languages (`Mathlib`'s `Language.IsContextFree`). -/
def cflFamily : LanguageFamily :=
  ⟨fun _ _ => { L | L.IsContextFree }⟩

theorem mem_cflFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ cflFamily.mem α ↔ L.IsContextFree := Iff.rfl

/-! ### Non-Mutual Parse Forests, Trees, and Contexts for `ContextFreeGrammar` -/

section Parikh

variable {T : Type}

/-- Finite set of all nonterminals mentioned in a `ContextFreeGrammar` (including `g.initial`). -/
noncomputable def usedNT (g : ContextFreeGrammar T) : Finset g.NT :=
  let _ := Classical.decEq g.NT
  insert g.initial <| g.rules.biUnion fun r =>
    insert r.input (r.output.filterMap fun
      | Symbol.nonterminal A => some A
      | Symbol.terminal _ => none).toFinset

lemma initial_mem_usedNT (g : ContextFreeGrammar T) : g.initial ∈ usedNT g := by
  classical
  exact Finset.mem_insert_self _ _

lemma rule_input_mem_usedNT {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : r.input ∈ usedNT g := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)

lemma rule_output_nt_mem_usedNT {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) {A : g.NT} (hA : Symbol.nonterminal A ∈ r.output) :
    A ∈ usedNT g := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem ?_⟩)
  simp only [List.mem_toFinset, List.mem_filterMap]
  exact ⟨Symbol.nonterminal A, hA, rfl⟩

/-- Concrete parse forest deriving a sentential form `s` of `g` (single non-mutual inductive). -/
inductive PForest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → Type
  | nil : PForest g []
  | consTerm (a : T) {s : List (Symbol T g.NT)} (rest : PForest g s) :
      PForest g (Symbol.terminal a :: s)
  | consNode {A : g.NT} {rhs s : List (Symbol T g.NT)}
      (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) (rest : PForest g s) :
      PForest g (Symbol.nonterminal A :: s)

/-- Concrete parse tree rooted at a nonterminal `A` of `g`. -/
inductive PTree (g : ContextFreeGrammar T) (A : g.NT) : Type
  | node {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) : PTree g A

/-- Prepend a parse tree `t : PTree g A` onto a parse forest `rest : PForest g s`. -/
@[expose] def PForest.consNT {g : ContextFreeGrammar T} {A : g.NT} {s : List (Symbol T g.NT)} :
    PTree g A → PForest g s → PForest g (Symbol.nonterminal A :: s)
  | .node hr ch, rest => .consNode hr ch rest

/-- Terminal yield of a parse forest. -/
@[expose] def PForest.yield {g : ContextFreeGrammar T} :
    {s : List (Symbol T g.NT)} → PForest g s → List T
  | _, .nil => []
  | _, .consTerm a rest => a :: rest.yield
  | _, .consNode _ ch rest => ch.yield ++ rest.yield

/-- Terminal yield of a parse tree. -/
@[expose] def PTree.yield {g : ContextFreeGrammar T} {A : g.NT} : PTree g A → List T
  | .node _ ch => ch.yield

/-- Number of nonterminal rule applications in a parse forest. -/
@[expose] def PForest.size {g : ContextFreeGrammar T} :
    {s : List (Symbol T g.NT)} → PForest g s → ℕ
  | _, .nil => 0
  | _, .consTerm _ rest => rest.size
  | _, .consNode _ ch rest => 1 + ch.size + rest.size

/-- Number of nonterminal rule applications in a parse tree. -/
@[expose] def PTree.size {g : ContextFreeGrammar T} {A : g.NT} : PTree g A → ℕ
  | .node _ ch => 1 + ch.size

/-- Maximum nesting height of a parse forest. -/
@[expose] def PForest.height {g : ContextFreeGrammar T} :
    {s : List (Symbol T g.NT)} → PForest g s → ℕ
  | _, .nil => 0
  | _, .consTerm _ rest => rest.height
  | _, .consNode _ ch rest => max (1 + ch.height) rest.height

/-- Height of a parse tree. -/
@[expose] def PTree.height {g : ContextFreeGrammar T} {A : g.NT} : PTree g A → ℕ
  | .node _ ch => 1 + ch.height

/-- Set of nonterminals appearing in a parse forest. -/
@[expose] noncomputable def PForest.vars {g : ContextFreeGrammar T} :
    {s : List (Symbol T g.NT)} → PForest g s → Finset g.NT
  | _, .nil => ∅
  | _, .consTerm _ rest => rest.vars
  | _, .consNode (A := A) _ ch rest => let _ := Classical.decEq g.NT; insert A ch.vars ∪ rest.vars

/-- Set of nonterminals appearing in a parse tree. -/
@[expose] noncomputable def PTree.vars {g : ContextFreeGrammar T} {A : g.NT} :
    PTree g A → Finset g.NT
  | .node _ ch => let _ := Classical.decEq g.NT; insert A ch.vars

@[simp] lemma PForest.consNT_node {g : ContextFreeGrammar T} {A : g.NT}
    {rhs s : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs)
    (rest : PForest g s) :
    PForest.consNT (PTree.node hr ch) rest = PForest.consNode hr ch rest := rfl

@[simp] lemma PForest.yield_nil {g : ContextFreeGrammar T} :
    (PForest.nil : PForest g []).yield = [] := rfl

@[simp] lemma PForest.yield_consTerm {g : ContextFreeGrammar T} (a : T)
    {s : List (Symbol T g.NT)} (rest : PForest g s) :
    (PForest.consTerm a rest).yield = a :: rest.yield := rfl

@[simp] lemma PForest.yield_consNode {g : ContextFreeGrammar T} {A : g.NT}
    {rhs s : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs)
    (rest : PForest g s) :
    (PForest.consNode hr ch rest).yield = ch.yield ++ rest.yield := rfl

@[simp] lemma PTree.yield_node {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) :
    (PTree.node hr ch).yield = ch.yield := rfl

@[simp] lemma PForest.size_nil {g : ContextFreeGrammar T} :
    (PForest.nil : PForest g []).size = 0 := rfl

@[simp] lemma PForest.size_consTerm {g : ContextFreeGrammar T} (a : T)
    {s : List (Symbol T g.NT)} (rest : PForest g s) :
    (PForest.consTerm a rest).size = rest.size := rfl

@[simp] lemma PForest.size_consNode {g : ContextFreeGrammar T} {A : g.NT}
    {rhs s : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs)
    (rest : PForest g s) :
    (PForest.consNode hr ch rest).size = 1 + ch.size + rest.size := rfl

@[simp] lemma PTree.size_node {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) :
    (PTree.node hr ch).size = 1 + ch.size := rfl

@[simp] lemma PForest.height_nil {g : ContextFreeGrammar T} :
    (PForest.nil : PForest g []).height = 0 := rfl

@[simp] lemma PForest.height_consTerm {g : ContextFreeGrammar T} (a : T)
    {s : List (Symbol T g.NT)} (rest : PForest g s) :
    (PForest.consTerm a rest).height = rest.height := rfl

@[simp] lemma PForest.height_consNode {g : ContextFreeGrammar T} {A : g.NT}
    {rhs s : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs)
    (rest : PForest g s) :
    (PForest.consNode hr ch rest).height = max (1 + ch.height) rest.height := rfl

@[simp] lemma PTree.height_node {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) :
    (PTree.node hr ch).height = 1 + ch.height := rfl

@[simp] lemma PForest.vars_nil {g : ContextFreeGrammar T} :
    (PForest.nil : PForest g []).vars = ∅ := rfl

@[simp] lemma PForest.vars_consTerm {g : ContextFreeGrammar T} (a : T)
    {s : List (Symbol T g.NT)} (rest : PForest g s) :
    (PForest.consTerm a rest).vars = rest.vars := rfl

lemma PTree.mem_vars_node {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) (x : g.NT) :
    x ∈ (PTree.node hr ch).vars ↔ x = A ∨ x ∈ ch.vars := by
  classical
  simp [PTree.vars]

lemma PTree.size_pos {g : ContextFreeGrammar T} {A : g.NT} (t : PTree g A) : 1 ≤ t.size := by
  cases t; simp [PTree.size]

lemma PTree.height_pos {g : ContextFreeGrammar T} {A : g.NT} (t : PTree g A) :
    1 ≤ t.height := by
  cases t; simp [PTree.height]

lemma PTree.root_mem_vars {g : ContextFreeGrammar T} {A : g.NT} (t : PTree g A) :
    A ∈ t.vars := by
  cases t
  classical
  exact Finset.mem_insert_self _ _

lemma PForest.yield_consNT {g : ContextFreeGrammar T} {A : g.NT}
    {s : List (Symbol T g.NT)} (t : PTree g A) (rest : PForest g s) :
    (PForest.consNT t rest).yield = t.yield ++ rest.yield := by
  cases t; rfl

@[simp] private lemma PForest.size_consNT {g : ContextFreeGrammar T} {A : g.NT}
    {s : List (Symbol T g.NT)} (t : PTree g A) (rest : PForest g s) :
    (PForest.consNT t rest).size = t.size + rest.size := by
  cases t; rfl

lemma PForest.height_consNT {g : ContextFreeGrammar T} {A : g.NT}
    {s : List (Symbol T g.NT)} (t : PTree g A) (rest : PForest g s) :
    (PForest.consNT t rest).height = max t.height rest.height := by
  cases t; rfl

lemma PForest.vars_consNT {g : ContextFreeGrammar T} {A : g.NT}
    {s : List (Symbol T g.NT)} (t : PTree g A) (rest : PForest g s) :
    let _ := Classical.decEq g.NT
    (PForest.consNT t rest).vars = t.vars ∪ rest.vars := by
  cases t; rfl

/-- Concatenate two parse forests. -/
@[expose] def PForest.append {g : ContextFreeGrammar T} :
    {s₁ s₂ : List (Symbol T g.NT)} → PForest g s₁ → PForest g s₂ → PForest g (s₁ ++ s₂)
  | _, _, .nil, f₂ => f₂
  | _, _, .consTerm a f₁, f₂ => .consTerm a (f₁.append f₂)
  | _, _, .consNode hr ch f₁, f₂ => .consNode hr ch (f₁.append f₂)

lemma PForest.yield_append {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} (f₁ : PForest g s₁) (f₂ : PForest g s₂) :
    (f₁.append f₂).yield = f₁.yield ++ f₂.yield := by
  induction f₁ with
  | nil => rfl
  | consTerm a _ ih => simp [PForest.append, PForest.yield, ih]
  | consNode _ _ _ _ ih => simp [PForest.append, PForest.yield, ih, List.append_assoc]

private lemma PForest.size_append {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} (f₁ : PForest g s₁) (f₂ : PForest g s₂) :
    (f₁.append f₂).size = f₁.size + f₂.size := by
  induction f₁ with
  | nil => simp [PForest.append, PForest.size]
  | consTerm _ _ ih => simp [PForest.append, PForest.size, ih]
  | consNode _ _ _ _ ih => simp [PForest.append, PForest.size, ih]; omega

lemma PForest.height_append {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} (f₁ : PForest g s₁) (f₂ : PForest g s₂) :
    (f₁.append f₂).height = max f₁.height f₂.height := by
  induction f₁ with
  | nil => simp [PForest.append, PForest.height]
  | consTerm _ _ ih => simp [PForest.append, PForest.height, ih]
  | consNode _ _ _ _ ih => simp [PForest.append, PForest.height, ih, max_assoc]

lemma PForest.vars_append {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} (f₁ : PForest g s₁) (f₂ : PForest g s₂) :
    let _ := Classical.decEq g.NT
    (f₁.append f₂).vars = f₁.vars ∪ f₂.vars := by
  classical
  induction f₁ with
  | nil => simp [PForest.append, PForest.vars]
  | consTerm _ _ ih => simp [PForest.append, PForest.vars, ih]
  | consNode _ _ _ _ ih => simp [PForest.append, PForest.vars, ih, Finset.union_assoc]

lemma PForest.vars_subset_usedNT {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} (f : PForest g s) : f.vars ⊆ usedNT g := by
  classical
  induction f with
  | nil => simp [PForest.vars]
  | consTerm _ _ ih => exact ih
  | consNode hr _ _ ihc ihr =>
    simp only [PForest.vars]
    exact Finset.union_subset (Finset.insert_subset (rule_input_mem_usedNT hr) ihc) ihr

lemma PTree.vars_subset_usedNT {g : ContextFreeGrammar T} {A : g.NT} (t : PTree g A) :
    t.vars ⊆ usedNT g := by
  classical
  cases t with
  | node hr ch => exact Finset.insert_subset (rule_input_mem_usedNT hr) ch.vars_subset_usedNT

private lemma PForest.derives {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} (f : PForest g s) :
    g.Derives s (f.yield.map Symbol.terminal) := by
  induction f with
  | nil => exact ContextFreeGrammar.Derives.refl _
  | consTerm a _ ih => simpa [PForest.yield] using ih.append_left [Symbol.terminal a]
  | @consNode A rhs _ hr ch _ ihc ihr =>
    have hstep : g.Produces [Symbol.nonterminal A] rhs :=
      ⟨⟨A, rhs⟩, hr, ContextFreeRule.Rewrites.input_output⟩
    simpa [PForest.yield, List.map_append] using (hstep.trans_derives ihc).append ihr

private lemma PTree.derives {g : ContextFreeGrammar T} {A : g.NT} (t : PTree g A) :
    g.Derives [Symbol.nonterminal A] (t.yield.map Symbol.terminal) := by
  cases t with
  | @node rhs hr ch =>
    have hstep : g.Produces [Symbol.nonterminal A] rhs :=
      ⟨⟨A, rhs⟩, hr, ContextFreeRule.Rewrites.input_output⟩
    exact hstep.trans_derives ch.derives

private lemma exists_pforest_of_derives {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T},
      g.Derives s (w.map Symbol.terminal) → ∃ f : PForest g s, f.yield = w := by
  intro s w h
  have hsplit : ∀ {s₁ s₂ : List (Symbol T g.NT)} (f : PForest g (s₁ ++ s₂)),
      ∃ (f₁ : PForest g s₁) (f₂ : PForest g s₂), f₁.yield ++ f₂.yield = f.yield := by
    intro s₁
    induction s₁ with
    | nil => intro s₂ f; exact ⟨.nil, f, rfl⟩
    | cons sym s₁' ih =>
      intro s₂ f
      cases sym with
      | terminal a =>
        cases f with
        | consTerm _ rest =>
          obtain ⟨f₁, f₂, hy⟩ := ih rest
          exact ⟨.consTerm a f₁, f₂, by simp [PForest.yield, hy]⟩
      | nonterminal A =>
        cases f with
        | consNode hr ch rest =>
          obtain ⟨f₁, f₂, hy⟩ := ih rest
          exact ⟨.consNode hr ch f₁, f₂, by simp [PForest.yield, hy, List.append_assoc]⟩
  have hterm : ∀ w : List T, ∃ f : PForest g (w.map Symbol.terminal), f.yield = w := by
    intro w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | cons a w ih =>
      obtain ⟨f, hf⟩ := ih; exact ⟨.consTerm a f, by simp [PForest.yield, hf]⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hterm w
  | @head u v hprod _ ih =>
    obtain ⟨f, hf⟩ := ih
    rcases hprod with ⟨r, hr, hrew⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    obtain ⟨fpq, fq, hy1⟩ := hsplit f
    obtain ⟨fp, fo, hy2⟩ := hsplit fpq
    refine ⟨(fp.append (PForest.consNode hr fo .nil)).append fq, ?_⟩
    simp [PForest.yield_append, PForest.yield, hy2, hy1, hf]

lemma mem_cfg_language_iff_ptree {g : ContextFreeGrammar T} {w : List T} :
    w ∈ g.language ↔ ∃ t : PTree g g.initial, t.yield = w := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_pforest_of_derives h
    cases f with
    | consNode hr ch rest =>
      cases rest with
      | nil => exact ⟨.node hr ch, by simpa [PForest.yield, PTree.yield] using hf⟩
  · rintro ⟨t, rfl⟩; exact t.derives

/-- A context (parse tree with a single hole of type `B`, rooted at `A`). -/
inductive PContext (g : ContextFreeGrammar T) (B : g.NT) : g.NT → Type
  | hole : PContext g B B
  | step {A C : g.NT} {l r : List (Symbol T g.NT)}
      (hr : ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩ ∈ g.rules)
      (fl : PForest g l) (ctx : PContext g B C) (fr : PForest g r) : PContext g B A

private def PContext.plug {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → PTree g B → PTree g A
  | _, .hole, t => t
  | _, .step hr fl ctx fr, t => .node hr ((fl.append (.consNT (ctx.plug t) .nil)).append fr)

private def PContext.size {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → ℕ
  | _, .hole => 0
  | _, .step _ fl ctx fr => 1 + fl.size + ctx.size + fr.size

/-- Height of a parse-tree context. -/
@[expose] def PContext.height {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → ℕ
  | _, .hole => 0
  | _, .step _ fl ctx fr => 1 + max (max fl.height fr.height) ctx.height

private def PContext.depth {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → ℕ
  | _, .hole => 0
  | _, .step _ _ ctx _ => 1 + ctx.depth

private def PContext.sideHeight {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → ℕ
  | _, .hole => 0
  | _, .step _ fl ctx fr => max (max fl.height fr.height) ctx.sideHeight

/-- Parikh vector of the terminals outside the hole of a parse-tree context. -/
@[expose] noncomputable def PContext.pvec {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → (T → ℕ)
  | _, .hole => 0
  | _, .step _ fl ctx fr => parikh fl.yield + ctx.pvec + parikh fr.yield

/-- Set of nonterminals appearing in a parse-tree context (including the hole type `B`). -/
@[expose] noncomputable def PContext.vars {g : ContextFreeGrammar T} {B : g.NT} :
    {A : g.NT} → PContext g B A → Finset g.NT
  | _, .hole => {B}
  | A, .step _ fl ctx fr => let _ := Classical.decEq g.NT; insert A (fl.vars ∪ ctx.vars ∪ fr.vars)

@[simp] lemma PContext.height_hole {g : ContextFreeGrammar T} {B : g.NT} :
    (PContext.hole : PContext g B B).height = 0 := rfl

@[simp] lemma PContext.height_step {g : ContextFreeGrammar T} {A B C : g.NT}
    {l r : List (Symbol T g.NT)} (hr : ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩ ∈ g.rules)
    (fl : PForest g l) (ctx : PContext g B C) (fr : PForest g r) :
    (PContext.step hr fl ctx fr).height = 1 + max (max fl.height fr.height) ctx.height := rfl

@[simp] lemma PContext.pvec_hole {g : ContextFreeGrammar T} {B : g.NT} :
    (PContext.hole : PContext g B B).pvec = 0 := rfl

@[simp] lemma PContext.pvec_step {g : ContextFreeGrammar T} {A B C : g.NT}
    {l r : List (Symbol T g.NT)} (hr : ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩ ∈ g.rules)
    (fl : PForest g l) (ctx : PContext g B C) (fr : PForest g r) :
    (PContext.step hr fl ctx fr).pvec = parikh fl.yield + ctx.pvec + parikh fr.yield := rfl

@[simp] lemma PContext.vars_hole {g : ContextFreeGrammar T} {B : g.NT} :
    (PContext.hole : PContext g B B).vars = {B} := rfl

lemma PContext.mem_vars_step {g : ContextFreeGrammar T} {A B C : g.NT}
    {l r : List (Symbol T g.NT)} (hr : ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩ ∈ g.rules)
    (fl : PForest g l) (ctx : PContext g B C) (fr : PForest g r) (x : g.NT) :
    x ∈ (PContext.step hr fl ctx fr).vars ↔
      x = A ∨ x ∈ fl.vars ∨ x ∈ ctx.vars ∨ x ∈ fr.vars := by
  classical
  simp [PContext.vars]

private def PContext.comp {g : ContextFreeGrammar T} {B C : g.NT} :
    {A : g.NT} → PContext g B A → PContext g C B → PContext g C A
  | _, .hole, c₂ => c₂
  | _, .step hr fl c₁ fr, c₂ => .step hr fl (c₁.comp c₂) fr

private lemma PContext.plug_comp {g : ContextFreeGrammar T} {A B C : g.NT}
    (c₁ : PContext g B A) (c₂ : PContext g C B) (t : PTree g C) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | step _ _ _ _ ih => simp [PContext.comp, PContext.plug, ih]

private lemma PTree.vars_node {g : ContextFreeGrammar T} {A : g.NT} {rhs : List (Symbol T g.NT)}
    (hr : ⟨A, rhs⟩ ∈ g.rules) (ch : PForest g rhs) :
    let _ := Classical.decEq g.NT
    (PTree.node hr ch).vars = insert A ch.vars := rfl

private lemma PContext.parikh_plug {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) (t : PTree g B) :
    parikh (ctx.plug t).yield = ctx.pvec + parikh t.yield := by
  induction ctx with
  | hole => simp [PContext.plug, PContext.pvec]
  | step hr fl ctx fr ih =>
    rw [PContext.plug, PTree.yield_node, PForest.yield_append, PForest.yield_append,
      PForest.yield_consNT, PForest.yield, List.append_nil, parikh_append, parikh_append, ih,
      PContext.pvec]
    abel

private lemma PContext.size_plug {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) (t : PTree g B) :
    (ctx.plug t).size = ctx.size + t.size := by
  induction ctx with
  | hole => simp [PContext.plug, PContext.size]
  | step hr fl ctx fr ih =>
    rw [PContext.plug, PTree.size_node, PForest.size_append, PForest.size_append,
      PForest.size_consNT, PForest.size, ih, PContext.size]
    omega

private lemma PContext.vars_plug {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) (t : PTree g B) :
    let _ := Classical.decEq g.NT
    (ctx.plug t).vars = ctx.vars ∪ t.vars := by
  classical
  induction ctx with
  | hole =>
    simp only [PContext.plug, PContext.vars]
    ext X; simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun hX => hX ▸ t.root_mem_vars) id⟩
  | step hr fl ctx fr ih =>
    rw [PContext.plug, PTree.vars_node, PForest.vars_append, PForest.vars_append,
      PForest.vars_consNT, PForest.vars, ih, PContext.vars]
    ext X; simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false]; tauto

private lemma PContext.height_le_depth_add_sideHeight {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) : ctx.height ≤ ctx.depth + ctx.sideHeight := by
  induction ctx with
  | hole => simp [PContext.height, PContext.depth, PContext.sideHeight]
  | step _ fl ctx fr ih =>
    simp only [PContext.height, PContext.depth, PContext.sideHeight]; omega

private lemma PContext.size_pos_of_depth_pos {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) (hd : 0 < ctx.depth) : 1 ≤ ctx.size := by
  cases ctx with
  | hole => simp [PContext.depth] at hd
  | step _ _ _ _ => simp [PContext.size]; omega

private lemma PContext.depth_comp {g : ContextFreeGrammar T} {A B C : g.NT}
    (c₁ : PContext g B A) (c₂ : PContext g C B) :
    (c₁.comp c₂).depth = c₁.depth + c₂.depth := by
  induction c₁ with
  | hole => simp [PContext.comp, PContext.depth]
  | step _ _ _ _ ih => simp [PContext.comp, PContext.depth, ih]; omega

private lemma PContext.sideHeight_comp {g : ContextFreeGrammar T} {A B C : g.NT}
    (c₁ : PContext g B A) (c₂ : PContext g C B) :
    (c₁.comp c₂).sideHeight = max c₁.sideHeight c₂.sideHeight := by
  induction c₁ with
  | hole => simp [PContext.comp, PContext.sideHeight]
  | step _ _ _ _ ih => simp [PContext.comp, PContext.sideHeight, ih, max_assoc]

private lemma PContext.vars_comp_right {g : ContextFreeGrammar T} {A B C : g.NT}
    (c₁ : PContext g B A) (c₂ : PContext g C B) : c₂.vars ⊆ (c₁.comp c₂).vars := by
  classical
  induction c₁ with
  | hole => exact Finset.Subset.rfl
  | step _ _ _ _ ih =>
    intro X hX
    simp only [PContext.comp, PContext.vars, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inr (ih hX)))

private def PContext.spineAt {g : ContextFreeGrammar T} {B : g.NT} :
    ∀ {A : g.NT}, PContext g B A → ℕ → g.NT
  | _, .hole, _ => B
  | A, .step _ _ _ _, 0 => A
  | _, .step _ _ ctx _, i + 1 => ctx.spineAt i

private lemma PContext.spineAt_zero {g : ContextFreeGrammar T} {A B : g.NT}
    (ctx : PContext g B A) : ctx.spineAt 0 = A := by
  cases ctx <;> rfl

private lemma PContext.spineAt_mem_vars {g : ContextFreeGrammar T} {B : g.NT} :
    ∀ {A : g.NT} (ctx : PContext g B A) (i : ℕ), i ≤ ctx.depth →
      ctx.spineAt i ∈ ctx.vars := by
  classical
  intro A ctx
  induction ctx with
  | hole => intro _ _; simp [PContext.spineAt, PContext.vars]
  | step _ _ _ _ ih =>
    intro i hi
    cases i with
    | zero => exact Finset.mem_insert_self _ _
    | succ i =>
      simp only [PContext.depth] at hi
      simp only [PContext.spineAt, PContext.vars, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inr (ih i (by omega))))

private lemma PContext.split_at {g : ContextFreeGrammar T} {B : g.NT} :
    ∀ {A : g.NT} (ctx : PContext g B A) (i : ℕ), i ≤ ctx.depth →
      ∃ (c₁ : PContext g (ctx.spineAt i) A) (c₂ : PContext g B (ctx.spineAt i)),
        ctx = c₁.comp c₂ ∧ c₁.depth = i ∧ c₂.depth = ctx.depth - i := by
  intro A ctx
  induction ctx with
  | hole =>
    intro i hi
    have hi0 : i = 0 := by simp [PContext.depth] at hi; omega
    subst hi0
    exact ⟨.hole, .hole, rfl, rfl, by simp [PContext.depth]⟩
  | @step A C l r hr fl ctx fr ih =>
    intro i hi
    cases i with
    | zero => exact ⟨.hole, .step hr fl ctx fr, rfl, rfl, by simp [PContext.depth]⟩
    | succ i =>
      dsimp only [PContext.spineAt]
      simp only [PContext.depth] at hi
      obtain ⟨c₁, c₂, hcomp, hd1, hd2⟩ := ih i (by omega)
      refine ⟨.step hr fl c₁ fr, c₂, ?_, ?_, ?_⟩
      · dsimp only [PContext.comp]; rw [← hcomp]
      · dsimp only [PContext.depth]; omega
      · dsimp only [PContext.depth]; omega

private lemma PContext.exists_pump_of_depth_ge {g : ContextFreeGrammar T} {U : Finset g.NT}
    {A B : g.NT} (ctx : PContext g B A) (hvars : ctx.vars ⊆ U) (hge : U.card ≤ ctx.depth) :
    ∃ (X : g.NT) (c₁ : PContext g X A) (p : PContext g X X) (c₃ : PContext g B X),
      ctx = (c₁.comp p).comp c₃ ∧ 1 ≤ p.depth ∧ p.depth ≤ U.card ∧
      p.sideHeight ≤ ctx.sideHeight := by
  classical
  obtain ⟨pre, suf, hctx_eq, hpre_d, _⟩ := ctx.split_at U.card hge
  have hpre_vars : pre.vars ⊆ U := by
    intro X hX; apply hvars; rw [hctx_eq]
    have : ∀ {A' B' C' : g.NT} (x : PContext g B' A') (y : PContext g C' B'),
        x.vars ⊆ (x.comp y).vars := by
      intro A' B' C' x y
      induction x with
      | hole =>
        intro Z hZ
        simp only [PContext.vars, Finset.mem_singleton] at hZ; subst hZ
        dsimp only [PContext.comp]
        simpa [PContext.spineAt_zero] using y.spineAt_mem_vars 0 (Nat.zero_le _)
      | step _ _ _ _ ihx =>
        intro Z hZ
        simp only [PContext.comp, PContext.vars, Finset.mem_insert, Finset.mem_union] at hZ ⊢
        rcases hZ with rfl | (h1 | h2) | h3
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl h1))
        · exact Or.inr (Or.inl (Or.inr (ihx h2)))
        · exact Or.inr (Or.inr h3)
    exact this pre suf hX
  let f : Fin (U.card + 1) → { X // X ∈ U } :=
    fun i => ⟨pre.spineAt i.1, hpre_vars (pre.spineAt_mem_vars i.1 (by omega))⟩
  obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hij_eq : pre.spineAt i.1 = pre.spineAt j.1 := congrArg Subtype.val hfeq
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hne.symm hfeq.symm hij_eq.symm (by omega)
  obtain ⟨c₁, rest, hpre_eq, hc1_d, hrest_d⟩ := pre.split_at i.1 (by omega)
  obtain ⟨p', c₂, hrest_eq, hp'_d, _⟩ := rest.split_at (j.1 - i.1) (by omega)
  have hspine_comp : ∀ {A' B' C' : g.NT} (x : PContext g B' A') (y : PContext g C' B') (k : ℕ),
      (x.comp y).spineAt (x.depth + k) = y.spineAt k := by
    intro A' B' C' x y k
    induction x with
    | hole => simp [PContext.comp, PContext.depth]
    | step _ _ x _ ihx =>
      simp only [PContext.comp, PContext.depth]
      have : 1 + x.depth + k = (x.depth + k) + 1 := by omega
      rw [this, PContext.spineAt, ihx]
  have hXeq : rest.spineAt (j.1 - i.1) = pre.spineAt i.1 := by
    have h1 := hspine_comp c₁ rest (j.1 - i.1)
    rw [← hpre_eq, hc1_d, Nat.add_sub_cancel' (le_of_lt hlt)] at h1
    rw [← h1, hij_eq]
  have hassoc : ∀ {A₁ A₂ A₃ A₄ : g.NT} (x : PContext g A₂ A₁)
      (y : PContext g A₃ A₂) (z : PContext g A₄ A₃),
      (x.comp y).comp z = x.comp (y.comp z) := by
    intro _ _ _ _ x y z
    induction x with
    | hole => rfl
    | step _ _ _ _ ihx => simp [PContext.comp, ihx]
  have hfinish : ∀ {X Y : g.NT} (c₁ : PContext g X A) (p' : PContext g Y X)
      (c₂ : PContext g (ctx.spineAt U.card) Y),
      Y = X → pre = c₁.comp (p'.comp c₂) → p'.depth = j.1 - i.1 →
      ∃ (Z : g.NT) (c₁' : PContext g Z A) (p : PContext g Z Z) (c₃ : PContext g B Z),
        ctx = (c₁'.comp p).comp c₃ ∧ 1 ≤ p.depth ∧ p.depth ≤ U.card ∧
        p.sideHeight ≤ ctx.sideHeight := by
    intro X Y c₁ p' c₂ hYX hpeq hpd
    rcases hYX with rfl
    have hp_side : p'.sideHeight ≤ ctx.sideHeight := by
      have h0 : ctx.sideHeight = max pre.sideHeight suf.sideHeight :=
        (congrArg PContext.sideHeight hctx_eq).trans (PContext.sideHeight_comp pre suf)
      have h2 : pre.sideHeight = max c₁.sideHeight (max p'.sideHeight c₂.sideHeight) := by
        rw [hpeq, PContext.sideHeight_comp, PContext.sideHeight_comp]
      omega
    refine ⟨Y, c₁, p', c₂.comp suf, ?_, by omega, by omega, hp_side⟩
    calc ctx = pre.comp suf := hctx_eq
      _ = (c₁.comp (p'.comp c₂)).comp suf := congrArg (·.comp suf) hpeq
      _ = (c₁.comp p').comp (c₂.comp suf) := by rw [hassoc, hassoc, hassoc]
  exact hfinish c₁ p' c₂ hXeq (hpre_eq.trans (congrArg c₁.comp hrest_eq)) hp'_d

private lemma PForest.exists_split_of_mem_vars {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} (f : PForest g s) {X : g.NT} (hX : X ∈ f.vars) :
    ∃ (C : g.NT) (l r : List (Symbol T g.NT)) (heq : s = l ++ [Symbol.nonterminal C] ++ r)
      (fl : PForest g l) (c : PTree g C) (fr : PForest g r),
      X ∈ c.vars ∧ heq ▸ f = (fl.append (.consNT c .nil)).append fr := by
  classical
  induction f with
  | nil => simp [PForest.vars] at hX
  | consTerm a rest ih =>
    obtain ⟨C, l, r, heq, fl, c, fr, hXc, hfeq⟩ := ih hX
    refine ⟨C, Symbol.terminal a :: l, r, by rw [heq]; simp, .consTerm a fl, c, fr, hXc, ?_⟩
    subst heq; simpa [PForest.append] using congrArg (PForest.consTerm a) hfeq
  | @consNode A rhs s' hr ch rest _ ih =>
    simp only [PForest.vars, Finset.mem_union] at hX
    rcases hX with hXt | hXr
    · exact ⟨A, [], s', rfl, .nil, .node hr ch, rest, hXt, by simp [PForest.append, PForest.consNT]⟩
    · obtain ⟨C, l, r, heq, fl, c, fr, hXc, hfeq⟩ := ih hXr
      refine ⟨C, Symbol.nonterminal A :: l, r, by rw [heq]; simp, .consNode hr ch fl, c, fr,
        hXc, ?_⟩
      subst heq; simpa [PForest.append] using congrArg (PForest.consNode hr ch) hfeq

private lemma PForest.exists_split_height {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} (f : PForest g s) (hpos : 0 < f.height) :
    ∃ (C : g.NT) (l r : List (Symbol T g.NT)) (heq : s = l ++ [Symbol.nonterminal C] ++ r)
      (fl : PForest g l) (c : PTree g C) (fr : PForest g r),
      c.height = f.height ∧ heq ▸ f = (fl.append (.consNT c .nil)).append fr := by
  induction f with
  | nil => simp [PForest.height] at hpos
  | consTerm a rest ih =>
    obtain ⟨C, l, r, heq, fl, c, fr, hch, hfeq⟩ := ih hpos
    refine ⟨C, Symbol.terminal a :: l, r, by rw [heq]; simp, .consTerm a fl, c, fr, hch, ?_⟩
    subst heq; simpa [PForest.append] using congrArg (PForest.consTerm a) hfeq
  | @consNode A rhs s' hr ch rest _ ih =>
    simp only [PForest.height] at hpos ⊢
    by_cases hle : rest.height ≤ 1 + ch.height
    · exact ⟨A, [], s', rfl, .nil, .node hr ch, rest,
        by simp [PTree.height]; omega, by simp [PForest.append, PForest.consNT]⟩
    · obtain ⟨C, l, r, heq, fl, c, fr, hch, hfeq⟩ := ih (by omega)
      refine ⟨C, Symbol.nonterminal A :: l, r, by rw [heq]; simp, .consNode hr ch fl, c, fr,
        by omega, ?_⟩
      subst heq; simpa [PForest.append] using congrArg (PForest.consNode hr ch) hfeq

private lemma PTree.exists_context_of_mem_vars {g : ContextFreeGrammar T} :
    ∀ {A : g.NT} (t : PTree g A) {B : g.NT}, B ∈ t.vars →
      ∃ (ctx : PContext g B A) (sub : PTree g B), t = ctx.plug sub := by
  classical
  have aux : ∀ (n : ℕ) {A : g.NT} (t : PTree g A), t.size ≤ n → ∀ {B : g.NT}, B ∈ t.vars →
      ∃ (ctx : PContext g B A) (sub : PTree g B), t = ctx.plug sub := by
    intro n
    induction n with
    | zero => intro _ t ht; have := t.size_pos; omega
    | succ n ih =>
      intro A t ht B hB
      cases t with
      | @node rhs hr ch =>
        simp only [PTree.size] at ht; simp only [PTree.vars, Finset.mem_insert] at hB
        rcases hB with rfl | hBch
        · exact ⟨.hole, .node hr ch, rfl⟩
        · obtain ⟨C, l, r, heq, fl, c, fr, hBc, hfeq⟩ := ch.exists_split_of_mem_vars hBch
          subst heq; simp only at hfeq
          have hc_size : c.size ≤ n := by
            have hs := congrArg PForest.size hfeq
            simp only [PForest.size_append, PForest.size_consNT, PForest.size] at hs; omega
          obtain ⟨ctx', sub, rfl⟩ := ih c hc_size hBc
          exact ⟨.step hr fl ctx' fr, sub, by simp only [PContext.plug, ← hfeq]⟩
  exact fun {A} t {B} hB => aux t.size t le_rfl hB

/-- Excision result: `t'` is a strictly smaller parse tree with `parikh t = parikh t' + p.pvec`,
`t'.vars ⊆ t.vars`, `p.vars ⊆ U`, `p.height ≤ 2 * U.card + 1`, and `S ⊆ t'.vars`. -/
private def PumpExcision (g : ContextFreeGrammar T) (U S : Finset g.NT)
    {A : g.NT} (t : PTree g A) : Prop :=
  ∃ (t' : PTree g A) (B : g.NT) (p : PContext g B B),
    B ∈ U ∧ parikh t.yield = parikh t'.yield + p.pvec ∧
    t'.size < t.size ∧ p.height ≤ 2 * U.card + 1 ∧ p.vars ⊆ U ∧
    t'.vars ⊆ t.vars ∧ S ⊆ t'.vars

/-- Base case (`S = ∅`): any parse tree with `t.vars ⊆ U` and `t.height > U.card` admits a small
pump excision. -/
private lemma exists_excision_empty {g : ContextFreeGrammar T} {U : Finset g.NT} :
    ∀ {A : g.NT} (t : PTree g A), t.vars ⊆ U → U.card < t.height →
      PumpExcision g U ∅ t := by
  classical
  have aux : ∀ (n : ℕ) {A : g.NT} (t : PTree g A), t.size ≤ n → t.vars ⊆ U → U.card < t.height →
      PumpExcision g U ∅ t := by
    intro n
    induction n with
    | zero => intro _ t ht; have := t.size_pos; omega
    | succ n ih =>
      intro A t ht hvars hgt
      cases t with
      | @node rhs hr ch =>
        simp only [PTree.size] at ht; simp only [PTree.height] at hgt
        by_cases hch : U.card < ch.height
        · obtain ⟨C, l, r, heq, fl, c, fr, hch_eq, hfeq⟩ := ch.exists_split_height (by omega)
          subst heq; simp only at hfeq
          have hc_size : c.size ≤ n := by
            have hs := congrArg PForest.size hfeq
            simp only [PForest.size_append, PForest.size_consNT, PForest.size] at hs; omega
          have hc_vars : c.vars ⊆ U := by
            intro X hX; apply hvars
            simp only [PTree.vars, Finset.mem_insert]; right
            rw [congrArg PForest.vars hfeq]
            simp only [PForest.vars_append, PForest.vars_consNT, PForest.vars, Finset.mem_union]
            exact Or.inl (Or.inr (Or.inl hX))
          obtain ⟨c', B, p, hBU, hpar, hsz, hph, hpv, hcv, _⟩ :=
            ih c hc_size hc_vars (by omega)
          let t' : PTree g A := .node hr ((fl.append (.consNT c' .nil)).append fr)
          refine ⟨t', B, p, hBU, ?_, ?_, hph, hpv, ?_, Finset.empty_subset _⟩
          · have hy := congrArg PForest.yield hfeq
            rw [PTree.yield_node, PTree.yield_node, hy, PForest.yield_append,
              PForest.yield_append, PForest.yield_append, PForest.yield_append,
              PForest.yield_consNT, PForest.yield_consNT, PForest.yield]
            simp only [List.append_nil, parikh_append]
            rw [hpar]; abel
          · have hs := congrArg PForest.size hfeq
            have h1 : t'.size = 1 + (fl.size + (c'.size + 0) + fr.size) := by
              rw [PTree.size_node, PForest.size_append, PForest.size_append,
                PForest.size_consNT, PForest.size]
            have h2 : (PTree.node hr ch).size = 1 + (fl.size + (c.size + 0) + fr.size) := by
              rw [PTree.size_node, hs, PForest.size_append, PForest.size_append,
                PForest.size_consNT, PForest.size]
            omega
          · intro X hX
            dsimp only [t', PTree.vars] at hX ⊢
            rw [Finset.mem_insert] at hX ⊢
            rcases hX with rfl | hX
            · exact Or.inl rfl
            · right; rw [congrArg PForest.vars hfeq]
              rw [PForest.vars_append, PForest.vars_append, PForest.vars_consNT,
                PForest.vars] at hX ⊢
              simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hX ⊢
              rcases hX with (h1 | h2) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr (hcv h2))
              · exact Or.inr h4
        · have hbuild : ∀ (k : ℕ) {A' : g.NT} (t' : PTree g A'),
              k + 1 ≤ t'.height → t'.height ≤ U.card + 1 →
              ∃ (B' : g.NT) (ctx : PContext g B' A') (sub : PTree g B'),
                t' = ctx.plug sub ∧ ctx.depth = k ∧ ctx.sideHeight ≤ U.card := by
            intro k
            induction k with
            | zero => intro A' t' _ _; exact ⟨A', .hole, t', rfl, rfl, Nat.zero_le _⟩
            | succ k ihk =>
              intro A' t' hlo hhi
              cases t' with
              | @node rhs' hr' ch' =>
                simp only [PTree.height] at hlo hhi
                obtain ⟨C, l, r, heq, fl, c, fr, hch', hfeq⟩ := ch'.exists_split_height (by omega)
                subst heq; simp only at hfeq
                have hside : max fl.height fr.height ≤ U.card := by
                  have hh := congrArg PForest.height hfeq
                  simp only [PForest.height_append, PForest.height_consNT, PForest.height] at hh
                  omega
                obtain ⟨B', ctx', sub', rfl, hd', hs'⟩ := ihk c (by omega) (by omega)
                refine ⟨B', .step hr' fl ctx' fr, sub', by simp only [PContext.plug, ← hfeq],
                  by simp [PContext.depth, hd']; omega, by simp [PContext.sideHeight]; omega⟩
          obtain ⟨B', spine, sub₀, hsp_eq, hsp_d, hsp_s⟩ :=
            hbuild U.card (.node hr ch) (by simp [PTree.height]; omega)
              (by simp [PTree.height]; omega)
          have hsp_vars : spine.vars ⊆ U := by
            intro X hX; apply hvars; rw [hsp_eq, PContext.vars_plug]
            exact Finset.mem_union_left _ hX
          obtain ⟨X, c₁, p, c₃, hcomp, hp_pos, hp_le, hp_side⟩ :=
            spine.exists_pump_of_depth_ge hsp_vars (by omega)
          have hp_h : p.height ≤ 2 * U.card + 1 := by
            have := p.height_le_depth_add_sideHeight; omega
          have ht_eq : PTree.node hr ch = c₁.plug (p.plug (c₃.plug sub₀)) := by
            rw [hsp_eq, hcomp, PContext.plug_comp, PContext.plug_comp]
          have hpv : p.vars ⊆ U := by
            intro Z hZ; apply hvars; rw [ht_eq, PContext.vars_plug, PContext.vars_plug]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ hZ)
          have hXmem : X ∈ p.vars := by
            simpa [PContext.spineAt_zero] using p.spineAt_mem_vars 0 (Nat.zero_le _)
          have hXU : X ∈ U := hpv hXmem
          refine ⟨c₁.plug (c₃.plug sub₀), X, p, hXU, ?_, ?_, hp_h, hpv, ?_,
            Finset.empty_subset _⟩
          · rw [ht_eq]; simp only [PContext.parikh_plug]; abel
          · have hps : 1 ≤ p.size := p.size_pos_of_depth_pos (by omega)
            rw [ht_eq]; simp only [PContext.size_plug]; omega
          · intro Z hZ; rw [ht_eq]
            rw [PContext.vars_plug] at hZ ⊢; rw [PContext.vars_plug]
            rcases Finset.mem_union.mp hZ with h1 | h2
            · exact Finset.mem_union_left _ h1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
  exact fun {A} t hv hgt => aux t.size t le_rfl hv hgt

/-- Forest-level excision lift for `S = ∅`. -/
private lemma exists_forest_excision_empty {g : ContextFreeGrammar T} {U : Finset g.NT}
    {s : List (Symbol T g.NT)} (f : PForest g s) (hfv : f.vars ⊆ U) (hgt : U.card < f.height) :
    ∃ (f' : PForest g s) (B : g.NT) (p : PContext g B B),
      B ∈ U ∧ parikh f.yield = parikh f'.yield + p.pvec ∧
      f'.size < f.size ∧ p.height ≤ 2 * U.card + 1 ∧ p.vars ⊆ U ∧ f'.vars ⊆ f.vars := by
  classical
  induction f with
  | nil => simp [PForest.height] at hgt
  | consTerm a rest ih =>
    obtain ⟨rest', B, p, hBU, hpar, hsz, hph, hpv, hrv⟩ := ih hfv hgt
    refine ⟨.consTerm a rest', B, p, hBU, ?_, hsz, hph, hpv, hrv⟩
    have h1 := parikh_cons a rest.yield
    have h2 := parikh_cons a rest'.yield
    dsimp only [PForest.yield]; rw [h1, h2, hpar]; abel
  | @consNode A rhs s' hr ch rest _ ih =>
    simp only [PForest.height] at hgt
    simp only [PForest.vars] at hfv
    let t : PTree g A := .node hr ch
    by_cases ht : U.card < t.height
    · obtain ⟨t', B, p, hBU, hpar, hsz, hph, hpv, htv, _⟩ :=
        exists_excision_empty t (Finset.union_subset_left hfv) ht
      refine ⟨.consNT t' rest, B, p, hBU, ?_, ?_, hph, hpv, ?_⟩
      · simp only [PForest.yield_consNT, PForest.yield, parikh_append]
        have hpar' : parikh ch.yield = parikh t'.yield + p.pvec := hpar
        rw [hpar']; abel
      · simp only [PForest.size_consNT, PForest.size]
        have hsz' : t'.size < 1 + ch.size := hsz; omega
      · rw [PForest.vars_consNT]
        exact Finset.union_subset_union_left htv
    · have hrt : U.card < rest.height := by simp only [t, PTree.height] at ht; omega
      obtain ⟨rest', B, p, hBU, hpar, hsz, hph, hpv, hrv⟩ :=
        ih (Finset.union_subset_right hfv) hrt
      refine ⟨.consNode hr ch rest', B, p, hBU, ?_, ?_, hph, hpv, ?_⟩
      · simp only [PForest.yield, parikh_append, hpar]; abel
      · simp only [PForest.size]; omega
      · simp only [PForest.vars]; exact Finset.union_subset_union_right hrv

/-- General variable-preserving pump excision (`exists_small_excision`): if `t.vars ⊆ U`,
`S ⊆ t.vars`, and `t.height > U.card + S.card * (U.card + 1)`, then `t` admits a pump excision
preserving `S`. -/
private lemma exists_small_excision {g : ContextFreeGrammar T} {U : Finset g.NT} :
    ∀ (m : ℕ) {A : g.NT} (t : PTree g A) (S : Finset g.NT),
      S.card ≤ m → t.vars ⊆ U → S ⊆ t.vars →
      U.card + m * (U.card + 1) < t.height → PumpExcision g U S t := by
  classical
  intro m
  induction m with
  | zero =>
    intro A t S hSm hvars _ hgt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSm)
    subst hS0
    simp only [Nat.zero_mul, Nat.add_zero] at hgt
    exact exists_excision_empty t hvars hgt
  | succ m ihm =>
    let F : ℕ → ℕ := fun k => U.card + k * (U.card + 1)
    have hwalk : ∀ (rem : ℕ) {A₀ C : g.NT} (pre : PContext g C A₀) (cur : PTree g C)
        (S : Finset g.NT),
        S.card ≤ m + 1 → (pre.plug cur).vars ⊆ U → S ⊆ cur.vars →
        pre.sideHeight ≤ U.card → pre.depth + rem = U.card → F m + rem + 1 < cur.height →
        PumpExcision g U S (pre.plug cur) := by
      intro rem
      induction rem with
      | zero =>
        intro A₀ C pre cur S _ hvars hS hside hdep _
        have hpre_vars : pre.vars ⊆ U := by
          intro X hX; apply hvars; rw [PContext.vars_plug]; exact Finset.mem_union_left _ hX
        obtain ⟨X, c₁, p, c₃, hcomp, hp_pos, hp_le, hp_side⟩ :=
          pre.exists_pump_of_depth_ge hpre_vars (by omega)
        have hp_h : p.height ≤ 2 * U.card + 1 := by
          have := p.height_le_depth_add_sideHeight; omega
        have ht_eq : pre.plug cur = c₁.plug (p.plug (c₃.plug cur)) := by
          rw [hcomp, PContext.plug_comp, PContext.plug_comp]
        have hpv : p.vars ⊆ U := by
          intro Z hZ; apply hvars; rw [ht_eq, PContext.vars_plug, PContext.vars_plug]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ hZ)
        have hXmem : X ∈ p.vars := by
          simpa [PContext.spineAt_zero] using p.spineAt_mem_vars 0 (Nat.zero_le _)
        have hXU : X ∈ U := hpv hXmem
        refine ⟨c₁.plug (c₃.plug cur), X, p, hXU, ?_, ?_, hp_h, hpv, ?_, ?_⟩
        · rw [ht_eq]; simp only [PContext.parikh_plug]; abel
        · have hps : 1 ≤ p.size := p.size_pos_of_depth_pos (by omega)
          rw [ht_eq]; simp only [PContext.size_plug]; omega
        · intro Z hZ; rw [ht_eq]
          rw [PContext.vars_plug] at hZ ⊢; rw [PContext.vars_plug]
          rcases Finset.mem_union.mp hZ with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
        · rw [PContext.vars_plug, PContext.vars_plug]
          exact hS.trans (Finset.subset_union_right.trans Finset.subset_union_right)
      | succ rem ihrem =>
        intro A₀ C pre cur S hSm hvars hS hside hdep hgt
        cases cur with
        | @node rhs hr ch =>
          have hch_gt : F m + rem + 1 < ch.height := by simp only [PTree.height] at hgt; omega
          obtain ⟨D, l, r, heq, fl, c, fr, hch_eq, hfeq⟩ := ch.exists_split_height (by omega)
          subst heq; simp only at hfeq
          have hcur_eq : PTree.node hr ch = (PContext.step hr fl .hole fr).plug c := by
            simp only [PContext.plug, ← hfeq]
          have hcur_vars : (PTree.node hr ch).vars ⊆ U := by
            intro X hX; apply hvars; rw [PContext.vars_plug]; exact Finset.mem_union_right _ hX
          have hc_vars : c.vars ⊆ U := by
            intro X hX; apply hcur_vars; rw [hcur_eq, PContext.vars_plug]
            exact Finset.mem_union_right _ hX
          have hfl_vars : fl.vars ⊆ U := by
            intro X hX; apply hcur_vars; rw [hcur_eq, PContext.vars_plug]
            refine Finset.mem_union_left _ ?_
            simp only [PContext.vars, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inl (Or.inl hX))
          have hfr_vars : fr.vars ⊆ U := by
            intro X hX; apply hcur_vars; rw [hcur_eq, PContext.vars_plug]
            refine Finset.mem_union_left _ ?_
            simp only [PContext.vars, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr hX)
          let otherVars : Finset g.NT := insert C (fl.vars ∪ fr.vars)
          let Sc : Finset g.NT := S \ otherVars
          have hSc_sub_c : Sc ⊆ c.vars := by
            intro X hX; rw [Finset.mem_sdiff] at hX
            have hXcur := hS hX.1
            rw [hcur_eq, PContext.vars_plug] at hXcur
            simp only [PContext.vars, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hXcur
            simp only [otherVars, Finset.mem_insert, Finset.mem_union] at hX
            rcases hXcur with (rfl | (h1 | rfl) | h2) | h3
            · exact absurd (Or.inl rfl) hX.2
            · exact absurd (Or.inr (Or.inl h1)) hX.2
            · exact c.root_mem_vars
            · exact absurd (Or.inr (Or.inr h2)) hX.2
            · exact h3
          by_cases hlt_card : Sc.card ≤ m
          · obtain ⟨c', B, p, hBU, hpar, hsz, hph, hpv, hcv, hSc_pres⟩ :=
              ihm c Sc hlt_card hc_vars hSc_sub_c (by simp only [F] at hch_gt ⊢; omega)
            let pre' : PContext g D A₀ := pre.comp (.step hr fl .hole fr)
            refine ⟨pre'.plug c', B, p, hBU, ?_, ?_, hph, hpv, ?_, ?_⟩
            · rw [hcur_eq, ← PContext.plug_comp, PContext.parikh_plug, PContext.parikh_plug, hpar]
              abel
            · rw [hcur_eq, ← PContext.plug_comp]
              simp only [pre', PContext.size_plug]; omega
            · intro X hX; rw [hcur_eq, ← PContext.plug_comp, PContext.vars_plug]
              rw [PContext.vars_plug] at hX
              rcases Finset.mem_union.mp hX with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (hcv h2)
            · intro X hX
              rw [PContext.vars_plug]
              by_cases hXo : X ∈ otherVars
              · refine Finset.mem_union_left _ ?_
                apply PContext.vars_comp_right pre (.step hr fl .hole fr)
                simp only [otherVars, Finset.mem_insert, Finset.mem_union] at hXo
                simp only [PContext.vars, Finset.mem_insert, Finset.mem_union]
                rcases hXo with rfl | h1 | h2
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (Or.inl h1))
                · exact Or.inr (Or.inr h2)
              · exact Finset.mem_union_right _ (hSc_pres (Finset.mem_sdiff.mpr ⟨hX, hXo⟩))
          · have hS_sub_c : S ⊆ c.vars := by
              have hle : Sc.card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
              have hSc_eq : Sc = S := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
              rwa [← hSc_eq]
            by_cases hfl_gt : U.card < fl.height
            · obtain ⟨fl', B, p, hBU, hpar, hsz, hph, hpv, hflv⟩ :=
                exists_forest_excision_empty fl hfl_vars hfl_gt
              let cur' : PTree g C := .node hr ((fl'.append (.consNT c .nil)).append fr)
              refine ⟨pre.plug cur', B, p, hBU, ?_, ?_, hph, hpv, ?_, ?_⟩
              · have h1 : parikh cur'.yield =
                    parikh fl'.yield + parikh c.yield + parikh fr.yield := by
                  rw [PTree.yield_node, PForest.yield_append, PForest.yield_append,
                    PForest.yield_consNT, PForest.yield]
                  simp only [List.append_nil, parikh_append]
                have h2 : parikh ((PContext.step hr fl .hole fr).plug c).yield =
                    parikh fl.yield + parikh c.yield + parikh fr.yield := by
                  rw [PContext.parikh_plug]; dsimp only [PContext.pvec]; abel
                rw [hcur_eq, PContext.parikh_plug pre, PContext.parikh_plug pre, h1, h2, hpar]; abel
              · rw [hcur_eq, PContext.size_plug, PContext.size_plug]
                have h1 : cur'.size = 1 + (fl'.size + (c.size + 0) + fr.size) := by
                  rw [PTree.size_node, PForest.size_append, PForest.size_append,
                    PForest.size_consNT, PForest.size]
                have h2 : ((PContext.step hr fl .hole fr).plug c).size =
                    1 + (fl.size + (c.size + 0) + fr.size) := by
                  rw [PContext.size_plug]; dsimp only [PContext.size]; omega
                omega
              · intro X hX; rw [hcur_eq, PContext.vars_plug]; rw [PContext.vars_plug] at hX
                rcases Finset.mem_union.mp hX with h1 | h2
                · exact Finset.mem_union_left _ h1
                · refine Finset.mem_union_right _ ?_
                  dsimp only [cur', PContext.plug, PTree.vars] at h2 ⊢
                  rw [PForest.vars_append, PForest.vars_append, PForest.vars_consNT,
                    PForest.vars] at h2 ⊢
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
                    or_false] at h2 ⊢
                  rcases h2 with rfl | (h3 | h4) | h6
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl (Or.inl (hflv h3)))
                  · exact Or.inr (Or.inl (Or.inr h4))
                  · exact Or.inr (Or.inr h6)
              · intro X hX; rw [PContext.vars_plug]; refine Finset.mem_union_right _ ?_
                dsimp only [cur', PTree.vars]
                rw [PForest.vars_append, PForest.vars_append, PForest.vars_consNT, PForest.vars]
                simp only [Finset.mem_insert, Finset.mem_union]
                exact Or.inr (Or.inl (Or.inr (Or.inl (hS_sub_c hX))))
            · by_cases hfr_gt : U.card < fr.height
              · obtain ⟨fr', B, p, hBU, hpar, hsz, hph, hpv, hfrv⟩ :=
                  exists_forest_excision_empty fr hfr_vars hfr_gt
                let cur' : PTree g C := .node hr ((fl.append (.consNT c .nil)).append fr')
                refine ⟨pre.plug cur', B, p, hBU, ?_, ?_, hph, hpv, ?_, ?_⟩
                · have h1 : parikh cur'.yield =
                      parikh fl.yield + parikh c.yield + parikh fr'.yield := by
                    rw [PTree.yield_node, PForest.yield_append, PForest.yield_append,
                      PForest.yield_consNT, PForest.yield]
                    simp only [List.append_nil, parikh_append]
                  have h2 : parikh ((PContext.step hr fl .hole fr).plug c).yield =
                      parikh fl.yield + parikh c.yield + parikh fr.yield := by
                    rw [PContext.parikh_plug]; dsimp only [PContext.pvec]; abel
                  rw [hcur_eq, PContext.parikh_plug pre, PContext.parikh_plug pre, h1, h2, hpar]
                  abel
                · rw [hcur_eq, PContext.size_plug, PContext.size_plug]
                  have h1 : cur'.size = 1 + (fl.size + (c.size + 0) + fr'.size) := by
                    rw [PTree.size_node, PForest.size_append, PForest.size_append,
                      PForest.size_consNT, PForest.size]
                  have h2 : ((PContext.step hr fl .hole fr).plug c).size =
                      1 + (fl.size + (c.size + 0) + fr.size) := by
                    rw [PContext.size_plug]; dsimp only [PContext.size]; omega
                  omega
                · intro X hX; rw [hcur_eq, PContext.vars_plug]; rw [PContext.vars_plug] at hX
                  rcases Finset.mem_union.mp hX with h1 | h2
                  · exact Finset.mem_union_left _ h1
                  · refine Finset.mem_union_right _ ?_
                    dsimp only [cur', PContext.plug, PTree.vars] at h2 ⊢
                    rw [PForest.vars_append, PForest.vars_append, PForest.vars_consNT,
                      PForest.vars] at h2 ⊢
                    simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
                      or_false] at h2 ⊢
                    rcases h2 with rfl | (h3 | h4) | h6
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl (Or.inl h3))
                    · exact Or.inr (Or.inl (Or.inr h4))
                    · exact Or.inr (Or.inr (hfrv h6))
                · intro X hX; rw [PContext.vars_plug]; refine Finset.mem_union_right _ ?_
                  dsimp only [cur', PTree.vars]
                  rw [PForest.vars_append, PForest.vars_append, PForest.vars_consNT, PForest.vars]
                  simp only [Finset.mem_insert, Finset.mem_union]
                  exact Or.inr (Or.inl (Or.inr (Or.inl (hS_sub_c hX))))
              · let pre' : PContext g D A₀ := pre.comp (.step hr fl .hole fr)
                have hpre'_eq : pre'.plug c = pre.plug (.node hr ch) := by
                  rw [PContext.plug_comp, ← hcur_eq]
                have hfl_le : fl.height ≤ U.card := not_lt.mp hfl_gt
                have hfr_le : fr.height ≤ U.card := not_lt.mp hfr_gt
                have hpre'_side : pre'.sideHeight ≤ U.card := by
                  rw [PContext.sideHeight_comp]; dsimp only [PContext.sideHeight]; omega
                have hpre'_dep : pre'.depth + rem = U.card := by
                  rw [PContext.depth_comp]; dsimp only [PContext.depth]; omega
                rw [← hpre'_eq]
                exact ihrem pre' c S hSm (hpre'_eq ▸ hvars) hS_sub_c hpre'_side hpre'_dep
                  (by omega)
    intro A t S hSm hvars hS hgt
    rw [Nat.succ_mul] at hgt
    exact hwalk U.card .hole t S hSm hvars hS (Nat.zero_le _) (by simp [PContext.depth])
      (by simp only [F]; omega)

/-! ### Finiteness of Bounded-Height Parse-Tree and Context Parikh Sets -/

private noncomputable def forestYieldsSet (g : ContextFreeGrammar T)
    (Tset : g.NT → Set (T → ℕ)) : List (Symbol T g.NT) → Set (T → ℕ)
  | [] => {0}
  | Symbol.terminal a :: s => (fun v => parikh [a] + v) '' forestYieldsSet g Tset s
  | Symbol.nonterminal A :: s => Tset A + forestYieldsSet g Tset s

private lemma finite_forestYieldsSet {g : ContextFreeGrammar T} {Tset : g.NT → Set (T → ℕ)}
    (hfin : ∀ A, (Tset A).Finite) (s : List (Symbol T g.NT)) :
    (forestYieldsSet g Tset s).Finite := by
  induction s with
  | nil => exact Set.finite_singleton 0
  | cons sym s ih =>
    cases sym with
    | terminal a => exact ih.image _
    | nonterminal A => exact (hfin A).add ih

private noncomputable def treeYieldsSet (g : ContextFreeGrammar T) : ℕ → g.NT → Set (T → ℕ)
  | 0, _ => ∅
  | H + 1, A =>
      let _ := Classical.decEq g.NT
      ⋃ r ∈ g.rules, if r.input = A then forestYieldsSet g (treeYieldsSet g H) r.output else ∅

private lemma finite_treeYieldsSet (g : ContextFreeGrammar T) (H : ℕ) :
    ∀ A, (treeYieldsSet g H A).Finite := by
  classical
  induction H with
  | zero => intro _; exact Set.finite_empty
  | succ H ih =>
    intro A
    dsimp only [treeYieldsSet]
    refine g.rules.finite_toSet.biUnion fun r _ => ?_
    by_cases h : r.input = A
    · simp only [h, ↓reduceIte]; exact finite_forestYieldsSet ih r.output
    · simp only [h, ↓reduceIte]; exact Set.finite_empty

private lemma mem_treeYieldsSet_of_height {g : ContextFreeGrammar T} :
    ∀ (H : ℕ),
      (∀ {A : g.NT} (t : PTree g A), t.height ≤ H → parikh t.yield ∈ treeYieldsSet g H A) ∧
      (∀ {s : List (Symbol T g.NT)} (f : PForest g s), f.height ≤ H →
        parikh f.yield ∈ forestYieldsSet g (treeYieldsSet g H) s) := by
  classical
  intro H
  induction H with
  | zero =>
    refine ⟨fun t ht => by have := t.height_pos; omega, fun f hf => ?_⟩
    induction f with
    | nil => simp [PForest.yield, forestYieldsSet]
    | consTerm a rest ih =>
      dsimp only [PForest.yield, forestYieldsSet]
      exact ⟨parikh rest.yield, ih hf, (parikh_cons a rest.yield).symm⟩
    | consNode _ _ _ _ _ => simp only [PForest.height] at hf; omega
  | succ H ih =>
    have htree : ∀ {A : g.NT} (t : PTree g A), t.height ≤ H + 1 →
        parikh t.yield ∈ treeYieldsSet g (H + 1) A := by
      intro A t ht
      cases t with
      | @node rhs hr ch =>
        simp only [PTree.height] at ht
        dsimp only [treeYieldsSet]
        refine Set.mem_iUnion₂.mpr ⟨⟨A, rhs⟩, hr, ?_⟩
        simp only [↓reduceIte, PTree.yield]
        exact ih.2 ch (by omega)
    refine ⟨htree, fun f hf => ?_⟩
    induction f with
    | nil => simp [PForest.yield, forestYieldsSet]
    | consTerm a rest ihf =>
      dsimp only [PForest.yield, forestYieldsSet]
      exact ⟨parikh rest.yield, ihf hf, (parikh_cons a rest.yield).symm⟩
    | @consNode A rhs s' hr ch rest _ ihf =>
      simp only [PForest.height] at hf
      simp only [PForest.yield, parikh_append, forestYieldsSet]
      exact Set.add_mem_add (htree (.node hr ch) (by simp [PTree.height]; omega)) (ihf (by omega))

private noncomputable def contextParikhsSet (g : ContextFreeGrammar T) (B : g.NT) :
    ℕ → g.NT → Set (T → ℕ)
  | 0, A => let _ := Classical.decEq g.NT; if A = B then {0} else ∅
  | H + 1, A =>
      let _ := Classical.decEq g.NT
      (if A = B then {0} else ∅) ∪
      ⋃ r ∈ g.rules, if r.input = A then
        ⋃ i : Fin r.output.length,
          match r.output[i] with
          | Symbol.terminal _ => ∅
          | Symbol.nonterminal C =>
              (forestYieldsSet g (treeYieldsSet g H) (r.output.take i.1) +
               contextParikhsSet g B H C) +
               forestYieldsSet g (treeYieldsSet g H) (r.output.drop (i.1 + 1))
      else ∅

private lemma finite_contextParikhsSet (g : ContextFreeGrammar T) (B : g.NT) (H : ℕ) :
    ∀ A, (contextParikhsSet g B H A).Finite := by
  classical
  induction H with
  | zero =>
    intro A; dsimp only [contextParikhsSet]
    by_cases h : A = B
    · simp only [h, ↓reduceIte]; exact Set.finite_singleton 0
    · simp only [h, ↓reduceIte]; exact Set.finite_empty
  | succ H ih =>
    intro A; dsimp only [contextParikhsSet]
    have h0 : (if A = B then ({0} : Set (T → ℕ)) else ∅).Finite := by
      by_cases h : A = B
      · simp only [h, ↓reduceIte]; exact Set.finite_singleton 0
      · simp only [h, ↓reduceIte]; exact Set.finite_empty
    refine h0.union (g.rules.finite_toSet.biUnion fun r _ => ?_)
    by_cases hr : r.input = A
    · simp only [hr, ↓reduceIte]
      refine Set.finite_iUnion fun i => ?_
      cases r.output[i] with
      | terminal _ => exact Set.finite_empty
      | nonterminal C =>
        exact ((finite_forestYieldsSet (finite_treeYieldsSet g H) _).add (ih C)).add
          (finite_forestYieldsSet (finite_treeYieldsSet g H) _)
    · simp only [hr, ↓reduceIte]; exact Set.finite_empty

private lemma mem_contextParikhsSet_of_height {g : ContextFreeGrammar T} {B : g.NT} :
    ∀ (H : ℕ) {A : g.NT} (ctx : PContext g B A), ctx.height ≤ H →
      ctx.pvec ∈ contextParikhsSet g B H A := by
  classical
  intro H
  induction H with
  | zero =>
    intro A ctx hh
    cases ctx with
    | hole => dsimp only [contextParikhsSet]; simp [PContext.pvec]
    | step _ _ _ _ => simp [PContext.height] at hh
  | succ H ih =>
    intro A ctx hh
    cases ctx with
    | hole => dsimp only [contextParikhsSet]; left; simp [PContext.pvec]
    | @step A C l r hr fl ctx' fr =>
      simp only [PContext.height] at hh
      dsimp only [contextParikhsSet]
      right
      let rule : ContextFreeRule T g.NT := ⟨A, l ++ [Symbol.nonterminal C] ++ r⟩
      refine Set.mem_iUnion₂.mpr ⟨rule, hr, ?_⟩
      simp only [rule, ↓reduceIte, Set.mem_iUnion]
      let idx : Fin (l ++ [Symbol.nonterminal C] ++ r).length := ⟨l.length, by simp⟩
      refine ⟨idx, ?_⟩
      have hget : (l ++ [Symbol.nonterminal C] ++ r)[idx] = Symbol.nonterminal C := by simp [idx]
      have htake : (l ++ [Symbol.nonterminal C] ++ r).take idx.1 = l := by
        simp [idx, List.append_assoc]
      have hdrop : (l ++ [Symbol.nonterminal C] ++ r).drop (idx.1 + 1) = r := by
        simp [idx, List.append_assoc]
      rw [hget, htake, hdrop]
      have hfl := (mem_treeYieldsSet_of_height H).2 fl (by omega)
      have hfr := (mem_treeYieldsSet_of_height H).2 fr (by omega)
      have hctx := ih ctx' (by omega)
      exact Set.add_mem_add (Set.add_mem_add hfl hctx) hfr

private lemma isSemilinearSet_biUnion_finset {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) {f : ι → Set M} (hf : ∀ i ∈ s, IsSemilinearSet (f i)) :
    IsSemilinearSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSemilinearSet.empty]
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Parikh's Theorem for `ContextFreeGrammar` -/

/-- Height-bounded Parikh decomposition of a `ContextFreeGrammar`: the Parikh image of
`g.language` is the union over nonterminal subsets `U ⊆ usedNT g` containing `g.initial` of
linear sets whose base vectors come from parse trees of height `≤ |U| + |U|(|U| + 1)` with exact
variable set `U` and whose periods come from self-contexts of height `≤ 2|U| + 1` inside `U`. -/
theorem parikhImage_cfg_height_decomp {α : Type} (g : ContextFreeGrammar α) :
    let _ := Classical.decEq g.NT
    parikhImage g.language =
      ⋃ U ∈ (usedNT g).powerset.filter (fun U => g.initial ∈ U),
        ⋃ c ∈ { v | ∃ t : PTree g g.initial, t.vars = U ∧
            t.height ≤ U.card + U.card * (U.card + 1) ∧ parikh t.yield = v },
          c +ᵥ (AddSubmonoid.closure
            { v | ∃ (B : g.NT) (p : PContext g B B),
                B ∈ U ∧ p.vars ⊆ U ∧ p.height ≤ 2 * U.card + 1 ∧ p.pvec = v } :
            Set (α → ℕ)) := by
  classical
  let subSets : Finset (Finset g.NT) := (usedNT g).powerset.filter fun U => g.initial ∈ U
  let baseOf : Finset g.NT → Set (α → ℕ) := fun U =>
    { v | ∃ t : PTree g g.initial, t.vars = U ∧
      t.height ≤ U.card + U.card * (U.card + 1) ∧ parikh t.yield = v }
  let perOf : Finset g.NT → Set (α → ℕ) := fun U =>
    { v | ∃ (B : g.NT) (p : PContext g B B),
      B ∈ U ∧ p.vars ⊆ U ∧ p.height ≤ 2 * U.card + 1 ∧ p.pvec = v }
  ext v
  simp only [mem_parikhImage, Set.mem_iUnion, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := mem_cfg_language_iff_ptree.mp hw
    have hstrip : ∀ (n : ℕ) (t : PTree g g.initial), t.size ≤ n →
        ∃ c ∈ baseOf t.vars, ∃ y ∈ AddSubmonoid.closure (perOf t.vars),
          c + y = parikh t.yield := by
      intro n
      induction n with
      | zero => intro t ht; have := t.size_pos; omega
      | succ n ih =>
        intro t ht
        by_cases hh : t.height ≤ t.vars.card + t.vars.card * (t.vars.card + 1)
        · exact ⟨parikh t.yield, ⟨t, rfl, hh, rfl⟩, 0, AddSubmonoid.zero_mem _, add_zero _⟩
        · obtain ⟨t', B, p, hBU, hpar, hsz, hph, hpv, htv_sub, htv_sup⟩ :=
            exists_small_excision t.vars.card t t.vars le_rfl Finset.Subset.rfl
              Finset.Subset.rfl (by omega)
          have hvars_eq : t'.vars = t.vars := Finset.Subset.antisymm htv_sub htv_sup
          obtain ⟨c, hc, y, hy, hcy⟩ := ih t' (by omega)
          rw [hvars_eq] at hc hy
          refine ⟨c, hc, y + p.pvec,
            AddSubmonoid.add_mem _ hy (AddSubmonoid.subset_closure ⟨B, p, hBU, hpv, hph, rfl⟩),
            ?_⟩
          rw [hpar, ← hcy, add_assoc]
    obtain ⟨c, hc, y, hy, hcy⟩ := hstrip t.size t le_rfl
    have hU_sub : t.vars ∈ subSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.vars_subset_usedNT, t.root_mem_vars⟩
    exact ⟨t.vars, hU_sub, c, hc, y, hy, hcy⟩
  · rintro ⟨U, _, c, ⟨t₀, ht₀_vars, _, rfl⟩, y, hy, rfl⟩
    have hpump : ∀ y ∈ AddSubmonoid.closure (perOf U),
        ∀ t₁ : PTree g g.initial, t₁.vars = U →
        ∃ t₂ : PTree g g.initial, t₂.vars = U ∧ parikh t₂.yield = parikh t₁.yield + y := by
      intro y hy
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hy
      · rintro _ ⟨B, p, hBU, hpv, _, rfl⟩ t₁ ht₁_vars
        obtain ⟨ctx, sub, ht₁_eq⟩ := t₁.exists_context_of_mem_vars (ht₁_vars.symm ▸ hBU)
        refine ⟨ctx.plug (p.plug sub), ?_, ?_⟩
        · rw [PContext.vars_plug, PContext.vars_plug]
          have h1 : ctx.vars ∪ sub.vars = U := by
            rw [← PContext.vars_plug, ← ht₁_eq, ht₁_vars]
          ext X; simp only [Finset.mem_union]
          constructor
          · rintro (h | h | h)
            · exact h1 ▸ Finset.mem_union_left _ h
            · exact hpv h
            · exact h1 ▸ Finset.mem_union_right _ h
          · intro hX
            rcases Finset.mem_union.mp (h1.symm ▸ hX) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rw [PContext.parikh_plug, PContext.parikh_plug, ht₁_eq, PContext.parikh_plug]; abel
      · intro t₁ ht₁_vars; exact ⟨t₁, ht₁_vars, by simp⟩
      · intro y₁ y₂ _ _ ih₁ ih₂ t₁ ht₁_vars
        obtain ⟨t₂, ht₂_vars, ht₂_par⟩ := ih₁ t₁ ht₁_vars
        obtain ⟨t₃, ht₃_vars, ht₃_par⟩ := ih₂ t₂ ht₂_vars
        exact ⟨t₃, ht₃_vars, by rw [ht₃_par, ht₂_par, add_assoc]⟩
    obtain ⟨t, _, ht_par⟩ := hpump y hy t₀ ht₀_vars
    exact ⟨t.yield, mem_cfg_language_iff_ptree.mpr ⟨t, rfl⟩, ht_par⟩

/-- **Parikh's theorem** for Mathlib's `ContextFreeGrammar`: every context-free language is
semilinear. -/
theorem isSemilinear_of_isContextFree {α : Type} {L : Language α}
    (hL : L.IsContextFree) : IsSemilinear L := by
  classical
  rcases hL with ⟨g, rfl⟩
  rw [isSemilinear_iff]
  let subSets : Finset (Finset g.NT) := (usedNT g).powerset.filter fun U => g.initial ∈ U
  let baseOf : Finset g.NT → Set (α → ℕ) := fun U =>
    { v | ∃ t : PTree g g.initial, t.vars = U ∧
      t.height ≤ U.card + U.card * (U.card + 1) ∧ parikh t.yield = v }
  let perOf : Finset g.NT → Set (α → ℕ) := fun U =>
    { v | ∃ (B : g.NT) (p : PContext g B B),
      B ∈ U ∧ p.vars ⊆ U ∧ p.height ≤ 2 * U.card + 1 ∧ p.pvec = v }
  have hbase_fin : ∀ U : Finset g.NT, (baseOf U).Finite := by
    intro U
    refine (finite_treeYieldsSet g (U.card + U.card * (U.card + 1)) g.initial).subset ?_
    rintro v ⟨t, _, hh, rfl⟩
    exact (mem_treeYieldsSet_of_height _).1 t hh
  have hper_fin : ∀ U : Finset g.NT, (perOf U).Finite := by
    intro U
    refine (U.finite_toSet.biUnion fun B _ =>
      finite_contextParikhsSet g B (2 * U.card + 1) B).subset ?_
    rintro v ⟨B, p, hBU, _, hh, rfl⟩
    exact Set.mem_biUnion hBU (mem_contextParikhsSet_of_height _ p hh)
  rw [parikhImage_cfg_height_decomp g]
  have hlin : ∀ U : Finset g.NT, ∀ c : α → ℕ,
      IsLinearSet (c +ᵥ (AddSubmonoid.closure (perOf U) : Set (α → ℕ))) := by
    intro U c
    refine isLinearSet_iff.mpr ⟨c, (hper_fin U).toFinset, ?_⟩
    simp
  have hU_semi : ∀ U ∈ subSets,
      IsSemilinearSet (⋃ c ∈ baseOf U,
        c +ᵥ (AddSubmonoid.closure (perOf U) : Set (α → ℕ))) := by
    intro U _
    have hfin := hbase_fin U
    have heq : (⋃ c ∈ baseOf U, c +ᵥ (AddSubmonoid.closure (perOf U) : Set (α → ℕ))) =
        ⋃ c ∈ hfin.toFinset, c +ᵥ (AddSubmonoid.closure (perOf U) : Set (α → ℕ)) := by
      ext v; simp
    rw [heq]
    exact isSemilinearSet_biUnion_finset hfin.toFinset fun c _ => (hlin U c).isSemilinearSet
  exact isSemilinearSet_biUnion_finset subSets hU_semi

/-- Every context-free language is semilinear (`CFL` is a semilinear family). -/
theorem isSemilinearFamily_cflFamily : IsSemilinearFamily cflFamily :=
  isSemilinearFamily_iff.mpr fun _ _ _ hL => isSemilinear_of_isContextFree hL

end Parikh

end Papers.arxiv_2212_01301
