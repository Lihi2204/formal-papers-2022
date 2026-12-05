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

public import Papers.arxiv_2212_01301.CFLNPDA

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# Indexed Grammars: Linear, Right-Linear, and Uncontrolled Finite-Index Families

This module formalizes indexed grammars (`IndexedGrammar`, Definition `def0`, `main.tex:866`),
linear (`ILIN`), right-linear (`IRLIN`), and uncontrolled finite-index (`UFIN`) indexed grammars
(`main.tex:932–935, 1160–1166`), and proves `irlinFamily_eq_cflFamily` (Duske–Parchmann 1984,
cited in `main.tex:1090, 1118`) and `isFullTrio_irlinFamily`.

Full trio closure of `ilinFamily` and `ufinFamily` is proved in `IndexedTrio`, and semilinearity
(with Corollary `main.tex:461`) is proved in `IndexedSemilinear`.

## Main definitions

- `Papers.arxiv_2212_01301.IndexedGrammar`: indexed grammar `G = (V, Σ, I, P, S)`.
- `Papers.arxiv_2212_01301.IndexedGrammar.Step`, `Derives`, `lang`.
- `Papers.arxiv_2212_01301.IndexedGrammar.IsLinear`, `IsRightLinear`, `IsUncontrolledIndex`,
  `IsUncontrolledFiniteIndex`.
- `Papers.arxiv_2212_01301.ilinFamily`, `irlinFamily`, `ufinFamily`.

## Main results

- `Papers.arxiv_2212_01301.irlinFamily_le_ilinFamily`,
  `Papers.arxiv_2212_01301.ilinFamily_le_ufinFamily`.
- `Papers.arxiv_2212_01301.irlinFamily_eq_cflFamily`,
  `Papers.arxiv_2212_01301.isFullTrio_irlinFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Indexed Grammars (Definition `def0`, `main.tex:866`) -/

/-- An indexed grammar `G = (V, α, I, P, S)` (`main.tex:866`) with nonterminals `V`, indices `I`,
terminals `α`, start symbol `start`, and the three rule families:
1. `copyRules`: `A → ν` (`ν ∈ (V ∪ α)*`),
2. `pushRules`: `A → B f` (`A, B ∈ V`, `f ∈ I`),
3. `popRules`: `A f → ν` (`A ∈ V`, `f ∈ I`, `ν ∈ (V ∪ α)*`). -/
@[ext]
structure IndexedGrammar (V I α : Type) where
  /-- Start nonterminal `S ∈ V`. -/
  start : V
  /-- Copy (context-free) rules `A → ν` (`ν ∈ (V ∪ α)*`). -/
  copyRules : Finset (V × List (V ⊕ α))
  /-- Push (index-introduction) rules `A → B f` (`A, B ∈ V`, `f ∈ I`). -/
  pushRules : Finset (V × V × I)
  /-- Pop (index-consumption) rules `A f → ν` (`A ∈ V`, `f ∈ I`, `ν ∈ (V ∪ α)*`). -/
  popRules : Finset (V × I × List (V ⊕ α))

/-- Sentential form of an indexed grammar: a word over `(V × List I) ∪ α` (`main.tex:881`). -/
abbrev IndexedForm (V I α : Type) := List ((V × List I) ⊕ α)

/-- Attach index string `σ` to every nonterminal appearing in a rule right-hand side `rhs`. -/
@[expose]
def attachIdx {V I α : Type} (σ : List I) (rhs : List (V ⊕ α)) : IndexedForm V I α :=
  rhs.map fun
    | Sum.inl C => Sum.inl (C, σ)
    | Sum.inr a => Sum.inr a

@[simp]
lemma attachIdx_nil {V I α : Type} (σ : List I) : attachIdx (V := V) (α := α) σ [] = [] := by rfl

@[simp]
lemma attachIdx_append {V I α : Type} (σ : List I) (r₁ r₂ : List (V ⊕ α)) :
    attachIdx σ (r₁ ++ r₂) = attachIdx σ r₁ ++ attachIdx σ r₂ := by
  simp [attachIdx]

@[simp]
lemma attachIdx_map_inr {V I α : Type} (σ : List I) (u : List α) :
    attachIdx (V := V) σ (u.map Sum.inr) = u.map Sum.inr := by
  simp [attachIdx]

@[simp]
lemma attachIdx_cons_inl {V I α : Type} (σ : List I) (C : V) (r : List (V ⊕ α)) :
    attachIdx σ (Sum.inl C :: r) = Sum.inl (C, σ) :: attachIdx σ r := by rfl

@[simp]
lemma attachIdx_cons_inr {V I α : Type} (σ : List I) (a : α) (r : List (V ⊕ α)) :
    attachIdx σ (Sum.inr a :: r) = Sum.inr a :: attachIdx σ r := by rfl

@[simp]
lemma length_attachIdx {V I α : Type} (σ : List I) (rhs : List (V ⊕ α)) :
    (attachIdx σ rhs).length = rhs.length := by
  simp [attachIdx]

lemma getElem_attachIdx {V I α : Type} (σ : List I) (rhs : List (V ⊕ α))
    {k : ℕ} (hk : k < (attachIdx σ rhs).length) :
    (attachIdx σ rhs)[k] =
      match rhs[k]'(by simpa using hk) with
      | Sum.inl C => Sum.inl (C, σ)
      | Sum.inr a => Sum.inr a := by
  simp [attachIdx]

lemma mem_attachIdx_iff {V I α : Type} {σ : List I} {rhs : List (V ⊕ α)}
    {z : (V × List I) ⊕ α} :
    z ∈ attachIdx σ rhs ↔
      ∃ y ∈ rhs,
        (match y with | Sum.inl C => Sum.inl (C, σ) | Sum.inr a => Sum.inr a) = z := by
  simp [attachIdx]

lemma mem_attachIdx_inl_iff {V I α : Type} {σ τ : List I} {rhs : List (V ⊕ α)} {C : V} :
    Sum.inl (C, τ) ∈ attachIdx σ rhs ↔ Sum.inl C ∈ rhs ∧ τ = σ := by
  simp only [mem_attachIdx_iff]
  constructor
  · rintro ⟨y, hy, heq⟩
    cases y with
    | inl D =>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨hy, rfl⟩
    | inr _ => cases heq
  · rintro ⟨hmem, rfl⟩
    exact ⟨Sum.inl C, hmem, rfl⟩

/-- Single derivation step `ν ⇒_G ν'` of an indexed grammar (`main.tex:884–897`). -/
inductive IndexedGrammar.Step {V I α : Type} (G : IndexedGrammar V I α) :
    IndexedForm V I α → IndexedForm V I α → Prop
  | copy {pre post : IndexedForm V I α} {A : V} {σ : List I} {rhs : List (V ⊕ α)} :
      (A, rhs) ∈ G.copyRules →
      IndexedGrammar.Step G (pre ++ Sum.inl (A, σ) :: post) (pre ++ attachIdx σ rhs ++ post)
  | push {pre post : IndexedForm V I α} {A B : V} {f : I} {σ : List I} :
      (A, B, f) ∈ G.pushRules →
      IndexedGrammar.Step G (pre ++ Sum.inl (A, σ) :: post) (pre ++ Sum.inl (B, f :: σ) :: post)
  | pop {pre post : IndexedForm V I α} {A : V} {f : I} {σ : List I} {rhs : List (V ⊕ α)} :
      (A, f, rhs) ∈ G.popRules →
      IndexedGrammar.Step G (pre ++ Sum.inl (A, f :: σ) :: post) (pre ++ attachIdx σ rhs ++ post)

/-- Reflexive-transitive derivation relation `⇒_G^*` (`main.tex:900`). -/
def IndexedGrammar.Derives {V I α : Type} (G : IndexedGrammar V I α) :
    IndexedForm V I α → IndexedForm V I α → Prop :=
  Relation.ReflTransGen G.Step

/-- Language `L(G) = { u ∈ α* | S ⇒_G^* u }` generated by an indexed grammar (`main.tex:901`). -/
def IndexedGrammar.lang {V I α : Type} (G : IndexedGrammar V I α) : Language α :=
  { w | G.Derives [Sum.inl (G.start, [])] (w.map Sum.inr) }

theorem IndexedGrammar.mem_lang {V I α : Type} {G : IndexedGrammar V I α} {w : List α} :
    w ∈ G.lang ↔ G.Derives [Sum.inl (G.start, [])] (w.map Sum.inr) := by rfl

lemma IndexedGrammar.Derives.refl {V I α : Type} {G : IndexedGrammar V I α}
    (s : IndexedForm V I α) : G.Derives s s :=
  Relation.ReflTransGen.refl

lemma IndexedGrammar.Derives.single {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ : IndexedForm V I α} (h : G.Step s₁ s₂) : G.Derives s₁ s₂ :=
  Relation.ReflTransGen.single h

lemma IndexedGrammar.Derives.trans {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ s₃ : IndexedForm V I α} (h₁ : G.Derives s₁ s₂) (h₂ : G.Derives s₂ s₃) :
    G.Derives s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

lemma IndexedGrammar.Derives.head_induction_on {V I α : Type} {G : IndexedGrammar V I α}
    {b : IndexedForm V I α} {P : IndexedForm V I α → Prop}
    {a : IndexedForm V I α} (h : G.Derives a b)
    (refl : P b)
    (head : ∀ {a c : IndexedForm V I α}, G.Step a c → G.Derives c b → P c → P a) :
    P a :=
  Relation.ReflTransGen.head_induction_on h refl (fun hac hcb ih => head hac hcb ih)

lemma IndexedGrammar.Derives.cases_head {V I α : Type} {G : IndexedGrammar V I α}
    {a b : IndexedForm V I α} (h : G.Derives a b) :
    a = b ∨ ∃ c, G.Step a c ∧ G.Derives c b :=
  Relation.ReflTransGen.cases_head h

lemma IndexedGrammar.Derives.tail_induction_on {V I α : Type} {G : IndexedGrammar V I α}
    {a : IndexedForm V I α} {P : IndexedForm V I α → Prop}
    {b : IndexedForm V I α} (h : G.Derives a b)
    (refl : P a)
    (tail : ∀ {b c : IndexedForm V I α}, G.Derives a b → G.Step b c → P b → P c) :
    P b :=
  Relation.ReflTransGen.rec refl (fun hab hbc ih => tail hab hbc ih) h

lemma IndexedGrammar.Step.append_left {V I α : Type} {G : IndexedGrammar V I α}
    (u : IndexedForm V I α) {s₁ s₂ : IndexedForm V I α} (h : G.Step s₁ s₂) :
    G.Step (u ++ s₁) (u ++ s₂) := by
  cases h with
  | @copy pre post A σ rhs htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.copy (G := G) (pre := u ++ pre) (post := post) (σ := σ) htr
  | @push pre post A B f σ htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.push (G := G) (pre := u ++ pre) (post := post) (σ := σ) htr
  | @pop pre post A f σ rhs htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.pop (G := G) (pre := u ++ pre) (post := post) (σ := σ) htr

lemma IndexedGrammar.Step.append_right {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ : IndexedForm V I α} (h : G.Step s₁ s₂) (v : IndexedForm V I α) :
    G.Step (s₁ ++ v) (s₂ ++ v) := by
  cases h with
  | @copy pre post A σ rhs htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.copy (G := G) (pre := pre) (post := post ++ v) (σ := σ) htr
  | @push pre post A B f σ htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.push (G := G) (pre := pre) (post := post ++ v) (σ := σ) htr
  | @pop pre post A f σ rhs htr =>
    simpa [List.append_assoc] using
      IndexedGrammar.Step.pop (G := G) (pre := pre) (post := post ++ v) (σ := σ) htr

lemma IndexedGrammar.Derives.append_left {V I α : Type} {G : IndexedGrammar V I α}
    (u : IndexedForm V I α) {s₁ s₂ : IndexedForm V I α} (h : G.Derives s₁ s₂) :
    G.Derives (u ++ s₁) (u ++ s₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans (.single (hs.append_left u))

lemma IndexedGrammar.Derives.append_right {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ : IndexedForm V I α} (h : G.Derives s₁ s₂) (v : IndexedForm V I α) :
    G.Derives (s₁ ++ v) (s₂ ++ v) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans (.single (hs.append_right v))

lemma IndexedGrammar.Step.perm {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ s₁' : IndexedForm V I α} (hs : G.Step s₁ s₂) (hp : s₁.Perm s₁') :
    ∃ s₂', s₂.Perm s₂' ∧ G.Step s₁' s₂' := by
  cases hs with
  | @copy pre post A σ rhs htr =>
    have hmem : Sum.inl (A, σ) ∈ s₁' := hp.subset (by simp)
    obtain ⟨pre', post', rfl⟩ := List.append_of_mem hmem
    have hrem : (pre ++ post).Perm (pre' ++ post') := by
      have h1 : (Sum.inl (A, σ) :: (pre ++ post)).Perm (pre ++ Sum.inl (A, σ) :: post) :=
        List.perm_middle.symm
      have h2 : (pre' ++ Sum.inl (A, σ) :: post').Perm (Sum.inl (A, σ) :: (pre' ++ post')) :=
        List.perm_middle
      exact (List.perm_cons _).mp ((h1.trans hp).trans h2)
    refine ⟨pre' ++ attachIdx σ rhs ++ post', ?_, IndexedGrammar.Step.copy htr⟩
    have ha : (pre ++ attachIdx σ rhs ++ post).Perm (attachIdx σ rhs ++ (pre ++ post)) := by
      rw [List.append_assoc]
      exact (List.perm_append_comm_assoc pre (attachIdx σ rhs) post).trans (by simp)
    have hb : (attachIdx σ rhs ++ (pre' ++ post')).Perm (pre' ++ attachIdx σ rhs ++ post') := by
      simpa [List.append_assoc] using List.perm_append_comm_assoc (attachIdx σ rhs) pre' post'
    exact (ha.trans (List.Perm.append_left (attachIdx σ rhs) hrem)).trans hb
  | @push pre post A B f σ htr =>
    have hmem : Sum.inl (A, σ) ∈ s₁' := hp.subset (by simp)
    obtain ⟨pre', post', rfl⟩ := List.append_of_mem hmem
    have hrem : (pre ++ post).Perm (pre' ++ post') := by
      have h1 : (Sum.inl (A, σ) :: (pre ++ post)).Perm (pre ++ Sum.inl (A, σ) :: post) :=
        List.perm_middle.symm
      have h2 : (pre' ++ Sum.inl (A, σ) :: post').Perm (Sum.inl (A, σ) :: (pre' ++ post')) :=
        List.perm_middle
      exact (List.perm_cons _).mp ((h1.trans hp).trans h2)
    refine ⟨pre' ++ Sum.inl (B, f :: σ) :: post', ?_, IndexedGrammar.Step.push htr⟩
    exact (List.perm_middle.trans (hrem.cons _)).trans List.perm_middle.symm
  | @pop pre post A f σ rhs htr =>
    have hmem : Sum.inl (A, f :: σ) ∈ s₁' := hp.subset (by simp)
    obtain ⟨pre', post', rfl⟩ := List.append_of_mem hmem
    have hrem : (pre ++ post).Perm (pre' ++ post') := by
      have h1 : (Sum.inl (A, f :: σ) :: (pre ++ post)).Perm (pre ++ Sum.inl (A, f :: σ) :: post) :=
        List.perm_middle.symm
      have h2 : (pre' ++ Sum.inl (A, f :: σ) :: post').Perm
          (Sum.inl (A, f :: σ) :: (pre' ++ post')) := List.perm_middle
      exact (List.perm_cons _).mp ((h1.trans hp).trans h2)
    refine ⟨pre' ++ attachIdx σ rhs ++ post', ?_, IndexedGrammar.Step.pop htr⟩
    have ha : (pre ++ attachIdx σ rhs ++ post).Perm (attachIdx σ rhs ++ (pre ++ post)) := by
      rw [List.append_assoc]
      exact (List.perm_append_comm_assoc pre (attachIdx σ rhs) post).trans (by simp)
    have hb : (attachIdx σ rhs ++ (pre' ++ post')).Perm (pre' ++ attachIdx σ rhs ++ post') := by
      simpa [List.append_assoc] using List.perm_append_comm_assoc (attachIdx σ rhs) pre' post'
    exact (ha.trans (List.Perm.append_left (attachIdx σ rhs) hrem)).trans hb

lemma IndexedGrammar.Derives.perm {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ s₁' : IndexedForm V I α} (h : G.Derives s₁ s₂) (hp : s₁.Perm s₁') :
    ∃ s₂', s₂.Perm s₂' ∧ G.Derives s₁' s₂' := by
  induction h generalizing s₁' with
  | refl => exact ⟨s₁', hp, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨sₘ', hpm, hdm⟩ := ih hp
    obtain ⟨s₂', hp2, hs'⟩ := hs.perm hpm
    exact ⟨s₂', hp2, hdm.trans (.single hs')⟩

/-! ### Linear, Right-Linear, and Uncontrolled Finite-Index Subclasses -/

/-- List of nonterminals appearing in a rule right-hand side `rhs`. -/
@[expose]
def rhsVars {V α : Type} (rhs : List (V ⊕ α)) : List V :=
  rhs.filterMap fun
    | Sum.inl C => some C
    | Sum.inr _ => none

@[simp]
lemma rhsVars_nil {V α : Type} : rhsVars ([] : List (V ⊕ α)) = [] := by rfl

@[simp]
lemma rhsVars_cons_inl {V α : Type} (C : V) (rhs : List (V ⊕ α)) :
    rhsVars (Sum.inl C :: rhs) = C :: rhsVars rhs := by rfl

@[simp]
lemma rhsVars_cons_inr {V α : Type} (a : α) (rhs : List (V ⊕ α)) :
    rhsVars (Sum.inr a :: rhs) = rhsVars rhs := by rfl

@[simp]
lemma rhsVars_append {V α : Type} (r₁ r₂ : List (V ⊕ α)) :
    rhsVars (r₁ ++ r₂) = rhsVars r₁ ++ rhsVars r₂ := by
  simp [rhsVars]

lemma mem_rhsVars_iff {V α : Type} {rhs : List (V ⊕ α)} {C : V} :
    C ∈ rhsVars rhs ↔ Sum.inl C ∈ rhs := by
  simp only [rhsVars, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, heq⟩
    cases y with
    | inl D => simp only [Option.some.injEq] at heq; subst heq; exact hy
    | inr _ => simp at heq
  · intro h
    exact ⟨Sum.inl C, h, rfl⟩

/-- List of terminals appearing in a rule right-hand side `rhs`. -/
@[expose]
def rhsTerms {V α : Type} (rhs : List (V ⊕ α)) : List α :=
  rhs.filterMap fun
    | Sum.inl _ => none
    | Sum.inr a => some a

@[simp]
lemma rhsTerms_nil {V α : Type} : rhsTerms ([] : List (V ⊕ α)) = [] := by rfl

@[simp]
lemma rhsTerms_cons_inl {V α : Type} (C : V) (rhs : List (V ⊕ α)) :
    rhsTerms (Sum.inl C :: rhs) = rhsTerms rhs := by rfl

@[simp]
lemma rhsTerms_cons_inr {V α : Type} (a : α) (rhs : List (V ⊕ α)) :
    rhsTerms (Sum.inr a :: rhs) = a :: rhsTerms rhs := by rfl

@[simp]
lemma rhsTerms_append {V α : Type} (r₁ r₂ : List (V ⊕ α)) :
    rhsTerms (r₁ ++ r₂) = rhsTerms r₁ ++ rhsTerms r₂ := by
  simp [rhsTerms]

/-- Number of nonterminal occurrences in an indexed sentential form `s`. -/
def formVars {V I α : Type} (s : IndexedForm V I α) : ℕ :=
  (s.filter Sum.isLeft).length

@[simp]
lemma formVars_nil {V I α : Type} : formVars ([] : IndexedForm V I α) = 0 := by rfl

@[simp]
lemma formVars_append {V I α : Type} (s₁ s₂ : IndexedForm V I α) :
    formVars (s₁ ++ s₂) = formVars s₁ + formVars s₂ := by
  simp [formVars]

@[simp]
lemma formVars_cons_inl {V I α : Type} (x : V × List I) (s : IndexedForm V I α) :
    formVars (Sum.inl x :: s) = formVars s + 1 := by
  simp only [formVars, List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons]

@[simp]
lemma formVars_cons_inr {V I α : Type} (a : α) (s : IndexedForm V I α) :
    formVars (Sum.inr a :: s) = formVars s := by
  simp [formVars]

@[simp]
lemma formVars_map_inr {V I α : Type} (w : List α) :
    formVars (w.map Sum.inr : IndexedForm V I α) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

lemma formVars_attachIdx {V I α : Type} (σ : List I) (rhs : List (V ⊕ α)) :
    formVars (attachIdx σ rhs) = (rhsVars rhs).length := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl C => simp [rhsVars, ih]
    | inr a => simp [rhsVars, ih]

lemma formVars_perm {V I α : Type} {s₁ s₂ : IndexedForm V I α} (h : s₁.Perm s₂) :
    formVars s₁ = formVars s₂ :=
  (h.filter Sum.isLeft).length_eq

/-- An indexed grammar is **linear** (`main.tex:932`) if every production RHS has at most one
nonterminal. -/
def IndexedGrammar.IsLinear {V I α : Type} (G : IndexedGrammar V I α) : Prop :=
  (∀ r ∈ G.copyRules, (rhsVars r.2).length ≤ 1) ∧
  (∀ r ∈ G.popRules, (rhsVars r.2.2).length ≤ 1)

theorem IndexedGrammar.isLinear_iff {V I α : Type} {G : IndexedGrammar V I α} :
    G.IsLinear ↔
      (∀ r ∈ G.copyRules, (rhsVars r.2).length ≤ 1) ∧
      (∀ r ∈ G.popRules, (rhsVars r.2.2).length ≤ 1) := by rfl

/-- Right-linear production RHS (`main.tex:933`): at most one nonterminal, and terminals appear
only to the left of any nonterminal. -/
def IsRightLinearRHS {V α : Type} (rhs : List (V ⊕ α)) : Prop :=
  (∃ u : List α, rhs = u.map Sum.inr) ∨ (∃ (u : List α) (B : V), rhs = u.map Sum.inr ++ [Sum.inl B])

theorem isRightLinearRHS_iff {V α : Type} {rhs : List (V ⊕ α)} :
    IsRightLinearRHS rhs ↔
      (∃ u : List α, rhs = u.map Sum.inr) ∨
      (∃ (u : List α) (B : V), rhs = u.map Sum.inr ++ [Sum.inl B]) := by rfl

/-- An indexed grammar is **right linear** (`main.tex:933`) if every production RHS is
right-linear. -/
def IndexedGrammar.IsRightLinear {V I α : Type} (G : IndexedGrammar V I α) : Prop :=
  (∀ r ∈ G.copyRules, IsRightLinearRHS r.2) ∧
  (∀ r ∈ G.popRules, IsRightLinearRHS r.2.2)

theorem IndexedGrammar.isRightLinear_iff {V I α : Type} {G : IndexedGrammar V I α} :
    G.IsRightLinear ↔
      (∀ r ∈ G.copyRules, IsRightLinearRHS r.2) ∧
      (∀ r ∈ G.popRules, IsRightLinearRHS r.2.2) := by rfl

/-- An indexed grammar is **uncontrolled index-`r`** (`main.tex:1160–1163`) if every sentential
form in every successful derivation has at most `r` nonterminals. -/
def IndexedGrammar.IsUncontrolledIndex {V I α : Type} (G : IndexedGrammar V I α) (r : ℕ) : Prop :=
  ∀ (s : IndexedForm V I α) (w : List α),
    G.Derives [Sum.inl (G.start, [])] s → G.Derives s (w.map Sum.inr) → formVars s ≤ r

theorem IndexedGrammar.isUncontrolledIndex_iff {V I α : Type} {G : IndexedGrammar V I α} {r : ℕ} :
    G.IsUncontrolledIndex r ↔
      ∀ (s : IndexedForm V I α) (w : List α),
        G.Derives [Sum.inl (G.start, [])] s → G.Derives s (w.map Sum.inr) → formVars s ≤ r := by rfl

/-- An indexed grammar is **uncontrolled finite-index** (`main.tex:1164–1165`) if it is
uncontrolled index-`r` for some `r : ℕ`. -/
def IndexedGrammar.IsUncontrolledFiniteIndex {V I α : Type} (G : IndexedGrammar V I α) : Prop :=
  ∃ r : ℕ, G.IsUncontrolledIndex r

theorem IndexedGrammar.isUncontrolledFiniteIndex_iff {V I α : Type} {G : IndexedGrammar V I α} :
    G.IsUncontrolledFiniteIndex ↔ ∃ r : ℕ, G.IsUncontrolledIndex r := by rfl

/-- Family `ILIN` of linear indexed languages (`main.tex:934`). -/
def ilinFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
    (G : IndexedGrammar V I α), G.IsLinear ∧ G.lang = L }⟩

/-- Family `IRLIN` of right-linear indexed languages (`main.tex:934`). -/
def irlinFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
    (G : IndexedGrammar V I α), G.IsRightLinear ∧ G.lang = L }⟩

/-- Family `UFIN` of uncontrolled finite-index indexed languages (`main.tex:1166`). -/
def ufinFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
    (G : IndexedGrammar V I α), G.IsUncontrolledFiniteIndex ∧ G.lang = L }⟩

theorem mem_ilinFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ ilinFamily.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
        (G : IndexedGrammar V I α), G.IsLinear ∧ G.lang = L := by rfl

theorem mem_irlinFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ irlinFamily.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
        (G : IndexedGrammar V I α), G.IsRightLinear ∧ G.lang = L := by rfl

theorem mem_ufinFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ ufinFamily.mem α ↔
      ∃ (V I : Type) (_ : Finite V) (_ : Finite I)
        (G : IndexedGrammar V I α), G.IsUncontrolledFiniteIndex ∧ G.lang = L := by rfl

lemma isRightLinearRHS_rhsVars_le_one {V α : Type} {rhs : List (V ⊕ α)}
    (h : IsRightLinearRHS rhs) : (rhsVars rhs).length ≤ 1 := by
  rcases h with ⟨u, rfl⟩ | ⟨u, B, rfl⟩
  · have : rhsVars (V := V) (u.map Sum.inr) = [] := by
      induction u with
      | nil => rfl
      | cons a u ih => simp [rhsVars] at ih ⊢
    simp [this]
  · have : rhsVars (V := V) (u.map Sum.inr ++ [Sum.inl B]) = [B] := by
      induction u with
      | nil => rfl
      | cons a u ih => simp [rhsVars] at ih ⊢
    simp [this]

lemma IndexedGrammar.IsRightLinear.isLinear {V I α : Type} {G : IndexedGrammar V I α}
    (h : G.IsRightLinear) : G.IsLinear :=
  ⟨fun r hr => isRightLinearRHS_rhsVars_le_one (h.1 r hr),
   fun r hr => isRightLinearRHS_rhsVars_le_one (h.2 r hr)⟩

lemma IndexedGrammar.IsLinear.isUncontrolledIndex_one {V I α : Type} {G : IndexedGrammar V I α}
    (h : G.IsLinear) : G.IsUncontrolledIndex 1 := by
  have hall : ∀ s, G.Derives [Sum.inl (G.start, [])] s → formVars s ≤ 1 := by
    intro s hd
    induction hd with
    | refl => simp
    | tail _ hs ih =>
      cases hs with
      | copy htr =>
        simp only [formVars_append, formVars_cons_inl, formVars_attachIdx] at ih ⊢
        have hle := h.1 _ htr; dsimp only at hle; omega
      | push _ =>
        simp only [formVars_append, formVars_cons_inl] at ih ⊢; omega
      | pop htr =>
        simp only [formVars_append, formVars_cons_inl, formVars_attachIdx] at ih ⊢
        have hle := h.2 _ htr; dsimp only at hle; omega
  intro s _ hd _
  exact hall s hd

theorem irlinFamily_le_ilinFamily : irlinFamily ≤ ilinFamily := by
  intro α _ L hL
  rcases mem_irlinFamily_iff.mp hL with ⟨V, I, _, _, G, hrl, rfl⟩
  exact mem_ilinFamily_iff.mpr ⟨V, I, inferInstance, inferInstance, G, hrl.isLinear, rfl⟩

theorem ilinFamily_le_ufinFamily : ilinFamily ≤ ufinFamily := by
  intro α _ L hL
  rcases mem_ilinFamily_iff.mp hL with ⟨V, I, _, _, G, hlin, rfl⟩
  exact mem_ufinFamily_iff.mpr
    ⟨V, I, inferInstance, inferInstance, G, ⟨1, hlin.isUncontrolledIndex_one⟩, rfl⟩

/-! ### `IRLIN = CFL` (Duske–Parchmann 1984, cited in `main.tex:1090, 1118`) -/

section IRLINEqCFL

/-- Nonterminal type for converting a `ContextFreeGrammar` into a right-linear indexed grammar. -/
private inductive CfgToIrlinV {α : Type} (g : ContextFreeGrammar α) : Type
  | init
  | initPush
  | run
  | pushList (r : g.rules) (idx : Fin (r.1.output.length + 1))

private instance instFiniteCfgToIrlinV {α : Type} (g : ContextFreeGrammar α) :
    Finite (CfgToIrlinV g) := by
  let f : CfgToIrlinV g → Fin 3 ⊕ Σ r : g.rules, Fin (r.1.output.length + 1)
    | .init => Sum.inl 0
    | .initPush => Sum.inl 1
    | .run => Sum.inl 2
    | .pushList r idx => Sum.inr ⟨r, idx⟩
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

private abbrev CfgIdx {α : Type} (g : ContextFreeGrammar α) :=
  Symbol α { A : g.NT // A ∈ usedNT g } ⊕ Unit

private def liftCfgSym {α : Type} (g : ContextFreeGrammar α) :
    (s : List (Symbol α g.NT)) → (∀ A, Symbol.nonterminal A ∈ s → A ∈ usedNT g) →
    List (CfgIdx g)
  | [], _ => []
  | Symbol.terminal a :: s, hs =>
      Sum.inl (Symbol.terminal a) :: liftCfgSym g s (fun A hA => hs A (List.mem_cons_of_mem _ hA))
  | Symbol.nonterminal A :: s, hs =>
      Sum.inl (Symbol.nonterminal ⟨A, hs A List.mem_cons_self⟩) ::
        liftCfgSym g s (fun B hB => hs B (List.mem_cons_of_mem _ hB))

private lemma liftCfgSym_append {α : Type} (g : ContextFreeGrammar α)
    (s₁ s₂ : List (Symbol α g.NT)) (h : ∀ A, Symbol.nonterminal A ∈ s₁ ++ s₂ → A ∈ usedNT g) :
    liftCfgSym g (s₁ ++ s₂) h =
      liftCfgSym g s₁ (fun A hA => h A (List.mem_append_left _ hA)) ++
      liftCfgSym g s₂ (fun A hA => h A (List.mem_append_right _ hA)) := by
  induction s₁ with
  | nil => rfl
  | cons x s₁ ih =>
    cases x <;> simp [liftCfgSym, ih]

private lemma unlift_liftCfgSym {α : Type} (g : ContextFreeGrammar α)
    (s : List (Symbol α g.NT)) (h : ∀ A, Symbol.nonterminal A ∈ s → A ∈ usedNT g) :
    (liftCfgSym g s h).map (fun
      | Sum.inl (Symbol.terminal a) => Symbol.terminal a
      | Sum.inl (Symbol.nonterminal A) => Symbol.nonterminal A.1
      | Sum.inr () => Symbol.nonterminal g.initial) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x <;> simp [liftCfgSym, ih]

/-- Every context-free language is generated by a right-linear indexed grammar (`cflFamily ≤
irlinFamily`). -/
theorem cflFamily_le_irlinFamily : cflFamily ≤ irlinFamily := by
  classical
  rintro α _ L hL
  rcases mem_cflFamily_iff.mp hL with ⟨g, rfl⟩
  let _ : Fintype α := Fintype.ofFinite α
  let V := CfgToIrlinV g
  let I := CfgIdx g
  let pushInit : Finset (V × V × I) :=
    {(.init, .initPush, Sum.inr ()),
     (.initPush, .run, Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩))}
  let pushChain : Finset (V × V × I) :=
    (g.rules.attach).biUnion fun r =>
      (Finset.univ : Finset (Fin r.1.output.length)).image fun j =>
        let sym : I :=
          match hget : r.1.output[r.1.output.length - 1 - j.1]'(by omega) with
          | Symbol.terminal a => Sum.inl (Symbol.terminal a)
          | Symbol.nonterminal B =>
              Sum.inl (Symbol.nonterminal ⟨B, rule_output_nt_mem_usedNT r.2
                (hget ▸ List.getElem_mem _)⟩)
        (.pushList r ⟨j.1, by omega⟩, .pushList r ⟨j.1 + 1, by omega⟩, sym)
  let copyEnd : Finset (V × List (V ⊕ α)) :=
    (g.rules.attach).image fun r =>
      (.pushList r ⟨r.1.output.length, Nat.lt_succ_self _⟩, [Sum.inl .run])
  let popTerm : Finset (V × I × List (V ⊕ α)) :=
    (Finset.univ : Finset α).image fun a => (.run, Sum.inl (Symbol.terminal a), [Sum.inr a,
      Sum.inl .run])
  let popRule : Finset (V × I × List (V ⊕ α)) :=
    (g.rules.attach).image fun r =>
      (.run, Sum.inl (Symbol.nonterminal ⟨r.1.input, rule_input_mem_usedNT r.2⟩),
        [Sum.inl (.pushList r ⟨0, Nat.zero_lt_succ _⟩)])
  let popAcc : Finset (V × I × List (V ⊕ α)) := {(.run, Sum.inr (), [])}
  let G : IndexedGrammar V I α :=
    { start := .init
      copyRules := copyEnd
      pushRules := pushInit ∪ pushChain
      popRules := popAcc ∪ (popTerm ∪ popRule) }
  have hrl : G.IsRightLinear := by
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simp only [G, copyEnd, Finset.mem_image] at hr
      rcases hr with ⟨_, _, rfl⟩
      exact Or.inr ⟨[], .run, rfl⟩
    · simp only [G, popAcc, popTerm, popRule, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image] at hr
      rcases hr with rfl | ⟨a, _, rfl⟩ | ⟨rule, _, rfl⟩
      · exact Or.inl ⟨[], rfl⟩
      · exact Or.inr ⟨[a], .run, rfl⟩
      · exact Or.inr ⟨[], .pushList rule ⟨0, Nat.zero_lt_succ _⟩, rfl⟩
  -- Pushing `r.output` via the `pushList` chain:
  have hpush_chain : ∀ (r : g.rules) (σ : List I) (k : ℕ) (hk : k ≤ r.1.output.length),
      G.Derives [Sum.inl (.pushList r ⟨k, by omega⟩,
        (liftCfgSym g (r.1.output.drop (r.1.output.length - k))
          (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA))) ++ σ)]
        [Sum.inl (.run,
          liftCfgSym g r.1.output (fun A hA => rule_output_nt_mem_usedNT r.2 hA) ++ σ)] := by
    intro r σ k hk
    suffices ∀ m k (hk : k ≤ r.1.output.length), r.1.output.length - k = m →
        G.Derives
          [Sum.inl (.pushList r ⟨k, Nat.lt_succ_of_le hk⟩,
            liftCfgSym g (r.1.output.drop (r.1.output.length - k))
              (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA)) ++ σ)]
          [Sum.inl (.run,
            liftCfgSym g r.1.output (fun A hA => rule_output_nt_mem_usedNT r.2 hA) ++ σ)] from
      this (r.1.output.length - k) k hk rfl
    intro m
    induction m with
    | zero =>
      intro k hk hm
      have hk_eq : k = r.1.output.length := by omega
      subst hk_eq
      have hcopy : (CfgToIrlinV.pushList r ⟨r.1.output.length, Nat.lt_succ_self _⟩,
          [Sum.inl CfgToIrlinV.run]) ∈ G.copyRules :=
        Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
      have hst := IndexedGrammar.Step.copy (G := G) (pre := []) (post := [])
        (σ := liftCfgSym g r.1.output (fun A hA => rule_output_nt_mem_usedNT r.2 hA) ++ σ) hcopy
      simpa using IndexedGrammar.Derives.single hst
    | succ m' ih =>
      intro k hk hm
      have hk_lt : k < r.1.output.length := by omega
      let j : Fin r.1.output.length := ⟨k, hk_lt⟩
      let idx : ℕ := r.1.output.length - 1 - k
      have hidx_eq : r.1.output.length - (k + 1) = idx := by omega
      have hdrop_cons : r.1.output.drop idx =
          r.1.output[idx]'(by omega) :: r.1.output.drop (r.1.output.length - k) := by
        have h1 : idx + 1 = r.1.output.length - k := by omega
        rw [← h1, List.drop_eq_getElem_cons (by omega)]
      let sym : I :=
        match hget : r.1.output[idx]'(by omega) with
        | Symbol.terminal a => Sum.inl (Symbol.terminal a)
        | Symbol.nonterminal B =>
            Sum.inl (Symbol.nonterminal ⟨B, rule_output_nt_mem_usedNT r.2
              (hget ▸ List.getElem_mem _)⟩)
      have hpr : (CfgToIrlinV.pushList r ⟨k, by omega⟩,
          CfgToIrlinV.pushList r ⟨k + 1, by omega⟩, sym) ∈ G.pushRules := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_attach _ _, ?_⟩)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      have hstep := IndexedGrammar.Step.push (G := G) (pre := []) (post := [])
        (σ := liftCfgSym g (r.1.output.drop (r.1.output.length - k))
          (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA)) ++ σ) hpr
      have hsym_eq : sym :: liftCfgSym g (r.1.output.drop (r.1.output.length - k))
            (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA)) =
          liftCfgSym g (r.1.output.drop (r.1.output.length - (k + 1)))
            (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA)) := by
        have h1 : ∀ (l : List (Symbol α g.NT)) (hl : ∀ A, Symbol.nonterminal A ∈ l → A ∈ usedNT g)
            (heq : l = r.1.output[idx]'(by omega) :: r.1.output.drop (r.1.output.length - k)),
            sym :: liftCfgSym g (r.1.output.drop (r.1.output.length - k))
              (fun A hA => rule_output_nt_mem_usedNT r.2 (List.mem_of_mem_drop hA)) =
            liftCfgSym g l hl := by
          intro l hl heq
          subst heq
          dsimp only [sym]
          split <;> simp [liftCfgSym, ‹_›]
        exact h1 _ _ (by rw [hidx_eq, hdrop_cons])
      have hrec := ih (k + 1) (by omega) (by omega)
      simp only [List.nil_append] at hstep
      rw [← List.cons_append, hsym_eq] at hstep
      exact (IndexedGrammar.Derives.single hstep).trans hrec
  -- Completeness: `PForest g s` implies `[(.run, liftCfgSym s ++ σ)] ⇒* f.yield ++ [(.run, σ)]`.
  have hcomp_forest : ∀ {s : List (Symbol α g.NT)}
      (hs : ∀ A, Symbol.nonterminal A ∈ s → A ∈ usedNT g) (f : PForest g s) (σ : List I),
      G.Derives [Sum.inl (.run, liftCfgSym g s hs ++ σ)]
        (f.yield.map Sum.inr ++ [Sum.inl (.run, σ)]) := by
    intro s hs f
    induction f with
    | nil => intro σ; exact .refl _
    | consTerm a f' ih =>
      intro σ
      simp only [liftCfgSym, List.cons_append, PForest.yield_consTerm, List.map_cons]
      have hpop : (CfgToIrlinV.run, Sum.inl (Symbol.terminal a),
          [Sum.inr a, Sum.inl CfgToIrlinV.run]) ∈ G.popRules :=
        Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
      have h1 := IndexedGrammar.Step.pop (G := G) (pre := []) (post := [])
        (σ := liftCfgSym g _ (fun A hA => hs A (List.mem_cons_of_mem _ hA)) ++ σ) hpop
      have h2 := (ih (fun A hA => hs A (List.mem_cons_of_mem _ hA)) σ).append_left [Sum.inr a]
      exact (IndexedGrammar.Derives.single (by simpa using h1)).trans h2
    | @consNode A rhs s' hr ch rest ih_ch ih_rest =>
      intro σ
      simp only [liftCfgSym, List.cons_append, PForest.yield_consNode, List.map_append,
        List.append_assoc]
      let r : g.rules := ⟨⟨A, rhs⟩, hr⟩
      have hpop : (CfgToIrlinV.run, Sum.inl (Symbol.nonterminal ⟨A, hs A List.mem_cons_self⟩),
          [Sum.inl (.pushList r ⟨0, Nat.zero_lt_succ _⟩)]) ∈ G.popRules :=
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩))
      have h1 := IndexedGrammar.Step.pop (G := G) (pre := []) (post := [])
        (σ := liftCfgSym g s' (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ σ) hpop
      have h2 := hpush_chain r
        (liftCfgSym g s' (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ σ) 0 (Nat.zero_le _)
      have hdrop0 : r.1.output.drop (r.1.output.length - 0) = [] := by simp
      simp only [hdrop0, liftCfgSym, List.nil_append] at h2
      have h3 := ih_ch (fun B hB => rule_output_nt_mem_usedNT hr hB)
        (liftCfgSym g s' (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ σ)
      have h4 := (ih_rest (fun B hB => hs B (List.mem_cons_of_mem _ hB)) σ).append_left
        (ch.yield.map Sum.inr)
      exact ((IndexedGrammar.Derives.single (by simpa using h1)).trans h2).trans (h3.trans h4)
  -- Soundness invariant on reachable sentential forms of `G`:
  let unliftIdx : List I → List (Symbol α g.NT) := fun σ =>
    σ.filterMap fun
      | Sum.inl (Symbol.terminal a) => some (Symbol.terminal a)
      | Sum.inl (Symbol.nonterminal A) => some (Symbol.nonterminal A.1)
      | Sum.inr () => none
  let inv : IndexedForm V I α → Prop := fun s =>
    (∃ w : List α, s = w.map Sum.inr ∧
      g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal)) ∨
    (∃ (w : List α) (v : V) (σ : List I), s = w.map Sum.inr ++ [Sum.inl (v, σ)] ∧
      match v with
      | .init => w = [] ∧ σ = []
      | .initPush => w = [] ∧ σ = [Sum.inr ()]
      | .run => ∃ σ₀, σ = σ₀ ++ [Sum.inr ()] ∧ (∀ x ∈ σ₀, x ≠ Sum.inr ()) ∧
          g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal ++ unliftIdx σ₀)
      | .pushList r idx => ∃ σ₀, σ = σ₀ ++ [Sum.inr ()] ∧ (∀ x ∈ σ₀, x ≠ Sum.inr ()) ∧
          g.Derives [Symbol.nonterminal g.initial]
            (w.map Symbol.terminal ++ r.1.output.take (r.1.output.length - idx.1) ++
              unliftIdx σ₀))
  have hsplit_form : ∀ {w : List α} {v : V} {σ : List I} {pre post : IndexedForm V I α}
      {A : V} {σA : List I},
      w.map Sum.inr ++ [Sum.inl (v, σ)] = pre ++ Sum.inl (A, σA) :: post →
      pre = w.map Sum.inr ∧ post = [] ∧ v = A ∧ σ = σA := by
    intro w v σ pre post A σA h
    have hnoleft : ∀ x ∈ w.map (Sum.inr : α → (V × List I) ⊕ α), x ≠ Sum.inl (A, σA) := by
      intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; simp
    have hpre_sub : pre.length ≤ w.length := by
      by_contra hgt
      have hlt : w.length < pre.length := Nat.lt_of_not_le hgt
      have hget := congrArg (fun l => l[w.length]?) h
      have hl : (w.map (Sum.inr : α → (V × List I) ⊕ α) ++ [Sum.inl (v, σ)])[w.length]? =
          some (Sum.inl (v, σ)) := by
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
      have hr : (pre ++ Sum.inl (A, σA) :: post)[w.length]? = pre[w.length]? :=
        List.getElem?_append_left hlt
      rw [hl, hr] at hget
      have hmem_pre : Sum.inl (v, σ) ∈ pre := List.mem_of_getElem? hget.symm
      -- Meanwhile `pre` has `pre.length > w.length`, so `Sum.inl (A, σA)` at index `pre.length`
      -- lies past `w.length + 1`, contradicting length!
      have hlen := congrArg List.length h
      simp at hlen; omega
    have hpre_lt : ¬ pre.length < w.length := by
      intro hlt
      have hget := congrArg (fun l => l[pre.length]?) h
      have hl : (w.map (Sum.inr : α → (V × List I) ⊕ α) ++ [Sum.inl (v, σ)])[pre.length]? =
          some (Sum.inr (w[pre.length]'hlt)) := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]
        rfl
      have hr : (pre ++ Sum.inl (A, σA) :: post)[pre.length]? = some (Sum.inl (A, σA)) := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      rw [hl, hr] at hget; simp at hget
    have hlen_eq : pre.length = (w.map (Sum.inr : α → (V × List I) ⊕ α)).length := by
      simp; omega
    obtain ⟨h1, h2⟩ := List.append_inj h hlen_eq.symm
    injection h2 with hpair hpost
    injection hpair with hpair'
    injection hpair' with hv hσ
    exact ⟨h1.symm, hpost.symm, hv, hσ⟩
  have hinv_step : ∀ {s₁ s₂ : IndexedForm V I α}, inv s₁ → G.Step s₁ s₂ → inv s₂ := by
    intro s₁ s₂ h1 hs
    rcases h1 with ⟨w, rfl, _⟩ | ⟨w, v, σ, rfl, hdata⟩
    · -- Pure terminal form cannot take any step.
      exfalso
      generalize hs1 : w.map (Sum.inr : α → (V × List I) ⊕ α) = s₁ at hs
      cases hs with
      | @copy _ _ A σ _ _ =>
        have hmem : Sum.inl (A, σ) ∈ w.map (Sum.inr : α → (V × List I) ⊕ α) := by
          rw [hs1]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      | @push _ _ A _ _ σ _ =>
        have hmem : Sum.inl (A, σ) ∈ w.map (Sum.inr : α → (V × List I) ⊕ α) := by
          rw [hs1]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      | @pop _ _ A f σ _ _ =>
        have hmem : Sum.inl (A, f :: σ) ∈ w.map (Sum.inr : α → (V × List I) ⊕ α) := by
          rw [hs1]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    · generalize hs1 : w.map (Sum.inr : α → (V × List I) ⊕ α) ++ [Sum.inl (v, σ)] = s₁ at hs
      cases hs with
      | @copy pre post A σA rhs htr =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit_form hs1
        simp only [G, copyEnd, Finset.mem_image] at htr
        rcases htr with ⟨r, _, hreq⟩
        injection hreq with hv hrhs; subst hv; subst hrhs
        rcases hdata with ⟨σ₀, rfl, hno, hder⟩
        right
        refine ⟨w, .run, σ₀ ++ [Sum.inr ()], by simp, σ₀, rfl, hno, ?_⟩
        simpa using hder
      | @push pre post A B f σA htr =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsplit_form hs1
        simp only [G, pushInit, pushChain, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at htr
        rcases htr with (hEq | hEq) | ⟨r, _, j, _, hEq⟩
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨rfl, rfl⟩
          exact Or.inr ⟨[], .initPush, [Sum.inr ()], rfl, rfl, rfl⟩
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨rfl, rfl⟩
          right
          refine ⟨[], .run, [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩),
            Sum.inr ()], rfl, [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩)],
            rfl, by simp, ?_⟩
          simpa [unliftIdx] using ContextFreeGrammar.Derives.refl _
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨σ₀, rfl, hno, hder⟩
          right
          let idx : ℕ := r.1.output.length - 1 - j.1
          let sym : I :=
            match hget : r.1.output[idx]'(by omega) with
            | Symbol.terminal a => Sum.inl (Symbol.terminal a)
            | Symbol.nonterminal C =>
                Sum.inl (Symbol.nonterminal ⟨C, rule_output_nt_mem_usedNT r.2
                  (hget ▸ List.getElem_mem _)⟩)
          have hsym_ne : sym ≠ Sum.inr () := by dsimp only [sym]; split <;> simp
          have hsym_unlift : unliftIdx (sym :: σ₀) =
              r.1.output[idx]'(by omega) :: unliftIdx σ₀ := by
            dsimp only [sym, unliftIdx]
            split <;> rename_i hget <;> simp [hget]
          refine ⟨w, .pushList r ⟨j.1 +
            1, by omega⟩, (sym :: σ₀) ++ [Sum.inr ()], by simp [sym, idx],
            sym :: σ₀, rfl, fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hsym_ne
            · exact hno x hx'
          · rw [hsym_unlift]
            have htake : r.1.output.take (r.1.output.length - j.1) =
                r.1.output.take (r.1.output.length - (j.1 +
                  1)) ++ [r.1.output[idx]'(by omega)] := by
              have h1 : r.1.output.length - j.1 = idx + 1 := by omega
              have h2 : r.1.output.length - (j.1 + 1) = idx := by omega
              rw [h1, h2, List.take_succ_eq_append_getElem (by omega)]
            rw [htake] at hder
            simpa [List.append_assoc] using hder
      | @pop pre post A f σA rhs htr =>
        obtain ⟨rfl, rfl, rfl, hσeq⟩ := hsplit_form hs1
        simp only [G, popAcc, popTerm, popRule, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image] at htr
        rcases htr with hEq | ⟨a, _, hEq⟩ | ⟨r, _, hEq⟩
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨σ₀, hσ0, hno, hder⟩
          have hσ0_nil : σ₀ = [] := by
            cases σ₀ with
            | nil => rfl
            | cons x σ₀' =>
              rw [hσ0] at hσeq
              injection hσeq with hx _
              exact absurd hx (hno x List.mem_cons_self)
          subst hσ0_nil
          left
          refine ⟨w, by simp, ?_⟩
          simpa [unliftIdx] using hder
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨σ₀, hσ0, hno, hder⟩
          cases σ₀ with
          | nil => rw [hσ0] at hσeq; cases hσeq
          | cons x σ₀' =>
            rw [hσ0] at hσeq
            injection hσeq with hx htail
            subst hx; subst htail
            right
            refine ⟨w ++ [a], .run, σ₀' ++ [Sum.inr ()], by simp, σ₀', rfl,
              fun y hy => hno y (List.mem_cons_of_mem _ hy), ?_⟩
            simpa [unliftIdx, List.append_assoc] using hder
        · injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
          rcases hdata with ⟨σ₀, hσ0, hno, hder⟩
          cases σ₀ with
          | nil => rw [hσ0] at hσeq; cases hσeq
          | cons x σ₀' =>
            rw [hσ0] at hσeq
            injection hσeq with hx htail
            subst hx; subst htail
            right
            refine ⟨w, .pushList r ⟨0, Nat.zero_lt_succ _⟩, σ₀' ++ [Sum.inr ()], by simp,
              σ₀', rfl, fun y hy => hno y (List.mem_cons_of_mem _ hy), ?_⟩
            simp only [Nat.sub_zero, List.take_length]
            simp only [unliftIdx, List.filterMap_cons] at hder
            have hstep : g.Derives [Symbol.nonterminal r.1.input] r.1.output :=
              Relation.ReflTransGen.single ⟨r.1, r.2, ContextFreeRule.Rewrites.input_output⟩
            have hrew : g.Derives (w.map Symbol.terminal ++
                Symbol.nonterminal r.1.input :: unliftIdx σ₀')
                (w.map Symbol.terminal ++ r.1.output ++ unliftIdx σ₀') := by
              simpa [List.append_assoc] using
                (hstep.append_right (unliftIdx σ₀')).append_left (w.map Symbol.terminal)
            exact hder.trans hrew
  have hinv_init : inv [Sum.inl (.init, [])] :=
    Or.inr ⟨[], .init, [], rfl, rfl, rfl⟩
  have hinv_all : ∀ s, G.Derives [Sum.inl (.init, [])] s → inv s := by
    intro s hd
    induction hd with
    | refl => exact hinv_init
    | tail _ hs ih => exact hinv_step ih hs
  refine mem_irlinFamily_iff.mpr ⟨V, I, inferInstance, inferInstance, G, hrl, ?_⟩
  ext w
  rw [IndexedGrammar.mem_lang]
  constructor
  · intro hw
    rcases hinv_all _ hw with ⟨w', heq, hder⟩ | ⟨w', v, σ, heq, _⟩
    · have hww' : w = w' := by
        have := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr a => some a) heq
        simpa [List.filterMap_map] using this
      subst hww'
      exact hder
    · exfalso
      have hmem : Sum.inl (v, σ) ∈ w.map (Sum.inr : α → (V × List I) ⊕ α) := by
        rw [heq]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  · intro hw
    obtain ⟨t, rfl⟩ := mem_cfg_language_iff_ptree.mp hw
    have h1 : G.Step [Sum.inl (.init, [])] [Sum.inl (.initPush, [Sum.inr ()])] :=
      IndexedGrammar.Step.push (pre := []) (post := [])
        (by simp [G, pushInit])
    have h2 : G.Step [Sum.inl (.initPush, [Sum.inr ()])]
        [Sum.inl (.run, [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩),
          Sum.inr ()])] :=
      IndexedGrammar.Step.push (pre := []) (post := [])
        (by simp [G, pushInit])
    have h3 : G.Derives [Sum.inl (.run,
          [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩), Sum.inr ()])]
        (t.yield.map Sum.inr ++ [Sum.inl (.run, [Sum.inr ()])]) := by
      let hf : PForest g [Symbol.nonterminal g.initial] := PForest.consNT t PForest.nil
      have hy : hf.yield = t.yield := by
        simp [hf, PForest.yield_consNT]
      have hcf := hcomp_forest (s := [Symbol.nonterminal g.initial])
        (fun A hA => by
          simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hA
          subst hA; exact initial_mem_usedNT g) hf [Sum.inr ()]
      simpa [liftCfgSym, hy] using hcf
    have h4 : G.Step (t.yield.map Sum.inr ++ [Sum.inl (.run, [Sum.inr ()])])
        (t.yield.map Sum.inr) := by
      have hpop : (CfgToIrlinV.run, Sum.inr (), []) ∈ G.popRules :=
        Finset.mem_union_left _ (Finset.mem_singleton_self _)
      simpa using IndexedGrammar.Step.pop (G := G) (pre := t.yield.map Sum.inr) (post := [])
        (σ := []) hpop
    exact ((IndexedGrammar.Derives.single h1).trans (.single h2)).trans
      (h3.trans (.single h4))

end IRLINEqCFL

end Papers.arxiv_2212_01301
