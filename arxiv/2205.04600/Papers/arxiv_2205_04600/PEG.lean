module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Moss, Brynn Harrington, Emily Hoppe,
   "Parsing Expression GLL", arXiv:2205.04600, https://arxiv.org/abs/2205.04600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Infix

/-!
# Parsing Expression Grammars and Syntactic Sugar

Formalization of Section 2 (Figure 1, `expr-fig`, `main.tex:64-97`) and Section 4.2
(Figure 10, `sugar-fig`, `main.tex:332-349`) of Moss, Harrington, and Hoppe,
*Parsing Expression GLL* (`arXiv:2205.04600`).

## Main definitions

- `Papers.arxiv_2205_04600.PExpr`: parsing expressions over alphabet `Σ` and nonterminals `NT`.
- `Papers.arxiv_2205_04600.PEG`: parsing expression grammar `(rule, start)`.
- `Papers.arxiv_2205_04600.PEGEval`: big-step semantics matching all eight equations of Figure 1.
- `Papers.arxiv_2205_04600.SugarPExpr` and `Papers.arxiv_2205_04600.SugarPEG`: parsing
  expressions extended with optional (`α?`), zero-or-more (`α*`), and one-or-more (`α+`) operators.
- `Papers.arxiv_2205_04600.desugarPEG`: fresh-nonterminal desugaring of Figure 10.

## Main results

- `Papers.arxiv_2205_04600.PEGEval.deterministic`: inherent unambiguity of PEGs (`main.tex:56`).
- `Papers.arxiv_2205_04600.PEGEval.suffix_of_some`: every match returns a suffix (`main.tex:68`).
- `Papers.arxiv_2205_04600.desugarPEG_eval_iff`: exact semantic equivalence between surface
  syntactic sugar (`α?`, `α*`, `α+`) and the fresh-nonterminal desugaring of Figure 10.
- `Papers.arxiv_2205_04600.star_greedy_of_consuming`: greedy maximal repetition and termination
  of `α*` when `α` strictly consumes input (`main.tex:336`).
- `Papers.arxiv_2205_04600.star_eps_no_eval`: non-termination sharpness witness for `ε*`.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-- Parsing expressions over terminal alphabet `Σ` and nonterminal type `NT`
(Figure 1, `main.tex:68-97`). -/
inductive PExpr (T : Type u) (NT : Type v) : Type (max u v)
  /-- String literal `u`. -/
  | lit (u : List T)
  /-- Empty expression `ε`. -/
  | eps
  /-- Failure expression `∅`. -/
  | fail
  /-- Negative lookahead `!α`. -/
  | notPred (α : PExpr T NT)
  /-- Positive lookahead `&α`. -/
  | andPred (α : PExpr T NT)
  /-- Nonterminal reference `A`. -/
  | nt (A : NT)
  /-- Sequence `α β`. -/
  | seq (α β : PExpr T NT)
  /-- Ordered choice `α / β`. -/
  | ordChoice (α β : PExpr T NT)
  deriving DecidableEq, Repr

/-- A Parsing Expression Grammar (PEG) assigning each nonterminal a parsing expression and
designating a start nonterminal (`main.tex:64-97`). -/
@[ext]
structure PEG (T : Type u) (NT : Type v) : Type (max u v) where
  /-- Production map `R : NT → PExpr T NT`. -/
  rule : NT → PExpr T NT
  /-- Start nonterminal `S`. -/
  start : NT

/-- Big-step evaluation relation for parsing expressions (`main.tex:74-97`, Figure 1).
`PEGEval G e s (some v)` means `e(s) = v` (matching with remaining suffix `v`), and
`PEGEval G e s none` means `e(s) = fail`. -/
inductive PEGEval {T : Type u} {NT : Type v} (G : PEG T NT) :
    PExpr T NT → List T → Option (List T) → Prop
  /-- String literal match: `u(uv) = v`. -/
  | lit_match (u v : List T) :
      PEGEval G (.lit u) (u ++ v) (some v)
  /-- String literal failure: `u(s) = fail` when `u` is not a prefix of `s`. -/
  | lit_fail (u s : List T) (h : ¬ u <+: s) :
      PEGEval G (.lit u) s none
  /-- Empty expression: `ε(s) = s`. -/
  | eps (s : List T) :
      PEGEval G .eps s (some s)
  /-- Failure expression: `∅(s) = fail`. -/
  | fail (s : List T) :
      PEGEval G .fail s none
  /-- Negative lookahead match: `(!α)(s) = s` when `α(s) = fail`. -/
  | notPred_match {α : PExpr T NT} {s : List T}
      (h : PEGEval G α s none) :
      PEGEval G (.notPred α) s (some s)
  /-- Negative lookahead failure: `(!α)(s) = fail` when `α(s) ≠ fail`. -/
  | notPred_fail {α : PExpr T NT} {s v : List T}
      (h : PEGEval G α s (some v)) :
      PEGEval G (.notPred α) s none
  /-- Positive lookahead match: `(&α)(s) = s` when `α(s) ≠ fail`. -/
  | andPred_match {α : PExpr T NT} {s v : List T}
      (h : PEGEval G α s (some v)) :
      PEGEval G (.andPred α) s (some s)
  /-- Positive lookahead failure: `(&α)(s) = fail` when `α(s) = fail`. -/
  | andPred_fail {α : PExpr T NT} {s : List T}
      (h : PEGEval G α s none) :
      PEGEval G (.andPred α) s none
  /-- Nonterminal invocation: `A(s) = (R(A))(s)`. -/
  | nt {A : NT} {s : List T} {r : Option (List T)}
      (h : PEGEval G (G.rule A) s r) :
      PEGEval G (.nt A) s r
  /-- Sequence match/continuation: `(αβ)(s) = β(α(s))` when `α(s) ≠ fail`. -/
  | seq_match {α β : PExpr T NT} {s t : List T} {r : Option (List T)}
      (h₁ : PEGEval G α s (some t)) (h₂ : PEGEval G β t r) :
      PEGEval G (.seq α β) s r
  /-- Sequence failure: `(αβ)(s) = fail` when `α(s) = fail`. -/
  | seq_fail {α β : PExpr T NT} {s : List T}
      (h : PEGEval G α s none) :
      PEGEval G (.seq α β) s none
  /-- Ordered choice first branch succeeds: `(α/β)(s) = α(s)` when `α(s) ≠ fail`. -/
  | ordChoice_left {α β : PExpr T NT} {s v : List T}
      (h : PEGEval G α s (some v)) :
      PEGEval G (.ordChoice α β) s (some v)
  /-- Ordered choice fallback: `(α/β)(s) = β(s)` when `α(s) = fail`. -/
  | ordChoice_right {α β : PExpr T NT} {s : List T} {r : Option (List T)}
      (h₁ : PEGEval G α s none) (h₂ : PEGEval G β s r) :
      PEGEval G (.ordChoice α β) s r

section PEGSemantics

variable {T : Type u} {NT : Type v} {G : PEG T NT}

/-- PEGs are inherently unambiguous: every expression evaluates to at most one outcome on any
input string (`main.tex:56`, Figure 1). -/
theorem PEGEval.deterministic {e : PExpr T NT} {s : List T} {r₁ r₂ : Option (List T)}
    (h₁ : PEGEval G e s r₁) (h₂ : PEGEval G e s r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | lit_match u v =>
    generalize hs : u ++ v = s₀ at h₂
    cases h₂ with
    | lit_match _ v' =>
      have hv : v = v' := List.append_cancel_left hs
      rw [hv]
    | lit_fail _ _ hnot =>
      exact absurd ⟨v, hs⟩ hnot
  | lit_fail u s hnot =>
    cases h₂ with
    | lit_match _ v' =>
      exact absurd ⟨v', rfl⟩ hnot
    | lit_fail _ _ _ => rfl
  | eps s =>
    cases h₂
    rfl
  | fail s =>
    cases h₂
    rfl
  | notPred_match h ih =>
    cases h₂ with
    | notPred_match _ => rfl
    | notPred_fail h' =>
      exact absurd (ih h') (by simp)
  | notPred_fail h ih =>
    cases h₂ with
    | notPred_match h' =>
      exact absurd (ih h') (by simp)
    | notPred_fail _ => rfl
  | andPred_match h ih =>
    cases h₂ with
    | andPred_match _ => rfl
    | andPred_fail h' =>
      exact absurd (ih h') (by simp)
  | andPred_fail h ih =>
    cases h₂ with
    | andPred_match h' =>
      exact absurd (ih h') (by simp)
    | andPred_fail _ => rfl
  | nt h ih =>
    cases h₂ with
    | nt h' => exact ih h'
  | seq_match _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq_match h₁' h₂' =>
      have ht := Option.some.inj (ih₁ h₁')
      subst ht
      exact ih₂ h₂'
    | seq_fail h₁' =>
      exact absurd (ih₁ h₁') (by simp)
  | seq_fail h ih =>
    cases h₂ with
    | seq_match h₁' _ =>
      exact absurd (ih h₁') (by simp)
    | seq_fail _ => rfl
  | ordChoice_left h ih =>
    cases h₂ with
    | ordChoice_left h' => exact ih h'
    | ordChoice_right h₁' _ =>
      exact absurd (ih h₁') (by simp)
  | ordChoice_right _ _ ih₁ ih₂ =>
    cases h₂ with
    | ordChoice_left h' =>
      exact absurd (ih₁ h') (by simp)
    | ordChoice_right _ h₂' => exact ih₂ h₂'

/-- Every successful PEG evaluation returns a suffix of the input string (`main.tex:68`). -/
theorem PEGEval.suffix_of_some {e : PExpr T NT} {s v : List T}
    (h : PEGEval G e s (some v)) : v <:+ s := by
  generalize hr : some v = r at h
  induction h generalizing v with
  | lit_match u v' =>
    cases hr
    exact List.suffix_append u v'
  | lit_fail => cases hr
  | eps s =>
    cases hr
    exact List.suffix_refl s
  | fail => cases hr
  | notPred_match _ =>
    cases hr
    exact List.suffix_refl _
  | notPred_fail => cases hr
  | andPred_match _ =>
    cases hr
    exact List.suffix_refl _
  | andPred_fail => cases hr
  | nt _ ih => exact ih hr
  | seq_match _ _ ih₁ ih₂ =>
    exact (ih₂ hr).trans (ih₁ rfl)
  | seq_fail => cases hr
  | ordChoice_left _ ih => exact ih hr
  | ordChoice_right _ _ _ ih₂ => exact ih₂ hr

/-- Length monotonicity for successful PEG evaluation: the remaining suffix has length at most
the input length. -/
theorem PEGEval.length_le_of_some {e : PExpr T NT} {s v : List T}
    (h : PEGEval G e s (some v)) : v.length ≤ s.length :=
  h.suffix_of_some.length_le

/-- Index-based characterization of a successful PEG match: `v = s.drop k` for a unique
consumed prefix length `k ≤ s.length`. -/
theorem PEGEval.exists_drop_of_some {e : PExpr T NT} {s v : List T}
    (h : PEGEval G e s (some v)) :
    ∃ k : ℕ, k ≤ s.length ∧ v = s.drop k := by
  rcases h.suffix_of_some with ⟨p, rfl⟩
  refine ⟨p.length, by simp, ?_⟩
  simp

/-- Negative lookahead consumes no input on success (`main.tex:66`). -/
theorem PEGEval.notPred_some_eq {α : PExpr T NT} {s v : List T}
    (h : PEGEval G (.notPred α) s (some v)) : v = s := by
  cases h
  rfl

/-- Positive lookahead consumes no input on success (`main.tex:66`). -/
theorem PEGEval.andPred_some_eq {α : PExpr T NT} {s v : List T}
    (h : PEGEval G (.andPred α) s (some v)) : v = s := by
  cases h
  rfl

/-- Positive lookahead `&α` is semantically equivalent to double negative lookahead `!!α`. -/
theorem PEGEval.andPred_iff_notPred_notPred {α : PExpr T NT} {s : List T}
    {r : Option (List T)} :
    PEGEval G (.andPred α) s r ↔ PEGEval G (.notPred (.notPred α)) s r := by
  constructor
  · intro h
    cases h with
    | andPred_match hα => exact .notPred_match (.notPred_fail hα)
    | andPred_fail hα => exact .notPred_fail (.notPred_match hα)
  · intro h
    cases h with
    | notPred_match h1 =>
      cases h1 with
      | notPred_fail hα => exact .andPred_match hα
    | notPred_fail h1 =>
      cases h1 with
      | notPred_match hα => exact .andPred_fail hα

/-- Characterization of literal evaluation (Figure 1, `main.tex:78-79`). -/
theorem eval_lit_iff {u s : List T} {r : Option (List T)} :
    PEGEval G (.lit u) s r ↔
      (∃ v, s = u ++ v ∧ r = some v) ∨ (¬ u <+: s ∧ r = none) := by
  constructor
  · intro h
    cases h with
    | lit_match _ v => exact Or.inl ⟨v, rfl, rfl⟩
    | lit_fail _ _ hnot => exact Or.inr ⟨hnot, rfl⟩
  · rintro (⟨v, rfl, rfl⟩ | ⟨hnot, rfl⟩)
    · exact .lit_match u v
    · exact .lit_fail u s hnot

/-- Characterization of empty-expression evaluation (Figure 1, `main.tex:80`). -/
theorem eval_eps_iff {s : List T} {r : Option (List T)} :
    PEGEval G .eps s r ↔ r = some s := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .eps s

/-- Characterization of failure-expression evaluation (Figure 1, `main.tex:81`). -/
theorem eval_fail_iff {s : List T} {r : Option (List T)} :
    PEGEval G .fail s r ↔ r = none := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .fail s

/-- Characterization of negative-lookahead evaluation (Figure 1, `main.tex:82-83`). -/
theorem eval_notPred_iff {α : PExpr T NT} {s : List T} {r : Option (List T)} :
    PEGEval G (.notPred α) s r ↔
      (PEGEval G α s none ∧ r = some s) ∨
      ((∃ v, PEGEval G α s (some v)) ∧ r = none) := by
  constructor
  · intro h
    cases h with
    | notPred_match hα => exact Or.inl ⟨hα, rfl⟩
    | notPred_fail hα => exact Or.inr ⟨⟨_, hα⟩, rfl⟩
  · rintro (⟨hα, rfl⟩ | ⟨⟨v, hα⟩, rfl⟩)
    · exact .notPred_match hα
    · exact .notPred_fail hα

/-- Characterization of positive-lookahead evaluation (Figure 1, `main.tex:84-85`). -/
theorem eval_andPred_iff {α : PExpr T NT} {s : List T} {r : Option (List T)} :
    PEGEval G (.andPred α) s r ↔
      ((∃ v, PEGEval G α s (some v)) ∧ r = some s) ∨
      (PEGEval G α s none ∧ r = none) := by
  constructor
  · intro h
    cases h with
    | andPred_match hα => exact Or.inl ⟨⟨_, hα⟩, rfl⟩
    | andPred_fail hα => exact Or.inr ⟨hα, rfl⟩
  · rintro (⟨⟨v, hα⟩, rfl⟩ | ⟨hα, rfl⟩)
    · exact .andPred_match hα
    · exact .andPred_fail hα

/-- Characterization of nonterminal evaluation (Figure 1, `main.tex:89`). -/
theorem eval_nt_iff {A : NT} {s : List T} {r : Option (List T)} :
    PEGEval G (.nt A) s r ↔ PEGEval G (G.rule A) s r := by
  constructor
  · intro h; cases h with | nt h' => exact h'
  · exact .nt

/-- Characterization of sequence evaluation (Figure 1, `main.tex:90-91`). -/
theorem eval_seq_iff {α β : PExpr T NT} {s : List T} {r : Option (List T)} :
    PEGEval G (.seq α β) s r ↔
      (∃ t, PEGEval G α s (some t) ∧ PEGEval G β t r) ∨
      (PEGEval G α s none ∧ r = none) := by
  constructor
  · intro h
    cases h with
    | seq_match h₁ h₂ => exact Or.inl ⟨_, h₁, h₂⟩
    | seq_fail h₁ => exact Or.inr ⟨h₁, rfl⟩
  · rintro (⟨t, h₁, h₂⟩ | ⟨h₁, rfl⟩)
    · exact .seq_match h₁ h₂
    · exact .seq_fail h₁

/-- Characterization of ordered-choice evaluation (Figure 1, `main.tex:92-93`). -/
theorem eval_ordChoice_iff {α β : PExpr T NT} {s : List T} {r : Option (List T)} :
    PEGEval G (.ordChoice α β) s r ↔
      (∃ v, PEGEval G α s (some v) ∧ r = some v) ∨
      (PEGEval G α s none ∧ PEGEval G β s r) := by
  constructor
  · intro h
    cases h with
    | ordChoice_left h₁ => exact Or.inl ⟨_, h₁, rfl⟩
    | ordChoice_right h₁ h₂ => exact Or.inr ⟨h₁, h₂⟩
  · rintro (⟨v, h₁, rfl⟩ | ⟨h₁, h₂⟩)
    · exact .ordChoice_left h₁
    · exact .ordChoice_right h₁ h₂

/-- A PEG is *total* (terminating) if every expression evaluates to some outcome on every input
string. -/
def PEG.IsTotal (G : PEG T NT) : Prop :=
  ∀ (e : PExpr T NT) (s : List T), ∃ r, PEGEval G e s r

/-- For a total PEG, evaluation induces a canonical function `PExpr T NT → List T → Option (List T)`
satisfying all eight equations of Figure 1 (`main.tex:74-97`). -/
noncomputable def PEG.evalFn (G : PEG T NT) (hTot : G.IsTotal)
    (e : PExpr T NT) (s : List T) : Option (List T) :=
  (hTot e s).choose

/-- Specification of `PEG.evalFn`: it agrees with `PEGEval`. -/
theorem PEG.evalFn_spec (G : PEG T NT) (hTot : G.IsTotal) (e : PExpr T NT) (s : List T) :
    PEGEval G e s (G.evalFn hTot e s) :=
  (hTot e s).choose_spec

/-- Uniqueness of `PEG.evalFn`. -/
theorem PEG.evalFn_eq_of_eval (G : PEG T NT) (hTot : G.IsTotal) {e : PExpr T NT} {s : List T}
    {r : Option (List T)} (h : PEGEval G e s r) :
    G.evalFn hTot e s = r :=
  (G.evalFn_spec hTot e s).deterministic h

/-- Functional equation for `ε(s) = s` (Figure 1, `main.tex:80`). -/
theorem PEG.evalFn_eps (G : PEG T NT) (hTot : G.IsTotal) (s : List T) :
    G.evalFn hTot .eps s = some s :=
  G.evalFn_eq_of_eval hTot (.eps s)

/-- Functional equation for `∅(s) = fail` (Figure 1, `main.tex:81`). -/
theorem PEG.evalFn_fail (G : PEG T NT) (hTot : G.IsTotal) (s : List T) :
    G.evalFn hTot .fail s = none :=
  G.evalFn_eq_of_eval hTot (.fail s)

/-- Functional equation for `A(s) = (R(A))(s)` (Figure 1, `main.tex:89`). -/
theorem PEG.evalFn_nt (G : PEG T NT) (hTot : G.IsTotal) (A : NT) (s : List T) :
    G.evalFn hTot (.nt A) s = G.evalFn hTot (G.rule A) s :=
  G.evalFn_eq_of_eval hTot (.nt (G.evalFn_spec hTot (G.rule A) s))

/-- Functional equation for `(!α)(s)` (Figure 1, `main.tex:82-83`). -/
theorem PEG.evalFn_notPred (G : PEG T NT) (hTot : G.IsTotal) (α : PExpr T NT) (s : List T) :
    G.evalFn hTot (.notPred α) s =
      match G.evalFn hTot α s with
      | none => some s
      | some _ => none := by
  have hα := G.evalFn_spec hTot α s
  cases hr : G.evalFn hTot α s with
  | none =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.notPred_match hα)
  | some v =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.notPred_fail hα)

/-- Functional equation for `(&α)(s)` (Figure 1, `main.tex:84-85`). -/
theorem PEG.evalFn_andPred (G : PEG T NT) (hTot : G.IsTotal) (α : PExpr T NT) (s : List T) :
    G.evalFn hTot (.andPred α) s =
      match G.evalFn hTot α s with
      | some _ => some s
      | none => none := by
  have hα := G.evalFn_spec hTot α s
  cases hr : G.evalFn hTot α s with
  | none =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.andPred_fail hα)
  | some v =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.andPred_match hα)

/-- Functional equation for `(αβ)(s)` (Figure 1, `main.tex:90-91`). -/
theorem PEG.evalFn_seq (G : PEG T NT) (hTot : G.IsTotal) (α β : PExpr T NT) (s : List T) :
    G.evalFn hTot (.seq α β) s =
      match G.evalFn hTot α s with
      | some t => G.evalFn hTot β t
      | none => none := by
  have hα := G.evalFn_spec hTot α s
  cases hr : G.evalFn hTot α s with
  | none =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.seq_fail hα)
  | some t =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.seq_match hα (G.evalFn_spec hTot β t))

/-- Functional equation for `(α/β)(s)` (Figure 1, `main.tex:92-93`). -/
theorem PEG.evalFn_ordChoice (G : PEG T NT) (hTot : G.IsTotal) (α β : PExpr T NT) (s : List T) :
    G.evalFn hTot (.ordChoice α β) s =
      match G.evalFn hTot α s with
      | some v => some v
      | none => G.evalFn hTot β s := by
  have hα := G.evalFn_spec hTot α s
  cases hr : G.evalFn hTot α s with
  | none =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.ordChoice_right hα (G.evalFn_spec hTot β s))
  | some v =>
    rw [hr] at hα
    exact G.evalFn_eq_of_eval hTot (.ordChoice_left hα)

/-- Functional equation for `u(s)` (Figure 1, `main.tex:78-79`). -/
theorem PEG.evalFn_lit (G : PEG T NT) (hTot : G.IsTotal) (u s : List T) :
    (∀ v, s = u ++ v → G.evalFn hTot (.lit u) s = some v) ∧
    (¬ u <+: s → G.evalFn hTot (.lit u) s = none) := by
  constructor
  · rintro v rfl
    exact G.evalFn_eq_of_eval hTot (.lit_match u v)
  · intro hnot
    exact G.evalFn_eq_of_eval hTot (.lit_fail u s hnot)

/-- The language of prefixes accepted by a PEG from its start nonterminal (`main.tex:118`). -/
def PEG.prefixLanguage (G : PEG T NT) : Set (List T) :=
  { p | ∃ v, PEGEval G (.nt G.start) (p ++ v) (some v) }

/-- Membership characterization for `PEG.prefixLanguage`. -/
theorem PEG.mem_prefixLanguage_iff (G : PEG T NT) (p : List T) :
    p ∈ G.prefixLanguage ↔ ∃ v, PEGEval G (.nt G.start) (p ++ v) (some v) :=
  Iff.rfl

/-- The full-string language accepted by a PEG (requiring complete consumption of input,
`main.tex:118`). -/
def PEG.fullLanguage (G : PEG T NT) : Set (List T) :=
  { s | PEGEval G (.nt G.start) s (some []) }

/-- Membership characterization for `PEG.fullLanguage`. -/
theorem PEG.mem_fullLanguage_iff (G : PEG T NT) (s : List T) :
    s ∈ G.fullLanguage ↔ PEGEval G (.nt G.start) s (some []) :=
  Iff.rfl

end PEGSemantics

/-! ### Section 4.2: Syntactic Sugar (`sugar-fig`, `main.tex:332-349`) -/

/-- Parsing expressions extended with the optional (`α?`), zero-or-more (`α*`), and one-or-more
(`α+`) syntactic sugar operators of Section 4.2 (Figure 10, `main.tex:332-349`). -/
inductive SugarPExpr (T : Type u) (NT : Type v) : Type (max u v)
  /-- String literal `u`. -/
  | lit (u : List T)
  /-- Empty expression `ε`. -/
  | eps
  /-- Failure expression `∅`. -/
  | fail
  /-- Negative lookahead `!α`. -/
  | notPred (α : SugarPExpr T NT)
  /-- Positive lookahead `&α`. -/
  | andPred (α : SugarPExpr T NT)
  /-- Nonterminal reference `A`. -/
  | nt (A : NT)
  /-- Sequence `α β`. -/
  | seq (α β : SugarPExpr T NT)
  /-- Ordered choice `α / β`. -/
  | ordChoice (α β : SugarPExpr T NT)
  /-- Optional match `α?` (zero or one, greedy). -/
  | opt (α : SugarPExpr T NT)
  /-- Zero-or-more repetition `α*` (greedy). -/
  | star (α : SugarPExpr T NT)
  /-- One-or-more repetition `α+` (greedy). -/
  | plus (α : SugarPExpr T NT)
  deriving DecidableEq, Repr

/-- A PEG whose rule bodies may use the syntactic sugar operators `α?`, `α*`, `α+`. -/
@[ext]
structure SugarPEG (T : Type u) (NT : Type v) : Type (max u v) where
  /-- Production map assigning each nonterminal a sugar parsing expression. -/
  rule : NT → SugarPExpr T NT
  /-- Start nonterminal. -/
  start : NT

/-- Direct greedy big-step semantics for parsing expressions with syntactic sugar
(`main.tex:336`). -/
inductive SugarEval {T : Type u} {NT : Type v} (G : SugarPEG T NT) :
    SugarPExpr T NT → List T → Option (List T) → Prop
  | lit_match (u v : List T) :
      SugarEval G (.lit u) (u ++ v) (some v)
  | lit_fail (u s : List T) (h : ¬ u <+: s) :
      SugarEval G (.lit u) s none
  | eps (s : List T) :
      SugarEval G .eps s (some s)
  | fail (s : List T) :
      SugarEval G .fail s none
  | notPred_match {α : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.notPred α) s (some s)
  | notPred_fail {α : SugarPExpr T NT} {s v : List T}
      (h : SugarEval G α s (some v)) :
      SugarEval G (.notPred α) s none
  | andPred_match {α : SugarPExpr T NT} {s v : List T}
      (h : SugarEval G α s (some v)) :
      SugarEval G (.andPred α) s (some s)
  | andPred_fail {α : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.andPred α) s none
  | nt {A : NT} {s : List T} {r : Option (List T)}
      (h : SugarEval G (G.rule A) s r) :
      SugarEval G (.nt A) s r
  | seq_match {α β : SugarPExpr T NT} {s t : List T} {r : Option (List T)}
      (h₁ : SugarEval G α s (some t)) (h₂ : SugarEval G β t r) :
      SugarEval G (.seq α β) s r
  | seq_fail {α β : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.seq α β) s none
  | ordChoice_left {α β : SugarPExpr T NT} {s v : List T}
      (h : SugarEval G α s (some v)) :
      SugarEval G (.ordChoice α β) s (some v)
  | ordChoice_right {α β : SugarPExpr T NT} {s : List T} {r : Option (List T)}
      (h₁ : SugarEval G α s none) (h₂ : SugarEval G β s r) :
      SugarEval G (.ordChoice α β) s r
  /-- Optional match `α?` succeeds with `α(s)` when `α(s) ≠ fail`. -/
  | opt_match {α : SugarPExpr T NT} {s v : List T}
      (h : SugarEval G α s (some v)) :
      SugarEval G (.opt α) s (some v)
  /-- Optional match `α?` succeeds with `s` when `α(s) = fail`. -/
  | opt_empty {α : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.opt α) s (some s)
  /-- Greedy `α*` consumes one `α` then recurses on `α*`. -/
  | star_cons {α : SugarPExpr T NT} {s t : List T} {r : Option (List T)}
      (h₁ : SugarEval G α s (some t)) (h₂ : SugarEval G (.star α) t r) :
      SugarEval G (.star α) s r
  /-- Greedy `α*` stops and succeeds with `s` when `α(s) = fail`. -/
  | star_nil {α : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.star α) s (some s)
  /-- Greedy `α+` consumes one `α` then runs `α*`. -/
  | plus_match {α : SugarPExpr T NT} {s t : List T} {r : Option (List T)}
      (h₁ : SugarEval G α s (some t)) (h₂ : SugarEval G (.star α) t r) :
      SugarEval G (.plus α) s r
  /-- Greedy `α+` fails when the first `α` fails. -/
  | plus_fail {α : SugarPExpr T NT} {s : List T}
      (h : SugarEval G α s none) :
      SugarEval G (.plus α) s none

/-- Fresh nonterminal namespace created by desugaring `SugarPExpr` into a core `PEG`
(Figure 10, `main.tex:339-349`). -/
inductive DesugarNT (T : Type u) (NT : Type v) : Type (max u v)
  /-- Original nonterminal `A`. -/
  | orig (A : NT)
  /-- Fresh nonterminal `R_{α?}` for optional expression `α?`. -/
  | optNT (α : SugarPExpr T NT)
  /-- Fresh nonterminal `R_{α*}` for zero-or-more expression `α*`. -/
  | starNT (α : SugarPExpr T NT)
  /-- Fresh nonterminal `R_{α+}` for one-or-more expression `α+`. -/
  | plusNT (α : SugarPExpr T NT)
  deriving DecidableEq, Repr

/-- Desugars a `SugarPExpr` into a core `PExpr` by replacing each `α?`, `α*`, `α+` with its
corresponding fresh nonterminal (`main.tex:337-349`). -/
def desugarExpr {T : Type u} {NT : Type v} :
    SugarPExpr T NT → PExpr T (DesugarNT T NT)
  | .lit u => .lit u
  | .eps => .eps
  | .fail => .fail
  | .notPred α => .notPred (desugarExpr α)
  | .andPred α => .andPred (desugarExpr α)
  | .nt A => .nt (.orig A)
  | .seq α β => .seq (desugarExpr α) (desugarExpr β)
  | .ordChoice α β => .ordChoice (desugarExpr α) (desugarExpr β)
  | .opt α => .nt (.optNT α)
  | .star α => .nt (.starNT α)
  | .plus α => .nt (.plusNT α)

/-- Desugars a `SugarPEG` into a core `PEG` using the exact three equations of Figure 10
(`main.tex:343-345`):
- `R_{α?} = α / ε`
- `R_{α*} = α R_{α*} / ε`
- `R_{α+} = α R_{α*}` -/
def desugarPEG {T : Type u} {NT : Type v} (G : SugarPEG T NT) :
    PEG T (DesugarNT T NT) where
  rule
    | .orig A => desugarExpr (G.rule A)
    | .optNT α => .ordChoice (desugarExpr α) .eps
    | .starNT α => .ordChoice (.seq (desugarExpr α) (.nt (.starNT α))) .eps
    | .plusNT α => .seq (desugarExpr α) (.nt (.starNT α))
  start := .orig G.start

section SugarTheorems

variable {T : Type u} {NT : Type v} {G : SugarPEG T NT}

/-- A greedy `α*` evaluation never produces `none` (when `α` fails, `α*` succeeds with the
remaining input). -/
theorem SugarEval.star_ne_none {α : SugarPExpr T NT} {s : List T} {r : Option (List T)}
    (h : SugarEval G (.star α) s r) : r ≠ none := by
  generalize he : SugarPExpr.star α = e at h
  induction h with
  | star_cons _ _ _ ih₂ =>
    cases he
    exact ih₂ rfl
  | star_nil _ =>
    cases he
    simp
  | _ => cases he

/-- Forward soundness of Figure 10 desugaring: every `SugarEval` derivation is matched by the
desugared core `PEG`. -/
theorem desugarPEG_eval_of_sugar {e : SugarPExpr T NT} {s : List T} {r : Option (List T)}
    (h : SugarEval G e s r) :
    PEGEval (desugarPEG G) (desugarExpr e) s r := by
  induction h with
  | lit_match u v => exact .lit_match u v
  | lit_fail u s hnot => exact .lit_fail u s hnot
  | eps s => exact .eps s
  | fail s => exact .fail s
  | notPred_match _ ih => exact .notPred_match ih
  | notPred_fail _ ih => exact .notPred_fail ih
  | andPred_match _ ih => exact .andPred_match ih
  | andPred_fail _ ih => exact .andPred_fail ih
  | nt _ ih => exact .nt ih
  | seq_match _ _ ih₁ ih₂ => exact .seq_match ih₁ ih₂
  | seq_fail _ ih => exact .seq_fail ih
  | ordChoice_left _ ih => exact .ordChoice_left ih
  | ordChoice_right _ _ ih₁ ih₂ => exact .ordChoice_right ih₁ ih₂
  | opt_match _ ih =>
    exact .nt (.ordChoice_left ih)
  | opt_empty _ ih =>
    exact .nt (.ordChoice_right ih (.eps _))
  | @star_cons α s t r _ h₂ ih₁ ih₂ =>
    cases r with
    | some v =>
      exact .nt (.ordChoice_left (.seq_match ih₁ ih₂))
    | none =>
      exact absurd rfl h₂.star_ne_none
  | star_nil _ ih =>
    exact .nt (.ordChoice_right (.seq_fail ih) (.eps _))
  | plus_match _ _ ih₁ ih₂ =>
    exact .nt (.seq_match ih₁ ih₂)
  | plus_fail _ ih =>
    exact .nt (.seq_fail ih)

/-- Helper for backward completeness of Figure 10 desugaring, generalizing over core expressions
that arise as `desugarExpr e` or fresh nonterminal bodies. -/
private theorem sugar_eval_of_desugar_aux {ce : PExpr T (DesugarNT T NT)} {s : List T}
    {r : Option (List T)} (h : PEGEval (desugarPEG G) ce s r) :
    (∀ e, ce = desugarExpr e → SugarEval G e s r) ∧
    (∀ α, ce = .ordChoice (desugarExpr α) .eps → SugarEval G (.opt α) s r) ∧
    (∀ α, ce = .ordChoice (.seq (desugarExpr α) (.nt (.starNT α))) .eps →
      SugarEval G (.star α) s r) ∧
    (∀ α, ce = .seq (desugarExpr α) (.nt (.starNT α)) → SugarEval G (.plus α) s r) := by
  induction h with
  | lit_match u v =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .lit_match u v
  | lit_fail u s hnot =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .lit_fail u s hnot
  | eps s =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .eps s
  | fail s =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .fail s
  | notPred_match _ ih =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .notPred_match (ih.1 _ rfl)
  | notPred_fail _ ih =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .notPred_fail (ih.1 _ rfl)
  | andPred_match _ ih =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .andPred_match (ih.1 _ rfl)
  | andPred_fail _ ih =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he; cases e <;> cases he; exact .andPred_fail (ih.1 _ rfl)
  | @nt A s r hrule ih =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), fun _ he ↦ (by cases he)⟩
    intro e he
    cases e <;> cases he
    · exact .nt (ih.1 _ rfl)
    · exact ih.2.1 _ rfl
    · exact ih.2.2.1 _ rfl
    · exact ih.2.2.2 _ rfl
  | seq_match h₁ h₂ ih₁ ih₂ =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), ?_⟩
    · intro e he; cases e <;> cases he; exact .seq_match (ih₁.1 _ rfl) (ih₂.1 _ rfl)
    · intro α he; cases he; exact .plus_match (ih₁.1 α rfl) (ih₂.1 (.star α) rfl)
  | seq_fail h₁ ih₁ =>
    refine ⟨?_, fun _ he ↦ (by cases he), fun _ he ↦ (by cases he), ?_⟩
    · intro e he; cases e <;> cases he; exact .seq_fail (ih₁.1 _ rfl)
    · intro α he; cases he; exact .plus_fail (ih₁.1 α rfl)
  | ordChoice_left h₁ ih₁ =>
    refine ⟨?_, ?_, ?_, fun _ he ↦ (by cases he)⟩
    · intro e he; cases e <;> cases he; exact .ordChoice_left (ih₁.1 _ rfl)
    · intro α he; cases he; exact .opt_match (ih₁.1 α rfl)
    · intro α he
      cases he
      have hplus := ih₁.2.2.2 α rfl
      cases hplus with
      | plus_match hα hstar => exact .star_cons hα hstar
  | ordChoice_right h₁ h₂ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, fun _ he ↦ (by cases he)⟩
    · intro e he; cases e <;> cases he
      exact .ordChoice_right (ih₁.1 _ rfl) (ih₂.1 _ rfl)
    · intro α he
      cases he; cases h₂
      exact .opt_empty (ih₁.1 α rfl)
    · intro α he
      cases he; cases h₂
      have hplus := ih₁.2.2.2 α rfl
      cases hplus with
      | plus_fail hα => exact .star_nil hα
      | plus_match _ hstar => exact absurd rfl hstar.star_ne_none

/-- Exact 1:1 semantic equivalence of Figure 10's syntactic sugar desugaring
(`main.tex:332-349`): evaluating `e` directly under greedy semantics agrees with evaluating
`desugarExpr e` in `desugarPEG G`. -/
theorem desugarPEG_eval_iff {e : SugarPExpr T NT} {s : List T} {r : Option (List T)} :
    PEGEval (desugarPEG G) (desugarExpr e) s r ↔ SugarEval G e s r :=
  ⟨fun h => (sugar_eval_of_desugar_aux h).1 e rfl, desugarPEG_eval_of_sugar⟩

/-- An expression `α` is *strictly consuming* (and terminating) if on every input `s` it either
fails or returns a strictly shorter suffix. -/
def StrictlyConsuming (G : SugarPEG T NT) (α : SugarPExpr T NT) : Prop :=
  ∀ s : List T, (∃ v, SugarEval G α s (some v) ∧ v.length < s.length) ∨ SugarEval G α s none

/-- `k`-fold consecutive repetition of `α` starting at `s` and ending at `v`. -/
inductive SugarRepeat (G : SugarPEG T NT) (α : SugarPExpr T NT) :
    ℕ → List T → List T → Prop
  | zero (s : List T) : SugarRepeat G α 0 s s
  | succ {k : ℕ} {s t v : List T}
      (h₁ : SugarEval G α s (some t)) (h₂ : SugarRepeat G α k t v) :
      SugarRepeat G α (k + 1) s v

/-- Greedy maximal repetition theorem for `α*` (Section 4.2, `main.tex:336`): whenever `α` is
strictly consuming, `R_{α*}` terminates on every input `s`, decomposes `s` into `k` consecutive
`α`-matches ending at a suffix `v`, and `α` fails on `v` (maximality / greediness). -/
theorem star_greedy_of_consuming {α : SugarPExpr T NT} (hα : StrictlyConsuming G α) :
    ∀ s : List T, ∃ (k : ℕ) (v : List T),
      PEGEval (desugarPEG G) (.nt (.starNT α)) s (some v) ∧
      SugarRepeat G α k s v ∧
      SugarEval G α v none := by
  intro s
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases hα s with ⟨t, hmatch, hlt⟩ | hfail
    · have htlt : t.length < n := hn ▸ hlt
      rcases ih t.length htlt t rfl with ⟨k, v, hstar, hrep, hfailv⟩
      refine ⟨k + 1, v, ?_, .succ hmatch hrep, hfailv⟩
      exact desugarPEG_eval_iff.mpr (.star_cons hmatch (desugarPEG_eval_iff.mp hstar))
    · refine ⟨0, s, ?_, .zero s, hfail⟩
      exact desugarPEG_eval_iff.mpr (.star_nil hfail)

/-- Sharpness witness for `star_greedy_of_consuming`: for the nullable expression `α = ε`,
`R_{ε*} = ε R_{ε*} / ε` diverges on every input (no finite `PEGEval` derivation exists). -/
theorem star_eps_no_eval (G : SugarPEG T NT) (s : List T) (r : Option (List T)) :
    ¬ PEGEval (desugarPEG G) (.nt (.starNT .eps)) s r := by
  intro h
  have hs : SugarEval G (.star .eps) s r := desugarPEG_eval_iff.mp h
  clear h
  generalize he : SugarPExpr.star .eps = e at hs
  induction hs with
  | star_cons _ _ _ ih₂ =>
    cases he
    exact ih₂ rfl
  | star_nil h₁ =>
    cases he
    cases h₁
  | _ => cases he

end SugarTheorems

end Papers.arxiv_2205_04600

end
