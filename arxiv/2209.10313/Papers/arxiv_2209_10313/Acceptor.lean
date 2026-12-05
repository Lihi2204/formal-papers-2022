module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation
public import Papers.arxiv_2209_10313.BorderFunc

import Mathlib.Tactic.Tauto

/-!
# Flat Acceptors and Regular Operations

This module formalizes Sections 3 (`Acceptors`, Definitions `Def_acceptor`, `Def_run`) and 4
(`Obtaining Acceptors by Regular Operations`, Definitions `Def_acc_from_borderfunc`,
`Def_operations`, `Def_union`, `Def_kleene_star`, `Def_two_more` and Theorems
`Theorem_concatenation`, `Theorem_union`, `Theorem_kleene_star`, `Theorem_two_more`) from
Hans de Nivelle and Dina Muktubayeva, *Generating Tokenizers with Flat Automata*
(`arXiv:2209.10313`, GandALF 2022).

States are indexed 0-based (`0, …, ‖A‖ - 1`, with initial state `0` and accepting state `‖A‖`,
corresponding to `1, …, ‖A‖` and accepting state `‖A‖ + 1` in the paper); relative integer
transition offsets are identical under this shift.

## Main definitions

* `AcceptorState`, `Acceptor`: flat committing finite acceptor with relative `ε`-transitions and
  border-function symbol transitions (`Def_acceptor`).
* `Acceptor.Step`, `Acceptor.StepsN`, `Acceptor.Steps`, `Acceptor.Accepts`, `Acceptor.language`:
  configuration transition relations and accepted language (`Def_run`), instantiating
  `Cslib.Automata.Acceptor` over `Mathlib.Computability.Language`.
* `Acceptor.eps`, `Acceptor.ofBorderFunc`, `Acceptor.empty`: primitive acceptors
  (`Def_acc_from_borderfunc`).
* `Acceptor.concat`, `Acceptor.addEps`, `Acceptor.union`, `Acceptor.kleeneStar`,
  `Acceptor.kleenePlus`, `Acceptor.optional`: regular operations on flat acceptors
  (`Def_operations`, `Def_union`, `Def_kleene_star`, `Def_two_more`).

## Main results

* `Acceptor.language_eps`, `Acceptor.mem_language_ofBorderFunc`, `Acceptor.language_empty`:
  languages of the primitive acceptors.
* `Acceptor.language_concat`: `L(A₁ ∘ A₂) = L(A₁) * L(A₂)` (`Theorem_concatenation`).
* `Acceptor.language_union`, `Acceptor.mem_language_union`:
  `L(A₁ | A₂) = L(A₁) + L(A₂)` (`Theorem_union`).
* `Acceptor.mem_language_kleeneStar`, `Acceptor.language_kleeneStar`:
  `L(A*) = (L(A))∗` (`Theorem_kleene_star`).
* `Acceptor.mem_language_kleenePlus`, `Acceptor.language_optional`,
  `Acceptor.mem_language_optional`: `L(A⁺)` and `L(A?) = L(A) ∪ {ε}` (`Theorem_two_more`).
-/

public section

namespace Papers.arxiv_2209_10313

universe u

/-- A single state `(Λ_i, φ_i)` of a flat acceptor (`Def_acceptor`), storing relative `ε`-offsets
`eps` and a border function `trans` mapping symbols to optional relative offsets (`none` denotes
`#`, meaning no transition). -/
@[ext]
structure AcceptorState (α : Type u) [LinearOrder α] [WellFoundedLT α] [Nonempty α] where
  /-- Relative offsets of outgoing `ε`-transitions (`Λ_i`). -/
  eps : Finset ℤ
  /-- Border function giving optional relative offsets of symbol transitions (`φ_i`). -/
  trans : BorderFunc α (Option ℤ)

/-- A flat committing acceptor `A = ((Λ_1, φ_1), …, (Λ_n, φ_n))` over alphabet `(α, <)`
(`Def_acceptor`). States are 0-indexed `0, …, n - 1` with initial state `0` and accepting state
`n`; every transition from state `i` lands in `[1, n]` (committing and in-bounds, corresponding to
`[2, n + 1]` in 1-based numbering). -/
@[ext]
structure Acceptor (α : Type u) [LinearOrder α] [WellFoundedLT α] [Nonempty α] where
  /-- The sequence of states of the acceptor. -/
  states : List (AcceptorState α)
  /-- All `ε`-transitions land in states `[1, states.length]` (never returning to initial state
  `0` or exceeding the accepting state `states.length`). -/
  eps_valid : ∀ (i : ℕ) (hi : i < states.length), ∀ j ∈ states[i].eps,
    1 ≤ (i : ℤ) + j ∧ (i : ℤ) + j ≤ states.length
  /-- All symbol transitions defined at border points land in `[1, states.length]`. -/
  trans_valid : ∀ (i : ℕ) (hi : i < states.length), ∀ σ ∈ states[i].trans.dom, ∀ j : ℤ,
    states[i].trans.toFun σ = some (some j) →
    1 ≤ (i : ℤ) + j ∧ (i : ℤ) + j ≤ states.length

namespace Acceptor

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α]

/-- The number of states `‖A‖` of an acceptor (`Def_acceptor`). -/
abbrev size (A : Acceptor α) : ℕ :=
  A.states.length

/-- An acceptor is deterministic if all `ε`-transition sets `Λ_i` are empty (`Def_acceptor`). -/
def IsDeterministic (A : Acceptor α) : Prop :=
  ∀ (i : ℕ) (hi : i < A.size), A.states[i].eps = ∅

/-- Every evaluated symbol transition `φ_i^≤(σ) = some j` lands in `[1, ‖A‖]`. -/
theorem trans_eval_valid (A : Acceptor α) {i : ℕ} (hi : i < A.size) (σ : α) {j : ℤ}
    (hj : A.states[i].trans.eval σ = some j) :
    1 ≤ (i : ℤ) + j ∧ (i : ℤ) + j ≤ A.size := by
  obtain ⟨τ, hτ, _, hfun⟩ := A.states[i].trans.exists_mem_dom_eval_eq σ
  rw [hj] at hfun
  exact A.trans_valid i hi τ hτ j hfun

/-- Single-step transition relation `⊢` between configurations `(z, w)` of an acceptor `A`, where
`z : ℕ` encodes state `z + 1` (`0` = initial state `1`, `A.size` = accepting state `‖A‖ + 1`)
(`Def_run`). -/
inductive Step (A : Acceptor α) : ℕ × List α → ℕ × List α → Prop
  | eps (i : ℕ) (hi : i < A.size) (w : List α) (j : ℤ) (hj : j ∈ A.states[i].eps)
      (k : ℕ) (hk : (k : ℤ) = (i : ℤ) + j) :
      Step A (i, w) (k, w)
  | char (i : ℕ) (hi : i < A.size) (w : List α) (σ : α) (j : ℤ)
      (hj : A.states[i].trans.eval σ = some j)
      (k : ℕ) (hk : (k : ℤ) = (i : ℤ) + j) :
      Step A (i, w) (k, w ++ [σ])

/-- `k`-step transition relation `⊢^k` on configurations (`Def_run`). -/
inductive StepsN (A : Acceptor α) : ℕ → ℕ × List α → ℕ × List α → Prop
  | refl (c : ℕ × List α) : StepsN A 0 c c
  | head {k : ℕ} {c₁ c₂ c₃ : ℕ × List α}
      (h₁ : A.Step c₁ c₂) (h₂ : A.StepsN k c₂ c₃) : StepsN A (k + 1) c₁ c₃

/-- Reflexive-transitive closure `⊢*` of `Step` (`Def_run`). -/
def Steps (A : Acceptor α) : ℕ × List α → ℕ × List α → Prop :=
  Relation.ReflTransGen A.Step

theorem Steps.refl {A : Acceptor α} {c : ℕ × List α} : A.Steps c c :=
  Relation.ReflTransGen.refl

theorem Steps.single {A : Acceptor α} {c₁ c₂ : ℕ × List α} (h : A.Step c₁ c₂) :
    A.Steps c₁ c₂ :=
  Relation.ReflTransGen.single h

theorem Steps.head {A : Acceptor α} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : A.Step c₁ c₂) (h₂ : A.Steps c₂ c₃) : A.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

theorem Steps.tail {A : Acceptor α} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : A.Steps c₁ c₂) (h₂ : A.Step c₂ c₃) : A.Steps c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

theorem Steps.trans {A : Acceptor α} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : A.Steps c₁ c₂) (h₂ : A.Steps c₂ c₃) : A.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Equivalence between `Steps` (`⊢*`) and `∃ k, StepsN k` (`⊢^k`). -/
theorem steps_iff_exists_stepsN {A : Acceptor α} {c₁ c₂ : ℕ × List α} :
    A.Steps c₁ c₂ ↔ ∃ k, A.StepsN k c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, StepsN.refl _⟩
    | head hstep _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, StepsN.head hstep hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact Steps.refl
    | head hstep _ ih => exact Steps.head hstep ih

/-- `A` accepts `w` if `(0, []) ⊢* (A.size, w)` (`Def_run`). -/
def Accepts (A : Acceptor α) (w : List α) : Prop :=
  A.Steps (0, []) (A.size, w)

/-- Semantic characterization of `Acceptor.Accepts`. -/
theorem accepts_iff {A : Acceptor α} {w : List α} :
    A.Accepts w ↔ A.Steps (0, []) (A.size, w) := by
  rfl

/-- Bridge to `Cslib.Automata.Acceptor`. -/
instance instCslibAcceptor : Cslib.Automata.Acceptor (Acceptor α) α where
  Accepts := Acceptor.Accepts

/-- The formal language `L(A)` accepted by `A`, via `Cslib.Automata.Acceptor.language` into
`Mathlib.Computability.Language` (`Def_run`). -/
def language (A : Acceptor α) : Language α :=
  Cslib.Automata.Acceptor.language A

/-- Membership in `A.language` is `A.Accepts`. -/
theorem mem_language_iff {A : Acceptor α} {w : List α} :
    w ∈ A.language ↔ A.Accepts w :=
  Cslib.Automata.Acceptor.mem_language A w

section BasicStepLemmas

/-- Any configuration taking a step has state strictly below `A.size`. -/
theorem Step.src_lt {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (h : A.Step c₁ c₂) : c₁.1 < A.size := by
  cases h with
  | eps _ hi => exact hi
  | char _ hi => exact hi

/-- Committing & bounds property: every step lands in `[1, A.size]`. -/
theorem Step.dst_bounds {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (h : A.Step c₁ c₂) : 1 ≤ c₂.1 ∧ c₂.1 ≤ A.size := by
  cases h with
  | eps i hi _ j hj _ hk =>
    have hv := A.eps_valid i hi j hj
    dsimp only [size]
    omega
  | char i hi _ σ j hj _ hk =>
    have hv := A.trans_eval_valid hi σ hj
    omega

/-- Committing property: every step lands in a state with index `≥ 1`. -/
theorem Step.dst_pos {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (h : A.Step c₁ c₂) : 1 ≤ c₂.1 :=
  h.dst_bounds.1

/-- Every step lands in a state with index `≤ A.size`. -/
theorem Step.dst_le {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (h : A.Step c₁ c₂) : c₂.1 ≤ A.size :=
  h.dst_bounds.2

/-- Once a run is in states `≥ 1`, it stays in states `≥ 1`. -/
theorem Steps.pos_of_pos {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (hz : 1 ≤ c₁.1) (h : A.Steps c₁ c₂) : 1 ≤ c₂.1 := by
  induction h with
  | refl => exact hz
  | tail _ hstep _ => exact hstep.dst_pos

/-- Runs starting at a valid state `≤ A.size` stay `≤ A.size`. -/
theorem Steps.le_size {A : Acceptor α} {c₁ c₂ : ℕ × List α}
    (hz : c₁.1 ≤ A.size) (h : A.Steps c₁ c₂) : c₂.1 ≤ A.size := by
  induction h with
  | refl => exact hz
  | tail _ hstep _ => exact hstep.dst_le

/-- No transition leaves a state `≥ A.size` (in particular, the accepting state `A.size`). -/
theorem Steps.eq_of_ge_size {A : Acceptor α} {z : ℕ} {w : List α} {c : ℕ × List α}
    (hz : A.size ≤ z) (h : A.Steps (z, w) c) : c = (z, w) := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact absurd hstep.src_lt (Nat.not_lt.2 hz)

/-- Prepending a word prefix `u` preserves single steps. -/
theorem Step.append_left {A : Acceptor α} (u : List α) {c₁ c₂ : ℕ × List α}
    (h : A.Step c₁ c₂) : A.Step (c₁.1, u ++ c₁.2) (c₂.1, u ++ c₂.2) := by
  cases h with
  | eps i hi w j hj k hk => exact Step.eps i hi (u ++ w) j hj k hk
  | char i hi w σ j hj k hk =>
    dsimp only
    rw [← List.append_assoc]
    exact Step.char i hi (u ++ w) σ j hj k hk

/-- Prepending a word prefix `u` preserves multi-step runs. -/
theorem Steps.append_left {A : Acceptor α} (u : List α) {c₁ c₂ : ℕ × List α}
    (h : A.Steps c₁ c₂) : A.Steps (c₁.1, u ++ c₁.2) (c₂.1, u ++ c₂.2) := by
  induction h with
  | refl => exact Steps.refl
  | tail _ hstep ih => exact Steps.tail ih (hstep.append_left u)

/-- Stripping a common prefix `u` from a single step. -/
theorem Step.strip_left {A : Acceptor α} (u : List α) {z z' : ℕ} {w w' : List α}
    (h : A.Step (z, u ++ w) (z', w')) :
    ∃ v : List α, w' = u ++ v ∧ A.Step (z, w) (z', v) := by
  generalize hc₁ : (z, u ++ w) = c₁ at h
  generalize hc₂ : (z', w') = c₂ at h
  cases h with
  | eps i hi w₀ j hj k hk =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
    exact ⟨w, rfl, Step.eps z hi w j hj z' hk⟩
  | char i hi w₀ σ j hj k hk =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
    exact ⟨w ++ [σ], by simp, Step.char z hi w σ j hj z' hk⟩

/-- Stripping a common prefix `u` from a multi-step run. -/
theorem Steps.strip_left {A : Acceptor α} (u : List α) {z : ℕ} {w : List α} {c : ℕ × List α}
    (h : A.Steps (z, u ++ w) c) :
    ∃ v : List α, c.2 = u ++ v ∧ A.Steps (z, w) (c.1, v) := by
  induction h with
  | refl => exact ⟨w, rfl, Steps.refl⟩
  | @tail c₂ c₃ _ hstep ih =>
    rcases c₂ with ⟨z₂, w₂⟩
    rcases c₃ with ⟨z₃, w₃⟩
    obtain ⟨v₂, hv₂, hsteps⟩ := ih
    dsimp only at hv₂
    subst hv₂
    obtain ⟨v₃, hv₃, hstep'⟩ := hstep.strip_left u
    exact ⟨v₃, hv₃, Steps.tail hsteps hstep'⟩

/-- Embedding a run of `A` into a larger acceptor `B` containing `A` at offset `off`. -/
theorem Steps.embed {A B : Acceptor α} (off : ℕ) (hoff : off + A.size ≤ B.size)
    (heps : ∀ (i : ℕ) (hi : i < A.size),
      A.states[i].eps ⊆ (B.states[off + i]'(by dsimp only [size] at hoff hi; omega)).eps)
    (htrans : ∀ (i : ℕ) (hi : i < A.size) (σ : α) (j : ℤ),
      A.states[i].trans.eval σ = some j →
      (B.states[off + i]'(by dsimp only [size] at hoff hi; omega)).trans.eval σ = some j)
    {c₁ c₂ : ℕ × List α} (h : A.Steps c₁ c₂) :
    B.Steps (off + c₁.1, c₁.2) (off + c₂.1, c₂.2) := by
  induction h with
  | refl => exact Steps.refl
  | tail _ hstep ih =>
    refine Steps.tail ih ?_
    cases hstep with
    | eps i hi w₀ j hj k hk =>
      exact Step.eps (off + i) (by omega) w₀ j (heps i hi hj) (off + k) (by omega)
    | char i hi w₀ σ j hj k hk =>
      exact Step.char (off + i) (by omega) w₀ σ j (htrans i hi σ j hj) (off + k) (by omega)

end BasicStepLemmas

section PrimitiveAcceptors

/-- The empty-word acceptor `A_ε = ()` (`Def_acc_from_borderfunc`). -/
def eps : Acceptor α where
  states := []
  eps_valid _ hi := absurd hi (Nat.not_lt_zero _)
  trans_valid _ hi := absurd hi (Nat.not_lt_zero _)

@[simp]
theorem size_eps : (eps : Acceptor α).size = 0 := by
  rfl

/-- `L(A_ε) = 1 = { [] }` (`Def_acc_from_borderfunc`). -/
theorem language_eps : (eps : Acceptor α).language = 1 := by
  ext w
  rw [mem_language_iff, Language.mem_one, Accepts, size_eps]
  constructor
  · intro h
    exact (Prod.mk.inj (Steps.eq_of_ge_size (by simp) h)).2
  · rintro rfl
    exact Steps.refl

/-- Map `f_#` sending `false ↦ #` (`none`) and `true ↦ 1` (`some 1`)
(`Def_acc_from_borderfunc`). -/
def boolToOffset : Bool → Option ℤ
  | false => none
  | true => some 1

/-- Single-symbol acceptor `A[φ] = ((∅, f_#(φ)))` constructed from a Boolean border function `φ`
(`Def_acc_from_borderfunc`). -/
noncomputable def ofBorderFunc (φ : BorderFunc α Bool) : Acceptor α where
  states := [{ eps := ∅, trans := φ.map boolToOffset }]
  eps_valid i hi j hj := by
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    simp at hj
  trans_valid i hi σ hσ j hfun := by
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    simp only [List.getElem_cons_zero] at hfun
    have hev : (φ.map boolToOffset).eval σ = some j := BorderFunc.eval_eq_of_toFun_eq_some hfun
    rw [BorderFunc.eval_map] at hev
    cases hb : φ.eval σ
    · simp only [hb, boolToOffset, reduceCtorEq] at hev
    · simp only [hb, boolToOffset, Option.some.injEq] at hev
      subst hev
      simp

@[simp]
theorem size_ofBorderFunc (φ : BorderFunc α Bool) : (ofBorderFunc φ).size = 1 := by
  rfl

/-- `A[φ]` accepts precisely the one-symbol words `[σ]` with `φ^≤(σ) = true`
(`Def_acc_from_borderfunc`). -/
theorem mem_language_ofBorderFunc (φ : BorderFunc α Bool) (w : List α) :
    w ∈ (ofBorderFunc φ).language ↔ ∃ σ : α, w = [σ] ∧ φ.eval σ = true := by
  rw [mem_language_iff, Accepts, size_ofBorderFunc]
  constructor
  · intro h
    generalize hc₁ : (0, ([] : List α)) = c₁ at h
    generalize hc₂ : (1, w) = c₂ at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
      omega
    | head hstep hrest =>
      subst hc₁; subst hc₂
      cases hstep with
      | eps i hi _ j hj =>
        simp [ofBorderFunc] at hj
      | char i hi _ σ j hj k hk =>
        simp only [ofBorderFunc, List.getElem_cons_zero, BorderFunc.eval_map] at hj
        cases hφ : φ.eval σ
        · simp only [boolToOffset, hφ, reduceCtorEq] at hj
        · simp only [boolToOffset, hφ, Option.some.injEq] at hj
          subst hj
          have hk1 : k = 1 := by omega
          subst hk1
          have hlast := (Prod.mk.inj (Steps.eq_of_ge_size (by simp) hrest)).2
          exact ⟨σ, by simpa using hlast, hφ⟩
  · rintro ⟨σ, rfl, hφ⟩
    exact Steps.single
      (Step.char 0 (by simp) [] σ 1 (by simp [ofBorderFunc, hφ, boolToOffset]) 1 (by omega))

/-- The empty-language acceptor `A_∅ = A[φ_∅]` (Section 4, below `Def_acc_from_borderfunc`). -/
noncomputable def empty : Acceptor α :=
  ofBorderFunc BorderFunc.emptyBool

@[simp]
theorem size_empty : (empty : Acceptor α).size = 1 := by
  rfl

/-- `L(A_∅) = 0 = ∅`. -/
theorem language_empty : (empty : Acceptor α).language = 0 := by
  ext w
  rw [empty, mem_language_ofBorderFunc]
  simp [Language.notMem_zero]

/-- `A_∅` has no outgoing transitions of any kind. -/
theorem not_step_empty {c₁ c₂ : ℕ × List α} :
    ¬ (empty : Acceptor α).Step c₁ c₂ := by
  intro h
  cases h with
  | eps i hi _ j hj =>
    have h0 : i = 0 := by rw [size_empty] at hi; omega
    subst h0
    simp [empty, ofBorderFunc] at hj
  | char i hi _ σ j hj =>
    have h0 : i = 0 := by rw [size_empty] at hi; omega
    subst h0
    simp [empty, ofBorderFunc, boolToOffset] at hj

end PrimitiveAcceptors

section Concatenation

/-- Concatenation `A₁ ∘ A₂` of two acceptors (`Def_operations`). -/
def concat (A₁ A₂ : Acceptor α) : Acceptor α where
  states := A₁.states ++ A₂.states
  eps_valid i hi j hj := by
    by_cases h1 : i < A₁.states.length
    · rw [List.getElem_append_left h1] at hj
      have hv := A₁.eps_valid i h1 j hj
      simp only [List.length_append]
      omega
    · rw [List.getElem_append_right (Nat.le_of_not_lt h1)] at hj
      have h2 : i - A₁.states.length < A₂.states.length := by
        simp only [List.length_append] at hi; omega
      have hv := A₂.eps_valid (i - A₁.states.length) h2 j hj
      simp only [List.length_append]
      omega
  trans_valid i hi σ hσ j hfun := by
    by_cases h1 : i < A₁.states.length
    · simp only [List.getElem_append_left h1] at hσ hfun
      have hv := A₁.trans_valid i h1 σ hσ j hfun
      simp only [List.length_append]
      omega
    · simp only [List.getElem_append_right (Nat.le_of_not_lt h1)] at hσ hfun
      have h2 : i - A₁.states.length < A₂.states.length := by
        simp only [List.length_append] at hi; omega
      have hv := A₂.trans_valid (i - A₁.states.length) h2 σ hσ j hfun
      simp only [List.length_append]
      omega

@[simp]
theorem size_concat (A₁ A₂ : Acceptor α) : (A₁.concat A₂).size = A₁.size + A₂.size := by
  simp [size, concat]

/-- Single-step characterization for `A₁ ∘ A₂`. -/
theorem step_concat_iff (A₁ A₂ : Acceptor α) (z z' : ℕ) (w w' : List α) :
    (A₁.concat A₂).Step (z, w) (z', w') ↔
      A₁.Step (z, w) (z', w') ∨
        (A₁.size ≤ z ∧ A₁.size ≤ z' ∧ A₂.Step (z - A₁.size, w) (z' - A₁.size, w')) := by
  constructor
  · intro h
    generalize hc₁ : (z, w) = c₁ at h
    generalize hc₂ : (z', w') = c₂ at h
    cases h with
    | eps i hi w₀ j hj k hk =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      by_cases h1 : z < A₁.size
      · left
        have hj' : j ∈ A₁.states[z].eps := by simpa [concat, List.getElem_append_left h1] using hj
        exact Step.eps z h1 w' j hj' z' hk
      · right
        have hge : A₁.size ≤ z := Nat.le_of_not_lt h1
        have h2 : z - A₁.size < A₂.size := by rw [size_concat] at hi; omega
        have hj' : j ∈ A₂.states[z - A₁.size].eps := by
          simpa [concat, size, List.getElem_append_right hge] using hj
        have hv := A₂.eps_valid (z - A₁.size) h2 j hj'
        refine ⟨hge, by omega, Step.eps (z - A₁.size) h2 w' j hj' (z' - A₁.size) (by omega)⟩
    | char i hi w₀ σ j hj k hk =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      by_cases h1 : z < A₁.size
      · left
        have hj' : A₁.states[z].trans.eval σ = some j := by
          simpa [concat, List.getElem_append_left h1] using hj
        exact Step.char z h1 w σ j hj' z' hk
      · right
        have hge : A₁.size ≤ z := Nat.le_of_not_lt h1
        have h2 : z - A₁.size < A₂.size := by rw [size_concat] at hi; omega
        have hj' : A₂.states[z - A₁.size].trans.eval σ = some j := by
          simpa [concat, size, List.getElem_append_right hge] using hj
        have hv := A₂.trans_eval_valid h2 σ hj'
        refine ⟨hge, by omega, Step.char (z - A₁.size) h2 w σ j hj' (z' - A₁.size) (by omega)⟩
  · rintro (h | ⟨hz, hz', h⟩)
    · cases h with
      | eps i hi w₀ j hj k hk =>
        exact Step.eps z (by rw [size_concat]; omega) w j
          (by simpa [concat, List.getElem_append_left hi] using hj) z' hk
      | char i hi w₀ σ j hj k hk =>
        exact Step.char z (by rw [size_concat]; omega) w σ j
          (by simpa [concat, List.getElem_append_left hi] using hj) z' hk
    · generalize hc₁ : (z - A₁.size, w) = c₁ at h
      generalize hc₂ : (z' - A₁.size, w') = c₂ at h
      cases h with
      | eps i hi w₀ j hj k hk =>
        obtain ⟨hzi, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨hz'k, rfl⟩ := Prod.mk.inj hc₂
        have hz_lt : z < (A₁.concat A₂).size := by rw [size_concat]; omega
        refine Step.eps z hz_lt w' j ?_ z' (by omega)
        have hidx : (A₁.concat A₂).states[z] = A₂.states[i] := by
          simp only [concat, List.getElem_append_right hz, hzi]
        rw [hidx]
        exact hj
      | char i hi w₀ σ j hj k hk =>
        obtain ⟨hzi, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨hz'k, rfl⟩ := Prod.mk.inj hc₂
        have hz_lt : z < (A₁.concat A₂).size := by rw [size_concat]; omega
        refine Step.char z hz_lt w σ j ?_ z' (by omega)
        have hidx : (A₁.concat A₂).states[z] = A₂.states[i] := by
          simp only [concat, List.getElem_append_right hz, hzi]
        rw [hidx]
        exact hj

private theorem steps_concat_right {A₁ A₂ : Acceptor α} {c₁ c₂ : ℕ × List α}
    (hz : A₁.size ≤ c₁.1) (h : (A₁.concat A₂).Steps c₁ c₂) :
    A₁.size ≤ c₂.1 ∧ A₂.Steps (c₁.1 - A₁.size, c₁.2) (c₂.1 - A₁.size, c₂.2) := by
  induction h with
  | refl => exact ⟨hz, Steps.refl⟩
  | @tail c₂ c₃ _ hstep ih =>
    rcases c₂ with ⟨z₂, w₂⟩
    rcases c₃ with ⟨z₃, w₃⟩
    obtain ⟨hz₂, hsteps₂⟩ := ih
    rw [step_concat_iff] at hstep
    rcases hstep with h1 | ⟨_, hz₃, h2⟩
    · exact absurd h1.src_lt (Nat.not_lt.2 hz₂)
    · exact ⟨hz₃, Steps.tail hsteps₂ h2⟩

private theorem steps_concat_split {A₁ A₂ : Acceptor α} {c₁ c₂ : ℕ × List α}
    (hz : c₁.1 ≤ A₁.size) (hz' : A₁.size ≤ c₂.1)
    (h : (A₁.concat A₂).Steps c₁ c₂) :
    ∃ w₁ : List α,
      A₁.Steps c₁ (A₁.size, w₁) ∧ (A₁.concat A₂).Steps (A₁.size, w₁) c₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hval : c₂.1 = A₁.size := le_antisymm hz hz'
    exact ⟨c₂.2, by rw [← hval]; exact Steps.refl, by rw [← hval]; exact Steps.refl⟩
  | @head c₁ c_mid hstep hrest ih =>
    rcases c₁ with ⟨z₁, w₁⟩
    rcases c_mid with ⟨zm, wm⟩
    by_cases hlt : z₁ < A₁.size
    · rw [step_concat_iff] at hstep
      rcases hstep with hA₁ | ⟨hge, _, _⟩
      · obtain ⟨u, h1, h2⟩ := ih hA₁.dst_le
        exact ⟨u, Steps.head hA₁ h1, h2⟩
      · omega
    · have hval : z₁ = A₁.size := by omega
      subst hval
      exact ⟨w₁, Steps.refl, Steps.head hstep hrest⟩

/-- Correctness of acceptor concatenation (`Theorem_concatenation`):
`L(A₁ ∘ A₂) = L(A₁) * L(A₂)`. -/
theorem language_concat (A₁ A₂ : Acceptor α) :
    (A₁.concat A₂).language = A₁.language * A₂.language := by
  ext w
  rw [mem_language_iff, Language.mem_mul]
  constructor
  · intro h
    obtain ⟨w₁, hA₁, hrest⟩ :=
      steps_concat_split (A₁ := A₁) (A₂ := A₂) (Nat.zero_le _) (by simp [size_concat]) h
    obtain ⟨_, hA₂_shifted⟩ := steps_concat_right (A₁ := A₁) (A₂ := A₂) le_rfl hrest
    simp only [Nat.sub_self, size_concat, Nat.add_sub_cancel_left] at hA₂_shifted
    have hA₂_pre : A₂.Steps (0, w₁ ++ []) (A₂.size, w) := by simpa using hA₂_shifted
    obtain ⟨w₂, hw, hA₂⟩ := hA₂_pre.strip_left w₁
    exact ⟨w₁, mem_language_iff.2 hA₁, w₂, mem_language_iff.2 hA₂, hw.symm⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [mem_language_iff] at hw₁ hw₂
    have h1 := Steps.embed (B := A₁.concat A₂) 0 (by simp [size_concat])
      (fun i hi ↦ by simp [concat, List.getElem_append_left hi])
      (fun i hi σ j hj ↦ by simpa [concat, List.getElem_append_left hi] using hj)
      hw₁
    have h2 := Steps.embed (B := A₁.concat A₂) A₁.size (by simp [size_concat])
      (fun i hi ↦ by simp [concat, List.getElem_append_right (Nat.le_add_right _ _)])
      (fun i hi σ j hj ↦ by
        simpa [concat, List.getElem_append_right (Nat.le_add_right _ _)] using hj)
      (hw₂.append_left w₁)
    simp only [Nat.zero_add, Nat.add_zero, List.append_nil] at h1 h2
    exact Steps.trans h1 (by simpa only [size_concat] using h2)

/-- Set-builder form of `Theorem_concatenation`. -/
theorem mem_language_concat (A₁ A₂ : Acceptor α) (w : List α) :
    w ∈ (A₁.concat A₂).language ↔
      ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ w₁ ∈ A₁.language ∧ w₂ ∈ A₂.language := by
  rw [language_concat, Language.mem_mul]
  constructor
  · rintro ⟨w₁, h₁, w₂, h₂, rfl⟩
    exact ⟨w₁, w₂, rfl, h₁, h₂⟩
  · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
    exact ⟨w₁, h₁, w₂, h₂, rfl⟩

end Concatenation

section AddEpsAndUnion

/-- Add an `ε`-transition from state `i` to state `j` (0-based; relative offset `j - i`) to an
acceptor `A`, written `A { i →^ε j }` (`Def_union`). -/
def addEps (A : Acceptor α) (i j : ℕ) (hi : i < A.size) (hj1 : 1 ≤ j) (hj2 : j ≤ A.size) :
    Acceptor α where
  states := A.states.set i
    { A.states[i] with eps := insert ((j : ℤ) - (i : ℤ)) A.states[i].eps }
  eps_valid k hk d hd := by
    have hk' : k < A.states.length := by simpa using hk
    by_cases hki : k = i
    · subst hki
      have hd' : d ∈ insert ((j : ℤ) - (k : ℤ)) A.states[k].eps := by
        simpa [List.getElem_set_self hk] using hd
      simp only [Finset.mem_insert] at hd'
      rcases hd' with rfl | hd''
      · simp only [List.length_set]
        dsimp only [size] at hj2
        omega
      · have hv := A.eps_valid k hk' d hd''
        simp only [List.length_set]; exact hv
    · have hd' : d ∈ A.states[k].eps := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hd
      have hv := A.eps_valid k hk' d hd'
      simp only [List.length_set]; exact hv
  trans_valid k hk σ hσ d hfun := by
    have hk' : k < A.states.length := by simpa using hk
    by_cases hki : k = i
    · subst hki
      have hσ' : σ ∈ A.states[k].trans.dom := by simpa [List.getElem_set_self hk] using hσ
      have hfun' : A.states[k].trans.toFun σ = some (some d) := by
        simpa [List.getElem_set_self hk] using hfun
      have hv := A.trans_valid k hk' σ hσ' d hfun'
      simp only [List.length_set]; exact hv
    · have hσ' : σ ∈ A.states[k].trans.dom := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hσ
      have hfun' : A.states[k].trans.toFun σ = some (some d) := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hfun
      have hv := A.trans_valid k hk' σ hσ' d hfun'
      simp only [List.length_set]; exact hv

@[simp]
theorem size_addEps (A : Acceptor α) (i j : ℕ) (hi : i < A.size) (hj1 : 1 ≤ j)
    (hj2 : j ≤ A.size) : (A.addEps i j hi hj1 hj2).size = A.size := by
  simp [size, addEps]

/-- Stepping in `A.addEps i j` is either a step in `A` or the newly added `ε`-transition
`(i, w) ⊢ (j, w)`. -/
theorem step_addEps_iff (A : Acceptor α) (i j : ℕ) (hi : i < A.size) (hj1 : 1 ≤ j)
    (hj2 : j ≤ A.size) (z z' : ℕ) (w w' : List α) :
    (A.addEps i j hi hj1 hj2).Step (z, w) (z', w') ↔
    A.Step (z, w) (z', w') ∨ (z = i ∧ z' = j ∧ w' = w) := by
  constructor
  · intro h
    generalize hc₁ : (z, w) = c₁ at h
    generalize hc₂ : (z', w') = c₂ at h
    cases h with
    | eps k hk w₀ d hd m hm =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      have hk' : z < A.size := by simpa [size_addEps] using hk
      by_cases hki : z = i
      · subst hki
        have hd' : d ∈ insert ((j : ℤ) - (z : ℤ)) A.states[z].eps := by
          simpa [addEps, List.getElem_set_self hk] using hd
        simp only [Finset.mem_insert] at hd'
        rcases hd' with rfl | hd''
        · exact Or.inr ⟨rfl, by omega, rfl⟩
        · exact Or.inl (Step.eps z hk' w' d hd'' z' hm)
      · have hd' : d ∈ A.states[z].eps := by
          simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
        exact Or.inl (Step.eps z hk' w' d hd' z' hm)
    | char k hk w₀ σ d hd m hm =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      have hk' : z < A.size := by simpa [size_addEps] using hk
      left
      by_cases hki : z = i
      · subst hki
        have hd' : A.states[z].trans.eval σ = some d := by
          simpa [addEps, List.getElem_set_self hk] using hd
        exact Step.char z hk' w σ d hd' z' hm
      · have hd' : A.states[z].trans.eval σ = some d := by
          simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
        exact Step.char z hk' w σ d hd' z' hm
  · rintro (h | ⟨rfl, rfl, rfl⟩)
    · cases h with
      | eps k hk w₀ d hd m hm =>
        have hk'' : z < (A.addEps i j hi hj1 hj2).size := by simpa [size_addEps] using hk
        refine Step.eps z hk'' w d ?_ z' hm
        by_cases hki : z = i
        · subst hki; simp [addEps, hd]
        · simp [addEps, List.getElem_set_ne (Ne.symm hki), hd]
      | char k hk w₀ σ d hd m hm =>
        have hk'' : z < (A.addEps i j hi hj1 hj2).size := by simpa [size_addEps] using hk
        refine Step.char z hk'' w σ d ?_ z' hm
        by_cases hki : z = i
        · subst hki; simpa [addEps, List.getElem_set_self hk''] using hd
        · simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
    · have hi'' : z < (A.addEps z z' hi hj1 hj2).size := by simpa [size_addEps] using hi
      exact Step.eps z hi'' w' ((z' : ℤ) - (z : ℤ))
        (by simp [addEps]) z' (by omega)

/-- Every run of `A` embeds into `A.addEps i j`. -/
theorem Steps.to_addEps {A : Acceptor α} {i j : ℕ} (hi : i < A.size) (hj1 : 1 ≤ j)
    (hj2 : j ≤ A.size) {c₁ c₂ : ℕ × List α} (h : A.Steps c₁ c₂) :
    (A.addEps i j hi hj1 hj2).Steps c₁ c₂ := by
  induction h with
  | refl => exact Steps.refl
  | @tail c₂ c₃ _ hstep ih =>
    rcases c₂ with ⟨z₂, w₂⟩
    rcases c₃ with ⟨z₃, w₃⟩
    exact Steps.tail ih ((step_addEps_iff A i j hi hj1 hj2 z₂ z₃ w₂ w₃).2 (Or.inl hstep))

/-- Union `A₁ | A₂` of two acceptors (`Def_union`):
`(A₁ ∘ A_∅ ∘ A₂) { 1 →^ε ‖A₁‖ + 2, ‖A₁‖ + 1 →^ε ‖A₁‖ + ‖A₂‖ + 2 }` (0-based: `0 →^ε n₁ + 1` and
`n₁ →^ε n₁ + n₂ + 1`). -/
noncomputable def union (A₁ A₂ : Acceptor α) : Acceptor α :=
  let base := (A₁.concat empty).concat A₂
  let step1 := base.addEps 0 (A₁.size + 1)
    (by simp [base, size_concat, size_empty]; omega) (by omega)
    (by simp [base, size_concat, size_empty])
  step1.addEps A₁.size (A₁.size + A₂.size + 1)
    (by simp [step1, base, size_addEps, size_concat, size_empty]; omega) (by omega)
    (by simp [step1, base, size_addEps, size_concat, size_empty]; omega)

@[simp]
theorem size_union (A₁ A₂ : Acceptor α) :
    (A₁.union A₂).size = A₁.size + A₂.size + 1 := by
  simp [union, size_addEps, size_concat, size_empty]
  omega

private theorem step_union_iff (A₁ A₂ : Acceptor α) (z z' : ℕ) (w w' : List α) :
    (A₁.union A₂).Step (z, w) (z', w') ↔
      A₁.Step (z, w) (z', w') ∨
      (A₁.size + 1 ≤ z ∧ A₁.size + 1 ≤ z' ∧
        A₂.Step (z - (A₁.size + 1), w) (z' - (A₁.size + 1), w')) ∨
      (z = 0 ∧ z' = A₁.size + 1 ∧ w' = w) ∨
      (z = A₁.size ∧ z' = A₁.size + A₂.size + 1 ∧ w' = w) := by
  unfold union
  rw [step_addEps_iff, step_addEps_iff, step_concat_iff, step_concat_iff]
  simp only [size_concat, size_empty]
  constructor
  · rintro ((((h1 | ⟨_, _, hemp⟩) | h2) | h3) | h4)
    · exact Or.inl h1
    · exact absurd hemp not_step_empty
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (h1 | h2 | h3 | h4)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4

private theorem steps_union_right {A₁ A₂ : Acceptor α} {c₁ c₂ : ℕ × List α}
    (hz : A₁.size + 1 ≤ c₁.1) (h : (A₁.union A₂).Steps c₁ c₂) :
    A₁.size + 1 ≤ c₂.1 ∧
      A₂.Steps (c₁.1 - (A₁.size + 1), c₁.2) (c₂.1 - (A₁.size + 1), c₂.2) := by
  induction h with
  | refl => exact ⟨hz, Steps.refl⟩
  | @tail c₂ c₃ _ hstep ih =>
    rcases c₂ with ⟨z₂, w₂⟩
    rcases c₃ with ⟨z₃, w₃⟩
    obtain ⟨hz₂, hsteps₂⟩ := ih
    rw [step_union_iff] at hstep
    rcases hstep with h1 | ⟨_, hz₃, h2⟩ | ⟨h0, _, _⟩ | ⟨hmid, _, _⟩
    · have := h1.src_lt; omega
    · exact ⟨hz₃, Steps.tail hsteps₂ h2⟩
    · omega
    · omega

private theorem steps_union_left_to_last {A₁ A₂ : Acceptor α}
    {c₁ : ℕ × List α} {w' : List α} (hz : c₁.1 ≤ A₁.size)
    (h : (A₁.union A₂).Steps c₁ (A₁.size + A₂.size + 1, w')) :
    A₁.Steps c₁ (A₁.size, w') ∨ (c₁.1 = 0 ∧ A₂.Steps (0, c₁.2) (A₂.size, w')) := by
  generalize hc₂ : (A₁.size + A₂.size + 1, w') = c₂ at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have := (Prod.mk.inj hc₂).1
    omega
  | @head c₁ c_mid hstep hrest ih =>
    rcases c₁ with ⟨z₁, w₁⟩
    rcases c_mid with ⟨zm, wm⟩
    rw [step_union_iff] at hstep
    rcases hstep with hA₁ | ⟨hge, _, _⟩ | ⟨hz0, hzm_eq, hwm⟩ | ⟨hmid, hzm_end, hwm⟩
    · rcases ih hA₁.dst_le with hA₁' | ⟨hzm0, _⟩
      · exact Or.inl (Steps.head hA₁ hA₁')
      · have := hA₁.dst_pos; omega
    · omega
    · subst hwm; subst hzm_eq; subst hc₂
      right
      refine ⟨hz0, ?_⟩
      obtain ⟨_, hA₂⟩ := steps_union_right (A₁ := A₁) (A₂ := A₂) le_rfl hrest
      have hsub : A₁.size + A₂.size + 1 - (A₁.size + 1) = A₂.size := by omega
      simpa [hsub] using hA₂
    · subst hwm; subst hzm_end; subst hc₂; subst hmid
      have hw_eq := (Prod.mk.inj (Steps.eq_of_ge_size (by simp [size_union]) hrest)).2
      subst hw_eq
      exact Or.inl Steps.refl

/-- Correctness of acceptor union (`Theorem_union`): `L(A₁ | A₂) = L(A₁) + L(A₂)`. -/
theorem language_union (A₁ A₂ : Acceptor α) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  ext w
  rw [Language.mem_add, mem_language_iff, mem_language_iff, mem_language_iff,
    Accepts, Accepts, Accepts, size_union]
  constructor
  · intro h
    rcases steps_union_left_to_last (A₁ := A₁) (A₂ := A₂) (Nat.zero_le _) h with h1 | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · have h1_emb : ∀ {c₁ c₂ : ℕ × List α}, A₁.Steps c₁ c₂ → (A₁.union A₂).Steps c₁ c₂ := by
        intro c₁ c₂ h
        induction h with
        | refl => exact Steps.refl
        | @tail c₂ c₃ _ hstep ih =>
          rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
          exact Steps.tail ih ((step_union_iff A₁ A₂ ..).2 (Or.inl hstep))
      exact Steps.tail (h1_emb h1)
        ((step_union_iff A₁ A₂ ..).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · have hstart : (A₁.union A₂).Step (0, []) (A₁.size + 1, []) :=
        (step_union_iff A₁ A₂ ..).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      have h2' : ∀ {c₁ c₂ : ℕ × List α}, A₂.Steps c₁ c₂ →
          (A₁.union A₂).Steps (A₁.size + 1 + c₁.1, c₁.2) (A₁.size + 1 + c₂.1, c₂.2) := by
        intro c₁ c₂ h
        induction h with
        | refl => exact Steps.refl
        | @tail c₂ c₃ _ hstep ih =>
          rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
          refine Steps.tail ih ((step_union_iff A₁ A₂ ..).2 (Or.inr (Or.inl ?_)))
          exact ⟨by omega, by omega, by simpa using hstep⟩
      have hemb := h2' h2
      have hsum : A₁.size + 1 + A₂.size = A₁.size + A₂.size + 1 := by omega
      simp only [Nat.add_zero, hsum] at hemb
      exact Steps.head hstart hemb

/-- Membership form of `Theorem_union`: `w ∈ L(A₁ | A₂) ↔ w ∈ L(A₁) ∨ w ∈ L(A₂)`. -/
theorem mem_language_union (A₁ A₂ : Acceptor α) (w : List α) :
    w ∈ (A₁.union A₂).language ↔ w ∈ A₁.language ∨ w ∈ A₂.language := by
  rw [language_union, Language.mem_add]

end AddEpsAndUnion

section KleeneStarAndMore

/-- Kleene star `A*` of an acceptor `A` (`Def_kleene_star`):
`(A_∅ ∘ A ∘ A_∅) { 1 →^ε 2, 2 →^ε ‖A‖ + 3, ‖A‖ + 2 →^ε 2 }` (0-based: `0 →^ε 1`, `1 →^ε ‖A‖ + 2`,
`‖A‖ + 1 →^ε 1`). -/
noncomputable def kleeneStar (A : Acceptor α) : Acceptor α :=
  let base := (empty.concat A).concat empty
  let s1 := base.addEps 0 1
    (by simp [base, size_concat, size_empty]) (by omega)
    (by simp [base, size_concat, size_empty])
  let s2 := s1.addEps 1 (A.size + 2)
    (by simp [s1, base, size_addEps, size_concat, size_empty]; omega) (by omega)
    (by simp [s1, base, size_addEps, size_concat, size_empty]; omega)
  s2.addEps (A.size + 1) 1
    (by simp [s2, s1, base, size_addEps, size_concat, size_empty]) (by omega)
    (by simp [s2, s1, base, size_addEps, size_concat, size_empty])

@[simp]
theorem size_kleeneStar (A : Acceptor α) : A.kleeneStar.size = A.size + 2 := by
  simp [kleeneStar, size_addEps, size_concat, size_empty]
  omega

private theorem step_sandwich_iff (A : Acceptor α) (z z' : ℕ) (w w' : List α) :
    ((empty.concat A).concat empty).Step (z, w) (z', w') ↔
      1 ≤ z ∧ 1 ≤ z' ∧ A.Step (z - 1, w) (z' - 1, w') := by
  rw [step_concat_iff, step_concat_iff]
  simp only [size_concat, size_empty]
  constructor
  · rintro ((hemp | hA) | ⟨_, _, hemp⟩)
    · exact absurd hemp not_step_empty
    · exact hA
    · exact absurd hemp not_step_empty
  · intro hA
    exact Or.inl (Or.inr hA)

private theorem step_kleeneStar_iff (A : Acceptor α) (z z' : ℕ) (w w' : List α) :
    A.kleeneStar.Step (z, w) (z', w') ↔
      (1 ≤ z ∧ 1 ≤ z' ∧ A.Step (z - 1, w) (z' - 1, w')) ∨
      (z = 0 ∧ z' = 1 ∧ w' = w) ∨
      (z = 1 ∧ z' = A.size + 2 ∧ w' = w) ∨
      (z = A.size + 1 ∧ z' = 1 ∧ w' = w) := by
  unfold kleeneStar
  rw [step_addEps_iff, step_addEps_iff, step_addEps_iff, step_sandwich_iff]
  tauto

private theorem kleeneStar_extract_cycle {A : Acceptor α} :
    ∀ (m z : ℕ) (u w : List α),
      2 ≤ z → z ≤ A.size + 1 →
      A.kleeneStar.StepsN m (z, u) (A.size + 2, w) →
      ∃ m' < m, ∃ v : List α,
        A.Steps (z - 1, u) (A.size, v) ∧ A.kleeneStar.StepsN m' (1, v) (A.size + 2, w) := by
  intro m
  induction m with
  | zero =>
    intro z u w _ hzn h
    generalize hc₁ : (z, u) = c₁ at h
    generalize hc₂ : (A.size + 2, w) = c₂ at h
    cases h
    have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
    omega
  | succ m ih =>
    intro z u w hz2 hzn h
    cases h with
    | head hstep hrest =>
      rename_i c₂
      rcases c₂ with ⟨z₂, u₂⟩
      rw [step_kleeneStar_iff] at hstep
      rcases hstep with ⟨_, _, hA⟩ | ⟨hz0, _, _⟩ | ⟨hz1, _, _⟩ | ⟨hzend, hz₂1, hu₂⟩
      · have h2 : 2 ≤ z₂ := by have := hA.dst_pos; dsimp only at this; omega
        have hn : z₂ ≤ A.size + 1 := by have := hA.dst_le; dsimp only at this; omega
        obtain ⟨m', hm', v, hArest, htail⟩ := ih z₂ u₂ w h2 hn hrest
        exact ⟨m', by omega, v, Steps.head hA hArest, htail⟩
      · omega
      · omega
      · subst hu₂; subst hz₂1
        have hsub : z - 1 = A.size := by omega
        exact ⟨m, Nat.lt_succ_self m, u₂, by rw [hsub]; exact Steps.refl, hrest⟩

private theorem kleeneStar_from_one {A : Acceptor α} :
    ∀ (m : ℕ) (u w : List α),
      A.kleeneStar.StepsN m (1, u) (A.size + 2, w) →
      ∃ L : List (List α), w = u ++ L.flatten ∧ ∀ v ∈ L, v ∈ A.language := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u w h
    generalize hc₁ : (1, u) = c₁ at h
    generalize hc₂ : (A.size + 2, w) = c₂ at h
    cases h with
    | refl =>
      have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
      omega
    | head hstep hrest =>
      rename_i m₀ c_mid
      subst hc₁; subst hc₂
      rcases c_mid with ⟨z₂, u₂⟩
      rw [step_kleeneStar_iff] at hstep
      rcases hstep with ⟨_, _, hA⟩ | ⟨h0, _, _⟩ | ⟨_, hz₂end, hu₂⟩ | ⟨_, hz₂1, hu₂⟩
      · have h2 : 2 ≤ z₂ := by have := hA.dst_pos; dsimp only at this; omega
        have hn : z₂ ≤ A.size + 1 := by have := hA.dst_le; dsimp only at this; omega
        obtain ⟨m', hm', v, hArest, htail⟩ := kleeneStar_extract_cycle m₀ z₂ u₂ w h2 hn hrest
        have hAfull : A.Steps (0, u) (A.size, v) := Steps.head hA hArest
        have hApre : A.Steps (0, u ++ []) (A.size, v) := by simpa using hAfull
        obtain ⟨w₁, hv, hAw₁⟩ := hApre.strip_left u
        dsimp only at hv; subst hv
        obtain ⟨L', hw, hL'⟩ := ih m' (by omega) (u ++ w₁) w htail
        refine ⟨w₁ :: L', by simpa [List.append_assoc] using hw, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact mem_language_iff.2 hAw₁
        · exact hL' x hx'
      · omega
      · subst hu₂; subst hz₂end
        have hlast := Steps.eq_of_ge_size (by simp [size_kleeneStar])
          (steps_iff_exists_stepsN.2 ⟨m₀, hrest⟩)
        have hw := (Prod.mk.inj hlast).2
        exact ⟨[], by simpa using hw, by simp⟩
      · subst hu₂; subst hz₂1
        exact ih m₀ (Nat.lt_succ_self m₀) u₂ w hrest

/-- Correctness of Kleene star (`Theorem_kleene_star`):
`w ∈ L(A*)` iff `w = w₁ ⋯ w_k` (`k ≥ 0`) with each `w_i ∈ L(A)`. -/
theorem mem_language_kleeneStar (A : Acceptor α) (w : List α) :
    w ∈ A.kleeneStar.language ↔
      ∃ L : List (List α), w = L.flatten ∧ ∀ v ∈ L, v ∈ A.language := by
  rw [mem_language_iff, Accepts, size_kleeneStar]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := steps_iff_exists_stepsN.1 h
    generalize hc₁ : (0, ([] : List α)) = c₁ at hm
    generalize hc₂ : (A.size + 2, w) = c₂ at hm
    cases hm with
    | refl =>
      have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
      omega
    | head hstep hrest =>
      rename_i m₀ c_mid
      subst hc₁; subst hc₂
      rcases c_mid with ⟨z₂, u₂⟩
      rw [step_kleeneStar_iff] at hstep
      rcases hstep with ⟨h1, _, _⟩ | ⟨_, hz₂1, hu₂⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · omega
      · subst hu₂; subst hz₂1
        obtain ⟨L, hw, hL⟩ := kleeneStar_from_one m₀ [] w hrest
        exact ⟨L, by simpa using hw, hL⟩
      · omega
      · omega
  · rintro ⟨L, rfl, hL⟩
    have hemb : ∀ {c₁ c₂ : ℕ × List α}, A.Steps c₁ c₂ →
        A.kleeneStar.Steps (c₁.1 + 1, c₁.2) (c₂.1 + 1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact Steps.refl
      | @tail c₂ c₃ _ hstep ih' =>
        rcases c₂ with ⟨z₂, x₂⟩; rcases c₃ with ⟨z₃, x₃⟩
        refine Steps.tail ih' ((step_kleeneStar_iff A ..).2 (Or.inl ?_))
        exact ⟨by omega, by omega, by simpa using hstep⟩
    have hloop : ∀ (L : List (List α)) (u : List α), (∀ v ∈ L, v ∈ A.language) →
        A.kleeneStar.Steps (1, u) (1, u ++ L.flatten) := by
      intro L
      induction L with
      | nil => intro u _; simpa using (Steps.refl : A.kleeneStar.Steps (1, u) (1, u))
      | cons v L ih =>
        intro u hmem
        have hv : A.Steps (0, u) (A.size, u ++ v) := by
          simpa using (mem_language_iff.1 (hmem v List.mem_cons_self)).append_left u
        have h1 : A.kleeneStar.Steps (1, u) (1, u ++ v) :=
          Steps.tail (hemb hv)
            ((step_kleeneStar_iff A ..).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
        have h2 := ih (u ++ v) (fun y hy ↦ hmem y (List.mem_cons_of_mem v hy))
        simpa [List.flatten_cons, List.append_assoc] using Steps.trans h1 h2
    have hstart : A.kleeneStar.Step (0, []) (1, []) :=
      (step_kleeneStar_iff A ..).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hmid : A.kleeneStar.Steps (1, []) (1, L.flatten) := by simpa using hloop L [] hL
    have hend : A.kleeneStar.Step (1, L.flatten) (A.size + 2, L.flatten) :=
      (step_kleeneStar_iff A ..).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact Steps.head hstart (Steps.tail hmid hend)

/-- `Language`-level Kleene star theorem (`Theorem_kleene_star`): `L(A*) = (L(A))∗`. -/
theorem language_kleeneStar (A : Acceptor α) :
    A.kleeneStar.language = KStar.kstar A.language := by
  ext w
  rw [mem_language_kleeneStar, Language.mem_kstar]

/-- Non-empty repetition `A⁺` of an acceptor `A` (`Def_two_more`):
`(A_∅ ∘ A ∘ A_∅) { 1 →^ε 2, ‖A‖ + 2 →^ε 2, ‖A‖ + 2 →^ε ‖A‖ + 3 }` (0-based: `0 →^ε 1`,
`‖A‖ + 1 →^ε 1`, `‖A‖ + 1 →^ε ‖A‖ + 2`). -/
noncomputable def kleenePlus (A : Acceptor α) : Acceptor α :=
  let base := (empty.concat A).concat empty
  let s1 := base.addEps 0 1
    (by simp [base, size_concat, size_empty]) (by omega)
    (by simp [base, size_concat, size_empty])
  let s2 := s1.addEps (A.size + 1) 1
    (by simp [s1, base, size_addEps, size_concat, size_empty]) (by omega)
    (by simp [s1, base, size_addEps, size_concat, size_empty])
  s2.addEps (A.size + 1) (A.size + 2)
    (by simp [s2, s1, base, size_addEps, size_concat, size_empty]) (by omega)
    (by simp [s2, s1, base, size_addEps, size_concat, size_empty]; omega)

@[simp]
theorem size_kleenePlus (A : Acceptor α) : A.kleenePlus.size = A.size + 2 := by
  simp [kleenePlus, size_addEps, size_concat, size_empty]
  omega

private theorem step_kleenePlus_iff (A : Acceptor α) (z z' : ℕ) (w w' : List α) :
    A.kleenePlus.Step (z, w) (z', w') ↔
      (1 ≤ z ∧ 1 ≤ z' ∧ A.Step (z - 1, w) (z' - 1, w')) ∨
      (z = 0 ∧ z' = 1 ∧ w' = w) ∨
      (z = A.size + 1 ∧ z' = 1 ∧ w' = w) ∨
      (z = A.size + 1 ∧ z' = A.size + 2 ∧ w' = w) := by
  unfold kleenePlus
  rw [step_addEps_iff, step_addEps_iff, step_addEps_iff, step_sandwich_iff]
  tauto

private theorem kleenePlus_extract_pass {A : Acceptor α} :
    ∀ (m z : ℕ) (u w : List α),
      1 ≤ z → z ≤ A.size + 1 →
      A.kleenePlus.StepsN m (z, u) (A.size + 2, w) →
      ∃ m' ≤ m, ∃ v : List α,
        A.Steps (z - 1, u) (A.size, v) ∧
        A.kleenePlus.StepsN m' (A.size + 1, v) (A.size + 2, w) := by
  intro m
  induction m with
  | zero =>
    intro z u w _ hzn h
    generalize hc₁ : (z, u) = c₁ at h
    generalize hc₂ : (A.size + 2, w) = c₂ at h
    cases h
    have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
    omega
  | succ m ih =>
    intro z u w hz1 hzn h
    by_cases hlast : z = A.size + 1
    · subst hlast
      exact ⟨m + 1, le_rfl, u, by simp only [Nat.add_one_sub_one]; exact Steps.refl, h⟩
    · cases h with
      | head hstep hrest =>
        rename_i c₂
        rcases c₂ with ⟨z₂, u₂⟩
        rw [step_kleenePlus_iff] at hstep
        rcases hstep with ⟨_, _, hA⟩ | ⟨hz0, _, _⟩ | ⟨hend, _, _⟩ | ⟨hend, _, _⟩
        · have h1 : 1 ≤ z₂ := by have := hA.dst_pos; dsimp only at this; omega
          have hn : z₂ ≤ A.size + 1 := by have := hA.dst_le; dsimp only at this; omega
          obtain ⟨m', hm', v, hArest, htail⟩ := ih z₂ u₂ w h1 hn hrest
          exact ⟨m', by omega, v, Steps.head hA hArest, htail⟩
        · omega
        · omega
        · omega

private theorem kleenePlus_from_one {A : Acceptor α} :
    ∀ (m : ℕ) (u w : List α),
      A.kleenePlus.StepsN m (1, u) (A.size + 2, w) →
      ∃ L : List (List α), L ≠ [] ∧ w = u ++ L.flatten ∧ ∀ v ∈ L, v ∈ A.language := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u w h
    obtain ⟨m', hm', v, hAfull, htail⟩ :=
      kleenePlus_extract_pass m 1 u w le_rfl (by omega) h
    have hApre : A.Steps (0, u ++ []) (A.size, v) := by simpa using hAfull
    obtain ⟨w₁, hv, hAw₁⟩ := hApre.strip_left u
    dsimp only at hv; subst hv
    generalize hc₁ : (A.size + 1, u ++ w₁) = c₁ at htail
    generalize hc₂ : (A.size + 2, w) = c₂ at htail
    cases htail with
    | refl =>
      have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
      omega
    | head hstep hrest =>
      rename_i m₀ c_mid
      subst hc₁; subst hc₂
      rcases c_mid with ⟨z₂, u₂⟩
      rw [step_kleenePlus_iff] at hstep
      rcases hstep with ⟨_, _, hA⟩ | ⟨h0', _, _⟩ | ⟨_, hz₂1, hu₂⟩ | ⟨_, hz₂end, hu₂⟩
      · have := hA.src_lt; dsimp only at this; omega
      · omega
      · subst hu₂; subst hz₂1
        obtain ⟨L', _, hw, hL'⟩ := ih m₀ (by omega) (u ++ w₁) w hrest
        refine ⟨w₁ :: L', List.cons_ne_nil _ _, by simpa [List.append_assoc] using hw, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact mem_language_iff.2 hAw₁
        · exact hL' x hx'
      · subst hu₂; subst hz₂end
        have hlast := Steps.eq_of_ge_size (by simp [size_kleenePlus])
          (steps_iff_exists_stepsN.2 ⟨m₀, hrest⟩)
        have hw := (Prod.mk.inj hlast).2
        refine ⟨[w₁], List.cons_ne_nil _ _, by simpa using hw, ?_⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact mem_language_iff.2 hAw₁

/-- Correctness of non-empty repetition `A⁺` (`Theorem_two_more`, part 1):
`w ∈ L(A⁺)` iff `w = w₁ ⋯ w_k` (`k ≥ 1`) with each `w_i ∈ L(A)`. -/
theorem mem_language_kleenePlus (A : Acceptor α) (w : List α) :
    w ∈ A.kleenePlus.language ↔
      ∃ L : List (List α), L ≠ [] ∧ w = L.flatten ∧ ∀ v ∈ L, v ∈ A.language := by
  rw [mem_language_iff, Accepts, size_kleenePlus]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := steps_iff_exists_stepsN.1 h
    generalize hc₁ : (0, ([] : List α)) = c₁ at hm
    generalize hc₂ : (A.size + 2, w) = c₂ at hm
    cases hm with
    | refl =>
      have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
      omega
    | head hstep hrest =>
      rename_i m₀ c_mid
      subst hc₁; subst hc₂
      rcases c_mid with ⟨z₂, u₂⟩
      rw [step_kleenePlus_iff] at hstep
      rcases hstep with ⟨h1, _, _⟩ | ⟨_, hz₂1, hu₂⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · omega
      · subst hu₂; subst hz₂1
        obtain ⟨L, hne, hw, hL⟩ := kleenePlus_from_one m₀ [] w hrest
        exact ⟨L, hne, by simpa using hw, hL⟩
      · omega
      · omega
  · rintro ⟨L, hne, rfl, hL⟩
    have hemb : ∀ {c₁ c₂ : ℕ × List α}, A.Steps c₁ c₂ →
        A.kleenePlus.Steps (c₁.1 + 1, c₁.2) (c₂.1 + 1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact Steps.refl
      | @tail c₂ c₃ _ hstep ih' =>
        rcases c₂ with ⟨z₂, x₂⟩; rcases c₃ with ⟨z₃, x₃⟩
        refine Steps.tail ih' ((step_kleenePlus_iff A ..).2 (Or.inl ?_))
        exact ⟨by omega, by omega, by simpa using hstep⟩
    have hrun : ∀ (L : List (List α)), L ≠ [] → ∀ (u : List α), (∀ v ∈ L, v ∈ A.language) →
        A.kleenePlus.Steps (1, u) (A.size + 2, u ++ L.flatten) := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons v L ih =>
        intro _ u hmem
        have hv : A.Steps (0, u) (A.size, u ++ v) := by
          simpa using (mem_language_iff.1 (hmem v List.mem_cons_self)).append_left u
        have hseg := hemb hv
        cases L with
        | nil =>
          have hend : A.kleenePlus.Step (A.size + 1, u ++ v) (A.size + 2, u ++ v) :=
            (step_kleenePlus_iff A ..).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
          simpa using Steps.tail hseg hend
        | cons v' L' =>
          have hback : A.kleenePlus.Step (A.size + 1, u ++ v) (1, u ++ v) :=
            (step_kleenePlus_iff A ..).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          have h1 := Steps.tail hseg hback
          have h2 := ih (List.cons_ne_nil _ _) (u ++ v)
            (fun y hy ↦ hmem y (List.mem_cons_of_mem v hy))
          simpa [List.flatten_cons, List.append_assoc] using Steps.trans h1 h2
    have hstart : A.kleenePlus.Step (0, []) (1, []) :=
      (step_kleenePlus_iff A ..).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    exact Steps.head hstart (by simpa using hrun L hne [] hL)

/-- Language-algebra form of `Theorem_two_more` (part 1): `L(A⁺) = L(A) * (L(A))∗`. -/
theorem language_kleenePlus (A : Acceptor α) :
    A.kleenePlus.language = A.language * KStar.kstar A.language := by
  ext w
  rw [mem_language_kleenePlus, Language.mem_mul]
  constructor
  · rintro ⟨L, hne, rfl, hL⟩
    cases L with
    | nil => exact absurd rfl hne
    | cons v L' =>
      refine ⟨v, hL v List.mem_cons_self, L'.flatten, ?_, by simp⟩
      rw [Language.mem_kstar]
      exact ⟨L', rfl, fun y hy ↦ hL y (List.mem_cons_of_mem v hy)⟩
  · rintro ⟨v, hv, u, hu, rfl⟩
    rw [Language.mem_kstar] at hu
    obtain ⟨L', rfl, hL'⟩ := hu
    refine ⟨v :: L', List.cons_ne_nil _ _, by simp, ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact hv
    · exact hL' y hy'

/-- Optional acceptor `A?` (`Def_two_more`): `A { 1 →^ε ‖A‖ + 1 }` when `‖A‖ > 0`, and `A`
itself when `‖A‖ = 0` (since `A_ε` already accepts `ε`). -/
def optional (A : Acceptor α) : Acceptor α :=
  if h : 0 < A.size then
    A.addEps 0 A.size h h le_rfl
  else
    A

@[simp]
theorem size_optional (A : Acceptor α) : A.optional.size = A.size := by
  unfold optional
  split_ifs with h
  · exact size_addEps ..
  · rfl

/-- Correctness of optional expression `A?` (`Theorem_two_more`, part 2):
`L(A?) = L(A) + 1 = L(A) ∪ { ε }`. -/
theorem language_optional (A : Acceptor α) :
    A.optional.language = A.language + 1 := by
  unfold optional
  split_ifs with hpos
  · ext w
    rw [Language.mem_add, Language.mem_one, mem_language_iff, mem_language_iff,
      Accepts, Accepts, size_addEps]
    constructor
    · intro h
      have hcast : ∀ {c₁ c₂ : ℕ × List α}, 1 ≤ c₁.1 →
          (A.addEps 0 A.size hpos hpos le_rfl).Steps c₁ c₂ → A.Steps c₁ c₂ := by
        intro c₁ c₂ hz1 hr
        induction hr with
        | refl => exact Steps.refl
        | @tail c₂ c₃ _ hstep ih =>
          rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
          have hz₂_pos : 1 ≤ z₂ := Steps.pos_of_pos hz1 ih
          rw [step_addEps_iff] at hstep
          rcases hstep with hAstep | ⟨hz₂0, _, _⟩
          · exact Steps.tail ih hAstep
          · omega
      generalize hc₁ : (0, ([] : List α)) = c₁ at h
      generalize hc₂ : (A.size, w) = c₂ at h
      cases h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
        omega
      | @head _ c_mid hstep hrest _ =>
        subst hc₁; subst hc₂
        rcases c_mid with ⟨z₂, u₂⟩
        rw [step_addEps_iff] at hstep
        rcases hstep with hAstep | ⟨_, hz₂last, hu₂⟩
        · exact Or.inl (Steps.head hAstep (hcast hAstep.dst_pos hrest))
        · subst hu₂; subst hz₂last
          exact Or.inr (Prod.mk.inj (Steps.eq_of_ge_size (by simp) hrest)).2
    · rintro (hA | rfl)
      · exact Steps.to_addEps hpos hpos le_rfl hA
      · exact Steps.single
          ((step_addEps_iff A 0 A.size hpos hpos le_rfl 0 A.size [] []).2 (Or.inr ⟨rfl, rfl, rfl⟩))
  · have hsz : A.size = 0 := Nat.eq_zero_of_not_pos hpos
    ext w
    rw [Language.mem_add, Language.mem_one, mem_language_iff, Accepts, hsz]
    constructor
    · intro h
      exact Or.inr (Prod.mk.inj (Steps.eq_of_ge_size (by omega) h)).2
    · rintro (h | rfl)
      · exact h
      · exact Steps.refl

/-- Membership form of `Theorem_two_more` (part 2): `w ∈ L(A?) ↔ w ∈ L(A) ∨ w = []`. -/
theorem mem_language_optional (A : Acceptor α) (w : List α) :
    w ∈ A.optional.language ↔ w ∈ A.language ∨ w = [] := by
  rw [language_optional, Language.mem_add, Language.mem_one]

end KleeneStarAndMore

end Acceptor

end Papers.arxiv_2209_10313
