module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Subsingleton

/-!
# Non-Returning Finite Automata With Translucent Letters: Definitions

This module defines finite automata with translucent letters (`NFAwtl`, `DFAwtl`) and
non-returning finite automata with translucent letters (`NrNFAwtl`, `nrDFAwtl`), together with
their single-step computation relations, sweeps, cycles, accepted languages, language classes,
and the shuffle operation.

## Source correspondence (`arXiv:2208.14729`, `main.tex`)

- Definition 1 (`DefNFAwtl1`, `main.tex:274-290`): `NFAwtl`, `NFAwtl.Config`, `NFAwtl.Step`,
  `NFAwtl.Accepts`, `NFAwtl.language`, `InNFAwtl`.
- Definition 2 (`DefDFAwtl`, `main.tex:330-338`): `NFAwtl.IsDet`, `InDFAwtl`.
- Definition 4 (`DefnrNFAwtl`, `main.tex:394-408`): `EndAction`, `NrNFAwtl`, `NrNFAwtl.Config`,
  `NrNFAwtl.Step`, `NrNFAwtl.Accepts`, `NrNFAwtl.language`, `InNrNFAwtl`.
- Definition 5 (`DefCycle`, `main.tex:451-468`): `NrNFAwtl.LetterStep`, `NrNFAwtl.Sweep`,
  `NrNFAwtl.Cycle`.
- Definition 6 (`DefnrDFAwtl`, `main.tex:477-485`): `NrNFAwtl.IsDet`, `InNrDFAwtl`.
-/

public section

namespace Papers.arxiv_2208_14729

/-! ## Finite Automata with Translucent Letters (Definitions 1 & 2) -/

/-- A nondeterministic finite automaton with translucent letters (`NFAwtl`),
corresponding to Definition 1 (`DefNFAwtl1`) of `arXiv:2208.14729`. -/
@[ext]
structure NFAwtl (Q : Type*) (α : Type*) where
  /-- Translucency mapping `τ : Q → P(Σ)`: letters invisible in state `q`. -/
  tau : Q → Set α
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Set of final (accepting) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Transition relation `δ : Q × Σ → P(Q)`. -/
  delta : Q → α → Set Q
  /-- Translucent letters have empty transition sets: `a ∈ τ(q) → δ(q, a) = ∅`. -/
  translucent_delta : ∀ q a, a ∈ tau q → delta q a = ∅

namespace NFAwtl

/-- Configuration of an `NFAwtl`: either a running state `(q, w)` with tape `w ◁`,
or a halting verdict `accept` / `reject`. -/
inductive Config (Q : Type*) (α : Type*) where
  /-- Active configuration `q w ◁`. -/
  | running (q : Q) (w : List α)
  /-- Accepting halting configuration `Accept`. -/
  | accept
  /-- Rejecting halting configuration `Reject`. -/
  | reject
  deriving DecidableEq

/-- Single-step computation relation `⊢_A` for an `NFAwtl`. -/
inductive Step {Q α : Type*} (A : NFAwtl Q α) : Config Q α → Config Q α → Prop where
  /-- Read and erase the leftmost non-translucent letter `a`, returning to the left end. -/
  | read {q q' : Q} {u v : List α} {a : α}
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.delta q a) :
      Step A (.running q (u ++ a :: v)) (.running q' (u ++ v))
  /-- Halt and reject when the leftmost non-translucent letter has no transition. -/
  | rejectLetter {q : Q} {u v : List α} {a : α}
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hδ : A.delta q a = ∅) :
      Step A (.running q (u ++ a :: v)) .reject
  /-- Reach the end-of-tape marker in a final state and accept. -/
  | acceptEnd {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q) (hq : q ∈ A.accept) :
      Step A (.running q w) .accept
  /-- Reach the end-of-tape marker in a non-final state and reject. -/
  | rejectEnd {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q) (hq : q ∉ A.accept) :
      Step A (.running q w) .reject

/-- Multi-step computation relation `⊢_A*` for an `NFAwtl`. -/
abbrev Steps {Q α : Type*} (A : NFAwtl Q α) : Config Q α → Config Q α → Prop :=
  Relation.ReflTransGen A.Step

/-- A word `w` is accepted by `A` if some initial state reaches `accept`. -/
def Accepts {Q α : Type*} (A : NFAwtl Q α) (w : List α) : Prop :=
  ∃ q₀ ∈ A.init, A.Steps (.running q₀ w) .accept

/-- The language `L(A)` accepted by an `NFAwtl`. -/
def language {Q α : Type*} (A : NFAwtl Q α) : Language α :=
  { w | A.Accepts w }

/-- An `NFAwtl` is deterministic (`DFAwtl`, Definition 2) if `|I| = 1` and
`|δ(q, a)| ≤ 1` for all `q` and `a`. -/
def IsDet {Q α : Type*} (A : NFAwtl Q α) : Prop :=
  (∃! q₀, q₀ ∈ A.init) ∧ ∀ q a, (A.delta q a).Subsingleton

/-- Characterization of acceptance for an `NFAwtl`. -/
theorem accepts_iff {Q α : Type*} {A : NFAwtl Q α} {w : List α} :
    A.Accepts w ↔ ∃ q₀ ∈ A.init, A.Steps (.running q₀ w) .accept := Iff.rfl

/-- Membership in `A.language` is acceptance by `A`. -/
@[simp]
theorem mem_language_iff {Q α : Type*} {A : NFAwtl Q α} {w : List α} :
    w ∈ A.language ↔ A.Accepts w := Iff.rfl

/-- Characterization of determinism for an `NFAwtl`. -/
theorem isDet_iff {Q α : Type*} {A : NFAwtl Q α} :
    A.IsDet ↔ (∃! q₀, q₀ ∈ A.init) ∧ ∀ q a, (A.delta q a).Subsingleton := Iff.rfl

/-- Unique split of a word at its leftmost non-translucent letter. -/
theorem split_unique {α : Type*} {S : Set α} {u₁ v₁ u₂ v₂ : List α} {a₁ a₂ : α}
    (hu₁ : ∀ x ∈ u₁, x ∈ S) (ha₁ : a₁ ∉ S)
    (hu₂ : ∀ x ∈ u₂, x ∈ S) (ha₂ : a₂ ∉ S)
    (heq : u₁ ++ a₁ :: v₁ = u₂ ++ a₂ :: v₂) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons b u₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (ha₁ (heq.1 ▸ hu₂ b List.mem_cons_self))
  | cons b u₁ ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (ha₂ (heq.1 ▸ hu₁ b List.mem_cons_self))
    | cons c u₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun x hx => hu₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu₂ x (List.mem_cons_of_mem _ hx)) htail
      exact ⟨rfl, rfl, rfl⟩

/-- Every word either consists solely of letters in `S` or splits uniquely at the first
letter outside `S`. -/
theorem exists_all_or_split {α : Type*} (S : Set α) (w : List α) :
    (∀ x ∈ w, x ∈ S) ∨ ∃ u a v, w = u ++ a :: v ∧ (∀ x ∈ u, x ∈ S) ∧ a ∉ S := by
  classical
  induction w with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    by_cases hx : x ∈ S
    · rcases ih with hall | ⟨u, a, v, rfl, hu, ha⟩
      · exact Or.inl (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact hall y hy)
      · refine Or.inr ⟨x :: u, a, v, rfl, ?_, ha⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hu y hy
    · exact Or.inr ⟨[], x, xs, rfl, by simp, hx⟩

/-- No step leaves `accept`. -/
theorem not_step_accept {Q α : Type*} {A : NFAwtl Q α} {c : Config Q α} :
    ¬ A.Step .accept c := by
  intro h; cases h

/-- No step leaves `reject`. -/
theorem not_step_reject {Q α : Type*} {A : NFAwtl Q α} {c : Config Q α} :
    ¬ A.Step .reject c := by
  intro h; cases h

/-- Case-analysis principle for a single `NFAwtl` step from a running configuration. -/
theorem Step.cases_running {Q α : Type*} {A : NFAwtl Q α} {q : Q} {w : List α}
    {c : Config Q α} (h : A.Step (.running q w) c) :
    (∃ q' u v a, w = u ++ a :: v ∧ (∀ x ∈ u, x ∈ A.tau q) ∧ a ∉ A.tau q ∧
      q' ∈ A.delta q a ∧ c = .running q' (u ++ v)) ∨
    (∃ u v a, w = u ++ a :: v ∧ (∀ x ∈ u, x ∈ A.tau q) ∧ a ∉ A.tau q ∧
      A.delta q a = ∅ ∧ c = .reject) ∨
    ((∀ x ∈ w, x ∈ A.tau q) ∧ q ∈ A.accept ∧ c = .accept) ∨
    ((∀ x ∈ w, x ∈ A.tau q) ∧ q ∉ A.accept ∧ c = .reject) := by
  generalize hc₁ : Config.running q w = c₁ at h
  cases h with
  | read hu ha hq' => cases hc₁; exact Or.inl ⟨_, _, _, _, rfl, hu, ha, hq', rfl⟩
  | rejectLetter hu ha hδ => cases hc₁; exact Or.inr (Or.inl ⟨_, _, _, rfl, hu, ha, hδ, rfl⟩)
  | acceptEnd hw hq => cases hc₁; exact Or.inr (Or.inr (Or.inl ⟨hw, hq, rfl⟩))
  | rejectEnd hw hq => cases hc₁; exact Or.inr (Or.inr (Or.inr ⟨hw, hq, rfl⟩))

/-- If a deterministic `NFAwtl` steps from `c` to both `c₁` and `c₂`, then `c₁ = c₂`. -/
theorem Step.det {Q α : Type*} {A : NFAwtl Q α} (hdet : A.IsDet)
    {c c₁ c₂ : Config Q α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | read hu₁ ha₁ hq₁ =>
    rename_i q q'₁ u₁ v₁ a₁
    generalize hc : Config.running q (u₁ ++ a₁ :: v₁) = c₀ at h₂
    cases h₂ with
    | read hu₂ ha₂ hq₂ =>
      injection hc with hq hEq
      subst hq
      obtain ⟨rfl, rfl, rfl⟩ := split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hdet.2 _ _ hq₁ hq₂]
    | rejectLetter hu₂ ha₂ hδ =>
      injection hc with hq hEq
      subst hq
      obtain ⟨rfl, rfl, rfl⟩ := split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hδ] at hq₁; exact hq₁.elim
    | acceptEnd hw _ =>
      injection hc with hq hEq
      subst hq
      exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | rejectEnd hw _ =>
      injection hc with hq hEq
      subst hq
      exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
  | rejectLetter hu₁ ha₁ hδ₁ =>
    rename_i q u₁ v₁ a₁
    generalize hc : Config.running q (u₁ ++ a₁ :: v₁) = c₀ at h₂
    cases h₂ with
    | read hu₂ ha₂ hq₂ =>
      injection hc with hq hEq
      subst hq
      obtain ⟨rfl, rfl, rfl⟩ := split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hδ₁] at hq₂; exact hq₂.elim
    | rejectLetter _ _ _ => rfl
    | acceptEnd hw _ =>
      injection hc with hq hEq; subst hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | rejectEnd hw _ =>
      injection hc with hq hEq; subst hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
  | acceptEnd hw₁ hq₁ =>
    cases h₂ with
    | read _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | rejectLetter _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | acceptEnd _ _ => rfl
    | rejectEnd _ hq₂ => exact False.elim (hq₂ hq₁)
  | rejectEnd hw₁ hq₁ =>
    cases h₂ with
    | read _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | rejectLetter _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | acceptEnd _ hq₂ => exact False.elim (hq₁ hq₂)
    | rejectEnd _ _ => rfl

/-- Transport an `NFAwtl` along a state equivalence `e : Q ≃ Q'`. -/
def mapStates {Q Q' α : Type*} (A : NFAwtl Q α) (e : Q ≃ Q') : NFAwtl Q' α where
  tau q' := A.tau (e.symm q')
  init := e '' A.init
  accept := e '' A.accept
  delta q' a := e '' A.delta (e.symm q') a
  translucent_delta q' a ha := by
    rw [A.translucent_delta (e.symm q') a ha, Set.image_empty]

private def mapConfig {Q Q' α : Type*} (f : Q → Q') : Config Q α → Config Q' α
  | .running q w => .running (f q) w
  | .accept => .accept
  | .reject => .reject

/-- Transporting an `NFAwtl` along a state equivalence preserves its language. -/
theorem mapStates_language {Q Q' α : Type*} (A : NFAwtl Q α) (e : Q ≃ Q') :
    (A.mapStates e).language = A.language := by
  have hfwd : ∀ {c₁ c₂ : Config Q α}, A.Steps c₁ c₂ →
      (A.mapStates e).Steps (mapConfig e c₁) (mapConfig e c₂) := by
    intro c₁ c₂ h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      cases hstep with
      | read hu ha hq' =>
        exact .read (by simpa [mapStates] using hu) (by simpa [mapStates] using ha)
          ⟨_, by simpa [mapStates] using hq', rfl⟩
      | rejectLetter hu ha hδ =>
        exact .rejectLetter (by simpa [mapStates] using hu) (by simpa [mapStates] using ha)
          (by simp [mapStates, hδ])
      | acceptEnd hw hq =>
        exact .acceptEnd (by simpa [mapStates] using hw) ⟨_, hq, rfl⟩
      | rejectEnd hw hq =>
        exact .rejectEnd (by simpa [mapStates] using hw)
          (by rintro ⟨q, hq', heq⟩; exact hq (e.injective heq ▸ hq'))
  have hbwd : ∀ {c₁ c₂ : Config Q' α}, (A.mapStates e).Steps c₁ c₂ →
      A.Steps (mapConfig e.symm c₁) (mapConfig e.symm c₂) := by
    intro c₁ c₂ h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      cases hstep with
      | read hu ha hq' =>
        rcases hq' with ⟨r, hr, rfl⟩
        rw [mapConfig, mapConfig, e.symm_apply_apply]
        exact .read hu ha hr
      | rejectLetter hu ha hδ =>
        exact .rejectLetter hu ha (by
          ext r; simp only [Set.mem_empty_iff_false, iff_false]
          intro hr
          have : e r ∈ (∅ : Set Q') := hδ ▸ ⟨r, hr, rfl⟩
          exact this)
      | acceptEnd hw hq =>
        rcases hq with ⟨r, hr, rfl⟩
        rw [mapConfig, mapConfig, e.symm_apply_apply]
        exact .acceptEnd (by simpa [mapStates, e.symm_apply_apply] using hw) hr
      | rejectEnd hw hq =>
        exact .rejectEnd hw (fun hr => hq ⟨_, hr, e.apply_symm_apply _⟩)
  ext w
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, hsteps⟩
    refine ⟨q, hq, ?_⟩
    have := hbwd hsteps
    simpa [mapConfig, e.symm_apply_apply] using this
  · rintro ⟨q, hq, hsteps⟩
    exact ⟨e q, ⟨q, hq, rfl⟩, hfwd hsteps⟩

/-- Transporting an `NFAwtl` along a state equivalence preserves determinism. -/
theorem mapStates_isDet {Q Q' α : Type*} {A : NFAwtl Q α} (hdet : A.IsDet) (e : Q ≃ Q') :
    (A.mapStates e).IsDet := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨e q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg e (huniq q hq)
  · intro q' a x hx y hy
    rcases hx with ⟨r₁, hr₁, rfl⟩
    rcases hy with ⟨r₂, hr₂, rfl⟩
    exact congrArg e (hdet.2 _ _ hr₁ hr₂)

end NFAwtl

/-- The class `L(NFAwtl)` of languages accepted by finite-state `NFAwtl`s over `α`. -/
def InNFAwtl {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : NFAwtl Q α), A.language = L

/-- The class `L(DFAwtl)` of languages accepted by finite-state `DFAwtl`s over `α`. -/
def InDFAwtl {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : NFAwtl Q α), A.IsDet ∧ A.language = L

/-- Characterization of `InNFAwtl`. -/
theorem inNFAwtl_iff {α : Type*} {L : Language α} :
    InNFAwtl L ↔ ∃ (Q : Type) (_ : Finite Q) (A : NFAwtl Q α), A.language = L := Iff.rfl

/-- Characterization of `InDFAwtl`. -/
theorem inDFAwtl_iff {α : Type*} {L : Language α} :
    InDFAwtl L ↔ ∃ (Q : Type) (_ : Finite Q) (A : NFAwtl Q α), A.IsDet ∧ A.language = L := Iff.rfl

/-- Any finite-state `NFAwtl` (in any universe) witnesses `InNFAwtl`. -/
theorem inNFAwtl_of_finite {Q α : Type*} [Finite Q] (A : NFAwtl Q α) :
    InNFAwtl A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, A.mapStates e, A.mapStates_language e⟩

/-- Any finite-state deterministic `NFAwtl` (in any universe) witnesses `InDFAwtl`. -/
theorem inDFAwtl_of_finite {Q α : Type*} [Finite Q] (A : NFAwtl Q α) (hdet : A.IsDet) :
    InDFAwtl A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, A.mapStates e, A.mapStates_isDet hdet e, A.mapStates_language e⟩

/-- Every `DFAwtl` language is an `NFAwtl` language. -/
theorem inDFAwtl_subset_inNFAwtl {α : Type*} {L : Language α} (h : InDFAwtl L) :
    InNFAwtl L := by
  obtain ⟨Q, hQ, A, _, rfl⟩ := h
  exact ⟨Q, hQ, A, rfl⟩

/-! ## Non-Returning Finite Automata with Translucent Letters (Definitions 4, 5 & 6) -/

/-- Transition action on the end-of-tape marker `◁`: either continue from the left end
in a state from `next : Set Q` (with `∅` representing rejection), or `accept`. -/
inductive EndAction (Q : Type*) where
  /-- Continue from the left end in one of the states in `next` (reject if `next = ∅`). -/
  | cont (next : Set Q)
  /-- Halt and accept. -/
  | accept

/-- Map a function across an `EndAction`. -/
def EndAction.map {Q Q' : Type*} (f : Q → Q') : EndAction Q → EndAction Q'
  | .cont S => .cont (f '' S)
  | .accept => .accept

/-- A non-returning finite automaton with translucent letters (`nrNFAwtl`),
corresponding to Definition 4 (`DefnrNFAwtl`) of `arXiv:2208.14729`. -/
@[ext]
structure NrNFAwtl (Q : Type*) (α : Type*) where
  /-- Translucency mapping `τ : Q → P(Σ)`: letters invisible in state `q`. -/
  tau : Q → Set α
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Letter transition relation `δ(q, a) ⊆ Q` for `a ∈ Σ`. -/
  delta : Q → α → Set Q
  /-- End-of-tape transition `δ(q, ◁) ∈ P(Q) ∪ {Accept}`. -/
  deltaEnd : Q → EndAction Q
  /-- Translucent letters have empty transition sets: `a ∈ τ(q) → δ(q, a) = ∅`. -/
  translucent_delta : ∀ q a, a ∈ tau q → delta q a = ∅

namespace NrNFAwtl

/-- Configuration of an `NrNFAwtl`: either `running left q right` representing
`left · q · right · ◁`, or a halting verdict `accept` / `reject`. -/
inductive Config (Q : Type*) (α : Type*) where
  /-- Active configuration `x q w ◁`. -/
  | running (left : List α) (q : Q) (right : List α)
  /-- Accepting halting configuration `Accept`. -/
  | accept
  /-- Rejecting halting configuration `Reject`. -/
  | reject
  deriving DecidableEq

/-- Single-step computation relation `⊢_A` for an `NrNFAwtl` (`main.tex:439-447`). -/
inductive Step {Q α : Type*} (A : NrNFAwtl Q α) : Config Q α → Config Q α → Prop where
  /-- Skip translucent prefix `u` of the suffix, erase non-translucent `a`, and stay in place. -/
  | read {q q' : Q} {x u v : List α} {a : α}
      (hu : ∀ b ∈ u, b ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.delta q a) :
      Step A (.running x q (u ++ a :: v)) (.running (x ++ u) q' v)
  /-- Halt and reject when the first non-translucent letter in the suffix has no transition. -/
  | rejectLetter {q : Q} {x u v : List α} {a : α}
      (hu : ∀ b ∈ u, b ∈ A.tau q) (ha : a ∉ A.tau q) (hδ : A.delta q a = ∅) :
      Step A (.running x q (u ++ a :: v)) .reject
  /-- Reach `◁`, change state to `q' ∈ δ(q, ◁)`, and return head to the left end of the tape. -/
  | restart {q q' : Q} {x w : List α} {S : Set Q}
      (hw : ∀ b ∈ w, b ∈ A.tau q) (hEnd : A.deltaEnd q = .cont S) (hq' : q' ∈ S) :
      Step A (.running x q w) (.running [] q' (x ++ w))
  /-- Reach `◁` with `δ(q, ◁) = Accept` and accept. -/
  | acceptEnd {q : Q} {x w : List α}
      (hw : ∀ b ∈ w, b ∈ A.tau q) (hEnd : A.deltaEnd q = .accept) :
      Step A (.running x q w) .accept
  /-- Reach `◁` with `δ(q, ◁) = ∅` and reject. -/
  | rejectEnd {q : Q} {x w : List α}
      (hw : ∀ b ∈ w, b ∈ A.tau q) (hEnd : A.deltaEnd q = .cont ∅) :
      Step A (.running x q w) .reject

/-- Multi-step computation relation `⊢_A*` for an `NrNFAwtl`. -/
abbrev Steps {Q α : Type*} (A : NrNFAwtl Q α) : Config Q α → Config Q α → Prop :=
  Relation.ReflTransGen A.Step

/-- A single letter-reading step (without visiting `◁`). -/
inductive LetterStep {Q α : Type*} (A : NrNFAwtl Q α) :
    (List α × Q × List α) → (List α × Q × List α) → Prop where
  /-- Read and erase the first non-translucent letter `a` in the suffix. -/
  | read {q q' : Q} {x u v : List α} {a : α}
      (hu : ∀ b ∈ u, b ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.delta q a) :
      LetterStep A (x, q, u ++ a :: v) (x ++ u, q', v)

/-- Multi-step letter-reading relation (within a single sweep). -/
abbrev LetterSteps {Q α : Type*} (A : NrNFAwtl Q α) :
    (List α × Q × List α) → (List α × Q × List α) → Prop :=
  Relation.ReflTransGen A.LetterStep

/-- A *sweep* `q₁ w ◁ ⊢_A^s w' q₂ ◁` (Definition 5(a), `DefCycle`): starting at the left end
in `q₁` on `w`, a sequence of letter-reading steps without visiting `◁` reaches a
configuration `(x, q₂, u)` with `u ∈ (τ(q₂))*` and remaining tape `x ++ u = w'`. -/
def Sweep {Q α : Type*} (A : NrNFAwtl Q α) (q₁ : Q) (w : List α) (q₂ : Q) (w' : List α) : Prop :=
  ∃ x u, A.LetterSteps ([], q₁, w) (x, q₂, u) ∧ (∀ b ∈ u, b ∈ A.tau q₂) ∧ x ++ u = w'

/-- A *cycle* `q₁ w ◁ ⊢_A^c q₃ w' ◁` (Definition 5(b), `DefCycle`): a sweep ending at `q₂`
with tape `w'` followed by an end-of-tape restart transition `q₃ ∈ δ(q₂, ◁)`. -/
def Cycle {Q α : Type*} (A : NrNFAwtl Q α) (q₁ : Q) (w : List α) (q₃ : Q) (w' : List α) : Prop :=
  ∃ q₂ S, A.Sweep q₁ w q₂ w' ∧ A.deltaEnd q₂ = .cont S ∧ q₃ ∈ S

/-- A word `w` is accepted by `A` if some initial state `q₀ ∈ I` reaches `accept`. -/
def Accepts {Q α : Type*} (A : NrNFAwtl Q α) (w : List α) : Prop :=
  ∃ q₀ ∈ A.init, A.Steps (.running [] q₀ w) .accept

/-- The language `L(A)` accepted by an `NrNFAwtl`. -/
def language {Q α : Type*} (A : NrNFAwtl Q α) : Language α :=
  { w | A.Accepts w }

/-- An `NrNFAwtl` is deterministic (`nrDFAwtl`, Definition 6) if `|I| = 1` and
`|δ(q, a)| ≤ 1` for all `q ∈ Q` and `a ∈ Σ ∪ {◁}`. -/
def IsDet {Q α : Type*} (A : NrNFAwtl Q α) : Prop :=
  (∃! q₀, q₀ ∈ A.init) ∧
    (∀ q a, (A.delta q a).Subsingleton) ∧
    (∀ q S, A.deltaEnd q = .cont S → S.Subsingleton)

/-- Characterization of `Sweep`. -/
theorem sweep_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₂ : Q} {w w' : List α} :
    A.Sweep q₁ w q₂ w' ↔
      ∃ x u, A.LetterSteps ([], q₁, w) (x, q₂, u) ∧ (∀ b ∈ u, b ∈ A.tau q₂) ∧ x ++ u = w' :=
  Iff.rfl

/-- Characterization of `Cycle`. -/
theorem cycle_iff {Q α : Type*} {A : NrNFAwtl Q α} {q₁ q₃ : Q} {w w' : List α} :
    A.Cycle q₁ w q₃ w' ↔
      ∃ q₂ S, A.Sweep q₁ w q₂ w' ∧ A.deltaEnd q₂ = .cont S ∧ q₃ ∈ S :=
  Iff.rfl

/-- Characterization of acceptance for an `NrNFAwtl`. -/
theorem accepts_iff {Q α : Type*} {A : NrNFAwtl Q α} {w : List α} :
    A.Accepts w ↔ ∃ q₀ ∈ A.init, A.Steps (.running [] q₀ w) .accept := Iff.rfl

/-- Membership in `A.language` is acceptance by `A`. -/
@[simp]
theorem mem_language_iff {Q α : Type*} {A : NrNFAwtl Q α} {w : List α} :
    w ∈ A.language ↔ A.Accepts w := Iff.rfl

/-- Characterization of determinism for an `NrNFAwtl`. -/
theorem isDet_iff {Q α : Type*} {A : NrNFAwtl Q α} :
    A.IsDet ↔
      (∃! q₀, q₀ ∈ A.init) ∧
        (∀ q a, (A.delta q a).Subsingleton) ∧
        (∀ q S, A.deltaEnd q = .cont S → S.Subsingleton) := Iff.rfl

/-- No step leaves `accept`. -/
theorem not_step_accept {Q α : Type*} {A : NrNFAwtl Q α} {c : Config Q α} :
    ¬ A.Step .accept c := by
  intro h; cases h

/-- No step leaves `reject`. -/
theorem not_step_reject {Q α : Type*} {A : NrNFAwtl Q α} {c : Config Q α} :
    ¬ A.Step .reject c := by
  intro h; cases h

/-- Case-analysis principle for a single `NrNFAwtl` step from a running configuration. -/
theorem Step.cases_running {Q α : Type*} {A : NrNFAwtl Q α} {x : List α} {q : Q} {w : List α}
    {c : Config Q α} (h : A.Step (.running x q w) c) :
    (∃ q' u v a, w = u ++ a :: v ∧ (∀ b ∈ u, b ∈ A.tau q) ∧ a ∉ A.tau q ∧
      q' ∈ A.delta q a ∧ c = .running (x ++ u) q' v) ∨
    (∃ u v a, w = u ++ a :: v ∧ (∀ b ∈ u, b ∈ A.tau q) ∧ a ∉ A.tau q ∧
      A.delta q a = ∅ ∧ c = .reject) ∨
    (∃ q' S, (∀ b ∈ w, b ∈ A.tau q) ∧ A.deltaEnd q = .cont S ∧ q' ∈ S ∧
      c = .running [] q' (x ++ w)) ∨
    ((∀ b ∈ w, b ∈ A.tau q) ∧ A.deltaEnd q = .accept ∧ c = .accept) ∨
    ((∀ b ∈ w, b ∈ A.tau q) ∧ A.deltaEnd q = .cont ∅ ∧ c = .reject) := by
  generalize hc₁ : Config.running x q w = c₁ at h
  cases h with
  | read hu ha hq' => cases hc₁; exact Or.inl ⟨_, _, _, _, rfl, hu, ha, hq', rfl⟩
  | rejectLetter hu ha hδ => cases hc₁; exact Or.inr (Or.inl ⟨_, _, _, rfl, hu, ha, hδ, rfl⟩)
  | restart hw hEnd hq' => cases hc₁; exact Or.inr (Or.inr (Or.inl ⟨_, _, hw, hEnd, hq', rfl⟩))
  | acceptEnd hw hEnd => cases hc₁; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hEnd, rfl⟩)))
  | rejectEnd hw hEnd => cases hc₁; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hEnd, rfl⟩)))

/-- Every letter step lifts to a full step. -/
theorem LetterStep.toStep {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterStep s₁ s₂) :
    A.Step (.running s₁.1 s₁.2.1 s₁.2.2) (.running s₂.1 s₂.2.1 s₂.2.2) := by
  cases h with
  | read hu ha hq' => exact .read hu ha hq'

/-- Every multi-step letter-reading computation lifts to `Steps`. -/
theorem LetterSteps.toSteps {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterSteps s₁ s₂) :
    A.Steps (.running s₁.1 s₁.2.1 s₁.2.2) (.running s₂.1 s₂.2.1 s₂.2.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.toStep

/-- A cycle lifts to a multi-step computation `q₁ w ◁ ⊢_A* q₃ w' ◁`. -/
theorem Cycle.toSteps {Q α : Type*} {A : NrNFAwtl Q α}
    {q₁ q₃ : Q} {w w' : List α} (h : A.Cycle q₁ w q₃ w') :
    A.Steps (.running [] q₁ w) (.running [] q₃ w') := by
  obtain ⟨q₂, S, ⟨x, u, hls, hu, rfl⟩, hEnd, hq₃⟩ := h
  exact hls.toSteps.tail (.restart hu hEnd hq₃)

/-- A sweep followed by an accept action yields an accepting multi-step computation. -/
theorem Sweep.toAcceptSteps {Q α : Type*} {A : NrNFAwtl Q α}
    {q₁ q₂ : Q} {w w' : List α} (h : A.Sweep q₁ w q₂ w') (hEnd : A.deltaEnd q₂ = .accept) :
    A.Steps (.running [] q₁ w) .accept := by
  obtain ⟨x, u, hls, hu, _⟩ := h
  exact hls.toSteps.tail (.acceptEnd hu hEnd)

/-- Each letter step strictly decreases the total tape length by `1` and strictly decreases
the unread suffix length. -/
theorem LetterStep.length_eq {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterStep s₁ s₂) :
    (s₂.1 ++ s₂.2.2).length + 1 = (s₁.1 ++ s₁.2.2).length ∧ s₂.2.2.length < s₁.2.2.length := by
  cases h with
  | read _ _ _ =>
    simp only [List.length_append, List.length_cons]
    omega

/-- Multi-step letter reading never increases total tape length. -/
theorem LetterSteps.length_le {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterSteps s₁ s₂) :
    (s₂.1 ++ s₂.2.2).length ≤ (s₁.1 ++ s₁.2.2).length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have h2 := hstep.length_eq.1
    omega

/-- A sweep never increases tape length. -/
theorem Sweep.length_le {Q α : Type*} {A : NrNFAwtl Q α}
    {q₁ q₂ : Q} {w w' : List α} (h : A.Sweep q₁ w q₂ w') :
    w'.length ≤ w.length := by
  obtain ⟨x, u, hls, _, rfl⟩ := h
  simpa using hls.length_le

/-- A cycle never increases tape length. -/
theorem Cycle.length_le {Q α : Type*} {A : NrNFAwtl Q α}
    {q₁ q₃ : Q} {w w' : List α} (h : A.Cycle q₁ w q₃ w') :
    w'.length ≤ w.length := by
  obtain ⟨_, _, hsw, _, _⟩ := h
  exact hsw.length_le

/-- Prepending a prefix `p` to the already-scanned `left` tape commutes with letter steps. -/
theorem LetterStep.prepend_left {Q α : Type*} {A : NrNFAwtl Q α} (p : List α)
    {s₁ s₂ : List α × Q × List α} (h : A.LetterStep s₁ s₂) :
    A.LetterStep (p ++ s₁.1, s₁.2.1, s₁.2.2) (p ++ s₂.1, s₂.2.1, s₂.2.2) := by
  cases h with
  | @read q q' x u v a hu ha hq' =>
    simpa [List.append_assoc] using LetterStep.read (x := p ++ x) hu ha hq'

/-- Prepending a prefix `p` to `left` commutes with multi-step letter reading. -/
theorem LetterSteps.prepend_left {Q α : Type*} {A : NrNFAwtl Q α} (p : List α)
    {s₁ s₂ : List α × Q × List α} (h : A.LetterSteps s₁ s₂) :
    A.LetterSteps (p ++ s₁.1, s₁.2.1, s₁.2.2) (p ++ s₂.1, s₂.2.1, s₂.2.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.prepend_left p)

/-- Letter steps are invariant under dropping a common prefix from `left` (in particular,
letter steps depend only on `q` and `right`). -/
theorem LetterStep.exists_from_nil {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterStep s₁ s₂) :
    ∃ d, s₂.1 = s₁.1 ++ d ∧ A.LetterStep ([], s₁.2.1, s₁.2.2) (d, s₂.2.1, s₂.2.2) := by
  cases h with
  | read hu ha hq' =>
    refine ⟨_, rfl, ?_⟩
    simpa using LetterStep.read (x := []) hu ha hq'

/-- Multi-step letter reading starting from `s₁` shifts `left` by an appended factor. -/
theorem LetterSteps.exists_from_nil {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterSteps s₁ s₂) :
    ∃ d, s₂.1 = s₁.1 ++ d ∧ A.LetterSteps ([], s₁.2.1, s₁.2.2) (d, s₂.2.1, s₂.2.2) := by
  induction h with
  | refl => exact ⟨[], by simp, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨d₁, hd₁, h₁⟩ := ih
    obtain ⟨d₂, hd₂, h₂⟩ := hstep.exists_from_nil
    refine ⟨d₁ ++ d₂, by rw [hd₂, hd₁, List.append_assoc], ?_⟩
    exact h₁.tail (by simpa using h₂.prepend_left d₁)

/-- Every letter step produces a sublist of the tape. -/
theorem LetterStep.sublist {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterStep s₁ s₂) :
    (s₂.1 ++ s₂.2.2).Sublist (s₁.1 ++ s₁.2.2) := by
  cases h with
  | read _ _ _ =>
    rw [List.append_assoc]
    exact List.Sublist.append_left (List.Sublist.append_left (List.sublist_cons_self _ _) _) _

/-- Multi-step letter reading produces a sublist of the tape. -/
theorem LetterSteps.sublist {Q α : Type*} {A : NrNFAwtl Q α}
    {s₁ s₂ : List α × Q × List α} (h : A.LetterSteps s₁ s₂) :
    (s₂.1 ++ s₂.2.2).Sublist (s₁.1 ++ s₁.2.2) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ hstep ih => exact hstep.sublist.trans ih

/-- A sweep produces a sublist of the input word. -/
theorem Sweep.sublist {Q α : Type*} {A : NrNFAwtl Q α}
    {q₁ q₂ : Q} {w w' : List α} (h : A.Sweep q₁ w q₂ w') :
    w'.Sublist w := by
  obtain ⟨x, u, hls, _, rfl⟩ := h
  simpa using hls.sublist

/-- Determinism of `Step` for an `nrDFAwtl`. -/
theorem Step.det {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet)
    {c c₁ c₂ : Config Q α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | read hu₁ ha₁ hq₁ =>
    rename_i q q'₁ x u₁ v₁ a₁
    generalize hc : Config.running x q (u₁ ++ a₁ :: v₁) = c₀ at h₂
    cases h₂ with
    | read hu₂ ha₂ hq₂ =>
      injection hc with hx hq hEq
      subst hx hq
      obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hdet.2.1 _ _ hq₁ hq₂]
    | rejectLetter hu₂ ha₂ hδ =>
      injection hc with hx hq hEq
      subst hx hq
      obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hδ] at hq₁; exact hq₁.elim
    | restart hw _ _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | acceptEnd hw _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | rejectEnd hw _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
  | rejectLetter hu₁ ha₁ hδ₁ =>
    rename_i q x u₁ v₁ a₁
    generalize hc : Config.running x q (u₁ ++ a₁ :: v₁) = c₀ at h₂
    cases h₂ with
    | read hu₂ ha₂ hq₂ =>
      injection hc with hx hq hEq
      subst hx hq
      obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu₁ ha₁ hu₂ ha₂ hEq
      rw [hδ₁] at hq₂; exact hq₂.elim
    | rejectLetter _ _ _ => rfl
    | restart hw _ _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | acceptEnd hw _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
    | rejectEnd hw _ =>
      injection hc with hx hq hEq; subst hx hq; exact False.elim (ha₁ (hw _ (hEq ▸ by simp)))
  | restart hw₁ hEnd₁ hq₁ =>
    cases h₂ with
    | read _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | rejectLetter _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | restart _ hEnd₂ hq₂ =>
      rw [hEnd₁] at hEnd₂
      cases hEnd₂
      rw [hdet.2.2 _ _ hEnd₁ hq₁ hq₂]
    | acceptEnd _ hEnd₂ => rw [hEnd₁] at hEnd₂; cases hEnd₂
    | rejectEnd _ hEnd₂ =>
      rw [hEnd₁] at hEnd₂; cases hEnd₂; exact hq₁.elim
  | acceptEnd hw₁ hEnd₁ =>
    cases h₂ with
    | read _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | rejectLetter _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | restart _ hEnd₂ _ => rw [hEnd₁] at hEnd₂; cases hEnd₂
    | acceptEnd _ _ => rfl
    | rejectEnd _ hEnd₂ => rw [hEnd₁] at hEnd₂; cases hEnd₂
  | rejectEnd hw₁ hEnd₁ =>
    cases h₂ with
    | read _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | rejectLetter _ ha₂ _ => exact False.elim (ha₂ (hw₁ _ (by simp)))
    | restart _ hEnd₂ hq₂ =>
      rw [hEnd₁] at hEnd₂; cases hEnd₂; exact hq₂.elim
    | acceptEnd _ hEnd₂ => rw [hEnd₁] at hEnd₂; cases hEnd₂
    | rejectEnd _ _ => rfl

/-- From any active configuration, at least one step is always possible. -/
theorem exists_step_running {Q α : Type*} (A : NrNFAwtl Q α) (x : List α) (q : Q) (w : List α) :
    ∃ c, A.Step (.running x q w) c := by
  classical
  rcases NFAwtl.exists_all_or_split (A.tau q) w with hall | ⟨u, a, v, rfl, hu, ha⟩
  · cases hEnd : A.deltaEnd q with
    | accept => exact ⟨.accept, .acceptEnd hall hEnd⟩
    | cont S =>
      by_cases hS : S = ∅
      · subst hS; exact ⟨.reject, .rejectEnd hall hEnd⟩
      · obtain ⟨q', hq'⟩ := Set.nonempty_iff_ne_empty.mpr hS
        exact ⟨.running [] q' (x ++ w), .restart hall hEnd hq'⟩
  · by_cases hδ : A.delta q a = ∅
    · exact ⟨.reject, .rejectLetter hu ha hδ⟩
    · obtain ⟨q', hq'⟩ := Set.nonempty_iff_ne_empty.mpr hδ
      exact ⟨.running (x ++ u) q' v, .read hu ha hq'⟩

/-- In a deterministic `NrNFAwtl`, if `c ⊢* c₁` and `c ⊢* c₂` where `c₂` is halting
(`accept` or `reject`), then `c₁ ⊢* c₂`. -/
theorem Steps.det_to_halting {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet)
    {c c₁ c₂ : Config Q α} (h₁ : A.Steps c c₁) (h₂ : A.Steps c c₂)
    (hhalt : ∀ c', ¬ A.Step c₂ c') : A.Steps c₁ c₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact h₂
  | head hstep _ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (hhalt _ hstep)
    | head hstep' hrest =>
      have heq := hstep.det hdet hstep'
      subst heq
      exact ih hrest

/-- Every accepting computation from `running [] q w` decomposes into zero or more cycles
followed by a final accepting sweep. -/
theorem steps_accept_iff_cycles {Q α : Type*} (A : NrNFAwtl Q α) (q : Q) (w : List α) :
    A.Steps (.running [] q w) .accept ↔
      ∃ q' w' qf wf, Relation.ReflTransGen (fun p₁ p₂ => A.Cycle p₁.1 p₁.2 p₂.1 p₂.2)
          (q, w) (q', w') ∧ A.Sweep q' w' qf wf ∧ A.deltaEnd qf = .accept := by
  constructor
  · intro h
    suffices ∀ x q w, A.Steps (.running x q w) .accept →
        ∃ q₁ x₁ u₁, A.LetterSteps (x, q, w) (x₁, q₁, u₁) ∧ (∀ b ∈ u₁, b ∈ A.tau q₁) ∧
          (A.deltaEnd q₁ = .accept ∨
            ∃ q₂ S, A.deltaEnd q₁ = .cont S ∧ q₂ ∈ S ∧
              ∃ q' w' qf wf,
                Relation.ReflTransGen (fun p₁ p₂ => A.Cycle p₁.1 p₁.2 p₂.1 p₂.2)
                  (q₂, x₁ ++ u₁) (q', w') ∧ A.Sweep q' w' qf wf ∧ A.deltaEnd qf = .accept) by
      obtain ⟨q₁, x₁, u₁, hls, hu, hcase⟩ := this [] q w h
      rcases hcase with hEnd | ⟨q₂, S, hEnd, hq₂, q', w', qf, wf, hcycs, hsw, hacc⟩
      · exact ⟨q, w, q₁, x₁ ++ u₁, .refl, ⟨x₁, u₁, hls, hu, rfl⟩, hEnd⟩
      · refine ⟨q', w', qf, wf, .head ?_ hcycs, hsw, hacc⟩
        exact ⟨q₁, S, ⟨x₁, u₁, hls, hu, rfl⟩, hEnd, hq₂⟩
    intro x q w hsteps
    generalize hc : Config.running x q w = c at hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on generalizing x q w with
    | refl => cases hc
    | head hstep hrest ih =>
      subst hc
      cases hstep with
      | read hu ha' hq' =>
        obtain ⟨q₁, x₁, u₁, hls, hu₁, hcase⟩ := ih _ _ _ rfl
        exact ⟨q₁, x₁, u₁, .head (.read hu ha' hq') hls, hu₁, hcase⟩
      | rejectLetter _ _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      | restart hw hEnd hq' =>
        obtain ⟨q₁, x₁, u₁, hls, hu₁, hcase⟩ := ih _ _ _ rfl
        refine ⟨q, x, w, .refl, hw, Or.inr ⟨_, _, hEnd, hq', ?_⟩⟩
        rcases hcase with hEnd₁ | ⟨q₂, S₂, hEnd₁, hq₂, q', w', qf, wf, hcycs, hsw, hacc⟩
        · exact ⟨_, _, q₁, x₁ ++ u₁, .refl, ⟨x₁, u₁, hls, hu₁, rfl⟩, hEnd₁⟩
        · exact ⟨q', w', qf, wf, .head ⟨q₁, S₂, ⟨x₁, u₁, hls, hu₁, rfl⟩, hEnd₁, hq₂⟩ hcycs,
            hsw, hacc⟩
      | acceptEnd hw hEnd =>
        exact ⟨q, x, w, .refl, hw, Or.inl hEnd⟩
      | rejectEnd _ _ =>
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
  · rintro ⟨q', w', qf, wf, hcycs, hsw, hacc⟩
    have h1 : ∀ {p₁ p₂ : Q × List α},
        Relation.ReflTransGen (fun a b => A.Cycle a.1 a.2 b.1 b.2) p₁ p₂ →
        A.Steps (.running [] p₁.1 p₁.2) (.running [] p₂.1 p₂.2) := by
      intro p₁ p₂ hc
      induction hc with
      | refl => exact .refl
      | tail _ hcyc ih => exact ih.trans hcyc.toSteps
    exact (h1 hcycs).trans (hsw.toAcceptSteps hacc)

/-- Transport an `NrNFAwtl` along a state equivalence `e : Q ≃ Q'`. -/
def mapStates {Q Q' α : Type*} (A : NrNFAwtl Q α) (e : Q ≃ Q') : NrNFAwtl Q' α where
  tau q' := A.tau (e.symm q')
  init := e '' A.init
  delta q' a := e '' A.delta (e.symm q') a
  deltaEnd q' := (A.deltaEnd (e.symm q')).map e
  translucent_delta q' a ha := by
    rw [A.translucent_delta (e.symm q') a ha, Set.image_empty]

private def mapConfig {Q Q' α : Type*} (f : Q → Q') : Config Q α → Config Q' α
  | .running x q w => .running x (f q) w
  | .accept => .accept
  | .reject => .reject

/-- Transporting an `NrNFAwtl` along a state equivalence preserves its language. -/
theorem mapStates_language {Q Q' α : Type*} (A : NrNFAwtl Q α) (e : Q ≃ Q') :
    (A.mapStates e).language = A.language := by
  have hfwd : ∀ {c₁ c₂ : Config Q α}, A.Steps c₁ c₂ →
      (A.mapStates e).Steps (mapConfig e c₁) (mapConfig e c₂) := by
    intro c₁ c₂ h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      cases hstep with
      | read hu ha hq' =>
        exact .read (by simpa [mapStates] using hu) (by simpa [mapStates] using ha)
          ⟨_, by simpa [mapStates] using hq', rfl⟩
      | rejectLetter hu ha hδ =>
        exact .rejectLetter (by simpa [mapStates] using hu) (by simpa [mapStates] using ha)
          (by simp [mapStates, hδ])
      | restart hw hEnd hq' =>
        exact .restart (by simpa [mapStates] using hw)
          (by simp [mapStates, hEnd, EndAction.map]) (Set.mem_image_of_mem e hq')
      | acceptEnd hw hEnd =>
        exact .acceptEnd (by simpa [mapStates] using hw)
          (by simp [mapStates, hEnd, EndAction.map])
      | rejectEnd hw hEnd =>
        exact .rejectEnd (by simpa [mapStates] using hw)
          (by simp [mapStates, hEnd, EndAction.map])
  have hbwd : ∀ {c₁ c₂ : Config Q' α}, (A.mapStates e).Steps c₁ c₂ →
      A.Steps (mapConfig e.symm c₁) (mapConfig e.symm c₂) := by
    intro c₁ c₂ h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      cases hstep with
      | read hu ha hq' =>
        rcases hq' with ⟨r, hr, rfl⟩
        rw [mapConfig, mapConfig, e.symm_apply_apply]
        exact .read hu ha hr
      | rejectLetter hu ha hδ =>
        exact .rejectLetter hu ha (by
          ext r; simp only [Set.mem_empty_iff_false, iff_false]
          intro hr
          have : e r ∈ (∅ : Set Q') := hδ ▸ ⟨r, hr, rfl⟩
          exact this)
      | @restart q₁ q₂ x w S hw hEnd hq' =>
        simp only [mapStates] at hEnd
        cases hA : A.deltaEnd (e.symm q₁) with
        | accept => rw [hA] at hEnd; simp [EndAction.map] at hEnd
        | cont S₀ =>
          rw [hA] at hEnd
          simp only [EndAction.map, EndAction.cont.injEq] at hEnd
          subst hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          rw [mapConfig, mapConfig, e.symm_apply_apply]
          exact .restart hw hA hr
      | @acceptEnd q₁ x w hw hEnd =>
        simp only [mapStates] at hEnd
        cases hA : A.deltaEnd (e.symm q₁) with
        | accept => exact .acceptEnd hw hA
        | cont S₀ => rw [hA] at hEnd; simp [EndAction.map] at hEnd
      | @rejectEnd q₁ x w hw hEnd =>
        simp only [mapStates] at hEnd
        cases hA : A.deltaEnd (e.symm q₁) with
        | accept => rw [hA] at hEnd; simp [EndAction.map] at hEnd
        | cont S₀ =>
          rw [hA] at hEnd
          simp only [EndAction.map, EndAction.cont.injEq] at hEnd
          have hS₀ : S₀ = ∅ := by
            ext r; simp only [Set.mem_empty_iff_false, iff_false]
            intro hr
            have : e r ∈ (∅ : Set Q') := hEnd ▸ ⟨r, hr, rfl⟩
            exact this
          subst hS₀
          exact .rejectEnd hw hA
  ext w
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, hsteps⟩
    refine ⟨q, hq, ?_⟩
    have := hbwd hsteps
    simpa [mapConfig, e.symm_apply_apply] using this
  · rintro ⟨q, hq, hsteps⟩
    exact ⟨e q, ⟨q, hq, rfl⟩, hfwd hsteps⟩

/-- Transporting an `NrNFAwtl` along a state equivalence preserves determinism. -/
theorem mapStates_isDet {Q Q' α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) (e : Q ≃ Q') :
    (A.mapStates e).IsDet := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨e q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg e (huniq q hq)
  · intro q' a x hx y hy
    rcases hx with ⟨r₁, hr₁, rfl⟩
    rcases hy with ⟨r₂, hr₂, rfl⟩
    exact congrArg e (hdet.2.1 _ _ hr₁ hr₂)
  · intro q' S hEnd x hx y hy
    simp only [mapStates] at hEnd
    cases hA : A.deltaEnd (e.symm q') with
    | accept => simp [hA, EndAction.map] at hEnd
    | cont S₀ =>
      rw [hA] at hEnd
      simp only [EndAction.map, EndAction.cont.injEq] at hEnd
      subst hEnd
      rcases hx with ⟨r₁, hr₁, rfl⟩
      rcases hy with ⟨r₂, hr₂, rfl⟩
      exact congrArg e (hdet.2.2 _ _ hA hr₁ hr₂)

end NrNFAwtl

/-- The class `L(nrNFAwtl)` of languages accepted by finite-state `NrNFAwtl`s over `α`. -/
def InNrNFAwtl {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : NrNFAwtl Q α), A.language = L

/-- The class `L(nrDFAwtl)` of languages accepted by finite-state `nrDFAwtl`s over `α`. -/
def InNrDFAwtl {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : NrNFAwtl Q α), A.IsDet ∧ A.language = L

/-- Characterization of `InNrNFAwtl`. -/
theorem inNrNFAwtl_iff {α : Type*} {L : Language α} :
    InNrNFAwtl L ↔ ∃ (Q : Type) (_ : Finite Q) (A : NrNFAwtl Q α), A.language = L := Iff.rfl

/-- Characterization of `InNrDFAwtl`. -/
theorem inNrDFAwtl_iff {α : Type*} {L : Language α} :
    InNrDFAwtl L ↔ ∃ (Q : Type) (_ : Finite Q) (A : NrNFAwtl Q α), A.IsDet ∧ A.language = L :=
  Iff.rfl

/-- Any finite-state `NrNFAwtl` (in any universe) witnesses `InNrNFAwtl`. -/
theorem inNrNFAwtl_of_finite {Q α : Type*} [Finite Q] (A : NrNFAwtl Q α) :
    InNrNFAwtl A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, A.mapStates e, A.mapStates_language e⟩

/-- Any finite-state deterministic `NrNFAwtl` (in any universe) witnesses `InNrDFAwtl`. -/
theorem inNrDFAwtl_of_finite {Q α : Type*} [Finite Q] (A : NrNFAwtl Q α) (hdet : A.IsDet) :
    InNrDFAwtl A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, A.mapStates e, A.mapStates_isDet hdet e, A.mapStates_language e⟩

/-- Every `nrDFAwtl` language is an `nrNFAwtl` language. -/
theorem inNrDFAwtl_subset_inNrNFAwtl {α : Type*} {L : Language α} (h : InNrDFAwtl L) :
    InNrNFAwtl L := by
  obtain ⟨Q, hQ, A, _, rfl⟩ := h
  exact ⟨Q, hQ, A, rfl⟩

/-! ## Word Shuffle and Disjoint Shuffle -/

/-- `IsShuffle u v w` holds when `w` is an interleaving (shuffle) of `u` and `v`. -/
inductive IsShuffle {α : Type*} : List α → List α → List α → Prop where
  /-- The empty word is a shuffle of two empty words. -/
  | nil : IsShuffle [] [] []
  /-- Take the next letter from the left word. -/
  | left {a : α} {u v w : List α} : IsShuffle u v w → IsShuffle (a :: u) v (a :: w)
  /-- Take the next letter from the right word. -/
  | right {b : α} {u v w : List α} : IsShuffle u v w → IsShuffle u (b :: v) (b :: w)

/-- Shuffle of two languages over the same alphabet: `sh(L₁, L₂)`. -/
def shuffleLang {α : Type*} (L₁ L₂ : Language α) : Language α :=
  { w | ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w }

/-- Membership characterization for `shuffleLang`. -/
theorem mem_shuffleLang_iff {α : Type*} {L₁ L₂ : Language α} {w : List α} :
    w ∈ shuffleLang L₁ L₂ ↔ ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w := Iff.rfl

/-- Disjoint shuffle of languages `L₁` over `α` and `L₂` over `β`, formed over `α ⊕ β`. -/
def disjointShuffle {α β : Type*} (L₁ : Language α) (L₂ : Language β) :
    Language (α ⊕ β) :=
  shuffleLang { w | ∃ u ∈ L₁, w = u.map Sum.inl } { w | ∃ v ∈ L₂, w = v.map Sum.inr }

/-- Over `α ⊕ β`, a word `w` is a shuffle of `u.map Sum.inl` and `v.map Sum.inr` iff its
left and right projections equal `u` and `v`. -/
theorem isShuffle_sum_iff {α β : Type*} {u : List α} {v : List β} {w : List (α ⊕ β)} :
    IsShuffle (u.map Sum.inl) (v.map Sum.inr) w ↔
      w.filterMap Sum.getLeft? = u ∧ w.filterMap Sum.getRight? = v := by
  constructor
  · intro h
    generalize hu : u.map Sum.inl = u' at h
    generalize hv : v.map Sum.inr = v' at h
    induction h generalizing u v with
    | nil =>
      cases u <;> cases v <;> simp_all
    | left _ ih =>
      cases u with
      | nil => simp at hu
      | cons a u =>
        simp only [List.map_cons, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨h₁, h₂⟩ := ih rfl hv
        simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, h₁, h₂, and_self]
    | right _ ih =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.map_cons, List.cons.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨h₁, h₂⟩ := ih hu rfl
        simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, h₁, h₂, and_self]
  · rintro ⟨rfl, rfl⟩
    induction w with
    | nil => exact .nil
    | cons x xs ih =>
      cases x with
      | inl a =>
        simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.map_cons]
        exact .left ih
      | inr b =>
        simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.map_cons]
        exact .right ih

/-- Projection characterization of `disjointShuffle`. -/
theorem mem_disjointShuffle_iff {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    {w : List (α ⊕ β)} :
    w ∈ disjointShuffle L₁ L₂ ↔
      w.filterMap Sum.getLeft? ∈ L₁ ∧ w.filterMap Sum.getRight? ∈ L₂ := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hsh⟩
    obtain ⟨rfl, rfl⟩ := isShuffle_sum_iff.mp hsh
    exact ⟨hu, hv⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, ⟨_, h₁, rfl⟩, _, ⟨_, h₂, rfl⟩, isShuffle_sum_iff.mpr ⟨rfl, rfl⟩⟩

end Papers.arxiv_2208_14729
