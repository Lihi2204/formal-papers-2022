module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "Quasi-deterministic 5' -> 3'
   Watson-Crick Automata", arXiv:2208.14730, https://arxiv.org/abs/2208.14730, DOI:
   https://doi.org/10.4204/EPTCS.367.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Option

/-!
# Quasi-Deterministic Finite Automata

This module formalizes Section 2 (finite automata definitions) and Section 3
("On quasi-deterministic finite automata") of Benedek Nagy,
*Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`).

## Main definitions

* `Papers.arxiv_2208_14730.FiniteAutomaton`: a single-start NFA with $\lambda$-transitions
  ($\text{NFA}+\lambda$), bridged to Mathlib's `εNFA`.
* `Papers.arxiv_2208_14730.PartialDFA`: a finite automaton with a possibly partially defined
  deterministic transition function `Q → T → Option Q`.
* `Papers.arxiv_2208_14730.FiniteAutomaton.IsLambdaFree`, `IsDeterministic`,
  `IsStateDeterministic`, `IsQuasiDeterministic`: determinism variants for finite automata.
* `Papers.arxiv_2208_14730.binaryIntAutomaton`: Example 1 (`ex1`), a quasi-deterministic finite
  automaton over `{+, -, 0, 1}` accepting binary integers that is neither deterministic nor
  state-deterministic.

## Main results

* `isDeterministic_of_isQuasiDeterministic_of_isLambdaFree` and
  `PartialDFA.toFiniteAutomaton_isQuasiDeterministic`: Section 3, Proposition 1.
* `isQuasiDeterministic_of_isStateDeterministic`: Section 3, Proposition 2.
* `binaryIntAutomaton_isQuasiDeterministic`, `binaryIntAutomaton_not_isDeterministic`,
  `binaryIntAutomaton_not_isStateDeterministic`, `binaryIntAutomaton_language`: Example 1 (`ex1`).
* `quasiDet_state_partition`: Section 3, Lemma 1 ($Q = Q_d \cup Q_s$, $Q_d \cap Q_s = \emptyset$).
* `qDFALang_eq_regLang`: quasi-deterministic finite automata characterize `Language.IsRegular`.
-/

public section

namespace Papers.arxiv_2208_14730

universe u v

/-- A finite automaton with $\lambda$-transitions ($\text{NFA}+\lambda$), represented as a
5-tuple $(T, Q, q_0, F, \delta)$ with $\delta : Q \times (T \cup \{\lambda\}) \to 2^Q$.
Finiteness of `Q` is supplied as a typeclass hypothesis on language-level results. -/
@[ext]
structure FiniteAutomaton (T : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting (final) states `F`. -/
  accept : Set Q
  /-- Transition mapping `δ : Q → Option T → Set Q`, where `none` represents `λ`. -/
  step : Q → Option T → Set Q

/-- A deterministic finite automaton with a possibly partially defined transition function
`δ : Q × T → Option Q` (Section 2, `main.tex:119`). -/
@[ext]
structure PartialDFA (T : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting (final) states `F`. -/
  accept : Set Q
  /-- Partial transition function `δ : Q → T → Option Q`. -/
  step : Q → T → Option Q

namespace FiniteAutomaton

variable {T : Type u} {Q : Type v}

/-- One configuration step `(q, w) ⇒ (q', u)` of a finite automaton `A`:
either a `λ`-transition `(q, u) ⇒ (q', u)` with `q' ∈ A.step q none`,
or a letter-reading transition `(q, a :: u) ⇒ (q', u)` with `q' ∈ A.step q (some a)`. -/
inductive Step (A : FiniteAutomaton T Q) : Q × List T → Q × List T → Prop
  | eps {q q' : Q} {u : List T} (h : q' ∈ A.step q none) :
      Step A (q, u) (q', u)
  | char {q q' : Q} {a : T} {u : List T} (h : q' ∈ A.step q (some a)) :
      Step A (q, a :: u) (q', u)

/-- Reflexive and transitive closure `⇒*` of `Step`. -/
abbrev Reaches (A : FiniteAutomaton T Q) : Q × List T → Q × List T → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by a finite automaton `A`: words `w` such that
`(A.start, w) ⇒* (qF, [])` for some `qF ∈ A.accept`. -/
def language (A : FiniteAutomaton T Q) : Language T :=
  {w : List T | ∃ qF ∈ A.accept, A.Reaches (A.start, w) (qF, [])}

/-- Membership characterization for `FiniteAutomaton.language`. -/
theorem mem_language_iff (A : FiniteAutomaton T Q) (w : List T) :
    w ∈ A.language ↔ ∃ qF ∈ A.accept, A.Reaches (A.start, w) (qF, []) :=
  Iff.rfl

/-- Bridge from `FiniteAutomaton` to Mathlib's `εNFA`. -/
@[expose, simps]
def toEpsilonNFA (A : FiniteAutomaton T Q) : εNFA T Q where
  step := A.step
  start := {A.start}
  accept := A.accept

private lemma reaches_eps_of_mem_εClosure (A : FiniteAutomaton T Q) {S : Set Q} {q' : Q}
    (hq' : q' ∈ A.toEpsilonNFA.εClosure S) (w : List T) :
    ∃ q ∈ S, A.Reaches (q, w) (q', w) := by
  induction hq' using εNFA.εClosure_induction with
  | base x hx => exact ⟨x, hx, Relation.ReflTransGen.refl⟩
  | step x y hyx _ ih =>
    obtain ⟨q, hqS, hreach⟩ := ih
    exact ⟨q, hqS, hreach.tail (Step.eps hyx)⟩

private lemma foldl_stepSet_mono (A : FiniteAutomaton T Q) (l : List T)
    {S₁ S₂ : Set Q} (hS : S₁ ⊆ S₂) :
    List.foldl A.toEpsilonNFA.stepSet S₁ l ⊆ List.foldl A.toEpsilonNFA.stepSet S₂ l := by
  induction l generalizing S₁ S₂ with
  | nil => exact hS
  | cons d l' ih =>
    apply ih
    intro z hz
    simp only [εNFA.stepSet, Set.mem_iUnion] at hz ⊢
    obtain ⟨s, hs, hzs⟩ := hz
    exact ⟨s, hS hs, hzs⟩

private lemma mem_evalFrom_of_reaches (A : FiniteAutomaton T Q) {q q' : Q} {w : List T}
    (h : A.Reaches (q, w) (q', [])) :
    q' ∈ A.toEpsilonNFA.evalFrom {q} w := by
  have aux : ∀ c₁ c₂ : Q × List T, A.Reaches c₁ c₂ → c₂.2 = [] →
      c₂.1 ∈ A.toEpsilonNFA.evalFrom {c₁.1} c₁.2 := by
    intro c₁ c₂ h' hc₂
    induction h' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [hc₂]
      simp only [εNFA.evalFrom_nil]
      exact εNFA.subset_εClosure _ _ rfl
    | @head a b hab _ ih =>
      rcases a with ⟨q₁, w₁⟩
      rcases b with ⟨q₂, w₂⟩
      cases hab with
      | eps hstep =>
        have hmem : q₂ ∈ A.toEpsilonNFA.εClosure {q₁} :=
          εNFA.mem_εClosure_of_mem_step _ hstep (εNFA.subset_εClosure _ _ rfl)
        have hcl : A.toEpsilonNFA.εClosure {q₂} ⊆ A.toEpsilonNFA.εClosure {q₁} :=
          εNFA.εClosure_min _ (Set.singleton_subset_iff.mpr hmem)
            (fun _ h1 _ h2 ↦ εNFA.mem_εClosure_of_mem_step _ h2 h1)
        exact foldl_stepSet_mono A w₁ hcl ih
      | @char _ _ ch _ hstep =>
        have hsub : A.toEpsilonNFA.εClosure {q₂} ⊆
            A.toEpsilonNFA.stepSet (A.toEpsilonNFA.εClosure {q₁}) ch := by
          intro y hy
          simp only [εNFA.stepSet, Set.mem_iUnion]
          refine ⟨q₁, εNFA.subset_εClosure _ _ rfl, ?_⟩
          exact εNFA.εClosure_min _ (Set.singleton_subset_iff.mpr
            (εNFA.subset_εClosure _ _ hstep))
            (fun _ h1 _ h2 ↦ εNFA.mem_εClosure_of_mem_step _ h2 h1) hy
        exact foldl_stepSet_mono A w₂ hsub ih
  exact aux (q, w) (q', []) h rfl

private lemma reaches_of_mem_evalFrom (A : FiniteAutomaton T Q) (w : List T) :
    ∀ {S : Set Q} {q' : Q}, q' ∈ A.toEpsilonNFA.evalFrom S w →
      ∃ q ∈ S, A.Reaches (q, w) (q', []) := by
  induction w with
  | nil =>
    intro S q' hq'
    simp only [εNFA.evalFrom_nil] at hq'
    exact reaches_eps_of_mem_εClosure A hq' []
  | cons a u ih =>
    intro S q' hq'
    have hfold : List.foldl A.toEpsilonNFA.stepSet (A.toEpsilonNFA.εClosure S) (a :: u) =
        A.toEpsilonNFA.evalFrom (A.toEpsilonNFA.stepSet (A.toEpsilonNFA.εClosure S) a) u := by
      have hcl : A.toEpsilonNFA.εClosure (A.toEpsilonNFA.stepSet (A.toEpsilonNFA.εClosure S) a) =
          A.toEpsilonNFA.stepSet (A.toEpsilonNFA.εClosure S) a := by
        apply Set.Subset.antisymm
        · refine εNFA.εClosure_min _ Set.Subset.rfl ?_
          intro x hx y hyx
          simp only [εNFA.stepSet, Set.mem_iUnion] at hx ⊢
          obtain ⟨s, hs, hxs⟩ := hx
          exact ⟨s, hs, εNFA.mem_εClosure_of_mem_step _ hyx hxs⟩
        · exact εNFA.subset_εClosure _ _
      simp only [εNFA.evalFrom, List.foldl_cons, hcl]
    rw [εNFA.evalFrom, hfold] at hq'
    obtain ⟨r, hr, hru⟩ := ih hq'
    simp only [εNFA.stepSet, Set.mem_iUnion] at hr
    obtain ⟨s, hs, hrs⟩ := hr
    obtain ⟨q, hqS, hqs⟩ := reaches_eps_of_mem_εClosure A hs (a :: u)
    obtain ⟨t, ht, htr⟩ := reaches_eps_of_mem_εClosure A hrs u
    exact ⟨q, hqS, (hqs.tail (Step.char ht)).trans (htr.trans hru)⟩

/-- The language of `A` agrees with Mathlib's `εNFA.accepts` for `A.toEpsilonNFA`. -/
theorem language_eq_toEpsilonNFA_accepts (A : FiniteAutomaton T Q) :
    A.language = A.toEpsilonNFA.accepts := by
  ext w
  constructor
  · rintro ⟨qF, hqF, hreach⟩
    exact ⟨qF, hqF, mem_evalFrom_of_reaches A hreach⟩
  · rintro ⟨qF, hqF, heval⟩
    obtain ⟨q, hq, hreach⟩ := reaches_of_mem_evalFrom A w heval
    have hqeq : q = A.start := hq
    subst hqeq
    exact ⟨qF, hqF, hreach⟩

/-- `A` is $\lambda$-transition free (`NFA`) if `A.step q none = ∅` for all `q`. -/
def IsLambdaFree (A : FiniteAutomaton T Q) : Prop :=
  ∀ q : Q, A.step q none = ∅

/-- `A` is deterministic (partial `DFA`) if it is $\lambda$-transition free and for every state `q`
and input symbol `a`, there is at most one target state in `A.step q (some a)`. -/
def IsDeterministic (A : FiniteAutomaton T Q) : Prop :=
  A.IsLambdaFree ∧ ∀ (q : Q) (a : T), (A.step q (some a)).Subsingleton

/-- `A` is state-deterministic (`sD`) if from every state `q`, all outgoing transitions go to
the same target state (Section 2, `main.tex:200-202`). -/
def IsStateDeterministic (A : FiniteAutomaton T Q) : Prop :=
  ∀ (q p r : Q) (x y : Option T), p ∈ A.step q x → r ∈ A.step q y → p = r

/-- `A` is quasi-deterministic (`qD`) if for every configuration `(q, w)`, all one-step
continuations lead to the same state (Section 2, `main.tex:205-208`). -/
def IsQuasiDeterministic (A : FiniteAutomaton T Q) : Prop :=
  ∀ (q p r : Q) (w u v : List T),
    A.Step (q, w) (p, u) → A.Step (q, w) (r, v) → p = r

/-- **Section 3, Proposition 1 (part 1)** (`main.tex:225-232`):
Every $\lambda$-transition free quasi-deterministic NFA is deterministic. -/
theorem isDeterministic_of_isQuasiDeterministic_of_isLambdaFree
    (A : FiniteAutomaton T Q) (hlf : A.IsLambdaFree) (hqd : A.IsQuasiDeterministic) :
    A.IsDeterministic := by
  refine ⟨hlf, fun q a p hp r hr ↦ ?_⟩
  exact hqd q p r [a] [] [] (Step.char hp) (Step.char hr)

/-- **Section 3, Proposition 2** (`main.tex:236-241`):
Every state-deterministic finite automaton ($\text{NFA}+\lambda$) is quasi-deterministic. -/
theorem isQuasiDeterministic_of_isStateDeterministic
    (A : FiniteAutomaton T Q) (hsd : A.IsStateDeterministic) :
    A.IsQuasiDeterministic := by
  intro q p r w u v hp hr
  cases hp with
  | eps h1 =>
    cases hr with
    | eps h2 => exact hsd q p r none none h1 h2
    | char h2 => exact hsd q p r none (some _) h1 h2
  | char h1 =>
    cases hr with
    | eps h2 => exact hsd q p r (some _) none h1 h2
    | char h2 => exact hsd q p r (some _) (some _) h1 h2

/-- Deterministic states `Q_d` in Lemma 1 (`main.tex:274`): states with no `λ`-transitions
and at most one target state per input symbol. -/
def stateSetDet (A : FiniteAutomaton T Q) : Set Q :=
  {q : Q | A.step q none = ∅ ∧ ∀ a : T, (A.step q (some a)).Subsingleton}

/-- State-deterministic `λ`-states `Q_s` in Lemma 1 (`main.tex:275-276`): states with a unique
`λ`-transition target `p` such that every symbol transition from `q` also goes to `p`. -/
def stateSetStateDet (A : FiniteAutomaton T Q) : Set Q :=
  {q : Q | ∃ p : Q, A.step q none = {p} ∧ ∀ (a : T) (q' : Q), q' ∈ A.step q (some a) → q' = p}

/-- **Section 3, Lemma 1** (`main.tex:268-285`):
For any quasi-deterministic $\text{NFA}+\lambda$ automaton `A`, the state set `Q` is partitioned
into `Q_d` and `Q_s`, i.e., `Q_d ∪ Q_s = Set.univ` and `Disjoint Q_d Q_s`. -/
theorem quasiDet_state_partition (A : FiniteAutomaton T Q) (hqd : A.IsQuasiDeterministic) :
    A.stateSetDet ∪ A.stateSetStateDet = Set.univ ∧ Disjoint A.stateSetDet A.stateSetStateDet := by
  constructor
  · ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hne : (A.step q none).Nonempty
    · right
      obtain ⟨p, hp⟩ := hne
      refine ⟨p, ?_, fun a q' hq' ↦ ?_⟩
      · ext r
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hr ↦ hqd q r p [] [] [] (Step.eps hr) (Step.eps hp), fun hr ↦ hr ▸ hp⟩
      · exact hqd q q' p [a] [] [a] (Step.char hq') (Step.eps hp)
    · left
      rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨hne, fun a p hp r hr ↦ ?_⟩
      exact hqd q p r [a] [] [] (Step.char hp) (Step.char hr)
  · rw [Set.disjoint_left]
    rintro q ⟨hEmpty, _⟩ ⟨p, hSingle, _⟩
    have hp : p ∈ (∅ : Set Q) := hEmpty ▸ hSingle.symm ▸ Set.mem_singleton p
    exact hp

/-- Remark following Lemma 1 (`main.tex:287-288`): a quasi-deterministic finite automaton is
deterministic if and only if `Q_d = Set.univ`. -/
theorem isDeterministic_iff_stateSetDet_eq_univ (A : FiniteAutomaton T Q) :
    A.IsDeterministic ↔ A.stateSetDet = Set.univ := by
  constructor
  · rintro ⟨hlf, hdet⟩
    ext q
    simp only [stateSetDet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨hlf q, hdet q⟩
  · intro h
    refine ⟨fun q ↦ ?_, fun q a ↦ ?_⟩
    · have hq : q ∈ A.stateSetDet := h ▸ Set.mem_univ q
      exact hq.1
    · have hq : q ∈ A.stateSetDet := h ▸ Set.mem_univ q
      exact hq.2 a

/-- Remark following Lemma 1 (`main.tex:288-289`): if `Q_s = Set.univ`, then `A` is
state-deterministic. -/
theorem isStateDeterministic_of_stateSetStateDet_eq_univ (A : FiniteAutomaton T Q)
    (h : A.stateSetStateDet = Set.univ) :
    A.IsStateDeterministic := by
  intro q p r x y hp hr
  have hq : q ∈ A.stateSetStateDet := h ▸ Set.mem_univ q
  obtain ⟨t, htEps, htChar⟩ := hq
  have hp' : p = t := by
    cases x with
    | none => simpa [htEps] using hp
    | some a => exact htChar a p hp
  have hr' : r = t := by
    cases y with
    | none => simpa [htEps] using hr
    | some a => exact htChar a r hr
  exact hp'.trans hr'.symm

end FiniteAutomaton

namespace PartialDFA

variable {T : Type u} {Q : Type v}

/-- Embed a `PartialDFA` as a $\lambda$-free `FiniteAutomaton`. -/
@[expose, simps]
def toFiniteAutomaton (D : PartialDFA T Q) : FiniteAutomaton T Q where
  start := D.start
  accept := D.accept
  step q x := Option.elim x ∅ (fun a ↦ {q' | D.step q a = some q'})

/-- **Section 3, Proposition 1 (part 2)** (`main.tex:226-227`):
Every (partial) DFA is a $\lambda$-transition free NFA. -/
theorem toFiniteAutomaton_isLambdaFree (D : PartialDFA T Q) :
    D.toFiniteAutomaton.IsLambdaFree :=
  fun _ ↦ rfl

/-- **Section 3, Proposition 1 (part 2)** (`main.tex:226-227`):
Every (partial) DFA is quasi-deterministic when viewed as a finite automaton. -/
theorem toFiniteAutomaton_isQuasiDeterministic (D : PartialDFA T Q) :
    D.toFiniteAutomaton.IsQuasiDeterministic := by
  intro q p r w u v hp hr
  cases hp with
  | eps h => exact False.elim h
  | char h1 =>
    cases hr with
    | eps h => exact False.elim h
    | char h2 =>
      have h1' : D.step q _ = some p := h1
      have h2' : D.step q _ = some r := h2
      exact Option.some.inj (h1'.symm.trans h2')

/-- Totalize a `PartialDFA` into a Mathlib `DFA` by adding a non-accepting sink state `none`. -/
@[expose, simps]
def toDFA (D : PartialDFA T Q) : DFA T (Option Q) where
  start := some D.start
  accept := some '' D.accept
  step s a := Option.bind s (fun q ↦ D.step q a)

private lemma evalFrom_toDFA_none (D : PartialDFA T Q) (w : List T) :
    D.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a u ih => exact ih

private lemma evalFrom_toDFA_eq_some_iff (D : PartialDFA T Q) (w : List T) :
    ∀ {q q' : Q}, D.toDFA.evalFrom (some q) w = some q' ↔
      D.toFiniteAutomaton.Reaches (q, w) (q', []) := by
  induction w with
  | nil =>
    intro q q'
    simp only [DFA.evalFrom_nil, Option.some.injEq]
    constructor
    · rintro rfl; exact Relation.ReflTransGen.refl
    · intro h
      rcases Relation.ReflTransGen.cases_head h with hEq | ⟨c, hstep, _⟩
      · exact (Prod.mk.inj hEq).1
      · cases hstep with
        | eps hbad => exact False.elim hbad
  | cons a u ih =>
    intro q q'
    simp only [DFA.evalFrom_cons, toDFA_step, Option.bind_some]
    constructor
    · intro heval
      cases hstep : D.step q a with
      | none =>
        rw [hstep, evalFrom_toDFA_none] at heval
        cases heval
      | some r =>
        rw [hstep] at heval
        have hru := (ih (q := r) (q' := q')).mp heval
        exact Relation.ReflTransGen.head (FiniteAutomaton.Step.char hstep) hru
    · intro hreach
      rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
      · cases (Prod.mk.inj hEq).2
      · cases hstep with
        | eps hbad => exact False.elim hbad
        | char hstep =>
          rename_i r
          have hstep' : D.step q a = some r := hstep
          rw [hstep']
          exact (ih (q := r) (q' := q')).mpr hrest

/-- Totalizing a `PartialDFA` into a Mathlib `DFA` preserves its accepted language. -/
theorem toDFA_accepts (D : PartialDFA T Q) :
    D.toDFA.accepts = D.toFiniteAutomaton.language := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval, toDFA_start, toDFA_accept, Set.mem_image,
    FiniteAutomaton.mem_language_iff]
  constructor
  · rintro ⟨qF, hqF, heval⟩
    exact ⟨qF, hqF, (evalFrom_toDFA_eq_some_iff D w).mp heval.symm⟩
  · rintro ⟨qF, hqF, hreach⟩
    exact ⟨qF, hqF, ((evalFrom_toDFA_eq_some_iff D w).mpr hreach).symm⟩

end PartialDFA

/-- Embed a total Mathlib `DFA` into a `PartialDFA`. -/
@[expose, simps]
def dfaToPartialDFA {T : Type u} {Q : Type v} (M : DFA T Q) : PartialDFA T Q where
  start := M.start
  accept := M.accept
  step q a := some (M.step q a)

/-- Embedding a total Mathlib `DFA` as a `PartialDFA` and then as a `FiniteAutomaton` preserves
the accepted language. -/
theorem dfaToPartialDFA_language {T : Type u} {Q : Type v} (M : DFA T Q) :
    (dfaToPartialDFA M).toFiniteAutomaton.language = M.accepts := by
  rw [← PartialDFA.toDFA_accepts]
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  have heval : ∀ (q : Q) (u : List T),
      (dfaToPartialDFA M).toDFA.evalFrom (some q) u = some (M.evalFrom q u) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q a)
  rw [PartialDFA.toDFA_start, dfaToPartialDFA_start, heval, PartialDFA.toDFA_accept,
    dfaToPartialDFA_accept]
  simp only [Set.mem_image, Option.some.injEq, exists_eq_right]

/-- The class of languages accepted by quasi-deterministic finite automata (`qDFA`). -/
def qDFALang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : FiniteAutomaton T Q),
    A.IsQuasiDeterministic ∧ A.language = L}

/-- Remark in Section 3 (`main.tex:293-295`): quasi-deterministic finite automata accept
exactly the class of regular languages (`Language.IsRegular`). -/
theorem qDFALang_eq_regLang (T : Type u) :
    qDFALang T = {L : Language T | L.IsRegular} := by
  ext L
  simp only [qDFALang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hfin, A, _, rfl⟩
    rw [A.language_eq_toEpsilonNFA_accepts]
    refine ⟨Set Q, inferInstance, A.toEpsilonNFA.toNFA.toDFA, ?_⟩
    rw [NFA.toDFA_correct, εNFA.toNFA_correct]
  · rintro ⟨Q, hfin, M, rfl⟩
    refine ⟨Q, hfin, (dfaToPartialDFA M).toFiniteAutomaton,
      (dfaToPartialDFA M).toFiniteAutomaton_isQuasiDeterministic,
      dfaToPartialDFA_language M⟩

/-! ### Example 1 (`ex1`, `main.tex:249-262`): Binary integers over `{+, -, 0, 1}` -/

/-- Alphabet `{+, -, 0, 1}` for Example 1 (`ex1`). -/
inductive BinaryIntSym : Type
  | plus
  | minus
  | zero
  | one
  deriving DecidableEq

instance : Fintype BinaryIntSym where
  elems := {.plus, .minus, .zero, .one}
  complete x := by cases x <;> decide

/-- Four states for Example 1 (`ex1`): initial state `q0`, post-sign state `q1`,
accepting zero state `q2`, and accepting nonzero binary state `q3`. -/
inductive BinaryIntState : Type
  | q0
  | q1
  | q2
  | q3
  deriving DecidableEq

instance : Fintype BinaryIntState where
  elems := {.q0, .q1, .q2, .q3}
  complete x := by cases x <;> decide

/-- **Section 3, Example 1** (`ex1`, `main.tex:249-262`):
A finite automaton over `{+, -, 0, 1}` accepting binary integers `[+-]?(0 | 1(0|1)*)` that is
quasi-deterministic, but neither deterministic (has a `λ`-transition from `q0`) nor
state-deterministic (from `q1`, reading `0` and `1` lead to distinct states `q2` and `q3`). -/
def binaryIntAutomaton : FiniteAutomaton BinaryIntSym BinaryIntState where
  start := .q0
  accept := {.q2, .q3}
  step q x := match q, x with
    | .q0, none => {.q1}
    | .q0, some .plus => {.q1}
    | .q0, some .minus => {.q1}
    | .q1, some .zero => {.q2}
    | .q1, some .one => {.q3}
    | .q3, some .zero => {.q3}
    | .q3, some .one => {.q3}
    | _, _ => ∅

/-- The language of signed binary integers `[+-]?(0 | 1(0|1)*)` over `BinaryIntSym`. -/
def binaryIntLanguage : Language BinaryIntSym :=
  {w : List BinaryIntSym |
    ∃ (sign : List BinaryIntSym) (digits : List BinaryIntSym),
      w = sign ++ digits ∧
      (sign = [] ∨ sign = [.plus] ∨ sign = [.minus]) ∧
      (digits = [.zero] ∨ ∃ rest : List BinaryIntSym,
        digits = .one :: rest ∧ ∀ d ∈ rest, d = .zero ∨ d = .one)}

/-- Example 1 (`ex1`): `binaryIntAutomaton` is quasi-deterministic. -/
theorem binaryIntAutomaton_isQuasiDeterministic :
    binaryIntAutomaton.IsQuasiDeterministic := by
  intro q p r w u v hp hr
  cases q with
  | q0 =>
    have hp1 : p = .q1 := by
      cases hp with
      | eps h => exact Set.mem_singleton_iff.mp h
      | @char _ _ a _ h =>
        cases a
        · exact Set.mem_singleton_iff.mp h
        · exact Set.mem_singleton_iff.mp h
        · exact False.elim h
        · exact False.elim h
    have hr1 : r = .q1 := by
      cases hr with
      | eps h => exact Set.mem_singleton_iff.mp h
      | @char _ _ a _ h =>
        cases a
        · exact Set.mem_singleton_iff.mp h
        · exact Set.mem_singleton_iff.mp h
        · exact False.elim h
        · exact False.elim h
    exact hp1.trans hr1.symm
  | q1 =>
    cases hp with
    | eps h => simp [binaryIntAutomaton] at h
    | @char _ _ a _ h1 =>
      cases hr with
      | eps h => simp [binaryIntAutomaton] at h
      | char h2 =>
        cases a <;> simp [binaryIntAutomaton] at h1 h2
        · exact h1.trans h2.symm
        · exact h1.trans h2.symm
  | q2 =>
    cases hp with
    | eps h => simp [binaryIntAutomaton] at h
    | @char _ _ a _ h => cases a <;> simp [binaryIntAutomaton] at h
  | q3 =>
    cases hp with
    | eps h => simp [binaryIntAutomaton] at h
    | @char _ _ a _ h1 =>
      cases hr with
      | eps h => simp [binaryIntAutomaton] at h
      | char h2 =>
        cases a <;> simp [binaryIntAutomaton] at h1 h2
        · exact h1.trans h2.symm
        · exact h1.trans h2.symm

/-- Example 1 (`ex1`): `binaryIntAutomaton` is not deterministic (it has a `λ`-transition
from `q0`). -/
theorem binaryIntAutomaton_not_isDeterministic :
    ¬ binaryIntAutomaton.IsDeterministic := by
  rintro ⟨hlf, _⟩
  have h := hlf .q0
  have hmem : BinaryIntState.q1 ∈ (∅ : Set BinaryIntState) :=
    h ▸ Set.mem_singleton BinaryIntState.q1
  exact hmem

/-- Example 1 (`ex1`): `binaryIntAutomaton` is not state-deterministic (from `q1`, reading
`0` and `1` go to different states `q2` and `q3`). -/
theorem binaryIntAutomaton_not_isStateDeterministic :
    ¬ binaryIntAutomaton.IsStateDeterministic := by
  intro hsd
  have h : BinaryIntState.q2 = BinaryIntState.q3 :=
    hsd .q1 .q2 .q3 (some .zero) (some .one) rfl rfl
  cases h

private lemma binaryIntAutomaton_reaches_q3_iff (w : List BinaryIntSym) :
    (∃ qF ∈ binaryIntAutomaton.accept, binaryIntAutomaton.Reaches (.q3, w) (qF, [])) ↔
      ∀ d ∈ w, d = .zero ∨ d = .one := by
  induction w with
  | nil =>
    constructor
    · intro _ d hd; cases hd
    · intro _; exact ⟨.q3, Or.inr rfl, Relation.ReflTransGen.refl⟩
  | cons a u ih =>
    constructor
    · rintro ⟨qF, hqF, hreach⟩
      rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
      · cases (Prod.mk.inj hEq).2
      · cases hstep with
        | eps h => simp [binaryIntAutomaton] at h
        | @char _ q' _ _ h =>
          cases a with
          | plus => simp [binaryIntAutomaton] at h
          | minus => simp [binaryIntAutomaton] at h
          | zero =>
            have hq : q' = BinaryIntState.q3 := h
            subst hq
            have hu := ih.mp ⟨qF, hqF, hrest⟩
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hdu
            · exact Or.inl rfl
            · exact hu d hdu
          | one =>
            have hq : q' = BinaryIntState.q3 := h
            subst hq
            have hu := ih.mp ⟨qF, hqF, hrest⟩
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hdu
            · exact Or.inr rfl
            · exact hu d hdu
    · intro h
      have ha := h a List.mem_cons_self
      have hu : ∀ d ∈ u, d = .zero ∨ d = .one := fun d hd ↦ h d (List.mem_cons_of_mem a hd)
      obtain ⟨qF, hqF, hreach⟩ := ih.mpr hu
      rcases ha with rfl | rfl
      · exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.char rfl) hreach⟩
      · exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.char rfl) hreach⟩

private lemma binaryIntAutomaton_reaches_q2_iff (w : List BinaryIntSym) :
    (∃ qF ∈ binaryIntAutomaton.accept, binaryIntAutomaton.Reaches (.q2, w) (qF, [])) ↔
      w = [] := by
  constructor
  · rintro ⟨qF, hqF, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, _⟩
    · exact (Prod.mk.inj hEq).2
    · cases hstep with
      | eps h => simp [binaryIntAutomaton] at h
      | @char _ _ a _ h => cases a <;> simp [binaryIntAutomaton] at h
  · rintro rfl
    exact ⟨.q2, Or.inl rfl, Relation.ReflTransGen.refl⟩

private lemma binaryIntAutomaton_reaches_q1_iff (w : List BinaryIntSym) :
    (∃ qF ∈ binaryIntAutomaton.accept, binaryIntAutomaton.Reaches (.q1, w) (qF, [])) ↔
      (w = [.zero] ∨ ∃ rest : List BinaryIntSym,
        w = .one :: rest ∧ ∀ d ∈ rest, d = .zero ∨ d = .one) := by
  constructor
  · rintro ⟨qF, hqF, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
    · have hq : BinaryIntState.q1 = qF := (Prod.mk.inj hEq).1
      subst hq
      rcases hqF with h | h <;> cases h
    · cases hstep with
      | eps h => simp [binaryIntAutomaton] at h
      | @char _ q' a u h =>
        cases a with
        | plus => simp [binaryIntAutomaton] at h
        | minus => simp [binaryIntAutomaton] at h
        | zero =>
          have hq : q' = BinaryIntState.q2 := h
          subst hq
          have hu := (binaryIntAutomaton_reaches_q2_iff u).mp ⟨qF, hqF, hrest⟩
          subst hu
          exact Or.inl rfl
        | one =>
          have hq : q' = BinaryIntState.q3 := h
          subst hq
          have hu := (binaryIntAutomaton_reaches_q3_iff u).mp ⟨qF, hqF, hrest⟩
          exact Or.inr ⟨u, rfl, hu⟩
  · rintro (rfl | ⟨rest, rfl, hrest⟩)
    · exact ⟨.q2, Or.inl rfl, Relation.ReflTransGen.single (FiniteAutomaton.Step.char rfl)⟩
    · obtain ⟨qF, hqF, hreach⟩ := (binaryIntAutomaton_reaches_q3_iff rest).mpr hrest
      exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.char rfl) hreach⟩

/-- Example 1 (`ex1`): `binaryIntAutomaton` accepts `binaryIntLanguage`. -/
theorem binaryIntAutomaton_language :
    binaryIntAutomaton.language = binaryIntLanguage := by
  ext w
  simp only [FiniteAutomaton.mem_language_iff, binaryIntLanguage]
  constructor
  · rintro ⟨qF, hqF, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
    · have hq : BinaryIntState.q0 = qF := (Prod.mk.inj hEq).1
      subst hq
      rcases hqF with h | h <;> cases h
    · cases hstep with
      | @eps _ q' _ h =>
        have hq : q' = BinaryIntState.q1 := h
        subst hq
        exact ⟨[], w, rfl, Or.inl rfl,
          (binaryIntAutomaton_reaches_q1_iff w).mp ⟨qF, hqF, hrest⟩⟩
      | @char _ q' a u h =>
        cases a with
        | plus =>
          have hq : q' = BinaryIntState.q1 := h
          subst hq
          exact ⟨[.plus], u, rfl, Or.inr (Or.inl rfl),
            (binaryIntAutomaton_reaches_q1_iff u).mp ⟨qF, hqF, hrest⟩⟩
        | minus =>
          have hq : q' = BinaryIntState.q1 := h
          subst hq
          exact ⟨[.minus], u, rfl, Or.inr (Or.inr rfl),
            (binaryIntAutomaton_reaches_q1_iff u).mp ⟨qF, hqF, hrest⟩⟩
        | zero => simp [binaryIntAutomaton] at h
        | one => simp [binaryIntAutomaton] at h
  · rintro ⟨sign, digits, rfl, hsign, hdig⟩
    obtain ⟨qF, hqF, hreach⟩ := (binaryIntAutomaton_reaches_q1_iff digits).mpr hdig
    rcases hsign with rfl | rfl | rfl
    · exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.eps rfl) hreach⟩
    · exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.char rfl) hreach⟩
    · exact ⟨qF, hqF, Relation.ReflTransGen.head (FiniteAutomaton.Step.char rfl) hreach⟩

end Papers.arxiv_2208_14730
