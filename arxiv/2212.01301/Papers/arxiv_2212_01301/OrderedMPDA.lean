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

public import Papers.arxiv_2212_01301.ParikhCFG

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# One-Way Ordered Multi-Pushdown Automata

This module formalizes one-way ordered `k`-multi-pushdown automata (`OrderedMPDA`), which have `k`
pushdowns that can all be written to simultaneously while only popping from the first non-empty
pushdown (Breveglieri–Cherubini–Citrini–Crespi-Reghizzi 1996, cited in Section 3,
`main.tex:460, 467`). We prove that their language family `mpdaFamily` is a semilinear full trio.

## Main definitions

- `Papers.arxiv_2212_01301.OrderedMPDA`: one-way ordered `k`-multi-pushdown automaton.
- `Papers.arxiv_2212_01301.OrderedMPDA.lang`: language accepted by final state.
- `Papers.arxiv_2212_01301.mpdaFamily`: the family of ordered multi-pushdown languages.

## Main results

- `Papers.arxiv_2212_01301.isFullTrio_mpdaFamily`: `mpdaFamily` is a full trio.
- `Papers.arxiv_2212_01301.isSemilinear_mpdaEmptyLang_zero`: base case `k = 0` semilinearity.
- Stack splitting and lower-run decomposition lemmas used by `OrderedMPDASemilinear.lean`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- One-way ordered `k`-multi-pushdown automaton over state type `Q`, stack alphabet `Γ`, and input
alphabet `α`. It can simultaneously push onto all `k` stacks, but may only pop from the first
non-empty stack (or take a `none` transition when all `k` stacks are empty). -/
@[ext]
structure OrderedMPDA (Q Γ α : Type) (k : ℕ) where
  /-- Initial control state. -/
  start : Q
  /-- Set of accepting control states. -/
  accept : Set Q
  /-- Transition relation `(state, inputOpt, firstNonEmptyTopOpt) ↦ (nextState, pushes)`. -/
  trans : Q → Option α → Option (Fin k × Γ) → Finset (Q × (Fin k → List Γ))

/-- One transition step of an ordered `k`-multi-pushdown automaton. -/
inductive OrderedMPDA.Step {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α k) :
    (Q × (Fin k → List Γ)) → Option α → (Q × (Fin k → List Γ)) → Prop
  | stepEmpty {q q' : Q} {aOpt : Option α} {push : Fin k → List Γ} :
      (q', push) ∈ M.trans q aOpt none →
      OrderedMPDA.Step M (q, fun _ => []) aOpt (q', push)
  | stepPop {q q' : Q} {aOpt : Option α} {j : Fin k} {γ : Γ} {rest : List Γ}
      {st push : Fin k → List Γ} :
      (∀ i : Fin k, i < j → st i = []) →
      st j = γ :: rest →
      (q', push) ∈ M.trans q aOpt (some (j, γ)) →
      OrderedMPDA.Step M (q, st) aOpt
        (q', fun i => push i ++ if i = j then rest else st i)

/-- Multi-step reachability of an ordered `k`-multi-pushdown automaton reading word `w`. -/
inductive OrderedMPDA.Reach {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α k) :
    (Q × (Fin k → List Γ)) → List α → (Q × (Fin k → List Γ)) → Prop
  | refl (c : Q × (Fin k → List Γ)) : OrderedMPDA.Reach M c [] c
  | stepEps {c₁ c₂ c₃ : Q × (Fin k → List Γ)} {w : List α} :
      M.Step c₁ none c₂ → OrderedMPDA.Reach M c₂ w c₃ → OrderedMPDA.Reach M c₁ w c₃
  | stepChar {c₁ c₂ c₃ : Q × (Fin k → List Γ)} {a : α} {w : List α} :
      M.Step c₁ (some a) c₂ → OrderedMPDA.Reach M c₂ w c₃ → OrderedMPDA.Reach M c₁ (a :: w) c₃

/-- The language accepted by an ordered `k`-multi-pushdown automaton `M` (by final state). -/
def OrderedMPDA.lang {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α k) : Language α :=
  { w | ∃ q ∈ M.accept, ∃ st : Fin k → List Γ, M.Reach (M.start, fun _ => []) w (q, st) }

/-- The family of languages accepted by one-way ordered multi-pushdown automata. -/
def mpdaFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (k : ℕ) (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ)
    (M : OrderedMPDA Q Γ α k), M.lang = L }⟩

theorem OrderedMPDA.mem_lang {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α k} {w : List α} :
    w ∈ M.lang ↔
      ∃ q ∈ M.accept, ∃ st : Fin k → List Γ, M.Reach (M.start, fun _ => []) w (q, st) := by rfl

theorem mem_mpdaFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ mpdaFamily.mem α ↔
      ∃ (k : ℕ) (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ)
        (M : OrderedMPDA Q Γ α k), M.lang = L := by rfl

theorem OrderedMPDA.Reach.trans {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α k}
    {c₁ c₂ c₃ : Q × (Fin k → List Γ)} {w₁ w₂ : List α}
    (h₁ : M.Reach c₁ w₁ c₂) (h₂ : M.Reach c₂ w₂ c₃) : M.Reach c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps hs _ ih => exact OrderedMPDA.Reach.stepEps hs (ih h₂)
  | stepChar hs _ ih => exact OrderedMPDA.Reach.stepChar hs (ih h₂)

/-! ### Full Trio Closure of `mpdaFamily` -/

section FullTrio

private noncomputable def weakCodingMPDA {Q Γ α β : Type} {k : ℕ} [Fintype α] [DecidableEq β]
    [DecidableEq Q] [DecidableEq Γ] (M : OrderedMPDA Q Γ α k) (h : Language.Hom α β) :
    OrderedMPDA Q Γ β k where
  start := M.start
  accept := M.accept
  trans q bOpt top :=
    match bOpt with
    | none =>
        M.trans q none top ∪
          (Finset.univ.filter (fun a : α => h [a] = [])).biUnion fun a => M.trans q (some a) top
    | some b =>
        (Finset.univ.filter (fun a : α => h [a] = [b])).biUnion fun a => M.trans q (some a) top

private lemma mpda_weakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom α β}
    (hL : L ∈ mpdaFamily.mem α) (hh : IsWeakCoding h) :
    L.image h ∈ mpdaFamily.mem β := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rcases mem_mpdaFamily_iff.mp hL with ⟨k, Q, Γ, _, _, M, rfl⟩
  let M' := weakCodingMPDA M h
  have hsound : ∀ {c₁ c₂ w'}, M'.Reach c₁ w' c₂ → ∃ w, h w = w' ∧ M.Reach c₁ w c₂ := by
    intro c₁ c₂ w' hr
    induction hr with
    | refl c => exact ⟨[], by simp, OrderedMPDA.Reach.refl c⟩
    | @stepEps c₁ c₂ c₃ w' hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stepEmpty htr =>
        simp only [M', weakCodingMPDA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty h0) hM⟩
      | stepPop hlt htop htr =>
        simp only [M', weakCodingMPDA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop h0) hM⟩
    | @stepChar c₁ c₂ c₃ b w' hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stepEmpty htr =>
        simp only [M', weakCodingMPDA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty h0) hM⟩
      | stepPop hlt htop htr =>
        simp only [M', weakCodingMPDA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop h0) hM⟩
  have hcomp : ∀ {c₁ c₂ w}, M.Reach c₁ w c₂ → M'.Reach c₁ (h w) c₂ := by
    intro c₁ c₂ w hr
    induction hr with
    | refl c => simpa using OrderedMPDA.Reach.refl c
    | @stepEps c₁ c₂ c₃ w hs _ ih =>
      cases hs with
      | stepEmpty htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepEmpty (by simp [M', weakCodingMPDA, htr])) ih
      | stepPop hlt htop htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepPop hlt htop (by simp [M', weakCodingMPDA, htr])) ih
    | @stepChar c₁ c₂ c₃ a w hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh a
      cases ha : h [a] with
      | nil =>
        rw [List.nil_append]
        cases hs with
        | stepEmpty htr =>
          refine OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty ?_) ih
          simp only [M', weakCodingMPDA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
        | stepPop hlt htop htr =>
          refine OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop ?_) ih
          simp only [M', weakCodingMPDA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
      | cons b rest =>
        rw [ha] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        cases hs with
        | stepEmpty htr =>
          refine OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty ?_) ih
          simp only [M', weakCodingMPDA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
        | stepPop hlt htop htr =>
          refine OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop ?_) ih
          simp only [M', weakCodingMPDA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
  rw [mem_mpdaFamily_iff]
  refine ⟨k, Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w'
  rw [OrderedMPDA.mem_lang]
  constructor
  · rintro ⟨q, hq, st, hr⟩
    obtain ⟨w, rfl, hM⟩ := hsound hr
    exact ⟨w, OrderedMPDA.mem_lang.mpr ⟨q, hq, st, hM⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, st, hM⟩ := OrderedMPDA.mem_lang.mp hw
    exact ⟨q, hq, st, hcomp hM⟩

/-- Push vector restoring a popped top symbol `top` unchanged onto its stack. -/
def mpdaRepush {Γ : Type} {k : ℕ} (top : Option (Fin k × Γ)) : Fin k → List Γ :=
  match top with
  | none => fun _ => []
  | some (j, γ) => fun i => if i = j then [γ] else []

lemma mpdaRepush_none {Γ : Type} {k : ℕ} :
    mpdaRepush (Γ := Γ) (k := k) none = fun _ => [] := by rfl

lemma mpda_step_repush_eq {Γ : Type} {k : ℕ} {j : Fin k} {γ : Γ} {rest : List Γ}
    {st : Fin k → List Γ} (htop : st j = γ :: rest) :
    (fun i => mpdaRepush (some (j, γ)) i ++ if i = j then rest else st i) = st := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [mpdaRepush, htop]
  · simp [mpdaRepush, hi]

lemma mpda_exists_top {Γ : Type} {k : ℕ} (st : Fin k → List Γ) :
    (∀ i, st i = []) ∨
      ∃ (j : Fin k) (γ : Γ) (rest : List Γ), (∀ i < j, st i = []) ∧ st j = γ :: rest := by
  classical
  by_cases hall : ∀ i : Fin k, st i = []
  · exact Or.inl hall
  · push Not at hall
    have hne : (Finset.univ.filter (fun i : Fin k => st i ≠ [])).Nonempty := by
      rcases hall with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let j := (Finset.univ.filter (fun i : Fin k => st i ≠ [])).min' hne
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin k => st i ≠ []) := Finset.min'_mem _ hne
    have hj_ne : st j ≠ [] := (Finset.mem_filter.mp hj_mem).2
    cases hstj : st j with
    | nil => exact absurd hstj hj_ne
    | cons γ rest =>
      refine Or.inr ⟨j, γ, rest, ?_, hstj⟩
      intro i hij
      by_contra hne_i
      have hle : j ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩)
      exact not_lt_of_ge hle hij

private noncomputable def invWeakCodingMPDA {Q Γ α β : Type} {k : ℕ}
    (M : OrderedMPDA Q Γ α k) (h : Language.Hom β α) :
    OrderedMPDA Q Γ β k where
  start := M.start
  accept := M.accept
  trans q bOpt top :=
    match bOpt with
    | none => M.trans q none top
    | some b =>
        match h [b] with
        | [] => {(q, mpdaRepush top)}
        | [a] => M.trans q (some a) top
        | _ :: _ :: _ => ∅

private lemma mpda_invWeakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom β α}
    (hL : L ∈ mpdaFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ mpdaFamily.mem β := by
  classical
  rcases mem_mpdaFamily_iff.mp hL with ⟨k, Q, Γ, _, _, M, rfl⟩
  let M' := invWeakCodingMPDA M h
  have hsound : ∀ {c₁ c₂ w}, M'.Reach c₁ w c₂ → M.Reach c₁ (h w) c₂ := by
    intro c₁ c₂ w hr
    induction hr with
    | refl c => simpa using OrderedMPDA.Reach.refl c
    | @stepEps c₁ c₂ c₃ w hs _ ih =>
      cases hs with
      | stepEmpty htr =>
        exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty htr) ih
      | stepPop hlt htop htr =>
        exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop htr) ih
    | @stepChar c₁ c₂ c₃ b w hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [List.nil_append]
        cases hs with
        | stepEmpty htr =>
          simp only [M', invWeakCodingMPDA, hb, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact ih
        | stepPop hlt htop htr =>
          simp only [M', invWeakCodingMPDA, hb, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rwa [mpda_step_repush_eq htop] at ih
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        cases hs with
        | stepEmpty htr =>
          simp only [M', invWeakCodingMPDA, hb] at htr
          exact OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty htr) ih
        | stepPop hlt htop htr =>
          simp only [M', invWeakCodingMPDA, hb] at htr
          exact OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop htr) ih
  have herase : ∀ (c : Q × (Fin k → List Γ)) (b : β), h [b] = [] → M'.Step c (some b) c := by
    rintro ⟨q, st⟩ b hb
    rcases mpda_exists_top st with hall | ⟨j, γ, rest, hlt, htop⟩
    · have hst : st = fun _ => [] := funext hall
      subst hst
      exact OrderedMPDA.Step.stepEmpty (by simp [M', invWeakCodingMPDA, hb, mpdaRepush])
    · have hst := OrderedMPDA.Step.stepPop (M := M') (q := q) (q' := q)
        (aOpt := some b) (push := mpdaRepush (some (j, γ))) hlt htop
        (by simp [M', invWeakCodingMPDA, hb])
      rwa [mpda_step_repush_eq htop] at hst
  have hcomp : ∀ {c₁ c₂ v}, M.Reach c₁ v c₂ → ∀ w, h w = v → M'.Reach c₁ w c₂ := by
    intro c₁ c₂ v hr
    induction hr with
    | refl c =>
      intro w hw
      induction w with
      | nil => exact OrderedMPDA.Reach.refl c
      | cons b w ih =>
        rw [Language.Hom.map_cons] at hw
        have ⟨hb, hw'⟩ := List.append_eq_nil_iff.mp hw
        exact OrderedMPDA.Reach.stepChar (herase c b hb) (ih hw')
    | @stepEps c₁ c₂ c₃ v hs _ ih =>
      intro w hw
      cases hs with
      | stepEmpty htr =>
        exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty htr) (ih w hw)
      | stepPop hlt htop htr =>
        exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop htr) (ih w hw)
    | @stepChar c₁ c₂ c₃ a v hs _ ih =>
      intro w hw
      induction w with
      | nil => simp at hw
      | cons b w ihw =>
        rw [Language.Hom.map_cons] at hw
        have hlen := isWeakCoding_iff.mp hh b
        cases hb : h [b] with
        | nil =>
          rw [hb, List.nil_append] at hw
          exact OrderedMPDA.Reach.stepChar (herase c₁ b hb) (ihw hw)
        | cons a' rest =>
          rw [hb] at hlen
          have hrest : rest = [] := by cases rest <;> simp_all
          subst hrest
          rw [hb, List.singleton_append] at hw
          injection hw with ha htail
          subst ha
          cases hs with
          | stepEmpty htr =>
            exact OrderedMPDA.Reach.stepChar
              (OrderedMPDA.Step.stepEmpty (by simp [M', invWeakCodingMPDA, hb, htr])) (ih w htail)
          | stepPop hlt htop htr =>
            exact OrderedMPDA.Reach.stepChar
              (OrderedMPDA.Step.stepPop hlt htop (by simp [M', invWeakCodingMPDA, hb, htr]))
              (ih w htail)
  rw [mem_mpdaFamily_iff]
  refine ⟨k, Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [OrderedMPDA.mem_lang, Language.mem_preimage, OrderedMPDA.mem_lang]
  exact ⟨fun ⟨q, hq, st, hr⟩ => ⟨q, hq, st, hsound hr⟩,
    fun ⟨q, hq, st, hr⟩ => ⟨q, hq, st, hcomp hr w rfl⟩⟩

private noncomputable def interRegMPDA {Q Γ S α : Type} {k : ℕ} [DecidableEq Q] [DecidableEq S]
    [DecidableEq Γ] (M : OrderedMPDA Q Γ α k) (D : DA.FinAcc S α) :
    OrderedMPDA (Q × S) Γ α k where
  start := (M.start, D.start)
  accept := M.accept ×ˢ D.accept
  trans qs aOpt top :=
    match aOpt with
    | none => (M.trans qs.1 none top).image fun p => ((p.1, qs.2), p.2)
    | some a => (M.trans qs.1 (some a) top).image fun p => ((p.1, D.tr qs.2 a), p.2)

private lemma mpda_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ mpdaFamily.mem α) (hR : R.IsRegular) :
    L ⊓ R ∈ mpdaFamily.mem α := by
  classical
  rcases mem_mpdaFamily_iff.mp hL with ⟨k, Q, Γ, _, _, M, rfl⟩
  obtain ⟨S, _, D, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.mp hR
  let M' := interRegMPDA M D
  have hsound : ∀ {q₁ s₁ st₁ q₂ s₂ st₂ w},
      M'.Reach ((q₁, s₁), st₁) w ((q₂, s₂), st₂) →
      M.Reach (q₁, st₁) w (q₂, st₂) ∧ D.mtr s₁ w = s₂ := by
    intro q₁ s₁ st₁ q₂ s₂ st₂ w hr
    generalize hc1 : ((q₁, s₁), st₁) = c₁ at hr
    generalize hc2 : ((q₂, s₂), st₂) = c₂ at hr
    induction hr generalizing q₁ s₁ st₁ with
    | refl _ =>
      subst hc1
      injection hc2 with hqs hst; injection hqs with hq hs; subst hq; subst hs; subst hst
      exact ⟨OrderedMPDA.Reach.refl _, rfl⟩
    | @stepEps _ c₂' _ w hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        simp only [M', interRegMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty h0) hM, hD⟩
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        simp only [M', interRegMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop h0) hM, hD⟩
    | @stepChar _ c₂' _ a w hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        simp only [M', interRegMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty h0) hM, hD⟩
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        simp only [M', interRegMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop h0) hM, hD⟩
  have hcomp : ∀ {q₁ st₁ q₂ st₂ w}, M.Reach (q₁, st₁) w (q₂, st₂) →
      ∀ s : S, M'.Reach ((q₁, s), st₁) w ((q₂, D.mtr s w), st₂) := by
    intro q₁ st₁ q₂ st₂ w hr
    generalize hc1 : (q₁, st₁) = c₁ at hr
    generalize hc2 : (q₂, st₂) = c₂ at hr
    induction hr generalizing q₁ st₁ with
    | refl _ =>
      subst hc1
      injection hc2 with hq hst; subst hq; subst hst
      intro s; exact OrderedMPDA.Reach.refl _
    | @stepEps _ c₂' _ w hs _ ih =>
      subst hc1; intro s
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepEmpty (by
            simp only [M', interRegMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩))
          (ih rfl hc2 s)
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepPop hlt htop (by
            simp only [M', interRegMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩))
          (ih rfl hc2 s)
    | @stepChar _ c₂' _ a w hs _ ih =>
      subst hc1; intro s
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepChar
          (OrderedMPDA.Step.stepEmpty (by
            simp only [M', interRegMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩))
          (ih rfl hc2 (D.tr s a))
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        exact OrderedMPDA.Reach.stepChar
          (OrderedMPDA.Step.stepPop hlt htop (by
            simp only [M', interRegMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩))
          (ih rfl hc2 (D.tr s a))
  rw [mem_mpdaFamily_iff]
  refine ⟨k, Q × S, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [OrderedMPDA.mem_lang, Language.mem_inf, OrderedMPDA.mem_lang]
  constructor
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, st, hr⟩
    obtain ⟨hM, hD⟩ := hsound hr
    refine ⟨⟨q, hq, st, hM⟩, ?_⟩
    change D.mtr D.start w ∈ D.accept
    rwa [hD]
  · rintro ⟨⟨q, hq, st, hM⟩, hDw⟩
    exact ⟨(q, D.mtr D.start w), ⟨hq, hDw⟩, st, hcomp hM D.start⟩

/-- `mpdaFamily` is a full trio (Breveglieri et al. 1996, `main.tex:460, 467`). -/
theorem isFullTrio_mpdaFamily : IsFullTrio mpdaFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL hh => mpda_weakCoding hL hh)
    (fun hL hh => mpda_invWeakCoding hL hh)
    (fun hL hR => mpda_interReg hL hR)

end FullTrio

/-! ### Semilinearity of `mpdaFamily` -/

section Semilinearity

/-- Empty-stack reachability language from state `q₀` to `q_f`. -/
def mpdaEmptyLang {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α k) (q₀ q_f : Q) :
    Language α :=
  { w | M.Reach (q₀, fun _ => []) w (q_f, fun _ => []) }

theorem mem_mpdaEmptyLang_iff {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α k} {q₀ q_f : Q}
    {w : List α} :
    w ∈ mpdaEmptyLang M q₀ q_f ↔ M.Reach (q₀, fun _ => []) w (q_f, fun _ => []) := by rfl

/-- Draining automaton converting final-state acceptance into empty-stack acceptance at `none`. -/
noncomputable def drainMPDA {Q Γ α : Type} {k : ℕ}
    (M : OrderedMPDA Q Γ α k) : OrderedMPDA (Option Q) Γ α k where
  start := some M.start
  accept := {none}
  trans qOpt aOpt top :=
    let _ := Classical.propDecidable
    match qOpt, aOpt with
    | some q, none =>
        ((M.trans q none top).image fun p => (some p.1, p.2)) ∪
          (if q ∈ M.accept then {(none, mpdaRepush top)} else ∅)
    | some q, some a =>
        (M.trans q (some a) top).image fun p => (some p.1, p.2)
    | none, none =>
        match top with
        | none => ∅
        | some _ => {(none, fun _ => [])}
    | none, some _ => ∅

lemma drainMPDA_emptyLang_eq_lang {Q Γ α : Type} {k : ℕ}
    (M : OrderedMPDA Q Γ α k) :
    mpdaEmptyLang (drainMPDA M) (some M.start) none = M.lang := by
  classical
  let M' := drainMPDA M
  have hnone_stay : ∀ {st₁ st₂ q' w}, M'.Reach (none, st₁) w (q', st₂) → q' = none ∧ w = [] := by
    intro st₁ st₂ q' w hr
    generalize hc1 : ((none : Option Q), st₁) = c₁ at hr
    generalize hc2 : (q', st₂) = c₂ at hr
    induction hr generalizing st₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq _; exact ⟨hq, rfl⟩
    | @stepEps _ c₂' _ w hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr => simp [M', drainMPDA] at htr
      | stepPop _ _ htr =>
        simp only [M', drainMPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        exact ih rfl hc2
    | @stepChar _ _ _ _ _ hs _ _ =>
      subst hc1
      cases hs with
      | stepEmpty htr => simp [M', drainMPDA] at htr
      | stepPop _ _ htr => simp [M', drainMPDA] at htr
  have hsound : ∀ {q st₁ st₂ w}, M'.Reach (some q, st₁) w (none, st₂) →
      ∃ q_f ∈ M.accept, ∃ st_f, M.Reach (q, st₁) w (q_f, st_f) := by
    intro q st₁ st₂ w hr
    generalize hc1 : (some q, st₁) = c₁ at hr
    generalize hc2 : ((none : Option Q), st₂) = c₂ at hr
    induction hr generalizing q st₁ with
    | refl _ => subst hc1; cases hc2
    | @stepEps _ c₂' _ w hs hrest ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        simp only [M', drainMPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩ | hacc
        · injection hEq with hq' hp; subst hq'; subst hp
          obtain ⟨q_f, hqf, st_f, hM⟩ := ih rfl hc2
          exact ⟨q_f, hqf, st_f, OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty h0) hM⟩
        · split_ifs at hacc with hqa
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hacc
            rcases hacc with ⟨rfl, rfl⟩
            have ⟨_, hw⟩ := hnone_stay (hc2 ▸ hrest)
            subst hw
            exact ⟨q, hqa, fun _ => [], OrderedMPDA.Reach.refl _⟩
          · simp at hacc
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        simp only [M', drainMPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩ | hacc
        · injection hEq with hq' hp; subst hq'; subst hp
          obtain ⟨q_f, hqf, st_f, hM⟩ := ih rfl hc2
          exact ⟨q_f, hqf, st_f,
            OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepPop hlt htop h0) hM⟩
        · split_ifs at hacc with hqa
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hacc
            rcases hacc with ⟨rfl, rfl⟩
            have ⟨_, hw⟩ := hnone_stay (hc2 ▸ hrest)
            subst hw
            exact ⟨q, hqa, st₁, OrderedMPDA.Reach.refl _⟩
          · simp at hacc
    | @stepChar _ c₂' _ a w hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        simp only [M', drainMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hq' hp; subst hq'; subst hp
        obtain ⟨q_f, hqf, st_f, hM⟩ := ih rfl hc2
        exact ⟨q_f, hqf, st_f, OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty h0) hM⟩
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        simp only [M', drainMPDA, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', p'', h0, hEq⟩
        injection hEq with hq' hp; subst hq'; subst hp
        obtain ⟨q_f, hqf, st_f, hM⟩ := ih rfl hc2
        exact ⟨q_f, hqf, st_f, OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepPop hlt htop h0) hM⟩
  have hdrain : ∀ st : Fin k → List Γ, M'.Reach (none, st) [] (none, fun _ => []) := by
    intro st
    generalize hn : ∑ i : Fin k, (st i).length = n
    induction n generalizing st with
    | zero =>
      have hall : st = fun _ => [] := by
        funext i
        have h0 : (st i).length = 0 :=
          Nat.eq_zero_of_le_zero (hn ▸ Finset.single_le_sum (f := fun i => (st i).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        exact List.eq_nil_of_length_eq_zero h0
      subst hall
      exact OrderedMPDA.Reach.refl _
    | succ n ih =>
      rcases mpda_exists_top st with hall | ⟨j, γ, rest, hlt, htop⟩
      · exfalso
        have : ∑ i : Fin k, (st i).length = 0 := by simp [hall]
        omega
      · let st' : Fin k → List Γ := fun i => [] ++ if i = j then rest else st i
        have hst : M'.Step (none, st) none (none, st') :=
          OrderedMPDA.Step.stepPop hlt htop (by simp [M', drainMPDA])
        have hsum : ∑ i : Fin k, (st' i).length = n := by
          have h1 : ∑ i : Fin k, (st i).length =
              (st j).length + ∑ i ∈ Finset.univ.erase j, (st i).length :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          have h2 : ∑ i : Fin k, (st' i).length =
              (st' j).length + ∑ i ∈ Finset.univ.erase j, (st' i).length :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          have heq : ∑ i ∈ Finset.univ.erase j, (st' i).length =
              ∑ i ∈ Finset.univ.erase j, (st i).length := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [st', hij]
          have hj1 : (st j).length = rest.length + 1 := by simp [htop]
          have hj2 : (st' j).length = rest.length := by simp [st']
          omega
        exact OrderedMPDA.Reach.stepEps hst (ih st' hsum)
  have hlift : ∀ {q₁ st₁ q₂ st₂ w}, M.Reach (q₁, st₁) w (q₂, st₂) →
      M'.Reach (some q₁, st₁) w (some q₂, st₂) := by
    intro q₁ st₁ q₂ st₂ w hr
    generalize hc1 : (q₁, st₁) = c₁ at hr
    generalize hc2 : (q₂, st₂) = c₂ at hr
    induction hr generalizing q₁ st₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq hst; subst hq; subst hst; exact OrderedMPDA.Reach.refl _
    | @stepEps _ c₂' _ w hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepEmpty (by
            simp only [M', drainMPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨q', push, htr, rfl⟩)) (ih rfl hc2)
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        exact OrderedMPDA.Reach.stepEps
          (OrderedMPDA.Step.stepPop hlt htop (by
            simp only [M', drainMPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨q', push, htr, rfl⟩)) (ih rfl hc2)
    | @stepChar _ c₂' _ a w hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepChar
          (OrderedMPDA.Step.stepEmpty (by
            simp only [M', drainMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩)) (ih rfl hc2)
      | @stepPop _ q' _ j γ rest _ push hlt htop htr =>
        exact OrderedMPDA.Reach.stepChar
          (OrderedMPDA.Step.stepPop hlt htop (by
            simp only [M', drainMPDA, Finset.mem_image, Prod.exists]
            exact ⟨q', push, htr, rfl⟩)) (ih rfl hc2)
  ext w
  rw [mem_mpdaEmptyLang_iff, OrderedMPDA.mem_lang]
  constructor
  · exact hsound
  · rintro ⟨q, hq, st, hM⟩
    have h1 := hlift hM
    have h2 : M'.Step (some q, st) none (none, st) := by
      rcases mpda_exists_top st with hall | ⟨j, γ, rest, hlt, htop⟩
      · have hst : st = fun _ => [] := funext hall
        subst hst
        exact OrderedMPDA.Step.stepEmpty (by simp [M', drainMPDA, hq, mpdaRepush])
      · have hs := OrderedMPDA.Step.stepPop (M := M') (q := some q) (q' := none)
          (aOpt := none) (push := mpdaRepush (some (j, γ))) hlt htop
          (by simp [M', drainMPDA, hq])
        rwa [mpda_step_repush_eq htop] at hs
    have h3 := OrderedMPDA.Reach.stepEps h2 (hdrain st)
    simpa using h1.trans h3

/-! #### Base case `k = 0`: regular hence semilinear -/

lemma isSemilinear_mpdaEmptyLang_zero {Q Γ α : Type} [Finite Q] [Finite α]
    (M : OrderedMPDA Q Γ α 0) (q₀ q_f : Q) :
    IsSemilinear (mpdaEmptyLang M q₀ q_f) := by
  classical
  let E : εNA.FinAcc Q α :=
    { start := {q₀}
      accept := {q_f}
      Tr := fun q aOpt q' => ∃ push, (q', push) ∈ M.trans q aOpt none }
  have hlang : Acceptor.language E = mpdaEmptyLang M q₀ q_f := by
    ext w
    rw [εNA.FinAcc.mem_language_iff, mem_mpdaEmptyLang_iff]
    have hiff : ∀ (q₁ q₂ : Q) (w : List α),
        (∃ μs : List (Option α), μs.reduceOption = w ∧ E.MTr q₁ μs q₂) ↔
          M.Reach (q₁, fun _ => []) w (q₂, fun _ => []) := by
      intro q₁ q₂ w
      constructor
      · rintro ⟨μs, rfl, htr⟩
        induction htr with
        | refl => exact OrderedMPDA.Reach.refl _
        | @stepL q₁ aOpt q' μs q₂ hst _ ih =>
          rcases hst with ⟨push, hp⟩
          have hp0 : push = fun _ => [] := funext fun i => i.elim0
          subst hp0
          cases aOpt with
          | none =>
            exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty hp) ih
          | some a =>
            exact OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty hp) ih
      · intro hr
        generalize hc1 : (q₁, (fun _ => [] : Fin 0 → List Γ)) = c₁ at hr
        generalize hc2 : (q₂, (fun _ => [] : Fin 0 → List Γ)) = c₂ at hr
        induction hr generalizing q₁ with
        | refl _ =>
          subst hc1; injection hc2 with hq _; subst hq
          exact ⟨[], rfl, LTS.MTr.refl⟩
        | @stepEps _ c₂' _ w hs _ ih =>
          subst hc1
          cases hs with
          | @stepEmpty _ q' _ push htr =>
            have hp0 : push = fun _ => [] := funext fun i => i.elim0
            subst hp0
            obtain ⟨μs, rfl, hm⟩ := ih q' rfl hc2
            exact ⟨none :: μs, rfl, LTS.MTr.stepL ⟨fun _ => [], htr⟩ hm⟩
          | @stepPop _ _ _ j _ _ _ _ _ _ _ => exact j.elim0
        | @stepChar _ c₂' _ a w hs _ ih =>
          subst hc1
          cases hs with
          | @stepEmpty _ q' _ push htr =>
            have hp0 : push = fun _ => [] := funext fun i => i.elim0
            subst hp0
            obtain ⟨μs, rfl, hm⟩ := ih q' rfl hc2
            exact ⟨some a :: μs, rfl, LTS.MTr.stepL ⟨fun _ => [], htr⟩ hm⟩
          | @stepPop _ _ _ j _ _ _ _ _ _ _ => exact j.elim0
    constructor
    · rintro ⟨q₁, hq₁, q₂, hq₂, μs, rfl, htr⟩
      simp only [E, Set.mem_singleton_iff] at hq₁ hq₂
      subst q₁; subst q₂
      exact (hiff q₀ q_f μs.reduceOption).mp ⟨μs, rfl, htr⟩
    · intro hr
      obtain ⟨μs, hw, htr⟩ := (hiff q₀ q_f w).mpr hr
      exact ⟨q₀, Set.mem_singleton _, q_f, Set.mem_singleton _, μs, hw, htr⟩
  rw [← hlang]
  exact isSemilinear_of_isRegular (Cslib.Language.IsRegular.iff_epsilon_nfa.mpr ⟨Q, inferInstance,
    E, rfl⟩)

/-! #### Inductive step `k → k + 1`: Last-stack epoch decomposition -/

/-- Append a highest-indexed stack `hi` to a `k`-stack tuple `lo` to form a `(k + 1)`-stack
tuple. -/
def mpdaSnoc {Γ : Type} {k : ℕ} (lo : Fin k → List Γ) (hi : List Γ) :
    Fin (k + 1) → List Γ :=
  Fin.snoc lo hi

lemma mpdaSnoc_castSucc {Γ : Type} {k : ℕ} (lo : Fin k → List Γ) (hi : List Γ)
    (i : Fin k) : mpdaSnoc lo hi i.castSucc = lo i := by
  simp [mpdaSnoc]

lemma mpdaSnoc_last {Γ : Type} {k : ℕ} (lo : Fin k → List Γ) (hi : List Γ) :
    mpdaSnoc lo hi (Fin.last k) = hi := by
  simp [mpdaSnoc]

lemma mpdaSnoc_eq_iff {Γ : Type} {k : ℕ} {lo₁ lo₂ : Fin k → List Γ} {hi₁ hi₂ : List Γ} :
    mpdaSnoc lo₁ hi₁ = mpdaSnoc lo₂ hi₂ ↔ lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, ?_⟩
    · simpa [mpdaSnoc_castSucc] using congrFun h i.castSucc
    · simpa [mpdaSnoc_last] using congrFun h (Fin.last k)
  · rintro ⟨rfl, rfl⟩; rfl

lemma mpdaSnoc_empty {Γ : Type} {k : ℕ} :
    mpdaSnoc (fun _ : Fin k => ([] : List Γ)) [] = (fun _ : Fin (k + 1) => []) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [mpdaSnoc_last]
  · simp [mpdaSnoc_castSucc]

lemma mpdaSnoc_of_fn {Γ : Type} {k : ℕ} (st : Fin (k + 1) → List Γ) :
    mpdaSnoc (fun i : Fin k => st i.castSucc) (st (Fin.last k)) = st := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [mpdaSnoc_last]
  · simp [mpdaSnoc_castSucc]

/-- Step of `M` that does not use `stepEmpty` (so it only pops a lower stack or the last stack). -/
inductive NonEmptyStep {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α (k + 1)) :
    (Q × (Fin k → List Γ) × List Γ) → Option α → (Q × (Fin k → List Γ) × List Γ) → Prop
  | lower {q q' : Q} {aOpt : Option α} {j : Fin k} {γ : Γ} {rest : List Γ}
      {lo : Fin k → List Γ} {hi : List Γ} {push : Fin (k + 1) → List Γ} :
      (∀ i : Fin k, i < j → lo i = []) →
      lo j = γ :: rest →
      (q', push) ∈ M.trans q aOpt (some (j.castSucc, γ)) →
      NonEmptyStep M (q, lo, hi) aOpt
        (q', (fun i => push i.castSucc ++ if i = j then rest else lo i),
          push (Fin.last k) ++ hi)
  | last {q q' : Q} {aOpt : Option α} {γ : Γ} {rest : List Γ} {push : Fin (k + 1) → List Γ} :
      (q', push) ∈ M.trans q aOpt (some (Fin.last k, γ)) →
      NonEmptyStep M (q, fun _ => [], γ :: rest) aOpt
        (q', (fun i => push i.castSucc), push (Fin.last k) ++ rest)

/-- Multi-step run without `stepEmpty`, counted by exact number of steps `n`. -/
inductive NonEmptyReach {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α (k + 1)) :
    ℕ → (Q × (Fin k → List Γ) × List Γ) → List α → (Q × (Fin k → List Γ) × List Γ) → Prop
  | refl (c) : NonEmptyReach M 0 c [] c
  | stepEps {n c₁ c₂ c₃ w} :
      NonEmptyStep M c₁ none c₂ → NonEmptyReach M n c₂ w c₃ → NonEmptyReach M (n + 1) c₁ w c₃
  | stepChar {n c₁ c₂ c₃ a w} :
      NonEmptyStep M c₁ (some a) c₂ → NonEmptyReach M n c₂ w c₃ →
      NonEmptyReach M (n + 1) c₁ (a :: w) c₃

/-- Full reachability of `M` counted by step length `n`. -/
inductive ReachN {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α (k + 1)) :
    ℕ → (Q × (Fin k → List Γ) × List Γ) → List α → (Q × (Fin k → List Γ) × List Γ) → Prop
  | refl (c) : ReachN M 0 c [] c
  | stepEps {n q₁ lo₁ hi₁ q₂ lo₂ hi₂ c₃ w} :
      M.Step (q₁, mpdaSnoc lo₁ hi₁) none (q₂, mpdaSnoc lo₂ hi₂) →
      ReachN M n (q₂, lo₂, hi₂) w c₃ →
      ReachN M (n + 1) (q₁, lo₁, hi₁) w c₃
  | stepChar {n q₁ lo₁ hi₁ q₂ lo₂ hi₂ c₃ a w} :
      M.Step (q₁, mpdaSnoc lo₁ hi₁) (some a) (q₂, mpdaSnoc lo₂ hi₂) →
      ReachN M n (q₂, lo₂, hi₂) w c₃ →
      ReachN M (n + 1) (q₁, lo₁, hi₁) (a :: w) c₃

lemma nonEmptyStep_toStep {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {q₁ lo₁ hi₁ aOpt q₂ lo₂ hi₂} (h : NonEmptyStep M (q₁, lo₁, hi₁) aOpt (q₂, lo₂, hi₂)) :
    M.Step (q₁, mpdaSnoc lo₁ hi₁) aOpt (q₂, mpdaSnoc lo₂ hi₂) := by
  cases h with
  | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
    have hlt' : ∀ i : Fin (k + 1), i < j.castSucc → mpdaSnoc lo₁ hi₁ i = [] := by
      intro i
      refine Fin.lastCases (fun hi => ?_) (fun i' hi' => ?_) i
      · exact absurd hi (not_lt_of_ge (Fin.le_last _))
      · rw [mpdaSnoc_castSucc]; exact hlt i' (Fin.castSucc_lt_castSucc_iff.mp hi')
    have htop' : mpdaSnoc lo₁ hi₁ j.castSucc = γ :: rest := by rw [mpdaSnoc_castSucc]; exact htop
    have hsnoc : (fun i => push i ++ if i = j.castSucc then rest else mpdaSnoc lo₁ hi₁ i) =
        mpdaSnoc (fun i => push i.castSucc ++ if i = j then rest else lo₁ i)
          (push (Fin.last k) ++ hi₁) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [mpdaSnoc_last, (Fin.castSucc_lt_last j).ne']
      · by_cases hi' : i' = j
        · subst hi'; simp [mpdaSnoc_castSucc]
        · simp [mpdaSnoc_castSucc, hi', Fin.castSucc_inj]
    rw [← hsnoc]
    exact OrderedMPDA.Step.stepPop hlt' htop' htr
  | @last _ _ _ γ rest push htr =>
    have hlt' : ∀ i : Fin (k + 1), i < Fin.last k → mpdaSnoc (fun _ => []) (γ :: rest) i = [] := by
      intro i
      refine Fin.lastCases (fun hi => ?_) (fun i' _ => ?_) i
      · exact absurd hi (lt_irrefl _)
      · simp [mpdaSnoc_castSucc]
    have htop' : mpdaSnoc (fun _ => []) (γ :: rest) (Fin.last k) = γ :: rest := mpdaSnoc_last _ _
    have hsnoc : (fun i => push i ++
          if i = Fin.last k then rest else mpdaSnoc (fun _ => []) (γ :: rest) i) =
        mpdaSnoc (fun i => push i.castSucc) (push (Fin.last k) ++ rest) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [mpdaSnoc_last]
      · simp [mpdaSnoc_castSucc, (Fin.castSucc_lt_last i').ne]
    rw [← hsnoc]
    exact OrderedMPDA.Step.stepPop hlt' htop' htr

lemma nonEmptyStep_append_hi {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {q₁ lo₁ hi₁ aOpt q₂ lo₂ hi₂} (h : NonEmptyStep M (q₁, lo₁, hi₁) aOpt (q₂, lo₂, hi₂))
    (u : List Γ) :
    NonEmptyStep M (q₁, lo₁, hi₁ ++ u) aOpt (q₂, lo₂, hi₂ ++ u) := by
  cases h with
  | lower hlt htop htr =>
    simpa [List.append_assoc] using NonEmptyStep.lower hlt htop htr
  | last htr =>
    simpa [List.append_assoc] using NonEmptyStep.last htr

lemma nonEmptyReach_append_hi {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {n q₁ lo₁ hi₁ q₂ lo₂ hi₂ w} (h : NonEmptyReach M n (q₁, lo₁, hi₁) w (q₂, lo₂, hi₂))
    (u : List Γ) :
    NonEmptyReach M n (q₁, lo₁, hi₁ ++ u) w (q₂, lo₂, hi₂ ++ u) := by
  generalize hc1 : (q₁, lo₁, hi₁) = c₁ at h
  generalize hc2 : (q₂, lo₂, hi₂) = c₂ at h
  induction h generalizing q₁ lo₁ hi₁ with
  | refl _ =>
    subst hc1; injection hc2 with hq h2; injection h2 with hlo hhi; subst hq; subst hlo; subst hhi
    exact NonEmptyReach.refl _
  | @stepEps _ _ c₂' _ _ hs _ ih =>
    subst hc1
    rcases c₂' with ⟨q', lo', hi'⟩
    exact NonEmptyReach.stepEps (nonEmptyStep_append_hi hs u) (ih rfl hc2)
  | @stepChar _ _ c₂' _ _ _ hs _ ih =>
    subst hc1
    rcases c₂' with ⟨q', lo', hi'⟩
    exact NonEmptyReach.stepChar (nonEmptyStep_append_hi hs u) (ih rfl hc2)

lemma nonEmptyReach_toReachN {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {n c₁ c₂ w} (h : NonEmptyReach M n c₁ w c₂) : ReachN M n c₁ w c₂ := by
  induction h with
  | refl c => exact ReachN.refl c
  | stepEps hs _ ih => exact ReachN.stepEps (nonEmptyStep_toStep hs) ih
  | stepChar hs _ ih => exact ReachN.stepChar (nonEmptyStep_toStep hs) ih

lemma reachN_trans {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {n₁ n₂ c₁ c₂ c₃ w₁ w₂} (h₁ : ReachN M n₁ c₁ w₁ c₂) (h₂ : ReachN M n₂ c₂ w₂ c₃) :
    ReachN M (n₁ + n₂) c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps hs _ ih =>
    have := ReachN.stepEps hs (ih h₂)
    rwa [Nat.succ_add]
  | stepChar hs _ ih =>
    have := ReachN.stepChar hs (ih h₂)
    rwa [Nat.succ_add]

lemma nonEmptyReach_trans {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {n₁ n₂ c₁ c₂ c₃ w₁ w₂} (h₁ : NonEmptyReach M n₁ c₁ w₁ c₂)
    (h₂ : NonEmptyReach M n₂ c₂ w₂ c₃) :
    NonEmptyReach M (n₁ + n₂) c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps hs _ ih =>
    have := NonEmptyReach.stepEps hs (ih h₂)
    rwa [Nat.succ_add]
  | stepChar hs _ ih =>
    have := NonEmptyReach.stepChar hs (ih h₂)
    rwa [Nat.succ_add]

lemma reach_iff_exists_reachN {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {q₁ lo₁ hi₁ q₂ lo₂ hi₂ w} :
    M.Reach (q₁, mpdaSnoc lo₁ hi₁) w (q₂, mpdaSnoc lo₂ hi₂) ↔
      ∃ n, ReachN M n (q₁, lo₁, hi₁) w (q₂, lo₂, hi₂) := by
  constructor
  · intro hr
    generalize hc1 : (q₁, mpdaSnoc lo₁ hi₁) = c₁ at hr
    generalize hc2 : (q₂, mpdaSnoc lo₂ hi₂) = c₂ at hr
    induction hr generalizing q₁ lo₁ hi₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq hst; subst hq
      obtain ⟨rfl, rfl⟩ := mpdaSnoc_eq_iff.mp hst
      exact ⟨0, ReachN.refl _⟩
    | @stepEps _ c₂' _ w hs _ ih =>
      subst hc1
      rcases c₂' with ⟨q', st'⟩
      have hst' := mpdaSnoc_of_fn st'
      rw [← hst'] at hs
      obtain ⟨n, hN⟩ := ih (by rw [hst']) hc2
      exact ⟨n + 1, ReachN.stepEps hs hN⟩
    | @stepChar _ c₂' _ a w hs _ ih =>
      subst hc1
      rcases c₂' with ⟨q', st'⟩
      have hst' := mpdaSnoc_of_fn st'
      rw [← hst'] at hs
      obtain ⟨n, hN⟩ := ih (by rw [hst']) hc2
      exact ⟨n + 1, ReachN.stepChar hs hN⟩
  · rintro ⟨n, hN⟩
    generalize hc1 : (q₁, lo₁, hi₁) = c₁ at hN
    generalize hc2 : (q₂, lo₂, hi₂) = c₂ at hN
    induction hN generalizing q₁ lo₁ hi₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq h2; injection h2 with hlo hhi; subst hq; subst hlo; subst hhi
      exact OrderedMPDA.Reach.refl _
    | stepEps hs _ ih =>
      injection hc1 with hq h2; injection h2 with hlo hhi; subst hq; subst hlo; subst hhi
      exact OrderedMPDA.Reach.stepEps hs (ih rfl hc2)
    | stepChar hs _ ih =>
      injection hc1 with hq h2; injection h2 with hlo hhi; subst hq; subst hlo; subst hhi
      exact OrderedMPDA.Reach.stepChar hs (ih rfl hc2)

/-- Classify any step of `M` on `mpdaSnoc lo hi` as either `stepEmpty` or `NonEmptyStep`. -/
lemma step_cases_snoc {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {q₁ lo₁ hi₁ aOpt q₂ lo₂ hi₂}
    (hs : M.Step (q₁, mpdaSnoc lo₁ hi₁) aOpt (q₂, mpdaSnoc lo₂ hi₂)) :
    (lo₁ = (fun _ => []) ∧ hi₁ = [] ∧
      ∃ push, (q₂, push) ∈ M.trans q₁ aOpt none ∧
        lo₂ = (fun i => push i.castSucc) ∧ hi₂ = push (Fin.last k)) ∨
    NonEmptyStep M (q₁, lo₁, hi₁) aOpt (q₂, lo₂, hi₂) := by
  generalize hc1 : (q₁, mpdaSnoc lo₁ hi₁) = c₁ at hs
  generalize hc2 : (q₂, mpdaSnoc lo₂ hi₂) = c₂ at hs
  cases hs with
  | @stepEmpty _ q' _ push htr =>
    injection hc1 with hq1 hst1; subst hq1
    injection hc2 with hq2 hst2; subst hq2
    have h1 : lo₁ = (fun _ => []) ∧ hi₁ = [] := mpdaSnoc_eq_iff.mp (hst1.trans mpdaSnoc_empty.symm)
    have h2 : lo₂ = (fun i => push i.castSucc) ∧ hi₂ = push (Fin.last k) := by
      have := mpdaSnoc_of_fn push
      exact mpdaSnoc_eq_iff.mp (hst2.trans this.symm)
    exact Or.inl ⟨h1.1, h1.2, push, htr, h2.1, h2.2⟩
  | @stepPop _ q' _ j γ rest st push hlt htop htr =>
    injection hc1 with hq1 hst1; subst hq1; subst hst1
    injection hc2 with hq2 hst2; subst hq2
    by_cases hj : j = Fin.last k
    · subst hj
      have hlo1 : lo₁ = fun _ => [] := funext fun i => by
        simpa [mpdaSnoc_castSucc] using hlt i.castSucc (Fin.castSucc_lt_last i)
      have hhi1 : hi₁ = γ :: rest := by simpa [mpdaSnoc_last] using htop
      have h2 : lo₂ = (fun i => push i.castSucc) ∧ hi₂ = push (Fin.last k) ++ rest := by
        have hsn : (fun i => push i ++ if i = Fin.last k then rest else mpdaSnoc lo₁ hi₁ i) =
            mpdaSnoc (fun i => push i.castSucc) (push (Fin.last k) ++ rest) := by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [mpdaSnoc_last]
          · simp [mpdaSnoc_castSucc, hlo1, (Fin.castSucc_lt_last i').ne]
        exact mpdaSnoc_eq_iff.mp (hst2.trans hsn)
      subst hlo1; subst hhi1; rcases h2 with ⟨rfl, rfl⟩
      exact Or.inr (NonEmptyStep.last htr)
    · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
      obtain ⟨j', hj_eq⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.1, hjlt⟩, Fin.ext rfl⟩
      subst hj_eq
      have hlt' : ∀ i : Fin k, i < j' → lo₁ i = [] := fun i hi => by
        simpa [mpdaSnoc_castSucc] using hlt i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi)
      have htop' : lo₁ j' = γ :: rest := by simpa [mpdaSnoc_castSucc] using htop
      have h2 : lo₂ = (fun i => push i.castSucc ++ if i = j' then rest else lo₁ i) ∧
          hi₂ = push (Fin.last k) ++ hi₁ := by
        have hsn : (fun i => push i ++ if i = j'.castSucc then rest else mpdaSnoc lo₁ hi₁ i) =
            mpdaSnoc (fun i => push i.castSucc ++ if i = j' then rest else lo₁ i)
              (push (Fin.last k) ++ hi₁) := by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [mpdaSnoc_last, (Fin.castSucc_lt_last j').ne']
          · by_cases hi' : i' = j'
            · subst hi'; simp [mpdaSnoc_castSucc]
            · simp [mpdaSnoc_castSucc, hi', Fin.castSucc_inj]
        exact mpdaSnoc_eq_iff.mp (hst2.trans hsn)
      rcases h2 with ⟨rfl, rfl⟩
      exact Or.inr (NonEmptyStep.lower hlt' htop' htr)

/-- Prefix splitting for `ReachN`: any run from `(q₁, lo₁, v₁ ++ u)` to `(q₂, empty, [])` splits
at the first moment `(lo, hi) = (empty, u)` into a `NonEmptyReach` draining `v₁` and a remaining
`ReachN` from `u`. -/
lemma reachN_split_suffix {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)} :
    ∀ {n q₁ lo₁ v₁ u q₂ w},
      ReachN M n (q₁, lo₁, v₁ ++ u) w (q₂, fun _ => [], []) →
      ∃ (r : Q) (n₁ n₂ : ℕ) (w₁ w₂ : List α),
        n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        NonEmptyReach M n₁ (q₁, lo₁, v₁) w₁ (r, fun _ => [], []) ∧
        ReachN M n₂ (r, fun _ => [], u) w₂ (q₂, fun _ => [], []) := by
  intro n
  induction n with
  | zero =>
    intro q₁ lo₁ v₁ u q₂ w hr
    generalize hhi : v₁ ++ u = hi at hr
    cases hr with
    | refl =>
      have ⟨hv1, hu⟩ := List.append_eq_nil_iff.mp hhi
      subst hv1; subst hu
      exact ⟨q₁, 0, 0, [], [], rfl, rfl, NonEmptyReach.refl _, ReachN.refl _⟩
  | succ n ih =>
    intro q₁ lo₁ v₁ u q₂ w hr
    by_cases hdone : lo₁ = (fun _ => []) ∧ v₁ = []
    · rcases hdone with ⟨rfl, rfl⟩
      exact ⟨q₁, 0, n + 1, [], w, Nat.zero_add _, rfl, NonEmptyReach.refl _, hr⟩
    · generalize hhi : v₁ ++ u = hi at hr
      cases hr with
      | @stepEps _ _ _ _ q' lo' hi' _ _ hs hrest =>
        rcases step_cases_snoc hs with ⟨hlo0, hhi0, _⟩ | hne
        · exfalso; rw [hhi0] at hhi; exact hdone ⟨hlo0, (List.append_eq_nil_iff.mp hhi).1⟩
        · cases hne with
          | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
            rw [← hhi, ← List.append_assoc] at hrest
            obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest
            exact ⟨r, n₁ + 1, n₂, w₁, w₂, by omega, rfl,
              NonEmptyReach.stepEps (NonEmptyStep.lower hlt htop htr) h1, h2⟩
          | @last _ _ _ γ rest push htr =>
            cases v₁ with
            | nil => exact absurd ⟨rfl, rfl⟩ hdone
            | cons γ' v₁' =>
              injection hhi with hγ hrest_eq; subst hγ; subst hrest_eq
              have hrest' : ReachN M n
                  (q', fun i => push i.castSucc, (push (Fin.last k) ++ v₁') ++ u)
                  w (q₂, fun _ => [], []) := by
                change ReachN M n
                  (q', fun i => push i.castSucc, push (Fin.last k) ++ (v₁' ++ u))
                  w (q₂, fun _ => [], []) at hrest
                rwa [← List.append_assoc] at hrest
              obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest'
              exact ⟨r, n₁ + 1, n₂, w₁, w₂, by omega, rfl,
                NonEmptyReach.stepEps (NonEmptyStep.last htr) h1, h2⟩
      | @stepChar _ _ _ _ q' lo' hi' _ a w' hs hrest =>
        rcases step_cases_snoc hs with ⟨hlo0, hhi0, _⟩ | hne
        · exfalso; rw [hhi0] at hhi; exact hdone ⟨hlo0, (List.append_eq_nil_iff.mp hhi).1⟩
        · cases hne with
          | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
            rw [← hhi, ← List.append_assoc] at hrest
            obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest
            exact ⟨r, n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
              NonEmptyReach.stepChar (NonEmptyStep.lower hlt htop htr) h1, h2⟩
          | @last _ _ _ γ rest push htr =>
            cases v₁ with
            | nil => exact absurd ⟨rfl, rfl⟩ hdone
            | cons γ' v₁' =>
              injection hhi with hγ hrest_eq; subst hγ; subst hrest_eq
              have hrest' : ReachN M n
                  (q', fun i => push i.castSucc, (push (Fin.last k) ++ v₁') ++ u)
                  w' (q₂, fun _ => [], []) := by
                change ReachN M n
                  (q', fun i => push i.castSucc, push (Fin.last k) ++ (v₁' ++ u))
                  w' (q₂, fun _ => [], []) at hrest
                rwa [← List.append_assoc] at hrest
              obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest'
              exact ⟨r, n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
                NonEmptyReach.stepChar (NonEmptyStep.last htr) h1, h2⟩

/-- Same prefix splitting for `NonEmptyReach`, preserving the `NonEmptyReach` property on both
halves. -/
lemma nonEmptyReach_split_suffix {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)} :
    ∀ {n q₁ lo₁ v₁ u q₂ w},
      NonEmptyReach M n (q₁, lo₁, v₁ ++ u) w (q₂, fun _ => [], []) →
      ∃ (r : Q) (n₁ n₂ : ℕ) (w₁ w₂ : List α),
        n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        NonEmptyReach M n₁ (q₁, lo₁, v₁) w₁ (r, fun _ => [], []) ∧
        NonEmptyReach M n₂ (r, fun _ => [], u) w₂ (q₂, fun _ => [], []) := by
  intro n
  induction n with
  | zero =>
    intro q₁ lo₁ v₁ u q₂ w hr
    generalize hhi : v₁ ++ u = hi at hr
    cases hr with
    | refl =>
      have ⟨hv1, hu⟩ := List.append_eq_nil_iff.mp hhi
      subst hv1; subst hu
      exact ⟨q₁, 0, 0, [], [], rfl, rfl, NonEmptyReach.refl _, NonEmptyReach.refl _⟩
  | succ n ih =>
    intro q₁ lo₁ v₁ u q₂ w hr
    by_cases hdone : lo₁ = (fun _ => []) ∧ v₁ = []
    · rcases hdone with ⟨rfl, rfl⟩
      exact ⟨q₁, 0, n + 1, [], w, Nat.zero_add _, rfl, NonEmptyReach.refl _, hr⟩
    · generalize hhi : v₁ ++ u = hi at hr
      cases hr with
      | @stepEps _ _ c₂' _ _ hs hrest =>
        cases hs with
        | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
          rw [← hhi, ← List.append_assoc] at hrest
          obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest
          exact ⟨r, n₁ + 1, n₂, w₁, w₂, by omega, rfl,
            NonEmptyReach.stepEps (NonEmptyStep.lower hlt htop htr) h1, h2⟩
        | @last _ q' _ γ rest push htr =>
          cases v₁ with
          | nil => exact absurd ⟨rfl, rfl⟩ hdone
          | cons γ' v₁' =>
            injection hhi with hγ hrest_eq; subst hγ; subst hrest_eq
            have hrest' : NonEmptyReach M n
                (q', fun i => push i.castSucc, (push (Fin.last k) ++ v₁') ++ u)
                w (q₂, fun _ => [], []) := by
              change NonEmptyReach M n
                (q', fun i => push i.castSucc, push (Fin.last k) ++ (v₁' ++ u))
                w (q₂, fun _ => [], []) at hrest
              rwa [← List.append_assoc] at hrest
            obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest'
            exact ⟨r, n₁ + 1, n₂, w₁, w₂, by omega, rfl,
              NonEmptyReach.stepEps (NonEmptyStep.last htr) h1, h2⟩
      | @stepChar _ _ c₂' _ a w' hs hrest =>
        cases hs with
        | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
          rw [← hhi, ← List.append_assoc] at hrest
          obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest
          exact ⟨r, n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
            NonEmptyReach.stepChar (NonEmptyStep.lower hlt htop htr) h1, h2⟩
        | @last _ q' _ γ rest push htr =>
          cases v₁ with
          | nil => exact absurd ⟨rfl, rfl⟩ hdone
          | cons γ' v₁' =>
            injection hhi with hγ hrest_eq; subst hγ; subst hrest_eq
            have hrest' : NonEmptyReach M n
                (q', fun i => push i.castSucc, (push (Fin.last k) ++ v₁') ++ u)
                w' (q₂, fun _ => [], []) := by
              change NonEmptyReach M n
                (q', fun i => push i.castSucc, push (Fin.last k) ++ (v₁' ++ u))
                w' (q₂, fun _ => [], []) at hrest
              rwa [← List.append_assoc] at hrest
            obtain ⟨r, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := ih hrest'
            exact ⟨r, n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
              NonEmptyReach.stepChar (NonEmptyStep.last htr) h1, h2⟩

/-- Pure lower-stack run: only `NonEmptyStep.lower` transitions until all `k` lower stacks are
empty, accumulating pushed strings onto stack `k`. -/
inductive LowerRun {Q Γ α : Type} {k : ℕ} (M : OrderedMPDA Q Γ α (k + 1)) :
    ℕ → (Q × (Fin k → List Γ)) → List α → (Q × List Γ) → Prop
  | refl (q : Q) : LowerRun M 0 (q, fun _ => []) [] (q, [])
  | stepEps {n q₁ lo₁ q' j γ rest push r w v} :
      (∀ i : Fin k, i < j → lo₁ i = []) →
      lo₁ j = γ :: rest →
      (q', push) ∈ M.trans q₁ none (some (j.castSucc, γ)) →
      LowerRun M n (q', fun i => push i.castSucc ++ if i = j then rest else lo₁ i) w (r, v) →
      LowerRun M (n + 1) (q₁, lo₁) w (r, v ++ push (Fin.last k))
  | stepChar {n q₁ lo₁ q' j γ rest push r a w v} :
      (∀ i : Fin k, i < j → lo₁ i = []) →
      lo₁ j = γ :: rest →
      (q', push) ∈ M.trans q₁ (some a) (some (j.castSucc, γ)) →
      LowerRun M n (q', fun i => push i.castSucc ++ if i = j then rest else lo₁ i) w (r, v) →
      LowerRun M (n + 1) (q₁, lo₁) (a :: w) (r, v ++ push (Fin.last k))

lemma lowerRun_toNonEmptyReach {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)}
    {n q₁ lo₁ r v w} (h : LowerRun M n (q₁, lo₁) w (r, v)) (hi : List Γ) :
    NonEmptyReach M n (q₁, lo₁, hi) w (r, fun _ => [], v ++ hi) := by
  generalize hc1 : (q₁, lo₁) = c₁ at h
  generalize hc2 : (r, v) = c₂ at h
  induction h generalizing q₁ lo₁ r v hi with
  | refl q =>
    injection hc1 with hq hlo; subst hq; subst hlo
    injection hc2 with hr hv; subst hr; subst hv
    exact NonEmptyReach.refl _
  | stepEps hlt htop htr _ ih =>
    injection hc1 with hq hlo; subst hq; subst hlo
    injection hc2 with hr hv; subst hr; subst hv
    simpa [List.append_assoc] using
      NonEmptyReach.stepEps (NonEmptyStep.lower hlt htop htr) (ih _ rfl rfl)
  | stepChar hlt htop htr _ ih =>
    injection hc1 with hq hlo; subst hq; subst hlo
    injection hc2 with hr hv; subst hr; subst hv
    simpa [List.append_assoc] using
      NonEmptyReach.stepChar (NonEmptyStep.lower hlt htop htr) (ih _ rfl rfl)

/-- Split any `ReachN` at the first moment the `k` lower stacks are all empty. -/
lemma reachN_split_lower {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)} :
    ∀ {n q₁ lo₁ hi₁ q₂ w},
      ReachN M n (q₁, lo₁, hi₁) w (q₂, fun _ => [], []) →
      ∃ (r : Q) (v : List Γ) (n₁ n₂ : ℕ) (w₁ w₂ : List α),
        n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        LowerRun M n₁ (q₁, lo₁) w₁ (r, v) ∧
        ReachN M n₂ (r, fun _ => [], v ++ hi₁) w₂ (q₂, fun _ => [], []) := by
  intro n
  induction n with
  | zero =>
    intro q₁ lo₁ hi₁ q₂ w hr
    cases hr with
    | refl => exact ⟨q₁, [], 0, 0, [], [], rfl, rfl, LowerRun.refl _, ReachN.refl _⟩
  | succ n ih =>
    intro q₁ lo₁ hi₁ q₂ w hr
    by_cases hlo : lo₁ = fun _ => []
    · subst hlo
      exact ⟨q₁, [], 0, n + 1, [], w, Nat.zero_add _, rfl, LowerRun.refl _, hr⟩
    · cases hr with
      | @stepEps _ _ _ _ q' lo' hi' _ _ hs hrest =>
        rcases step_cases_snoc hs with ⟨hlo0, _, _⟩ | hne
        · exact absurd hlo0 hlo
        · cases hne with
          | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
            obtain ⟨r, v, n₁, n₂, w₁, w₂, hn, rfl, hloR, hrem⟩ := ih hrest
            rw [← List.append_assoc] at hrem
            exact ⟨r, v ++ push (Fin.last k), n₁ + 1, n₂, w₁, w₂, by omega, rfl,
              LowerRun.stepEps hlt htop htr hloR, hrem⟩
          | last => exact absurd rfl hlo
      | @stepChar _ _ _ _ q' lo' hi' _ a w' hs hrest =>
        rcases step_cases_snoc hs with ⟨hlo0, _, _⟩ | hne
        · exact absurd hlo0 hlo
        · cases hne with
          | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
            obtain ⟨r, v, n₁, n₂, w₁, w₂, hn, rfl, hloR, hrem⟩ := ih hrest
            rw [← List.append_assoc] at hrem
            exact ⟨r, v ++ push (Fin.last k), n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
              LowerRun.stepChar hlt htop htr hloR, hrem⟩
          | last => exact absurd rfl hlo

/-- Same lower-stack split for `NonEmptyReach`. -/
lemma nonEmptyReach_split_lower {Q Γ α : Type} {k : ℕ} {M : OrderedMPDA Q Γ α (k + 1)} :
    ∀ {n q₁ lo₁ hi₁ q₂ w},
      NonEmptyReach M n (q₁, lo₁, hi₁) w (q₂, fun _ => [], []) →
      ∃ (r : Q) (v : List Γ) (n₁ n₂ : ℕ) (w₁ w₂ : List α),
        n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        LowerRun M n₁ (q₁, lo₁) w₁ (r, v) ∧
        NonEmptyReach M n₂ (r, fun _ => [], v ++ hi₁) w₂ (q₂, fun _ => [], []) := by
  intro n
  induction n with
  | zero =>
    intro q₁ lo₁ hi₁ q₂ w hr
    cases hr with
    | refl => exact ⟨q₁, [], 0, 0, [], [], rfl, rfl, LowerRun.refl _, NonEmptyReach.refl _⟩
  | succ n ih =>
    intro q₁ lo₁ hi₁ q₂ w hr
    by_cases hlo : lo₁ = fun _ => []
    · subst hlo
      exact ⟨q₁, [], 0, n + 1, [], w, Nat.zero_add _, rfl, LowerRun.refl _, hr⟩
    · cases hr with
      | @stepEps _ _ c₂' _ _ hs hrest =>
        cases hs with
        | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
          obtain ⟨r, v, n₁, n₂, w₁, w₂, hn, rfl, hloR, hrem⟩ := ih hrest
          rw [← List.append_assoc] at hrem
          exact ⟨r, v ++ push (Fin.last k), n₁ + 1, n₂, w₁, w₂, by omega, rfl,
            LowerRun.stepEps hlt htop htr hloR, hrem⟩
        | last => exact absurd rfl hlo
      | @stepChar _ _ c₂' _ a w' hs hrest =>
        cases hs with
        | @lower _ _ _ j γ rest _ _ push hlt htop htr =>
          obtain ⟨r, v, n₁, n₂, w₁, w₂, hn, rfl, hloR, hrem⟩ := ih hrest
          rw [← List.append_assoc] at hrem
          exact ⟨r, v ++ push (Fin.last k), n₁ + 1, n₂, a :: w₁, w₂, by omega, rfl,
            LowerRun.stepChar hlt htop htr hloR, hrem⟩
        | last => exact absurd rfl hlo

/-- A state-threaded chain matching stack contents `u : List Γ` from state `a` to state `b` via a
list of triples `ms : List (Γ × Q × Q)`. -/
inductive StateChain {Q Γ : Type} : List Γ → Q → Q → List (Γ × Q × Q) → Prop
  | nil (q : Q) : StateChain [] q q []
  | cons {γ : Γ} {u : List Γ} {q₁ q₂ q₃ : Q} {ms : List (Γ × Q × Q)} :
      StateChain u q₂ q₃ ms → StateChain (γ :: u) q₁ q₃ ((γ, q₁, q₂) :: ms)

lemma stateChain_append {Q Γ : Type} {u₁ u₂ : List Γ} {q₁ q₂ q₃ : Q}
    {ms₁ ms₂ : List (Γ × Q × Q)}
    (h₁ : StateChain u₁ q₁ q₂ ms₁) (h₂ : StateChain u₂ q₂ q₃ ms₂) :
    StateChain (u₁ ++ u₂) q₁ q₃ (ms₁ ++ ms₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons _ ih => exact StateChain.cons (ih h₂)


end Semilinearity

end Papers.arxiv_2212_01301
