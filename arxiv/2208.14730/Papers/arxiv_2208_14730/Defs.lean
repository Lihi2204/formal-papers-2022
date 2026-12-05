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
public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation

import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Sensing $5' \to 3'$ Watson-Crick Automata: Definitions and Basic Properties

This module formalizes Section 2 (sensing $5' \to 3'$ Watson-Crick automata, restricted variants,
determinism, state-determinism, and quasi-determinism), Section 4 Propositions 3 and 4, and
Section 4.1 Proposition 5 and Corollary 2 of Benedek Nagy,
*Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`).

## Main definitions

* `Papers.arxiv_2208_14730.SensingWKAutomaton`: sensing $5' \to 3'$ Watson-Crick automaton
  $A = (T, Q, q_0, F, \delta)$ with finite transition support.
* `SensingWKAutomaton.Step`, `SensingWKAutomaton.Reaches`, `SensingWKAutomaton.Trace`,
  `SensingWKAutomaton.language`: configuration transitions, multi-step computations, explicit
  left/right read traces, and accepted language `L(A)`.
* `LangEquivModEmpty`: language equivalence modulo the empty word
  (`L₁ - 1 = L₂ - 1`, `main.tex:165`).
* Restricted variants (`IsStateless` / N, `IsAllFinal` / F, `IsSimple` / S, `IsOneLimited` / 1)
  and determinism variants (`IsDeterministic` / D, `IsStateDeterministic` / sD,
  `IsQuasiDeterministic` / qD) together with their combined classes.
* Language classes: `linLang`, `twoDetLIN`, `sDLang`, `qDLang`, `qDSLang`, `qD1Lang`, `qDFLang`,
  `qDFSLang`, `qDF1Lang`, `qDNLang`, `qDNSLang`, `qDN1Lang`, `nLang`, `nsLang`, `n1Lang`, `d1Lang`,
  and `regLang`.

## Main results

* `SensingWKAutomaton.isQuasiDeterministic_of_isDeterministic`: Section 4, Proposition 3.
* `SensingWKAutomaton.isQuasiDeterministic_of_isStateDeterministic`: Section 4, Proposition 4.
* `SensingWKAutomaton.isQuasiDeterministic_of_isStateless`: Section 4.1, Proposition 5.
* `nLang_eq_qDNLang`, `nsLang_eq_qDNSLang`, `n1Lang_eq_qDN1Lang`: Section 4.1, Corollary 2.
-/

public section

namespace Papers.arxiv_2208_14730

universe u v

/-- A sensing $5' \to 3'$ Watson-Crick automaton $A = (T, Q, q_0, F, \delta)$
(Section 2, `main.tex:134-142`), where `δ : Q × T* × T* → 2^Q` is non-empty for only finitely
many triples `(q, u, v)`. Finiteness of `Q` is supplied as a `[Finite Q]`/`[Fintype Q]` hypothesis
where finite state sets are quantified over. -/
@[ext]
structure SensingWKAutomaton (T : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of final (accepting) states `F`. -/
  accept : Set Q
  /-- Transition mapping `δ(q, u, v) ⊆ Q`. -/
  step : Q → List T → List T → Set Q
  /-- Only finitely many triples `(q, u, v)` have a non-empty transition target set. -/
  finite_support : {t : Q × List T × List T | (step t.1 t.2.1 t.2.2).Nonempty}.Finite

/-- Equivalence of languages modulo the empty word $\lambda$ (`main.tex:165`):
`L₁` and `L₂` contain the same non-empty words. -/
def LangEquivModEmpty {T : Type u} (L₁ L₂ : Language T) : Prop :=
  L₁ - 1 = L₂ - 1

/-- Characterization of `LangEquivModEmpty` in terms of non-empty words. -/
theorem langEquivModEmpty_iff {T : Type u} {L₁ L₂ : Language T} :
    LangEquivModEmpty L₁ L₂ ↔ ∀ w : List T, w ≠ [] → (w ∈ L₁ ↔ w ∈ L₂) := by
  constructor
  · intro h w hw
    have hmem : w ∈ L₁ - 1 ↔ w ∈ L₂ - 1 := Set.ext_iff.mp h w
    rw [Language.mem_sub, Language.mem_sub, Language.mem_one] at hmem
    exact ⟨fun hw₁ ↦ (hmem.mp ⟨hw₁, hw⟩).1, fun hw₂ ↦ (hmem.mpr ⟨hw₂, hw⟩).1⟩
  · intro h
    ext w
    simp only [Language.mem_sub, Language.mem_one]
    constructor
    · rintro ⟨hw₁, hne⟩
      exact ⟨(h w hne).mp hw₁, hne⟩
    · rintro ⟨hw₂, hne⟩
      exact ⟨(h w hne).mpr hw₂, hne⟩

/-- Closure of a language class under equivalence modulo the empty word. -/
def modEmptyClass {T : Type u} (𝒞 : Set (Language T)) : Set (Language T) :=
  {L : Language T | ∃ L' ∈ 𝒞, LangEquivModEmpty L L'}

/-- Membership characterization for `modEmptyClass`. -/
theorem mem_modEmptyClass_iff {T : Type u} {𝒞 : Set (Language T)} {L : Language T} :
    L ∈ modEmptyClass 𝒞 ↔ ∃ L' ∈ 𝒞, LangEquivModEmpty L L' :=
  Iff.rfl

namespace SensingWKAutomaton

variable {T : Type u} {Q : Type v}

/-- One computation step `(q, x ++ w' ++ y) ⇒ (q', w')` iff `q' ∈ A.step q x y`
(Section 2, `main.tex:155-156`). -/
def Step (A : SensingWKAutomaton T Q) (c₁ c₂ : Q × List T) : Prop :=
  ∃ x y : List T, c₂.1 ∈ A.step c₁.1 x y ∧ c₁.2 = x ++ c₂.2 ++ y

/-- Characterization of a single configuration step `Step`. -/
theorem step_iff (A : SensingWKAutomaton T Q) (c₁ c₂ : Q × List T) :
    A.Step c₁ c₂ ↔ ∃ x y : List T, c₂.1 ∈ A.step c₁.1 x y ∧ c₁.2 = x ++ c₂.2 ++ y :=
  Iff.rfl

/-- Constructor for a single configuration step `A.Step (q, w) (q', w')`. -/
theorem Step.mk {A : SensingWKAutomaton T Q} {q q' : Q} {w w' x y : List T}
    (hstep : q' ∈ A.step q x y) (hw : w = x ++ w' ++ y) :
    A.Step (q, w) (q', w') :=
  ⟨x, y, hstep, hw⟩

/-- Reflexive and transitive closure `⇒*` of `Step`. -/
abbrev Reaches (A : SensingWKAutomaton T Q) : Q × List T → Q × List T → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by a sensing $5' \to 3'$ WK automaton `A` (`main.tex:158-159`). -/
def language (A : SensingWKAutomaton T Q) : Language T :=
  {w : List T | ∃ qF ∈ A.accept, A.Reaches (A.start, w) (qF, [])}

/-- Membership characterization for `SensingWKAutomaton.language`. -/
theorem mem_language_iff (A : SensingWKAutomaton T Q) (w : List T) :
    w ∈ A.language ↔ ∃ qF ∈ A.accept, A.Reaches (A.start, w) (qF, []) :=
  Iff.rfl

/-- An `n`-step read trace `A.Trace n q X Y q'` recording that `A` can move in `n` steps from
state `q` to state `q'` while consuming prefix `X` with the left head and suffix `Y` with the
right head. -/
inductive Trace (A : SensingWKAutomaton T Q) : ℕ → Q → List T → List T → Q → Prop
  | nil (q : Q) : Trace A 0 q [] [] q
  | cons {n : ℕ} {q q₁ q₂ : Q} {x y X Y : List T}
      (hstep : q₁ ∈ A.step q x y) (hrest : Trace A n q₁ X Y q₂) :
      Trace A (n + 1) q (x ++ X) (Y ++ y) q₂

/-- Composing two traces appends left reads in order and right reads in reverse order. -/
theorem Trace.trans {A : SensingWKAutomaton T Q} {n₁ n₂ : ℕ} {q₁ q₂ q₃ : Q}
    {X₁ Y₁ X₂ Y₂ : List T}
    (h₁ : A.Trace n₁ q₁ X₁ Y₁ q₂) (h₂ : A.Trace n₂ q₂ X₂ Y₂ q₃) :
    A.Trace (n₁ + n₂) q₁ (X₁ ++ X₂) (Y₂ ++ Y₁) q₃ := by
  induction h₁ with
  | nil q =>
    simpa only [Nat.zero_add, List.nil_append, List.append_nil] using h₂
  | @cons n q q' q'' x y X Y hstep _ ih =>
    have h := Trace.cons hstep (ih h₂)
    rw [Nat.add_right_comm]
    simpa only [List.append_assoc] using h

/-- Single-step trace constructor. -/
theorem Trace.single {A : SensingWKAutomaton T Q} {q q' : Q} {x y : List T}
    (h : q' ∈ A.step q x y) :
    A.Trace 1 q x y q' := by
  simpa only [List.append_nil, List.nil_append] using Trace.cons h (Trace.nil q')

/-- Context insertion: a trace `A.Trace n q X Y q'` acts on any middle word `m` to yield
`(q, X ++ m ++ Y) ⇒* (q', m)`. -/
theorem Trace.reaches {A : SensingWKAutomaton T Q} {n : ℕ} {q q' : Q} {X Y : List T}
    (h : A.Trace n q X Y q') (m : List T) :
    A.Reaches (q, X ++ m ++ Y) (q', m) := by
  induction h with
  | nil q =>
    simpa only [List.nil_append, List.append_nil] using Relation.ReflTransGen.refl
  | @cons n q q₁ q₂ x y X Y hstep _ ih =>
    have h1 : A.Step (q, (x ++ X) ++ m ++ (Y ++ y)) (q₁, X ++ m ++ Y) :=
      ⟨x, y, hstep, by simp only [List.append_assoc]⟩
    exact Relation.ReflTransGen.head h1 ih

/-- Every multi-step computation `(q, w) ⇒* (q', w')` is realized by an explicit `Trace`. -/
theorem exists_trace_of_reaches {A : SensingWKAutomaton T Q} {q q' : Q} {w w' : List T}
    (h : A.Reaches (q, w) (q', w')) :
    ∃ n X Y, A.Trace n q X Y q' ∧ w = X ++ w' ++ Y := by
  have aux : ∀ c₁ c₂ : Q × List T, A.Reaches c₁ c₂ →
      ∃ n X Y, A.Trace n c₁.1 X Y c₂.1 ∧ c₁.2 = X ++ c₂.2 ++ Y := by
    intro c₁ c₂ h'
    induction h' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, [], [], Trace.nil c₂.1, by simp only [List.nil_append, List.append_nil]⟩
    | @head a b hab _ ih =>
      rcases hab with ⟨x, y, hstep, hw⟩
      obtain ⟨n, X, Y, htr, hb⟩ := ih
      refine ⟨n + 1, x ++ X, Y ++ y, Trace.cons hstep htr, ?_⟩
      rw [hw, hb]
      simp only [List.append_assoc]
  exact aux (q, w) (q', w') h

/-- Characterization of `Reaches` via `Trace`. -/
theorem reaches_iff_exists_trace (A : SensingWKAutomaton T Q) (q q' : Q) (w w' : List T) :
    A.Reaches (q, w) (q', w') ↔ ∃ n X Y, A.Trace n q X Y q' ∧ w = X ++ w' ++ Y := by
  constructor
  · exact exists_trace_of_reaches
  · rintro ⟨n, X, Y, htr, rfl⟩
    exact htr.reaches w'

/-- Characterization of accepted language membership via `Trace`. -/
theorem mem_language_iff_exists_trace (A : SensingWKAutomaton T Q) (w : List T) :
    w ∈ A.language ↔ ∃ qF ∈ A.accept, ∃ n X Y, A.Trace n A.start X Y qF ∧ w = X ++ Y := by
  constructor
  · rintro ⟨qF, hqF, hreach⟩
    obtain ⟨n, X, Y, htr, hw⟩ := exists_trace_of_reaches hreach
    exact ⟨qF, hqF, n, X, Y, htr, by simpa only [List.append_nil] using hw⟩
  · rintro ⟨qF, hqF, n, X, Y, htr, rfl⟩
    refine ⟨qF, hqF, ?_⟩
    simpa only [List.append_nil] using htr.reaches []

/-- Splitting an `(n₁ + n₂)`-step trace into an `n₁`-step prefix trace and an `n₂`-step suffix
trace. -/
theorem Trace.split {A : SensingWKAutomaton T Q} {n₁ n₂ : ℕ} {q q' : Q} {X Y : List T}
    (h : A.Trace (n₁ + n₂) q X Y q') :
    ∃ qm X₁ Y₁ X₂ Y₂,
      A.Trace n₁ q X₁ Y₁ qm ∧ A.Trace n₂ qm X₂ Y₂ q' ∧ X = X₁ ++ X₂ ∧ Y = Y₂ ++ Y₁ := by
  induction n₁ generalizing q X Y with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨q, [], [], X, Y, Trace.nil q, h, rfl, (List.append_nil Y).symm⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    cases h with
    | @cons _ _ q₁ _ x y Xr Yr hstep hrest =>
      obtain ⟨qm, X₁, Y₁, X₂, Y₂, h1, h2, rfl, rfl⟩ := ih hrest
      refine ⟨qm, x ++ X₁, Y₁ ++ y, X₂, Y₂, Trace.cons hstep h1, h2, ?_, ?_⟩
      · simp only [List.append_assoc]
      · simp only [List.append_assoc]

/-- Splitting a trace at any intermediate index `k ≤ n`. -/
theorem Trace.split_at {A : SensingWKAutomaton T Q} {n k : ℕ} (hk : k ≤ n)
    {q q' : Q} {X Y : List T} (h : A.Trace n q X Y q') :
    ∃ qm X₁ Y₁ X₂ Y₂,
      A.Trace k q X₁ Y₁ qm ∧ A.Trace (n - k) qm X₂ Y₂ q' ∧ X = X₁ ++ X₂ ∧ Y = Y₂ ++ Y₁ := by
  have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
  exact Trace.split (hnk.symm ▸ h)

private lemma flatten_replicate_succ_right (Y : List T) :
    ∀ k : ℕ, (List.replicate (k + 1) Y).flatten = (List.replicate k Y).flatten ++ Y
  | 0 => by simp
  | m + 1 => by
    calc
      (List.replicate (m + 2) Y).flatten = Y ++ (List.replicate (m + 1) Y).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      _ = Y ++ ((List.replicate m Y).flatten ++ Y) := by
        rw [flatten_replicate_succ_right Y m]
      _ = (Y ++ (List.replicate m Y).flatten) ++ Y := by
        rw [List.append_assoc]
      _ = (List.replicate (m + 1) Y).flatten ++ Y := by
        rw [List.replicate_succ, List.flatten_cons]

/-- Iterating a cycle trace `k` times. -/
theorem Trace.iterate {A : SensingWKAutomaton T Q} {n : ℕ} {q : Q} {X Y : List T}
    (h : A.Trace n q X Y q) :
    ∀ k : ℕ, A.Trace (k * n) q ((List.replicate k X).flatten) ((List.replicate k Y).flatten) q
  | 0 => by simpa only [Nat.zero_mul, List.replicate_zero, List.flatten_nil] using Trace.nil q
  | k + 1 => by
    have ih := h.iterate k
    have hstep := h.trans ih
    rw [Nat.succ_mul, Nat.add_comm]
    rw [List.replicate_succ, List.flatten_cons, flatten_replicate_succ_right Y k]
    exact hstep

/-- Maximum string length read by either head in any transition of `A` (the radius of `A`). -/
noncomputable def maxReadLen (A : SensingWKAutomaton T Q) : ℕ :=
  sSup {n : ℕ | ∃ (q : Q) (u v : List T), (A.step q u v).Nonempty ∧ (n = u.length ∨ n = v.length)}

private lemma finite_readLenSet (A : SensingWKAutomaton T Q) :
    {n : ℕ | ∃ (q : Q) (u v : List T),
      (A.step q u v).Nonempty ∧ (n = u.length ∨ n = v.length)}.Finite := by
  have h1 : (fun t : Q × List T × List T ↦ t.2.1.length) ''
      {t : Q × List T × List T | (A.step t.1 t.2.1 t.2.2).Nonempty} |>.Finite :=
    A.finite_support.image _
  have h2 : (fun t : Q × List T × List T ↦ t.2.2.length) ''
      {t : Q × List T × List T | (A.step t.1 t.2.1 t.2.2).Nonempty} |>.Finite :=
    A.finite_support.image _
  refine (h1.union h2).subset ?_
  rintro n ⟨q, u, v, hne, rfl | rfl⟩
  · exact Or.inl ⟨(q, u, v), hne, rfl⟩
  · exact Or.inr ⟨(q, u, v), hne, rfl⟩

/-- The left string read in any transition of `A` has length at most `A.maxReadLen`. -/
theorem length_left_le_maxReadLen {A : SensingWKAutomaton T Q} {q q' : Q} {u v : List T}
    (h : q' ∈ A.step q u v) :
    u.length ≤ A.maxReadLen :=
  le_csSup A.finite_readLenSet.bddAbove ⟨q, u, v, ⟨q', h⟩, Or.inl rfl⟩

/-- The right string read in any transition of `A` has length at most `A.maxReadLen`. -/
theorem length_right_le_maxReadLen {A : SensingWKAutomaton T Q} {q q' : Q} {u v : List T}
    (h : q' ∈ A.step q u v) :
    v.length ≤ A.maxReadLen :=
  le_csSup A.finite_readLenSet.bddAbove ⟨q, u, v, ⟨q', h⟩, Or.inr rfl⟩

/-- In an `n`-step trace, the left head reads at most `n * A.maxReadLen` symbols. -/
theorem Trace.length_left_le {A : SensingWKAutomaton T Q} {n : ℕ} {q q' : Q} {X Y : List T}
    (h : A.Trace n q X Y q') :
    X.length ≤ n * A.maxReadLen := by
  induction h with
  | nil _ => simp only [List.length_nil, Nat.zero_mul, le_refl]
  | @cons m _ _ _ x _ X _ hstep _ ih =>
    rw [List.length_append, Nat.succ_mul]
    calc
      x.length + X.length ≤ A.maxReadLen + m * A.maxReadLen :=
        Nat.add_le_add (length_left_le_maxReadLen hstep) ih
      _ = m * A.maxReadLen + A.maxReadLen := Nat.add_comm _ _

/-- In an `n`-step trace, the right head reads at most `n * A.maxReadLen` symbols. -/
theorem Trace.length_right_le {A : SensingWKAutomaton T Q} {n : ℕ} {q q' : Q} {X Y : List T}
    (h : A.Trace n q X Y q') :
    Y.length ≤ n * A.maxReadLen := by
  induction h with
  | nil _ => simp only [List.length_nil, Nat.zero_mul, le_refl]
  | @cons m _ _ _ _ y _ Y hstep _ ih =>
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add ih (length_right_le_maxReadLen hstep)

/-- Reindexing the state set of a sensing WK automaton along an equivalence `e : Q ≃ Q'`. -/
def reindex {Q' : Type*} (e : Q ≃ Q') (A : SensingWKAutomaton T Q) :
    SensingWKAutomaton T Q' where
  start := e A.start
  accept := e.symm ⁻¹' A.accept
  step q' u v := e.symm ⁻¹' A.step (e.symm q') u v
  finite_support := by
    have himg : ((fun t : Q × List T × List T ↦ (e t.1, t.2.1, t.2.2)) ''
        {t : Q × List T × List T | (A.step t.1 t.2.1 t.2.2).Nonempty}).Finite :=
      A.finite_support.image _
    refine himg.subset ?_
    rintro ⟨q', u, v⟩ ⟨p', hp'⟩
    refine ⟨(e.symm q', u, v), ⟨e.symm p', hp'⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]

/-- Reindexing preserves `Trace`. -/
theorem trace_reindex_iff {Q' : Type*} (e : Q ≃ Q') (A : SensingWKAutomaton T Q)
    (n : ℕ) (q₁ q₂ : Q) (X Y : List T) :
    (A.reindex e).Trace n (e q₁) X Y (e q₂) ↔ A.Trace n q₁ X Y q₂ := by
  constructor
  · intro h
    generalize h1 : e q₁ = r₁ at h
    generalize h2 : e q₂ = r₂ at h
    induction h generalizing q₁ q₂ with
    | nil r =>
      have hq : q₁ = q₂ := e.injective (h1.trans h2.symm)
      subst hq
      exact Trace.nil q₁
    | @cons m r r' r'' x y Xr Yr hstep _ ih =>
      subst h1
      have hstep' : e.symm r' ∈ A.step q₁ x y := by
        simpa only [reindex, Set.mem_preimage, Equiv.symm_apply_apply] using hstep
      exact Trace.cons hstep' (ih (e.symm r') q₂ (e.apply_symm_apply r') h2)
  · intro h
    induction h with
    | nil q => exact Trace.nil (e q)
    | @cons m q q' q'' x y Xr Yr hstep _ ih =>
      refine Trace.cons ?_ ih
      simpa only [reindex, Set.mem_preimage, Equiv.symm_apply_apply] using hstep

/-- Reindexing preserves the accepted language. -/
theorem language_reindex {Q' : Type*} (e : Q ≃ Q') (A : SensingWKAutomaton T Q) :
    (A.reindex e).language = A.language := by
  ext w
  rw [mem_language_iff_exists_trace, mem_language_iff_exists_trace]
  constructor
  · rintro ⟨qF', hqF', n, X, Y, htr, hw⟩
    have hqF : e.symm qF' ∈ A.accept := hqF'
    have htr' : (A.reindex e).Trace n (e A.start) X Y (e (e.symm qF')) := by
      have hstart : (A.reindex e).start = e A.start := rfl
      rw [hstart] at htr
      simpa only [Equiv.apply_symm_apply] using htr
    exact ⟨e.symm qF', hqF, n, X, Y,
      (trace_reindex_iff e A n A.start (e.symm qF') X Y).mp htr', hw⟩
  · rintro ⟨qF, hqF, n, X, Y, htr, hw⟩
    have hqF' : e qF ∈ (A.reindex e).accept := by
      simpa only [reindex, Set.mem_preimage, Equiv.symm_apply_apply] using hqF
    exact ⟨e qF, hqF', n, X, Y,
      (trace_reindex_iff e A n A.start qF X Y).mpr htr, hw⟩

/-! ### Restricted variants and determinism notions (Section 2, `main.tex:170-210`) -/

/-- Stateless (`N`): $Q = F = \{q_0\}$, i.e., `Q` has a unique state and every state is final. -/
def IsStateless (A : SensingWKAutomaton T Q) : Prop :=
  (∀ q : Q, q = A.start) ∧ A.accept = Set.univ

/-- Characterization of `IsStateless`. -/
theorem isStateless_iff (A : SensingWKAutomaton T Q) :
    A.IsStateless ↔ (∀ q : Q, q = A.start) ∧ A.accept = Set.univ :=
  Iff.rfl

/-- All-final (`F`): $Q = F$, i.e., every state is accepting. -/
def IsAllFinal (A : SensingWKAutomaton T Q) : Prop :=
  A.accept = Set.univ

/-- Characterization of `IsAllFinal`. -/
theorem isAllFinal_iff (A : SensingWKAutomaton T Q) :
    A.IsAllFinal ↔ A.accept = Set.univ :=
  Iff.rfl

/-- Simple (`S`): at most one head moves in every transition (`u = [] ∨ v = []`). -/
def IsSimple (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p : Q) (u v : List T), p ∈ A.step q u v → u = [] ∨ v = []

/-- Characterization of `IsSimple`. -/
theorem isSimple_iff (A : SensingWKAutomaton T Q) :
    A.IsSimple ↔ ∀ (q p : Q) (u v : List T), p ∈ A.step q u v → u = [] ∨ v = [] :=
  Iff.rfl

/-- 1-limited (`1`): exactly one input symbol is read in every transition
(`(u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1)`). -/
def IsOneLimited (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p : Q) (u v : List T), p ∈ A.step q u v →
    (u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1)

/-- Characterization of `IsOneLimited`. -/
theorem isOneLimited_iff (A : SensingWKAutomaton T Q) :
    A.IsOneLimited ↔ ∀ (q p : Q) (u v : List T), p ∈ A.step q u v →
      (u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1) :=
  Iff.rfl

/-- Deterministic (`D`, classical determinism, `main.tex:193-195`):
in every configuration `(q, w)`, at most one transition `(x, y, p)` is applicable. -/
def IsDeterministic (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p₁ p₂ : Q) (w w₁ w₂ x₁ y₁ x₂ y₂ : List T),
    p₁ ∈ A.step q x₁ y₁ → p₂ ∈ A.step q x₂ y₂ →
    w = x₁ ++ w₁ ++ y₁ → w = x₂ ++ w₂ ++ y₂ →
    x₁ = x₂ ∧ y₁ = y₂ ∧ p₁ = p₂

/-- Characterization of `IsDeterministic`. -/
theorem isDeterministic_iff (A : SensingWKAutomaton T Q) :
    A.IsDeterministic ↔ ∀ (q p₁ p₂ : Q) (w w₁ w₂ x₁ y₁ x₂ y₂ : List T),
      p₁ ∈ A.step q x₁ y₁ → p₂ ∈ A.step q x₂ y₂ →
      w = x₁ ++ w₁ ++ y₁ → w = x₂ ++ w₂ ++ y₂ →
      x₁ = x₂ ∧ y₁ = y₂ ∧ p₁ = p₂ :=
  Iff.rfl

/-- Configuration-deterministic consequence (`main.tex:194-195`): in every configuration `(q, w)`,
there is at most one next configuration `(p, u)` with `(q, w) ⇒ (p, u)`. -/
def IsConfigDeterministic (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p r : Q) (w u v : List T),
    A.Step (q, w) (p, u) → A.Step (q, w) (r, v) → p = r ∧ u = v

/-- Characterization of `IsConfigDeterministic`. -/
theorem isConfigDeterministic_iff (A : SensingWKAutomaton T Q) :
    A.IsConfigDeterministic ↔ ∀ (q p r : Q) (w u v : List T),
      A.Step (q, w) (p, u) → A.Step (q, w) (r, v) → p = r ∧ u = v :=
  Iff.rfl

/-- State-deterministic (`sD`, `main.tex:200-202`): from each state `q`, all outgoing
transitions lead to the same target state. -/
def IsStateDeterministic (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p r : Q) (u₁ v₁ u₂ v₂ : List T),
    p ∈ A.step q u₁ v₁ → r ∈ A.step q u₂ v₂ → p = r

/-- Characterization of `IsStateDeterministic`. -/
theorem isStateDeterministic_iff (A : SensingWKAutomaton T Q) :
    A.IsStateDeterministic ↔ ∀ (q p r : Q) (u₁ v₁ u₂ v₂ : List T),
      p ∈ A.step q u₁ v₁ → r ∈ A.step q u₂ v₂ → p = r :=
  Iff.rfl

/-- Quasi-deterministic (`qD`, `main.tex:205-208`): for every configuration `(q, w)`, if
`(q, w) ⇒ (p, u)` and `(q, w) ⇒ (r, v)` then `p = r`. -/
def IsQuasiDeterministic (A : SensingWKAutomaton T Q) : Prop :=
  ∀ (q p r : Q) (w u v : List T),
    A.Step (q, w) (p, u) → A.Step (q, w) (r, v) → p = r

/-- Characterization of `IsQuasiDeterministic`. -/
theorem isQuasiDeterministic_iff (A : SensingWKAutomaton T Q) :
    A.IsQuasiDeterministic ↔ ∀ (q p r : Q) (w u v : List T),
      A.Step (q, w) (p, u) → A.Step (q, w) (r, v) → p = r :=
  Iff.rfl

/-- Every stateless WK automaton is all-final (`main.tex:186`). -/
theorem isAllFinal_of_isStateless {A : SensingWKAutomaton T Q} (h : A.IsStateless) :
    A.IsAllFinal :=
  h.2

/-- Every 1-limited WK automaton is simple (`main.tex:186`). -/
theorem isSimple_of_isOneLimited {A : SensingWKAutomaton T Q} (h : A.IsOneLimited) :
    A.IsSimple := by
  intro q p u v hp
  rcases h q p u v hp with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Transition-determinism implies configuration-determinism (`main.tex:194-195`). -/
theorem isConfigDeterministic_of_isDeterministic {A : SensingWKAutomaton T Q}
    (h : A.IsDeterministic) :
    A.IsConfigDeterministic := by
  rintro q p r w u v ⟨x₁, y₁, hp, hw₁⟩ ⟨x₂, y₂, hr, hw₂⟩
  obtain ⟨rfl, rfl, rfl⟩ := h q p r w u v x₁ y₁ x₂ y₂ hp hr hw₁ hw₂
  refine ⟨rfl, ?_⟩
  have h1 : x₁ ++ (u ++ y₁) = x₁ ++ (v ++ y₁) := by
    simpa only [List.append_assoc] using hw₁.symm.trans hw₂
  exact List.append_cancel_right (List.append_cancel_left h1)

/-- **Section 4, Proposition 3** (`main.tex:308-313`):
Every deterministic sensing $5' \to 3'$ WK automaton is quasi-deterministic. -/
theorem isQuasiDeterministic_of_isDeterministic {A : SensingWKAutomaton T Q}
    (h : A.IsDeterministic) :
    A.IsQuasiDeterministic :=
  fun q p r w u v hp hr ↦ (isConfigDeterministic_of_isDeterministic h q p r w u v hp hr).1

/-- **Section 4, Proposition 4** (`main.tex:315-320`):
Every state-deterministic sensing $5' \to 3'$ WK automaton is quasi-deterministic. -/
theorem isQuasiDeterministic_of_isStateDeterministic {A : SensingWKAutomaton T Q}
    (h : A.IsStateDeterministic) :
    A.IsQuasiDeterministic := by
  rintro q p r w u v ⟨x₁, y₁, hp, _⟩ ⟨x₂, y₂, hr, _⟩
  exact h q p r x₁ y₁ x₂ y₂ hp hr

/-- Every stateless sensing $5' \to 3'$ WK automaton is state-deterministic. -/
theorem isStateDeterministic_of_isStateless {A : SensingWKAutomaton T Q}
    (h : A.IsStateless) :
    A.IsStateDeterministic :=
  fun _ p r _ _ _ _ _ _ ↦ (h.1 p).trans (h.1 r).symm

/-- **Section 4.1, Proposition 5** (`main.tex:431-436`):
Every stateless sensing $5' \to 3'$ WK automaton is quasi-deterministic. -/
theorem isQuasiDeterministic_of_isStateless {A : SensingWKAutomaton T Q}
    (h : A.IsStateless) :
    A.IsQuasiDeterministic :=
  isQuasiDeterministic_of_isStateDeterministic (isStateDeterministic_of_isStateless h)

/-- Every all-final sensing WK automaton accepts the empty word `[]`. -/
theorem nil_mem_language_of_isAllFinal {A : SensingWKAutomaton T Q} (h : A.IsAllFinal) :
    [] ∈ A.language :=
  ⟨A.start, h ▸ Set.mem_univ A.start, Relation.ReflTransGen.refl⟩

/-- Reindexing preserves `IsStateless`. -/
theorem isStateless_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsStateless) :
    (A.reindex e).IsStateless := by
  refine ⟨fun q' ↦ ?_, ?_⟩
  · have hq : e.symm q' = A.start := h.1 (e.symm q')
    simpa only [reindex, Equiv.apply_symm_apply] using congrArg e hq
  · ext q'
    simp only [reindex, Set.mem_preimage, h.2, Set.mem_univ]

/-- Reindexing preserves `IsAllFinal`. -/
theorem isAllFinal_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsAllFinal) :
    (A.reindex e).IsAllFinal := by
  ext q'
  have hacc : A.accept = Set.univ := h
  simp only [reindex, Set.mem_preimage, hacc, Set.mem_univ]

/-- Reindexing preserves `IsSimple`. -/
theorem isSimple_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsSimple) :
    (A.reindex e).IsSimple :=
  fun q' p' u v hp ↦ h (e.symm q') (e.symm p') u v hp

/-- Reindexing preserves `IsOneLimited`. -/
theorem isOneLimited_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsOneLimited) :
    (A.reindex e).IsOneLimited :=
  fun q' p' u v hp ↦ h (e.symm q') (e.symm p') u v hp

/-- Reindexing preserves `IsDeterministic`. -/
theorem isDeterministic_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsDeterministic) :
    (A.reindex e).IsDeterministic := by
  intro q' p₁' p₂' w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
  obtain ⟨hx, hy, hp⟩ := h (e.symm q') (e.symm p₁') (e.symm p₂') w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
  exact ⟨hx, hy, e.symm.injective hp⟩

/-- Reindexing preserves `IsStateDeterministic`. -/
theorem isStateDeterministic_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsStateDeterministic) :
    (A.reindex e).IsStateDeterministic := by
  intro q' p' r' u₁ v₁ u₂ v₂ hp hr
  exact e.symm.injective (h (e.symm q') (e.symm p') (e.symm r') u₁ v₁ u₂ v₂ hp hr)

/-- Reindexing preserves `IsQuasiDeterministic`. -/
theorem isQuasiDeterministic_reindex {Q' : Type*} (e : Q ≃ Q') {A : SensingWKAutomaton T Q}
    (h : A.IsQuasiDeterministic) :
    (A.reindex e).IsQuasiDeterministic := by
  rintro q' p' r' w u v ⟨x₁, y₁, hp, hw₁⟩ ⟨x₂, y₂, hr, hw₂⟩
  exact e.symm.injective (h (e.symm q') (e.symm p') (e.symm r') w u v
    ⟨x₁, y₁, hp, hw₁⟩ ⟨x₂, y₂, hr, hw₂⟩)

/-! ### Combined variant predicates (Section 2 & 4) -/

/-- `qDN`: quasi-deterministic stateless sensing WK automaton. -/
def IsQDN (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsStateless

/-- Characterization of `IsQDN`. -/
theorem isQDN_iff (A : SensingWKAutomaton T Q) :
    A.IsQDN ↔ A.IsQuasiDeterministic ∧ A.IsStateless := Iff.rfl

/-- `qDNS`: quasi-deterministic stateless simple sensing WK automaton. -/
def IsQDNS (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsStateless ∧ A.IsSimple

/-- Characterization of `IsQDNS`. -/
theorem isQDNS_iff (A : SensingWKAutomaton T Q) :
    A.IsQDNS ↔ A.IsQuasiDeterministic ∧ A.IsStateless ∧ A.IsSimple := Iff.rfl

/-- `qDN1`: quasi-deterministic stateless 1-limited sensing WK automaton. -/
def IsQDN1 (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsStateless ∧ A.IsOneLimited

/-- Characterization of `IsQDN1`. -/
theorem isQDN1_iff (A : SensingWKAutomaton T Q) :
    A.IsQDN1 ↔ A.IsQuasiDeterministic ∧ A.IsStateless ∧ A.IsOneLimited := Iff.rfl

/-- `NS`: stateless simple sensing WK automaton. -/
def IsNS (A : SensingWKAutomaton T Q) : Prop :=
  A.IsStateless ∧ A.IsSimple

/-- Characterization of `IsNS`. -/
theorem isNS_iff (A : SensingWKAutomaton T Q) :
    A.IsNS ↔ A.IsStateless ∧ A.IsSimple := Iff.rfl

/-- `N1`: stateless 1-limited sensing WK automaton. -/
def IsN1 (A : SensingWKAutomaton T Q) : Prop :=
  A.IsStateless ∧ A.IsOneLimited

/-- Characterization of `IsN1`. -/
theorem isN1_iff (A : SensingWKAutomaton T Q) :
    A.IsN1 ↔ A.IsStateless ∧ A.IsOneLimited := Iff.rfl

/-- `qDF`: quasi-deterministic all-final sensing WK automaton. -/
def IsQDF (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsAllFinal

/-- Characterization of `IsQDF`. -/
theorem isQDF_iff (A : SensingWKAutomaton T Q) :
    A.IsQDF ↔ A.IsQuasiDeterministic ∧ A.IsAllFinal := Iff.rfl

/-- `qDFS`: quasi-deterministic all-final simple sensing WK automaton. -/
def IsQDFS (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsAllFinal ∧ A.IsSimple

/-- Characterization of `IsQDFS`. -/
theorem isQDFS_iff (A : SensingWKAutomaton T Q) :
    A.IsQDFS ↔ A.IsQuasiDeterministic ∧ A.IsAllFinal ∧ A.IsSimple := Iff.rfl

/-- `qDF1`: quasi-deterministic all-final 1-limited sensing WK automaton. -/
def IsQDF1 (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsAllFinal ∧ A.IsOneLimited

/-- Characterization of `IsQDF1`. -/
theorem isQDF1_iff (A : SensingWKAutomaton T Q) :
    A.IsQDF1 ↔ A.IsQuasiDeterministic ∧ A.IsAllFinal ∧ A.IsOneLimited := Iff.rfl

/-- `qDS`: quasi-deterministic simple sensing WK automaton. -/
def IsQDS (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsSimple

/-- Characterization of `IsQDS`. -/
theorem isQDS_iff (A : SensingWKAutomaton T Q) :
    A.IsQDS ↔ A.IsQuasiDeterministic ∧ A.IsSimple := Iff.rfl

/-- `qD1`: quasi-deterministic 1-limited sensing WK automaton. -/
def IsQD1 (A : SensingWKAutomaton T Q) : Prop :=
  A.IsQuasiDeterministic ∧ A.IsOneLimited

/-- Characterization of `IsQD1`. -/
theorem isQD1_iff (A : SensingWKAutomaton T Q) :
    A.IsQD1 ↔ A.IsQuasiDeterministic ∧ A.IsOneLimited := Iff.rfl

/-- `D1`: deterministic 1-limited sensing WK automaton. -/
def IsD1 (A : SensingWKAutomaton T Q) : Prop :=
  A.IsDeterministic ∧ A.IsOneLimited

/-- Characterization of `IsD1`. -/
theorem isD1_iff (A : SensingWKAutomaton T Q) :
    A.IsD1 ↔ A.IsDeterministic ∧ A.IsOneLimited := Iff.rfl

/-- **Section 4.1, Corollary 2 (automaton-level, part 1)** (`main.tex:441`):
the class of `N` sensing $5' \to 3'$ WK automata equals the class of `qDN` automata. -/
theorem isStateless_iff_isQDN (A : SensingWKAutomaton T Q) :
    A.IsStateless ↔ A.IsQDN :=
  ⟨fun h ↦ ⟨isQuasiDeterministic_of_isStateless h, h⟩, fun h ↦ h.2⟩

/-- **Section 4.1, Corollary 2 (automaton-level, part 2)** (`main.tex:443`):
the class of `NS` sensing $5' \to 3'$ WK automata equals the class of `qDNS` automata. -/
theorem isNS_iff_isQDNS (A : SensingWKAutomaton T Q) :
    A.IsNS ↔ A.IsQDNS :=
  ⟨fun h ↦ ⟨isQuasiDeterministic_of_isStateless h.1, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- **Section 4.1, Corollary 2 (automaton-level, part 3)** (`main.tex:445`):
the class of `N1` sensing $5' \to 3'$ WK automata equals the class of `qDN1` automata. -/
theorem isN1_iff_isQDN1 (A : SensingWKAutomaton T Q) :
    A.IsN1 ↔ A.IsQDN1 :=
  ⟨fun h ↦ ⟨isQuasiDeterministic_of_isStateless h.1, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

end SensingWKAutomaton

/-! ### Language classes -/

/-- Class `REG` of regular languages over `T` (Mathlib's `Language.IsRegular`). -/
def regLang (T : Type u) : Set (Language T) :=
  {L : Language T | L.IsRegular}

/-- Membership characterization for `regLang`. -/
theorem mem_regLang_iff {T : Type u} {L : Language T} :
    L ∈ regLang T ↔ L.IsRegular := Iff.rfl

/-- Class `LIN` of languages accepted by (nondeterministic) sensing $5' \to 3'$ WK automata. -/
def linLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q), A.language = L}

/-- Membership characterization for `linLang`. -/
theorem mem_linLang_iff {T : Type u} {L : Language T} :
    L ∈ linLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q), A.language = L :=
  Iff.rfl

/-- Class `2detLIN` of languages accepted by deterministic sensing $5' \to 3'$ WK automata. -/
def twoDetLIN (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsDeterministic ∧ A.language = L}

/-- Membership characterization for `twoDetLIN`. -/
theorem mem_twoDetLIN_iff {T : Type u} {L : Language T} :
    L ∈ twoDetLIN T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsDeterministic ∧ A.language = L :=
  Iff.rfl

/-- Class of languages accepted by deterministic 1-limited (`D1`) sensing WK automata. -/
def d1Lang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsD1 ∧ A.language = L}

/-- Membership characterization for `d1Lang`. -/
theorem mem_d1Lang_iff {T : Type u} {L : Language T} :
    L ∈ d1Lang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsD1 ∧ A.language = L :=
  Iff.rfl

/-- Class `sD` of languages accepted by state-deterministic sensing $5' \to 3'$ WK automata. -/
def sDLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsStateDeterministic ∧ A.language = L}

/-- Membership characterization for `sDLang`. -/
theorem mem_sDLang_iff {T : Type u} {L : Language T} :
    L ∈ sDLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsStateDeterministic ∧ A.language = L :=
  Iff.rfl

/-- Class `qD` of languages accepted by quasi-deterministic sensing $5' \to 3'$ WK automata. -/
def qDLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQuasiDeterministic ∧ A.language = L}

/-- Membership characterization for `qDLang`. -/
theorem mem_qDLang_iff {T : Type u} {L : Language T} :
    L ∈ qDLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQuasiDeterministic ∧ A.language = L :=
  Iff.rfl

/-- Class `qDS` of languages accepted by quasi-deterministic simple sensing WK automata. -/
def qDSLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDS ∧ A.language = L}

/-- Membership characterization for `qDSLang`. -/
theorem mem_qDSLang_iff {T : Type u} {L : Language T} :
    L ∈ qDSLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDS ∧ A.language = L :=
  Iff.rfl

/-- Class `qD1` of languages accepted by quasi-deterministic 1-limited sensing WK automata. -/
def qD1Lang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQD1 ∧ A.language = L}

/-- Membership characterization for `qD1Lang`. -/
theorem mem_qD1Lang_iff {T : Type u} {L : Language T} :
    L ∈ qD1Lang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQD1 ∧ A.language = L :=
  Iff.rfl

/-- Class `qDF` of languages accepted by quasi-deterministic all-final sensing WK automata. -/
def qDFLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDF ∧ A.language = L}

/-- Membership characterization for `qDFLang`. -/
theorem mem_qDFLang_iff {T : Type u} {L : Language T} :
    L ∈ qDFLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDF ∧ A.language = L :=
  Iff.rfl

/-- Class `qDFS` of languages accepted by quasi-deterministic all-final simple WK automata. -/
def qDFSLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDFS ∧ A.language = L}

/-- Membership characterization for `qDFSLang`. -/
theorem mem_qDFSLang_iff {T : Type u} {L : Language T} :
    L ∈ qDFSLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDFS ∧ A.language = L :=
  Iff.rfl

/-- Class `qDF1` of languages accepted by quasi-deterministic all-final 1-limited WK automata. -/
def qDF1Lang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDF1 ∧ A.language = L}

/-- Membership characterization for `qDF1Lang`. -/
theorem mem_qDF1Lang_iff {T : Type u} {L : Language T} :
    L ∈ qDF1Lang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDF1 ∧ A.language = L :=
  Iff.rfl

/-- Class `N` of languages accepted by stateless sensing $5' \to 3'$ WK automata. -/
def nLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsStateless ∧ A.language = L}

/-- Membership characterization for `nLang`. -/
theorem mem_nLang_iff {T : Type u} {L : Language T} :
    L ∈ nLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsStateless ∧ A.language = L :=
  Iff.rfl

/-- Class `NS` of languages accepted by stateless simple sensing $5' \to 3'$ WK automata. -/
def nsLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsNS ∧ A.language = L}

/-- Membership characterization for `nsLang`. -/
theorem mem_nsLang_iff {T : Type u} {L : Language T} :
    L ∈ nsLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsNS ∧ A.language = L :=
  Iff.rfl

/-- Class `N1` of languages accepted by stateless 1-limited sensing $5' \to 3'$ WK automata. -/
def n1Lang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsN1 ∧ A.language = L}

/-- Membership characterization for `n1Lang`. -/
theorem mem_n1Lang_iff {T : Type u} {L : Language T} :
    L ∈ n1Lang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsN1 ∧ A.language = L :=
  Iff.rfl

/-- Class `qDN` of languages accepted by quasi-deterministic stateless sensing WK automata. -/
def qDNLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDN ∧ A.language = L}

/-- Membership characterization for `qDNLang`. -/
theorem mem_qDNLang_iff {T : Type u} {L : Language T} :
    L ∈ qDNLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDN ∧ A.language = L :=
  Iff.rfl

/-- Class `qDNS` of languages accepted by quasi-deterministic stateless simple WK automata. -/
def qDNSLang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDNS ∧ A.language = L}

/-- Membership characterization for `qDNSLang`. -/
theorem mem_qDNSLang_iff {T : Type u} {L : Language T} :
    L ∈ qDNSLang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDNS ∧ A.language = L :=
  Iff.rfl

/-- Class `qDN1` of languages accepted by quasi-deterministic stateless 1-limited WK automata. -/
def qDN1Lang (T : Type u) : Set (Language T) :=
  {L : Language T | ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
    A.IsQDN1 ∧ A.language = L}

/-- Membership characterization for `qDN1Lang`. -/
theorem mem_qDN1Lang_iff {T : Type u} {L : Language T} :
    L ∈ qDN1Lang T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : SensingWKAutomaton T Q),
      A.IsQDN1 ∧ A.language = L :=
  Iff.rfl

/-- **Section 4.1, Corollary 2 (language-class level, part 1)** (`main.tex:441`):
`L(N) = L(qDN)`. -/
theorem nLang_eq_qDNLang (T : Type u) : nLang T = qDNLang T := by
  ext L
  simp only [nLang, qDNLang, Set.mem_ofPred_eq, SensingWKAutomaton.isStateless_iff_isQDN]

/-- **Section 4.1, Corollary 2 (language-class level, part 2)** (`main.tex:443`):
`L(NS) = L(qDNS)`. -/
theorem nsLang_eq_qDNSLang (T : Type u) : nsLang T = qDNSLang T := by
  ext L
  simp only [nsLang, qDNSLang, Set.mem_ofPred_eq, SensingWKAutomaton.isNS_iff_isQDNS]

/-- **Section 4.1, Corollary 2 (language-class level, part 3)** (`main.tex:445`):
`L(N1) = L(qDN1)`. -/
theorem n1Lang_eq_qDN1Lang (T : Type u) : n1Lang T = qDN1Lang T := by
  ext L
  simp only [n1Lang, qDN1Lang, Set.mem_ofPred_eq, SensingWKAutomaton.isN1_iff_isQDN1]

/-- Universe-polymorphic membership helper: any finite state type `Q : Type v` can be lowered to
`Type 0` via `Small.equiv_small` while preserving the language and every variant predicate. -/
theorem exists_type0_reindex {T : Type u} {Q : Type v} [Finite Q] (A : SensingWKAutomaton T Q) :
    ∃ (Q₀ : Type) (_ : Fintype Q₀) (e : Q ≃ Q₀), (A.reindex e).language = A.language := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨Q₀, ⟨e⟩⟩ := Small.equiv_small.{0, v} (α := Q)
  exact ⟨Q₀, Fintype.ofEquiv Q e, e, A.language_reindex e⟩

/-! ### Basic class inclusions -/

/-- `2detLIN ⊆ qD` (follows from Proposition 3). -/
theorem twoDetLIN_subset_qDLang (T : Type u) : twoDetLIN T ⊆ qDLang T := by
  rintro L ⟨Q, hfin, A, hdet, rfl⟩
  exact ⟨Q, hfin, A, A.isQuasiDeterministic_of_isDeterministic hdet, rfl⟩

/-- `sD ⊆ qD` (follows from Proposition 4). -/
theorem sDLang_subset_qDLang (T : Type u) : sDLang T ⊆ qDLang T := by
  rintro L ⟨Q, hfin, A, hsd, rfl⟩
  exact ⟨Q, hfin, A, A.isQuasiDeterministic_of_isStateDeterministic hsd, rfl⟩

/-- `qD ⊆ LIN`. -/
theorem qDLang_subset_linLang (T : Type u) : qDLang T ⊆ linLang T := by
  rintro L ⟨Q, hfin, A, _, rfl⟩
  exact ⟨Q, hfin, A, rfl⟩

/-- `D1 ⊆ qD1`. -/
theorem d1Lang_subset_qD1Lang (T : Type u) : d1Lang T ⊆ qD1Lang T := by
  rintro L ⟨Q, hfin, A, ⟨hdet, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨A.isQuasiDeterministic_of_isDeterministic hdet, h1⟩, rfl⟩

/-- `qDN1 ⊆ qDNS`. -/
theorem qDN1Lang_subset_qDNSLang (T : Type u) : qDN1Lang T ⊆ qDNSLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hN, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, hN, A.isSimple_of_isOneLimited h1⟩, rfl⟩

/-- `qDNS ⊆ qDN`. -/
theorem qDNSLang_subset_qDNLang (T : Type u) : qDNSLang T ⊆ qDNLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hN, _⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, hN⟩, rfl⟩

/-- `qDN ⊆ sD`. -/
theorem qDNLang_subset_sDLang (T : Type u) : qDNLang T ⊆ sDLang T := by
  rintro L ⟨Q, hfin, A, ⟨_, hN⟩, rfl⟩
  exact ⟨Q, hfin, A, A.isStateDeterministic_of_isStateless hN, rfl⟩

/-- `qDN ⊆ qD`. -/
theorem qDNLang_subset_qDLang (T : Type u) : qDNLang T ⊆ qDLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, _⟩, rfl⟩
  exact ⟨Q, hfin, A, hqd, rfl⟩

/-- `qDN1 ⊆ qDF1`. -/
theorem qDN1Lang_subset_qDF1Lang (T : Type u) : qDN1Lang T ⊆ qDF1Lang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hN, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, A.isAllFinal_of_isStateless hN, h1⟩, rfl⟩

/-- `qDNS ⊆ qDFS`. -/
theorem qDNSLang_subset_qDFSLang (T : Type u) : qDNSLang T ⊆ qDFSLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hN, hS⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, A.isAllFinal_of_isStateless hN, hS⟩, rfl⟩

/-- `qDN ⊆ qDF`. -/
theorem qDNLang_subset_qDFLang (T : Type u) : qDNLang T ⊆ qDFLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hN⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, A.isAllFinal_of_isStateless hN⟩, rfl⟩

/-- `qDF1 ⊆ qDFS`. -/
theorem qDF1Lang_subset_qDFSLang (T : Type u) : qDF1Lang T ⊆ qDFSLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hF, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, hF, A.isSimple_of_isOneLimited h1⟩, rfl⟩

/-- `qDFS ⊆ qDF`. -/
theorem qDFSLang_subset_qDFLang (T : Type u) : qDFSLang T ⊆ qDFLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, hF, _⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, hF⟩, rfl⟩

/-- `qDF ⊆ qD`. -/
theorem qDFLang_subset_qDLang (T : Type u) : qDFLang T ⊆ qDLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, _⟩, rfl⟩
  exact ⟨Q, hfin, A, hqd, rfl⟩

/-- `qDF1 ⊆ qD1`. -/
theorem qDF1Lang_subset_qD1Lang (T : Type u) : qDF1Lang T ⊆ qD1Lang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, _, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, h1⟩, rfl⟩

/-- `qDFS ⊆ qDS`. -/
theorem qDFSLang_subset_qDSLang (T : Type u) : qDFSLang T ⊆ qDSLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, _, hS⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, hS⟩, rfl⟩

/-- **Section 4.3, Corollary 8** (`main.tex:619-622`): `qD1 ⊆ qDS`. -/
theorem qD1Lang_subset_qDSLang (T : Type u) : qD1Lang T ⊆ qDSLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, h1⟩, rfl⟩
  exact ⟨Q, hfin, A, ⟨hqd, A.isSimple_of_isOneLimited h1⟩, rfl⟩

/-- `qDS ⊆ qD`. -/
theorem qDSLang_subset_qDLang (T : Type u) : qDSLang T ⊆ qDLang T := by
  rintro L ⟨Q, hfin, A, ⟨hqd, _⟩, rfl⟩
  exact ⟨Q, hfin, A, hqd, rfl⟩

end Papers.arxiv_2208_14730
