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

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2209_10313.Acceptor

/-!
# Flat Classifiers and Longest-Match Classification

This module formalizes Section 5 (`Classifiers`, Definitions `Def_classifier`, 5.2, 5.4, and
`Def_run_classifier`) from Hans de Nivelle and Dina Muktubayeva,
*Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`, GandALF 2022).

States are indexed 0-based (`0, …, ‖C‖ - 1`, with initial/error state `0`, corresponding to
`1, …, ‖C‖` with initial/error state `1` in the paper); relative integer transition offsets are
identical under this shift.

## Main definitions

* `ClassifierState`, `Classifier`: flat non-empty finite classifier over `(α, <)` into token
  classes `T` (`Def_classifier`).
* `Classifier.ofAcceptor`, `Classifier.constError`, `Classifier.addEps`, `Classifier.append`,
  `Classifier.addAcceptor`: classifier constructors `A[e, t]`, `C_e`, and `C[t : A]`
  (Section 5, Definition 5.2).
* `Classifier.Step`, `Classifier.Steps`, `Classifier.Reaches`: configuration transitions `⊢`, `⊢*`,
  and state reachability (`Def_run_classifier`).
* `Classifier.WellFormed`: well-formedness predicate forbidding an `ε`-run from state `0` to a
  state with non-error token class (Section 5, Definition 5.4; using the intended `t_i = t_1`
  condition).
* `Classifier.Classifies`, `Classifier.classify`: relational and functional longest-match
  classification semantics (`Def_run_classifier`).
* `Classifier.stepDet`, `Classifier.runDet`: single-step and multi-step execution for deterministic
  classifiers.

## Main results

* `Classifier.classify_spec`, `Classifier.Classifies.unique`,
  `Classifier.classifies_iff_classify_eq`: existence, uniqueness, and exact equivalence of
  `Classifier.classify` with the longest-match specification `Def_run_classifier`.
* `Classifier.steps_iff_runDet`, `Classifier.reaches_iff_runDet`: exact equivalence between
  relational runs and deterministic execution when `C.IsDeterministic`.
* `Classifier.reaches_addAcceptor_iff`, `Classifier.wellFormed_constError`,
  `Classifier.classify_constError`: semantics of the classifier constructors.
-/

public section

namespace Papers.arxiv_2209_10313

universe u v

/-- A single state `(Λ_i, φ_i, t_i)` of a flat classifier (`Def_classifier`). -/
@[ext]
structure ClassifierState (α : Type u) (T : Type v)
    [LinearOrder α] [WellFoundedLT α] [Nonempty α] where
  /-- Relative offsets of outgoing `ε`-transitions (`Λ_i`). -/
  eps : Finset ℤ
  /-- Border function giving optional relative offsets of symbol transitions (`φ_i`). -/
  trans : BorderFunc α (Option ℤ)
  /-- Token class `t_i ∈ T` attached to this state. -/
  token : T

/-- A flat classifier `C = ((Λ_1, φ_1, t_1), …, (Λ_n, φ_n, t_n))` (`n ≥ 1`) over alphabet `(α, <)`
into token classes `T` (`Def_classifier`). States are 0-indexed `0, …, n - 1` with initial state
`0` defining the error token class `t_0`; every transition lands in `[0, n - 1]`. -/
@[ext]
structure Classifier (α : Type u) (T : Type v)
    [LinearOrder α] [WellFoundedLT α] [Nonempty α] where
  /-- Non-empty sequence of classifier states. -/
  states : List (ClassifierState α T)
  /-- A classifier has at least one state (`n ≥ 1`). -/
  nonempty : states ≠ []
  /-- All `ε`-transitions land in valid states `[0, states.length - 1]`. -/
  eps_valid : ∀ (i : ℕ) (hi : i < states.length), ∀ j ∈ states[i].eps,
    0 ≤ (i : ℤ) + j ∧ (i : ℤ) + j < states.length
  /-- All symbol transitions defined at border points land in `[0, states.length - 1]`. -/
  trans_valid : ∀ (i : ℕ) (hi : i < states.length), ∀ σ ∈ states[i].trans.dom, ∀ j : ℤ,
    states[i].trans.toFun σ = some (some j) →
    0 ≤ (i : ℤ) + j ∧ (i : ℤ) + j < states.length

namespace Classifier

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

/-- The number of states `‖C‖` of a classifier (`Def_classifier`). -/
abbrev size (C : Classifier α T) : ℕ :=
  C.states.length

/-- Every classifier has strictly positive size `‖C‖ ≥ 1`. -/
theorem size_pos (C : Classifier α T) : 0 < C.size :=
  List.length_pos_of_ne_nil C.nonempty

/-- The initial state `0 : Fin C.size` (1-based state `1`). -/
def start (C : Classifier α T) : Fin C.size :=
  ⟨0, C.size_pos⟩

@[simp]
theorem start_val (C : Classifier α T) : C.start.val = 0 := by
  rfl

/-- The token class `t_i` of state `i : Fin C.size`. -/
def token (C : Classifier α T) (i : Fin C.size) : T :=
  C.states[i.val].token

theorem token_eq (C : Classifier α T) (i : Fin C.size) : C.token i = C.states[i.val].token := by
  rfl

/-- The error token class `t_1` defined by the initial state `0`. -/
def errorToken (C : Classifier α T) : T :=
  C.token C.start

theorem errorToken_eq (C : Classifier α T) : C.errorToken = C.token C.start := by
  rfl

/-- The token class of a classifier is non-empty (witnessed by `C.errorToken`). -/
theorem nonempty_token (C : Classifier α T) : Nonempty T :=
  ⟨C.errorToken⟩

/-- A classifier is deterministic if all `ε`-transition sets `Λ_i` are empty (`Def_classifier`). -/
def IsDeterministic (C : Classifier α T) : Prop :=
  ∀ (i : ℕ) (hi : i < C.size), C.states[i].eps = ∅

theorem isDeterministic_iff {C : Classifier α T} :
    C.IsDeterministic ↔ ∀ (i : ℕ) (hi : i < C.size), C.states[i].eps = ∅ := by
  rfl

/-- Every evaluated symbol transition `φ_i^≤(σ) = some j` lands in `[0, ‖C‖ - 1]`. -/
theorem trans_eval_valid (C : Classifier α T) {i : ℕ} (hi : i < C.size) (σ : α) {j : ℤ}
    (hj : C.states[i].trans.eval σ = some j) :
    0 ≤ (i : ℤ) + j ∧ (i : ℤ) + j < C.size := by
  obtain ⟨τ, hτ, _, hfun⟩ := C.states[i].trans.exists_mem_dom_eval_eq σ
  rw [hj] at hfun
  exact C.trans_valid i hi τ hτ j hfun

section RunsAndSemantics

/-- Single-step transition relation `⊢` between configurations `(z, w)` of a classifier `C`
(`Def_run_classifier`). -/
inductive Step (C : Classifier α T) : ℕ × List α → ℕ × List α → Prop
  | eps (i : ℕ) (hi : i < C.size) (w : List α) (j : ℤ) (hj : j ∈ C.states[i].eps)
      (k : ℕ) (hk : (k : ℤ) = (i : ℤ) + j) :
      Step C (i, w) (k, w)
  | char (i : ℕ) (hi : i < C.size) (w : List α) (σ : α) (j : ℤ)
      (hj : C.states[i].trans.eval σ = some j)
      (k : ℕ) (hk : (k : ℤ) = (i : ℤ) + j) :
      Step C (i, w) (k, w ++ [σ])

/-- Reflexive-transitive closure `⊢*` of `Step` (`Def_run_classifier`). -/
def Steps (C : Classifier α T) : ℕ × List α → ℕ × List α → Prop :=
  Relation.ReflTransGen C.Step

theorem steps_iff_reflTransGen {C : Classifier α T} {c₁ c₂ : ℕ × List α} :
    C.Steps c₁ c₂ ↔ Relation.ReflTransGen C.Step c₁ c₂ := by
  rfl

theorem Steps.refl {C : Classifier α T} {c : ℕ × List α} : C.Steps c c :=
  Relation.ReflTransGen.refl

theorem Steps.single {C : Classifier α T} {c₁ c₂ : ℕ × List α} (h : C.Step c₁ c₂) :
    C.Steps c₁ c₂ :=
  Relation.ReflTransGen.single h

theorem Steps.head {C : Classifier α T} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : C.Step c₁ c₂) (h₂ : C.Steps c₂ c₃) : C.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

theorem Steps.tail {C : Classifier α T} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : C.Steps c₁ c₂) (h₂ : C.Step c₂ c₃) : C.Steps c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

theorem Steps.trans {C : Classifier α T} {c₁ c₂ c₃ : ℕ × List α}
    (h₁ : C.Steps c₁ c₂) (h₂ : C.Steps c₂ c₃) : C.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Source state of any step is `< C.size`. -/
theorem Step.src_lt {C : Classifier α T} {c₁ c₂ : ℕ × List α} (h : C.Step c₁ c₂) :
    c₁.1 < C.size := by
  cases h with
  | eps _ hi => exact hi
  | char _ hi => exact hi

/-- Destination state of any step is `< C.size`. -/
theorem Step.dst_lt {C : Classifier α T} {c₁ c₂ : ℕ × List α} (h : C.Step c₁ c₂) :
    c₂.1 < C.size := by
  cases h with
  | eps i hi _ j hj _ hk =>
    have hv := C.eps_valid i hi j hj
    dsimp only [size]
    omega
  | char i hi _ σ j hj _ hk =>
    have hv := C.trans_eval_valid hi σ hj
    omega

/-- Runs starting in a valid state `< C.size` stay `< C.size`. -/
theorem Steps.dst_lt {C : Classifier α T} {c₁ c₂ : ℕ × List α}
    (hz : c₁.1 < C.size) (h : C.Steps c₁ c₂) : c₂.1 < C.size := by
  induction h with
  | refl => exact hz
  | tail _ hstep _ => exact hstep.dst_lt

/-- Prepending a word prefix `u` preserves single steps. -/
theorem Step.append_left {C : Classifier α T} (u : List α) {c₁ c₂ : ℕ × List α}
    (h : C.Step c₁ c₂) : C.Step (c₁.1, u ++ c₁.2) (c₂.1, u ++ c₂.2) := by
  cases h with
  | eps i hi w j hj k hk => exact Step.eps i hi (u ++ w) j hj k hk
  | char i hi w σ j hj k hk =>
    dsimp only
    rw [← List.append_assoc]
    exact Step.char i hi (u ++ w) σ j hj k hk

/-- Prepending a word prefix `u` preserves multi-step runs. -/
theorem Steps.append_left {C : Classifier α T} (u : List α) {c₁ c₂ : ℕ × List α}
    (h : C.Steps c₁ c₂) : C.Steps (c₁.1, u ++ c₁.2) (c₂.1, u ++ c₂.2) := by
  induction h with
  | refl => exact Steps.refl
  | tail _ hstep ih => exact Steps.tail ih (hstep.append_left u)

/-- Stripping a common prefix `u` from a single step. -/
theorem Step.strip_left {C : Classifier α T} (u : List α) {z z' : ℕ} {w w' : List α}
    (h : C.Step (z, u ++ w) (z', w')) :
    ∃ v : List α, w' = u ++ v ∧ C.Step (z, w) (z', v) := by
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
theorem Steps.strip_left {C : Classifier α T} (u : List α) {z : ℕ} {w : List α} {c : ℕ × List α}
    (h : C.Steps (z, u ++ w) c) :
    ∃ v : List α, c.2 = u ++ v ∧ C.Steps (z, w) (c.1, v) := by
  induction h with
  | refl => exact ⟨w, rfl, Steps.refl⟩
  | @tail c₂ c₃ _ hstep ih =>
    rcases c₂ with ⟨z₂, w₂⟩
    rcases c₃ with ⟨z₃, w₃⟩
    obtain ⟨v₂, hv₂, hsteps⟩ := ih
    dsimp only at hv₂; subst hv₂
    obtain ⟨v₃, hv₃, hstep'⟩ := hstep.strip_left u
    exact ⟨v₃, hv₃, Steps.tail hsteps hstep'⟩

/-- Every single step either preserves the word or appends a single symbol. -/
theorem Step.length_le {C : Classifier α T} {c₁ c₂ : ℕ × List α} (h : C.Step c₁ c₂) :
    c₁.2.length ≤ c₂.2.length := by
  cases h with
  | eps => exact le_rfl
  | char => simp

/-- Word lengths are non-decreasing along runs. -/
theorem Steps.length_le {C : Classifier α T} {c₁ c₂ : ℕ × List α} (h : C.Steps c₁ c₂) :
    c₁.2.length ≤ c₂.2.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.length_le

/-- State `i` is reachable on word `w` if `(0, []) ⊢* (i, w)`. -/
def Reaches (C : Classifier α T) (i : Fin C.size) (w : List α) : Prop :=
  C.Steps (0, []) (i.val, w)

theorem reaches_iff {C : Classifier α T} {i : Fin C.size} {w : List α} :
    C.Reaches i w ↔ C.Steps (0, []) (i.val, w) := by
  rfl

/-- A classifier is well-formed if no state with a non-error token class is reachable on the empty
word `ε` (Section 5, Definition 5.4, implementing the intended condition `t_i = t_1`). -/
def WellFormed (C : Classifier α T) : Prop :=
  ∀ i : Fin C.size, C.Reaches i [] → C.token i = C.errorToken

theorem wellFormed_iff {C : Classifier α T} :
    C.WellFormed ↔ ∀ i : Fin C.size, C.Reaches i [] → C.token i = C.errorToken := by
  rfl

/-- Relational specification of longest-match classification (`Def_run_classifier`):
`C.Classifies w w' t` means either no prefix of `w` reaches a non-error state (in which case
`(w', t) = ([], C.errorToken)`), or `w'` is the longest prefix of `w` reaching a non-error state
and `t` is the token class of the largest such state. -/
def Classifies (C : Classifier α T) (w w' : List α) (t : T) : Prop :=
  ((∀ u, u <+: w → ∀ i : Fin C.size, C.Reaches i u → C.token i = C.errorToken) ∧
      w' = [] ∧ t = C.errorToken) ∨
  (w' <+: w ∧
    (∀ u, u <+: w → (∃ i : Fin C.size, C.Reaches i u ∧ C.token i ≠ C.errorToken) → u <+: w') ∧
    ∃ i : Fin C.size, C.Reaches i w' ∧ C.token i ≠ C.errorToken ∧
      (∀ j : Fin C.size, C.Reaches j w' → C.token j ≠ C.errorToken → j ≤ i) ∧
      t = C.token i)

theorem classifies_iff {C : Classifier α T} {w w' : List α} {t : T} :
    C.Classifies w w' t ↔
      ((∀ u, u <+: w → ∀ i : Fin C.size, C.Reaches i u → C.token i = C.errorToken) ∧
          w' = [] ∧ t = C.errorToken) ∨
      (w' <+: w ∧
        (∀ u, u <+: w → (∃ i : Fin C.size, C.Reaches i u ∧ C.token i ≠ C.errorToken) → u <+: w') ∧
        ∃ i : Fin C.size, C.Reaches i w' ∧ C.token i ≠ C.errorToken ∧
          (∀ j : Fin C.size, C.Reaches j w' → C.token j ≠ C.errorToken → j ≤ i) ∧
          t = C.token i) := by
  rfl

/-- Uniqueness of classification under `Def_run_classifier`. -/
theorem Classifies.unique {C : Classifier α T} {w w₁ w₂ : List α} {t₁ t₂ : T}
    (h₁ : C.Classifies w w₁ t₁) (h₂ : C.Classifies w w₂ t₂) :
    w₁ = w₂ ∧ t₁ = t₂ := by
  rcases h₁ with ⟨hnone₁, rfl, rfl⟩ | ⟨hp₁, hmax₁, i₁, hr₁, hne₁, himax₁, rfl⟩
  · rcases h₂ with ⟨_, rfl, rfl⟩ | ⟨hp₂, _, i₂, hr₂, hne₂, _, _⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (hnone₁ w₂ hp₂ i₂ hr₂) hne₂
  · rcases h₂ with ⟨hnone₂, _, _⟩ | ⟨hp₂, hmax₂, i₂, hr₂, hne₂, himax₂, rfl⟩
    · exact absurd (hnone₂ w₁ hp₁ i₁ hr₁) hne₁
    · have h12 : w₁ <+: w₂ := hmax₂ w₁ hp₁ ⟨i₁, hr₁, hne₁⟩
      have h21 : w₂ <+: w₁ := hmax₁ w₂ hp₂ ⟨i₂, hr₂, hne₂⟩
      have hw : w₁ = w₂ := List.IsPrefix.eq_of_length h12
        (le_antisymm h12.length_le h21.length_le)
      subst hw
      have hi : i₁ = i₂ := le_antisymm (himax₂ i₁ hr₁ hne₁) (himax₁ i₂ hr₂ hne₂)
      exact ⟨rfl, congrArg C.token hi⟩

private noncomputable def goodLens (C : Classifier α T) (w : List α) : Finset ℕ :=
  let _ := Classical.propDecidable
  (Finset.range (w.length + 1)).filter fun k ↦
    ∃ i : Fin C.size, C.Reaches i (w.take k) ∧ C.token i ≠ C.errorToken

private noncomputable def goodStates (C : Classifier α T) (w' : List α) : Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ C.Reaches i w' ∧ C.token i ≠ C.errorToken

/-- The classification function `classify C w : List α × T` computing the unique `(w', t)` of
`Def_run_classifier`. -/
noncomputable def classify (C : Classifier α T) (w : List α) : List α × T :=
  if h : (C.goodLens w).Nonempty then
    let k := (C.goodLens w).max' h
    let w' := w.take k
    have hStates : (C.goodStates w').Nonempty := by
      have hm := Finset.max'_mem (C.goodLens w) h
      simp only [goodLens, Finset.mem_filter] at hm
      obtain ⟨i, hi⟩ := hm.2
      exact ⟨i, by simp only [goodStates, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
    (w', C.token ((C.goodStates w').max' hStates))
  else
    ([], C.errorToken)

/-- `C.classify w` always satisfies the relational longest-match specification `C.Classifies`. -/
theorem classify_spec (C : Classifier α T) (w : List α) :
    C.Classifies w (C.classify w).1 (C.classify w).2 := by
  unfold classify
  split_ifs with hne
  · set k := (C.goodLens w).max' hne
    set w' := w.take k
    have hStates : (C.goodStates w').Nonempty := by
      have hm := Finset.max'_mem (C.goodLens w) hne
      simp only [goodLens, Finset.mem_filter] at hm
      obtain ⟨i, hi⟩ := hm.2
      exact ⟨i, by simp only [goodStates, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
    right
    refine ⟨List.take_prefix k w, ?_, ?_⟩
    · intro u hu ⟨i, hri, hnei⟩
      have hulen : u.length < w.length + 1 := Nat.lt_succ_of_le hu.length_le
      have hutake : w.take u.length = u := by
        obtain ⟨r, hr⟩ := hu
        rw [← hr, List.take_left]
      have hmem : u.length ∈ C.goodLens w := by
        simp only [goodLens, Finset.mem_filter, Finset.mem_range]
        exact ⟨hulen, i, by rwa [hutake], hnei⟩
      have hle : u.length ≤ k := Finset.le_max' (C.goodLens w) u.length hmem
      rw [← hutake]
      have htake_eq : w.take u.length = (w.take k).take u.length := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [htake_eq]
      exact List.take_prefix u.length (w.take k)
    · set imax := (C.goodStates w').max' hStates
      have himem := Finset.max'_mem (C.goodStates w') hStates
      simp only [goodStates, Finset.mem_filter, Finset.mem_univ, true_and] at himem
      refine ⟨imax, himem.1, himem.2, ?_, rfl⟩
      intro j hrj hnej
      refine Finset.le_max' (C.goodStates w') j ?_
      simp only [goodStates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hrj, hnej⟩
  · left
    refine ⟨?_, rfl, rfl⟩
    intro u hu i hri
    by_contra hnei
    have hulen : u.length < w.length + 1 := Nat.lt_succ_of_le hu.length_le
    have hutake : w.take u.length = u := by
      obtain ⟨r, hr⟩ := hu
      rw [← hr, List.take_left]
    apply hne
    refine ⟨u.length, ?_⟩
    simp only [goodLens, Finset.mem_filter, Finset.mem_range]
    exact ⟨hulen, i, by rwa [hutake], hnei⟩

/-- Exact equivalence between relational `Classifies` and functional `classify`. -/
theorem classifies_iff_classify_eq {C : Classifier α T} {w w' : List α} {t : T} :
    C.Classifies w w' t ↔ C.classify w = (w', t) := by
  constructor
  · intro h
    obtain ⟨hw, ht⟩ := (C.classify_spec w).unique h
    exact Prod.ext hw ht
  · intro h
    have hs := C.classify_spec w
    rwa [h] at hs

end RunsAndSemantics

section DeterministicExecution

/-- Single deterministic transition step from state `i` on symbol `σ` (`none` if stuck at `#`). -/
noncomputable def stepDet (C : Classifier α T) (i : Fin C.size) (σ : α) : Option (Fin C.size) :=
  match h : C.states[i.val].trans.eval σ with
  | none => none
  | some j =>
    some ⟨((i.val : ℤ) + j).toNat, by
      have hv := C.trans_eval_valid i.isLt σ h
      omega⟩

/-- Characterization of `stepDet C i σ = some k`. -/
theorem stepDet_eq_some_iff (C : Classifier α T) (i k : Fin C.size) (σ : α) :
    C.stepDet i σ = some k ↔ ∃ j : ℤ, C.states[i.val].trans.eval σ = some j ∧
      (k.val : ℤ) = (i.val : ℤ) + j := by
  unfold stepDet
  split
  · rename_i h
    simp [h]
  · rename_i j h
    constructor
    · intro heq
      have hk := Option.some_injective _ heq
      have hv := C.trans_eval_valid i.isLt σ h
      refine ⟨j, h, ?_⟩
      have hval := congrArg Fin.val hk
      dsimp only at hval
      omega
    · rintro ⟨j', hj', hk⟩
      rw [h] at hj'
      cases Option.some_injective _ hj'
      congr 1
      ext
      dsimp only
      omega

/-- Characterization of `stepDet C i σ = none`. -/
theorem stepDet_eq_none_iff (C : Classifier α T) (i : Fin C.size) (σ : α) :
    C.stepDet i σ = none ↔ C.states[i.val].trans.eval σ = none := by
  unfold stepDet
  split <;> rename_i h <;> simp [h]

/-- Multi-step deterministic execution from state `i` on word `w`. -/
noncomputable def runDet (C : Classifier α T) (i : Fin C.size) : List α → Option (Fin C.size)
  | [] => some i
  | σ :: w => (C.stepDet i σ).bind (fun j ↦ C.runDet j w)

@[simp]
theorem runDet_nil (C : Classifier α T) (i : Fin C.size) : C.runDet i [] = some i := by
  rfl

@[simp]
theorem runDet_cons (C : Classifier α T) (i : Fin C.size) (σ : α) (w : List α) :
    C.runDet i (σ :: w) = (C.stepDet i σ).bind (fun j ↦ C.runDet j w) := by
  rfl

theorem runDet_append (C : Classifier α T) (i : Fin C.size) (w₁ w₂ : List α) :
    C.runDet i (w₁ ++ w₂) = (C.runDet i w₁).bind (fun j ↦ C.runDet j w₂) := by
  induction w₁ generalizing i with
  | nil => simp
  | cons σ w₁ ih =>
    simp only [List.cons_append, runDet_cons]
    cases hstep : C.stepDet i σ with
    | none => simp
    | some j => simp [ih j]

theorem runDet_concat (C : Classifier α T) (i : Fin C.size) (w : List α) (σ : α) :
    C.runDet i (w ++ [σ]) = (C.runDet i w).bind (fun j ↦ C.stepDet j σ) := by
  rw [runDet_append]
  cases C.runDet i w <;> simp

/-- For a deterministic classifier, single steps correspond exactly to `stepDet`. -/
theorem step_iff_stepDet_of_isDeterministic {C : Classifier α T} (hdet : C.IsDeterministic)
    (i k : Fin C.size) (w w' : List α) :
    C.Step (i.val, w) (k.val, w') ↔
      ∃ σ : α, w' = w ++ [σ] ∧ C.stepDet i σ = some k := by
  constructor
  · intro h
    generalize hc₁ : (i.val, w) = c₁ at h
    generalize hc₂ : (k.val, w') = c₂ at h
    cases h with
    | eps s hs _ j hj _ _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      rw [hdet i.val hs] at hj
      exact absurd hj (Finset.notMem_empty j)
    | char s hs _ σ j hj t ht =>
      obtain ⟨hsi, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨htk, rfl⟩ := Prod.mk.inj hc₂
      refine ⟨σ, rfl, (stepDet_eq_some_iff C i k σ).2 ⟨j, ?_, by omega⟩⟩
      simpa [hsi] using hj
  · rintro ⟨σ, rfl, hstep⟩
    obtain ⟨j, hj, hk⟩ := (stepDet_eq_some_iff C i k σ).1 hstep
    exact Step.char i.val i.isLt w σ j hj k.val hk

/-- For a deterministic classifier, `(i, []) ⊢* (k, w)` holds if and only if
`C.runDet i w = some k`. -/
theorem steps_iff_runDet_of_isDeterministic {C : Classifier α T} (hdet : C.IsDeterministic)
    (i k : Fin C.size) (w : List α) :
    C.Steps (i.val, []) (k.val, w) ↔ C.runDet i w = some k := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    constructor
    · intro h
      generalize hc₁ : (i.val, ([] : List α)) = c₁ at h
      generalize hc₂ : (k.val, ([] : List α)) = c₂ at h
      cases h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have heq := (Prod.mk.inj (hc₁.trans hc₂.symm)).1
        simp [Fin.ext heq]
      | head hstep hrest =>
        subst hc₁; subst hc₂
        rename_i c_mid _
        rcases c_mid with ⟨zm, wm⟩
        have hzm : zm < C.size := hstep.dst_lt
        obtain ⟨σ, hwm, _⟩ := (step_iff_stepDet_of_isDeterministic hdet i ⟨zm, hzm⟩ [] wm).1 hstep
        have hlen := Steps.length_le hrest
        simp [hwm] at hlen
    · intro h
      have hik : i = k := Option.some_injective _ h
      subst hik
      exact Steps.refl
  | append_singleton w σ ih =>
    rw [runDet_concat]
    constructor
    · intro h
      generalize hc₁ : (i.val, ([] : List α)) = c₁ at h
      generalize hc₂ : (k.val, w ++ [σ]) = c₂ at h
      cases h with
      | refl =>
        have := (Prod.mk.inj (hc₁.trans hc₂.symm)).2
        simp at this
      | tail hprev hstep =>
        subst hc₁; subst hc₂
        rename_i c_mid
        rcases c_mid with ⟨zm, wm⟩
        have hzm : zm < C.size := hstep.src_lt
        obtain ⟨σ', hwm, hdet_step⟩ :=
          (step_iff_stepDet_of_isDeterministic hdet ⟨zm, hzm⟩ k wm (w ++ [σ])).1 hstep
        have hpair := List.append_inj' hwm (by simp)
        obtain ⟨hw_eq, hσeq⟩ := hpair
        have hσ : σ = σ' := by simpa using hσeq
        subst hσ; subst hw_eq
        have hrun : C.runDet i w = some ⟨zm, hzm⟩ := (ih ⟨zm, hzm⟩).1 hprev
        simp [hrun, hdet_step]
    · intro h
      cases hrun : C.runDet i w with
      | none => simp [hrun] at h
      | some j =>
        simp only [hrun, Option.bind_some] at h
        have hprev : C.Steps (i.val, []) (j.val, w) := (ih j).2 hrun
        have hstep : C.Step (j.val, w) (k.val, w ++ [σ]) :=
          (step_iff_stepDet_of_isDeterministic hdet j k w (w ++ [σ])).2 ⟨σ, rfl, h⟩
        exact Steps.tail hprev hstep

/-- For a deterministic classifier, `C.Reaches i w ↔ C.runDet C.start w = some i`. -/
theorem reaches_iff_runDet_of_isDeterministic {C : Classifier α T} (hdet : C.IsDeterministic)
    (i : Fin C.size) (w : List α) :
    C.Reaches i w ↔ C.runDet C.start w = some i :=
  steps_iff_runDet_of_isDeterministic hdet C.start i w

/-- Every deterministic classifier is well-formed. -/
theorem wellFormed_of_isDeterministic {C : Classifier α T} (hdet : C.IsDeterministic) :
    C.WellFormed := by
  intro i hi
  rw [reaches_iff_runDet_of_isDeterministic hdet, runDet_nil] at hi
  have h0 : i = C.start := (Option.some_injective _ hi).symm
  rw [h0, errorToken]

end DeterministicExecution

section Constructors

/-- Convert an acceptor `A` into a classifier `A[e, t]` that classifies words accepted by `A` as
`t` and all other words as `e` (Section 5, Definition 5.2). -/
noncomputable def ofAcceptor (A : Acceptor α) (e t : T) : Classifier α T where
  states :=
    A.states.map (fun s ↦ { eps := s.eps, trans := s.trans, token := e }) ++
      [{ eps := ∅, trans := BorderFunc.const none, token := t }]
  nonempty := by simp
  eps_valid i hi j hj := by
    by_cases h1 : i < A.states.length
    · have hlen : i < (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
        simpa using h1
      rw [List.getElem_append_left hlen, List.getElem_map] at hj
      have hv := A.eps_valid i h1 j hj
      simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    · have hi' : i = A.states.length := by
        simp only [List.length_append, List.length_map, List.length_singleton] at hi
        omega
      subst hi'
      have hge : (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length ≤
          A.states.length := by simp
      simp only [List.getElem_append_right hge, List.length_map, Nat.sub_self,
        List.getElem_cons_zero] at hj
      exact absurd hj (Finset.notMem_empty j)
  trans_valid i hi σ hσ j hfun := by
    by_cases h1 : i < A.states.length
    · have hlen : i < (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
        simpa using h1
      simp only [List.getElem_append_left hlen, List.getElem_map] at hσ hfun
      have hv := A.trans_valid i h1 σ hσ j hfun
      simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    · have hi' : i = A.states.length := by
        simp only [List.length_append, List.length_map, List.length_singleton] at hi
        omega
      subst hi'
      have hge : (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length ≤
          A.states.length := by simp
      simp only [List.getElem_append_right hge, List.length_map, Nat.sub_self,
        List.getElem_cons_zero] at hfun
      have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
      simp at hev

@[simp]
theorem size_ofAcceptor (A : Acceptor α) (e t : T) : (ofAcceptor A e t).size = A.size + 1 := by
  simp [size, ofAcceptor]

/-- The trivial classifier `C_e = ((∅, { (c_⊥, 0) }, e))` classifying every word as `e`
(Section 5, Definition 5.2). -/
noncomputable def constError (e : T) : Classifier α T where
  states := [{ eps := ∅, trans := BorderFunc.const (some 0), token := e }]
  nonempty := List.cons_ne_nil _ _
  eps_valid i hi j hj := by
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    simp at hj
  trans_valid i hi σ hσ j hfun := by
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    simp only [List.getElem_cons_zero] at hfun
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    simp only [BorderFunc.eval_const, Option.some.injEq] at hev
    subst hev
    simp

@[simp]
theorem size_constError (e : T) : (constError (α := α) e).size = 1 := by
  rfl

@[simp]
theorem errorToken_constError (e : T) : (constError (α := α) e).errorToken = e := by
  rfl

/-- Every state of `C_e` carries token `e`. -/
@[simp]
theorem token_constError (e : T) (i : Fin (constError (α := α) e).size) :
    (constError (α := α) e).token i = e := by
  have h0 : i.val = 0 := by have := i.isLt; simp [size_constError] at this; omega
  simp [token, constError, h0]

/-- Every word `w` reaches the unique state of `C_e` via its self-loop `{ (c_⊥, 0) }`. -/
theorem reaches_constError (e : T) (i : Fin (constError (α := α) e).size) (w : List α) :
    (constError (α := α) e).Reaches i w := by
  have h0 : i.val = 0 := by have := i.isLt; simp [size_constError] at this; omega
  rw [reaches_iff, h0]
  induction w using List.reverseRecOn with
  | nil => exact Steps.refl
  | append_singleton u c ih =>
    refine Steps.tail ih ?_
    exact Step.char 0 (by rw [size_constError]; omega) u c 0
      (by simp [constError]) 0 (by omega)

/-- `C_e` is deterministic. -/
theorem isDeterministic_constError (e : T) : (constError (α := α) e).IsDeterministic := by
  intro i hi
  have h0 : i = 0 := by simp [size_constError] at hi; omega
  subst h0
  rfl

/-- `C_e` is well-formed. -/
theorem wellFormed_constError (e : T) : (constError (α := α) e).WellFormed :=
  wellFormed_of_isDeterministic (isDeterministic_constError e)

/-- `C_e` classifies every word as `([], e)`. -/
theorem classify_constError (e : T) (w : List α) :
    (constError (α := α) e).classify w = ([], e) := by
  rw [← classifies_iff_classify_eq]
  left
  refine ⟨?_, rfl, rfl⟩
  intro u _ i _
  have h0 : i.val = 0 := by have := i.isLt; simp [size_constError] at this; omega
  simp [token, errorToken, start, h0]

/-- Concatenate two classifiers `C₁` and `C₂` (preserving relative transitions in each block). -/
def append (C₁ C₂ : Classifier α T) : Classifier α T where
  states := C₁.states ++ C₂.states
  nonempty := by simp [C₁.nonempty]
  eps_valid i hi j hj := by
    by_cases h1 : i < C₁.states.length
    · rw [List.getElem_append_left h1] at hj
      have hv := C₁.eps_valid i h1 j hj
      simp only [List.length_append]; omega
    · rw [List.getElem_append_right (Nat.le_of_not_lt h1)] at hj
      have h2 : i - C₁.states.length < C₂.states.length := by
        simp only [List.length_append] at hi; omega
      have hv := C₂.eps_valid (i - C₁.states.length) h2 j hj
      simp only [List.length_append]; omega
  trans_valid i hi σ hσ j hfun := by
    by_cases h1 : i < C₁.states.length
    · simp only [List.getElem_append_left h1] at hσ hfun
      have hv := C₁.trans_valid i h1 σ hσ j hfun
      simp only [List.length_append]; omega
    · simp only [List.getElem_append_right (Nat.le_of_not_lt h1)] at hσ hfun
      have h2 : i - C₁.states.length < C₂.states.length := by
        simp only [List.length_append] at hi; omega
      have hv := C₂.trans_valid (i - C₁.states.length) h2 σ hσ j hfun
      simp only [List.length_append]; omega

@[simp]
theorem size_append (C₁ C₂ : Classifier α T) : (C₁.append C₂).size = C₁.size + C₂.size := by
  simp [size, append]

/-- Add an `ε`-transition from state `i` to state `j` (0-based) to a classifier `C`. -/
def addEps (C : Classifier α T) (i j : ℕ) (hi : i < C.size) (hj : j < C.size) :
    Classifier α T where
  states := C.states.set i
    { C.states[i] with eps := insert ((j : ℤ) - (i : ℤ)) C.states[i].eps }
  nonempty := by
    intro h
    have := congrArg List.length h
    simp only [List.length_set, List.length_nil] at this
    exact absurd this (Nat.ne_of_gt C.size_pos)
  eps_valid k hk d hd := by
    have hk' : k < C.states.length := by simpa using hk
    by_cases hki : k = i
    · subst hki
      have hd' : d ∈ insert ((j : ℤ) - (k : ℤ)) C.states[k].eps := by
        simpa [List.getElem_set_self hk] using hd
      simp only [Finset.mem_insert] at hd'
      rcases hd' with rfl | hd''
      · simp only [List.length_set]
        dsimp only [size] at hj
        omega
      · have hv := C.eps_valid k hk' d hd''
        simp only [List.length_set]; exact hv
    · have hd' : d ∈ C.states[k].eps := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hd
      have hv := C.eps_valid k hk' d hd'
      simp only [List.length_set]; exact hv
  trans_valid k hk σ hσ d hfun := by
    have hk' : k < C.states.length := by simpa using hk
    by_cases hki : k = i
    · subst hki
      have hσ' : σ ∈ C.states[k].trans.dom := by simpa [List.getElem_set_self hk] using hσ
      have hfun' : C.states[k].trans.toFun σ = some (some d) := by
        simpa [List.getElem_set_self hk] using hfun
      have hv := C.trans_valid k hk' σ hσ' d hfun'
      simp only [List.length_set]; exact hv
    · have hσ' : σ ∈ C.states[k].trans.dom := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hσ
      have hfun' : C.states[k].trans.toFun σ = some (some d) := by
        simpa [List.getElem_set_ne (Ne.symm hki)] using hfun
      have hv := C.trans_valid k hk' σ hσ' d hfun'
      simp only [List.length_set]; exact hv

@[simp]
theorem size_addEps (C : Classifier α T) (i j : ℕ) (hi : i < C.size) (hj : j < C.size) :
    (C.addEps i j hi hj).size = C.size := by
  simp [size, addEps]

/-- Extend a classifier `C` with an acceptor `A` for token class `t`, written `C[t : A]`
(Section 5, Definition 5.2): `C { 1 →^ε ‖C‖ + 1 } ∘ A[t_1, t]`. -/
noncomputable def addAcceptor (C : Classifier α T) (t : T) (A : Acceptor α) : Classifier α T :=
  let base := C.append (ofAcceptor A C.errorToken t)
  base.addEps 0 C.size (by simp [base, size_append]; omega)
    (by simp [base, size_append, size_ofAcceptor])

@[simp]
theorem size_addAcceptor (C : Classifier α T) (t : T) (A : Acceptor α) :
    (C.addAcceptor t A).size = C.size + A.size + 1 := by
  simp [addAcceptor, size_addEps, size_append, size_ofAcceptor]
  omega

@[simp]
theorem errorToken_addAcceptor (C : Classifier α T) (t : T) (A : Acceptor α) :
    (C.addAcceptor t A).errorToken = C.errorToken := by
  simp [addAcceptor, errorToken, token, start, addEps, append, C.size_pos]

/-- Single-step characterization for `A[e, t]`: transitions mirror `A.Step`. -/
theorem step_ofAcceptor_iff (A : Acceptor α) (e t : T) (z z' : ℕ) (w w' : List α) :
    (ofAcceptor A e t).Step (z, w) (z', w') ↔ A.Step (z, w) (z', w') := by
  constructor
  · intro h
    generalize hc₁ : (z, w) = c₁ at h
    generalize hc₂ : (z', w') = c₂ at h
    cases h with
    | eps i hi w₀ j hj k hk =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      by_cases h1 : z < A.size
      · have hlen : z < (A.states.map fun s ↦
            ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
          simpa using h1
        have hj' : j ∈ A.states[z].eps := by
          simpa [ofAcceptor, List.getElem_append_left hlen, List.getElem_map] using hj
        exact Acceptor.Step.eps z h1 w' j hj' z' hk
      · have hz_eq : z = A.size := by rw [size_ofAcceptor] at hi; omega
        subst hz_eq
        have hge : (A.states.map fun s ↦
            ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length ≤
            A.size := by simp
        simp only [ofAcceptor, List.getElem_append_right hge, List.length_map,
          Nat.sub_self, List.getElem_cons_zero] at hj
        exact absurd hj (Finset.notMem_empty j)
    | char i hi w₀ σ j hj k hk =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
      by_cases h1 : z < A.size
      · have hlen : z < (A.states.map fun s ↦
            ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
          simpa using h1
        have hj' : A.states[z].trans.eval σ = some j := by
          simpa [ofAcceptor, List.getElem_append_left hlen, List.getElem_map] using hj
        exact Acceptor.Step.char z h1 w σ j hj' z' hk
      · have hz_eq : z = A.size := by rw [size_ofAcceptor] at hi; omega
        subst hz_eq
        have hge : (A.states.map fun s ↦
            ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length ≤
            A.size := by simp
        simp only [ofAcceptor, List.getElem_append_right hge, List.length_map,
          Nat.sub_self, List.getElem_cons_zero, BorderFunc.eval_const, reduceCtorEq] at hj
  · intro h
    cases h with
    | eps i hi w₀ j hj k hk =>
      have hlen : z < (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
        simpa using hi
      refine Step.eps z (by rw [size_ofAcceptor]; omega) w j ?_ z' hk
      simpa [ofAcceptor, List.getElem_append_left hlen, List.getElem_map] using hj
    | char i hi w₀ σ j hj k hk =>
      have hlen : z < (A.states.map fun s ↦
          ({ eps := s.eps, trans := s.trans, token := e } : ClassifierState α T)).length := by
        simpa using hi
      refine Step.char z (by rw [size_ofAcceptor]; omega) w σ j ?_ z' hk
      simpa [ofAcceptor, List.getElem_append_left hlen, List.getElem_map] using hj

/-- Single-step characterization for `C.addAcceptor t A`. -/
theorem step_addAcceptor_iff (C : Classifier α T) (t : T) (A : Acceptor α)
    (z z' : ℕ) (w w' : List α) :
    (C.addAcceptor t A).Step (z, w) (z', w') ↔
      C.Step (z, w) (z', w') ∨
      (C.size ≤ z ∧ C.size ≤ z' ∧ A.Step (z - C.size, w) (z' - C.size, w')) ∨
      (z = 0 ∧ z' = C.size ∧ w' = w) := by
  have hstep_addEps : ∀ (D : Classifier α T) (i j : ℕ) (hi : i < D.size) (hj : j < D.size)
      (z z' : ℕ) (w w' : List α),
      (D.addEps i j hi hj).Step (z, w) (z', w') ↔
        D.Step (z, w) (z', w') ∨ (z = i ∧ z' = j ∧ w' = w) := by
    intro D i j hi hj z z' w w'
    constructor
    · intro h
      generalize hc₁ : (z, w) = c₁ at h
      generalize hc₂ : (z', w') = c₂ at h
      cases h with
      | eps k hk w₀ d hd m hm =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
        have hk' : z < D.size := by simpa [size_addEps] using hk
        by_cases hki : z = i
        · subst hki
          have hd' : d ∈ insert ((j : ℤ) - (z : ℤ)) D.states[z].eps := by
            simpa [addEps, List.getElem_set_self hk] using hd
          simp only [Finset.mem_insert] at hd'
          rcases hd' with rfl | hd''
          · exact Or.inr ⟨rfl, by omega, rfl⟩
          · exact Or.inl (Step.eps z hk' w' d hd'' z' hm)
        · have hd' : d ∈ D.states[z].eps := by
            simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
          exact Or.inl (Step.eps z hk' w' d hd' z' hm)
      | char k hk w₀ σ d hd m hm =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
        have hk' : z < D.size := by simpa [size_addEps] using hk
        left
        by_cases hki : z = i
        · subst hki
          have hd' : D.states[z].trans.eval σ = some d := by
            simpa [addEps, List.getElem_set_self hk] using hd
          exact Step.char z hk' w σ d hd' z' hm
        · have hd' : D.states[z].trans.eval σ = some d := by
            simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
          exact Step.char z hk' w σ d hd' z' hm
    · rintro (h | ⟨rfl, rfl, rfl⟩)
      · cases h with
        | eps k hk w₀ d hd m hm =>
          have hk'' : z < (D.addEps i j hi hj).size := by simpa [size_addEps] using hk
          refine Step.eps z hk'' w d ?_ z' hm
          by_cases hki : z = i
          · subst hki; simp [addEps, hd]
          · simp [addEps, List.getElem_set_ne (Ne.symm hki), hd]
        | char k hk w₀ σ d hd m hm =>
          have hk'' : z < (D.addEps i j hi hj).size := by simpa [size_addEps] using hk
          refine Step.char z hk'' w σ d ?_ z' hm
          by_cases hki : z = i
          · subst hki; simpa [addEps, List.getElem_set_self hk''] using hd
          · simpa [addEps, List.getElem_set_ne (Ne.symm hki)] using hd
      · have hi'' : z < (D.addEps z z' hi hj).size := by simpa [size_addEps] using hi
        exact Step.eps z hi'' w' ((z' : ℤ) - (z : ℤ)) (by simp [addEps]) z' (by omega)
  have hstep_append : ∀ (C₁ C₂ : Classifier α T) (z z' : ℕ) (w w' : List α),
      (C₁.append C₂).Step (z, w) (z', w') ↔
        C₁.Step (z, w) (z', w') ∨
        (C₁.size ≤ z ∧ C₁.size ≤ z' ∧ C₂.Step (z - C₁.size, w) (z' - C₁.size, w')) := by
    intro C₁ C₂ z z' w w'
    constructor
    · intro h
      generalize hc₁ : (z, w) = c₁ at h
      generalize hc₂ : (z', w') = c₂ at h
      cases h with
      | eps i hi w₀ d hd k hk =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
        by_cases h1 : z < C₁.size
        · left
          have hd' : d ∈ C₁.states[z].eps := by
            simpa [append, List.getElem_append_left h1] using hd
          exact Step.eps z h1 w' d hd' z' hk
        · right
          have hge : C₁.size ≤ z := Nat.le_of_not_lt h1
          have h2 : z - C₁.size < C₂.size := by rw [size_append] at hi; omega
          have hd' : d ∈ C₂.states[z - C₁.size].eps := by
            simpa [append, List.getElem_append_right hge] using hd
          have hv := C₂.eps_valid (z - C₁.size) h2 d hd'
          refine ⟨hge, by omega, Step.eps (z - C₁.size) h2 w' d hd' (z' - C₁.size) (by omega)⟩
      | char i hi w₀ σ d hd k hk =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
        by_cases h1 : z < C₁.size
        · left
          have hd' : C₁.states[z].trans.eval σ = some d := by
            simpa [append, List.getElem_append_left h1] using hd
          exact Step.char z h1 w σ d hd' z' hk
        · right
          have hge : C₁.size ≤ z := Nat.le_of_not_lt h1
          have h2 : z - C₁.size < C₂.size := by rw [size_append] at hi; omega
          have hd' : C₂.states[z - C₁.size].trans.eval σ = some d := by
            simpa [append, List.getElem_append_right hge] using hd
          have hv := C₂.trans_eval_valid h2 σ hd'
          refine ⟨hge, by omega, Step.char (z - C₁.size) h2 w σ d hd' (z' - C₁.size) (by omega)⟩
    · rintro (h | ⟨hz, hz', h⟩)
      · cases h with
        | eps i hi w₀ d hd k hk =>
          exact Step.eps z (by rw [size_append]; omega) w d
            (by simpa [append, List.getElem_append_left hi] using hd) z' hk
        | char i hi w₀ σ d hd k hk =>
          exact Step.char z (by rw [size_append]; omega) w σ d
            (by simpa [append, List.getElem_append_left hi] using hd) z' hk
      · generalize hc₁ : (z - C₁.size, w) = c₁ at h
        generalize hc₂ : (z' - C₁.size, w') = c₂ at h
        cases h with
        | eps i hi w₀ d hd k hk =>
          obtain ⟨hzi, rfl⟩ := Prod.mk.inj hc₁
          obtain ⟨hz'k, rfl⟩ := Prod.mk.inj hc₂
          have hz_lt : z < (C₁.append C₂).size := by rw [size_append]; omega
          refine Step.eps z hz_lt w' d ?_ z' (by omega)
          have hidx : (C₁.append C₂).states[z] = C₂.states[i] := by
            simp only [append, List.getElem_append_right hz, hzi]
          rw [hidx]; exact hd
        | char i hi w₀ σ d hd k hk =>
          obtain ⟨hzi, rfl⟩ := Prod.mk.inj hc₁
          obtain ⟨hz'k, rfl⟩ := Prod.mk.inj hc₂
          have hz_lt : z < (C₁.append C₂).size := by rw [size_append]; omega
          refine Step.char z hz_lt w σ d ?_ z' (by omega)
          have hidx : (C₁.append C₂).states[z] = C₂.states[i] := by
            simp only [append, List.getElem_append_right hz, hzi]
          rw [hidx]; exact hd
  unfold addAcceptor
  rw [hstep_addEps, hstep_append, step_ofAcceptor_iff]
  exact or_assoc

/-- In `C.addAcceptor t A`, any state `< C.size` is reachable on `w` iff it was already reachable
in `C`, and any state `≥ C.size` is reachable on `w` iff `w = w₁ ++ w₂` where state `0` is
reachable on `w₁` in `C` and `A` reaches `z - C.size` on `w₂` from `(0, [])`. -/
theorem reaches_addAcceptor_iff (C : Classifier α T) (t : T) (A : Acceptor α)
    (i : Fin (C.addAcceptor t A).size) (w : List α) :
    (C.addAcceptor t A).Reaches i w ↔
      (∃ hi : i.val < C.size, C.Reaches ⟨i.val, hi⟩ w) ∨
      (C.size ≤ i.val ∧ ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧
        C.Reaches C.start w₁ ∧ A.Steps (0, []) (i.val - C.size, w₂)) := by
  have hgen : ∀ {c : ℕ × List α}, (C.addAcceptor t A).Steps (0, []) c →
      (c.1 < C.size ∧ C.Steps (0, []) c) ∨
      (C.size ≤ c.1 ∧ ∃ w₁ w₂ : List α, c.2 = w₁ ++ w₂ ∧
        C.Steps (0, []) (0, w₁) ∧ A.Steps (0, []) (c.1 - C.size, w₂)) := by
    intro c h
    induction h with
    | refl => exact Or.inl ⟨C.size_pos, Steps.refl⟩
    | @tail c₂ c₃ _ hstep ih =>
      rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
      rw [step_addAcceptor_iff] at hstep
      rcases ih with ⟨hz₂lt, hC⟩ | ⟨hz₂ge, w₁, w₂, rfl, hCw₁, hAw₂⟩
      · rcases hstep with hCstep | ⟨hge, _, _⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl ⟨hCstep.dst_lt, Steps.tail hC hCstep⟩
        · omega
        · exact Or.inr ⟨le_rfl, u₃, [], by simp, hC,
            by simp only [Nat.sub_self]; exact Acceptor.Steps.refl⟩
      · rcases hstep with hCstep | ⟨_, hz₃ge, hAstep⟩ | ⟨hz₂0, _, _⟩
        · have := hCstep.src_lt; omega
        · obtain ⟨v, hv, hAstep'⟩ := hAstep.strip_left w₁
          exact Or.inr ⟨hz₃ge, w₁, v, hv, hCw₁, Acceptor.Steps.tail hAw₂ hAstep'⟩
        · have := C.size_pos; omega
  constructor
  · intro h
    rcases hgen h with ⟨hi, hC⟩ | ⟨hge, w₁, w₂, hw, hC, hA⟩
    · exact Or.inl ⟨hi, hC⟩
    · exact Or.inr ⟨hge, w₁, w₂, hw, hC, hA⟩
  · rintro (⟨hi, hC⟩ | ⟨hge, w₁, w₂, rfl, hCw₁, hAw₂⟩)
    · have hembC : ∀ {c₁ c₂ : ℕ × List α}, C.Steps c₁ c₂ → (C.addAcceptor t A).Steps c₁ c₂ := by
        intro c₁ c₂ h
        induction h with
        | refl => exact Steps.refl
        | @tail c₂ c₃ _ hstep ih =>
          rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
          exact Steps.tail ih ((step_addAcceptor_iff C t A ..).2 (Or.inl hstep))
      exact hembC hC
    · have hembC : ∀ {c₁ c₂ : ℕ × List α}, C.Steps c₁ c₂ → (C.addAcceptor t A).Steps c₁ c₂ := by
        intro c₁ c₂ h
        induction h with
        | refl => exact Steps.refl
        | @tail c₂ c₃ _ hstep ih =>
          rcases c₂ with ⟨z₂, u₂⟩; rcases c₃ with ⟨z₃, u₃⟩
          exact Steps.tail ih ((step_addAcceptor_iff C t A ..).2 (Or.inl hstep))
      have hembA : ∀ {c₁ c₂ : ℕ × List α}, A.Steps c₁ c₂ →
          (C.addAcceptor t A).Steps (C.size + c₁.1, c₁.2) (C.size + c₂.1, c₂.2) := by
        intro c₁ c₂ h
        obtain ⟨k, hk⟩ := Acceptor.steps_iff_exists_stepsN.1 h
        clear h
        induction hk with
        | refl => exact Steps.refl
        | @head _ c₁ c₂ c₃ hstep _ ih =>
          rcases c₁ with ⟨z₁, u₁⟩; rcases c₂ with ⟨z₂, u₂⟩
          refine Steps.head ((step_addAcceptor_iff C t A ..).2 (Or.inr (Or.inl ?_))) ih
          exact ⟨by omega, by omega, by simpa using hstep⟩
      have h1 : (C.addAcceptor t A).Steps (0, []) (0, w₁) := hembC hCw₁
      have h2 : (C.addAcceptor t A).Step (0, w₁) (C.size, w₁) :=
        (step_addAcceptor_iff C t A ..).2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      have h3 : (C.addAcceptor t A).Steps (C.size, w₁) (i.val, w₁ ++ w₂) := by
        have h := hembA (hAw₂.append_left w₁)
        have hsum : C.size + (i.val - C.size) = i.val := by omega
        simpa [hsum] using h
      exact Steps.trans (Steps.tail h1 h2) h3

/-- In `C.addAcceptor t A`, the token of the final state `C.size + A.size` is `t`, every interior
state of `A` carries `C.errorToken`, and every state of `C` retains its original token. -/
theorem token_addAcceptor (C : Classifier α T) (t : T) (A : Acceptor α)
    (i : Fin (C.addAcceptor t A).size) :
    (C.addAcceptor t A).token i =
      if h : i.val < C.size then C.token ⟨i.val, h⟩
      else if i.val = C.size + A.size then t
      else C.errorToken := by
  have hi_lt : i.val < C.size + A.size + 1 := by
    simpa [size_addAcceptor] using i.isLt
  unfold token addAcceptor addEps
  by_cases h0 : i.val = 0
  · simp [h0, C.size_pos, append, token, start, errorToken]
  · simp only [List.getElem_set_ne (Ne.symm h0), append]
    by_cases h1 : i.val < C.size
    · simp [h1, List.getElem_append_left h1]
    · simp only [h1, ↓reduceDIte]
      have hge : C.states.length ≤ i.val := Nat.le_of_not_lt h1
      rw [List.getElem_append_right hge]
      unfold ofAcceptor
      by_cases h2 : i.val = C.size + A.size
      · simp only [h2, ↓reduceIte]
        simp [size]
      · simp only [h2, ↓reduceIte]
        have hlt2 : i.val - C.states.length < (A.states.map fun s ↦
            ({ eps := s.eps, trans := s.trans, token := C.errorToken } :
              ClassifierState α T)).length := by
          simp only [List.length_map]
          have hlt' : i.val < C.states.length + A.states.length + 1 := hi_lt
          have hne' : i.val ≠ C.states.length + A.states.length := h2
          omega
        simp [List.getElem_append_left hlt2]

/-- If `C` is well-formed and `A` does not accept `[]`, then `C[t : A]` is well-formed. -/
theorem wellFormed_addAcceptor {C : Classifier α T} (hC : C.WellFormed) (t : T)
    {A : Acceptor α} (hA : [] ∉ A.language) :
    (C.addAcceptor t A).WellFormed := by
  intro i hi
  rw [errorToken_addAcceptor, token_addAcceptor]
  rw [reaches_addAcceptor_iff] at hi
  rcases hi with ⟨hlt, hCi⟩ | ⟨hge, w₁, w₂, hw, _, hAw₂⟩
  · simp [hlt, hC ⟨i.val, hlt⟩ hCi]
  · have hw₂ : w₂ = [] := by
      have := List.append_eq_nil_iff.1 hw.symm
      exact this.2
    subst hw₂
    have hnot : ¬ i.val < C.size := Nat.not_lt.2 hge
    simp only [hnot, ↓reduceDIte]
    split_ifs with hlast
    · exfalso
      apply hA
      rw [Acceptor.mem_language_iff, Acceptor.accepts_iff]
      have hsub : i.val - C.size = A.size := by omega
      rwa [hsub] at hAw₂
    · rfl

end Constructors

end Classifier

end Papers.arxiv_2209_10313
