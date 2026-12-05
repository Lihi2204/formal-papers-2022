module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pál Dömösi, Adama Diene, "A
   Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher", arXiv:2208.14727v1,
   https://arxiv.org/abs/2208.14727v1, DOI: https://doi.org/10.4204/EPTCS.367.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_14727.Quasigroup

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Key Automata, Inverse Key Automata, and Correspondence with Quasigroups

This module formalizes Sections 2, 3, 4, and 5 of `arXiv:2208.14727v1`
("A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher"), modeling deterministic
automata without outputs directly via `Cslib.FLTS`.

## Main definitions

* `Papers.arxiv_2208_14727.automatonTrace`: the state-trace word $\delta(a, a_1\cdots a_n)$
  (`main.tex:83-90`).
* `Papers.arxiv_2208_14727.transitionTable`: the transition table of an automaton, with rows
  indexed by inputs and columns by states (`main.tex:77-80`).
* `Papers.arxiv_2208_14727.IsKeyAutomaton`, `Papers.arxiv_2208_14727.KeyAutomaton`:
  key automata whose rows and columns have pairwise distinct entries (`main.tex:113-114`).
* `Papers.arxiv_2208_14727.IsInverseKeyAutomaton`, `Papers.arxiv_2208_14727.KeyAutomaton.inv`:
  the inverse key automaton ${\bf A}^{-1} = (A, A, \delta^{-1})$ satisfying
  $\delta^{-1}(\delta(a, b), b) = a$ (`main.tex:118-119`).
* `Papers.arxiv_2208_14727.keyAutomatonEquivQuasigroup`: the canonical bijection between finite
  key automata ${\bf A} = (A, A, \delta)$ and quasigroups $Q = (A, *)$ under the standing
  convention $\delta(a, b) = b * a$ (`main.tex:95, 115-116, 253, 280`).

## Main results

* `Papers.arxiv_2208_14727.prop1_existsUnique_inverseKeyAutomaton`: Proposition 1
  (`main.tex:122-124`).
* `Papers.arxiv_2208_14727.prop2_isKeyAutomaton_of_isInverse`: Proposition 2
  (`main.tex:136-138`).
* `Papers.arxiv_2208_14727.cor3_isInverseKeyAutomaton_symm`: Corollary 3
  (`main.tex:159-161`).
* `Papers.arxiv_2208_14727.prop4_trace_iff_inv_trace`: Proposition 4 (`main.tex:164-169`).
* `Papers.arxiv_2208_14727.prop5_lastLetter_trace_iff`: Proposition 5
  (`main.tex:189-195`).
* `Papers.arxiv_2208_14727.thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv`,
  `Papers.arxiv_2208_14727.thm8_leftInv_iff_isInverseKeyAutomaton`,
  `Papers.arxiv_2208_14727.thm8_toKeyAutomaton_leftInv_eq_inv`: Theorem 8
  (`main.tex:243-247`).
* `Papers.arxiv_2208_14727.prop9_lastLetter_trace_eq_foldLeft`,
  `Papers.arxiv_2208_14727.prop9_lastLetter_trace_eq_iff_foldLeft_eq`: Proposition 9
  (`main.tex:270-276`).
* `Papers.arxiv_2208_14727.counterexample_unswapped_convention_thm8_and_prop9`:
  concrete finite counterexample showing that the unswapped equation $a * b = \delta(a, b)$
  printed at `main.tex:239` (in contrast to `main.tex:95, 116, 253, 280`) violates both
  Theorem 8 and Proposition 9.
-/

public section

namespace Papers.arxiv_2208_14727

universe u v

/-- The state-trace word $\delta(a, a_1\cdots a_n) = b_1\cdots b_n$ of an automaton
`M : Cslib.FLTS α σ`, where $b_1 = \delta(a, a_1)$, $b_k = \delta(b_{k-1}, a_k)$,
and $\delta(a, \lambda) = \lambda$ (`main.tex:83-90`). -/
def automatonTrace {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ) (a : α) :
    List σ → List α
  | [] => []
  | x :: xs =>
    let b := M.tr a x
    b :: automatonTrace M b xs

/-- The trace of the empty word is empty: $\delta(a, \lambda) = \lambda$ (`main.tex:90`). -/
@[simp]
theorem automatonTrace_nil {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ) (a : α) :
    automatonTrace M a [] = [] := by rfl

/-- Step equation for `automatonTrace` on a cons word. -/
@[simp]
theorem automatonTrace_cons {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (x : σ) (xs : List σ) :
    automatonTrace M a (x :: xs) = M.tr a x :: automatonTrace M (M.tr a x) xs := by rfl

/-- The trace of a single-letter word `[x]` is `[M.tr a x]`. -/
theorem automatonTrace_singleton {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (x : σ) :
    automatonTrace M a [x] = [M.tr a x] := by rfl

/-- The trace has the same length as the input word. -/
@[simp]
theorem length_automatonTrace {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (w : List σ) :
    (automatonTrace M a w).length = w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The trace is empty if and only if the input word is empty. -/
@[simp]
theorem automatonTrace_eq_nil_iff {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) {w : List σ} :
    automatonTrace M a w = [] ↔ w = [] := by
  cases w <;> simp

/-- The trace is nonempty if and only if the input word is nonempty. -/
theorem automatonTrace_ne_nil_iff {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) {w : List σ} :
    automatonTrace M a w ≠ [] ↔ w ≠ [] :=
  not_congr (automatonTrace_eq_nil_iff M a)

private theorem flts_mtr_cons {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (x : σ) (xs : List σ) :
    M.mtr a (x :: xs) = M.mtr (M.tr a x) xs := rfl

/-- Trace of a concatenated word `u ++ v` splits using `Cslib.FLTS.mtr`. -/
theorem automatonTrace_append {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (u v : List σ) :
    automatonTrace M a (u ++ v) = automatonTrace M a u ++ automatonTrace M (M.mtr a u) v := by
  induction u generalizing a with
  | nil => simp [Cslib.FLTS.mtr_nil_eq]
  | cons x xs ih =>
    simp [flts_mtr_cons, ih]

/-- Trace of `u ++ [x]` appends the final transitioned state `M.tr (M.mtr a u) x`. -/
theorem automatonTrace_concat {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) (u : List σ) (x : σ) :
    automatonTrace M a (u ++ [x]) = automatonTrace M a u ++ [M.tr (M.mtr a u) x] := by
  rw [automatonTrace_append, automatonTrace_singleton]

/-- For every nonempty word `w`, the last letter $\overrightarrow{\delta(a, w)}$ of the trace
coincides with the upstream `Cslib.FLTS.mtr M a w` (`main.tex:87-89`). -/
theorem getLast_automatonTrace_eq_mtr {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ)
    (a : α) {w : List σ} (hw : w ≠ []) :
    (automatonTrace M a w).getLast ((automatonTrace_ne_nil_iff M a).mpr hw) = M.mtr a w := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton u x _ =>
    simp [automatonTrace_concat, Cslib.FLTS.mtr_concat_eq]

/-- The transition table of an automaton ${\bf A} = (A, \Sigma, \delta)$: rows are indexed by
inputs $x \in \Sigma$, columns by states $a \in A$, and entry $(x, a)$ is $\delta(a, x)$
(`main.tex:77-80`). -/
def transitionTable {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ) : Matrix σ α α :=
  Matrix.of fun x a ↦ M.tr a x

/-- Entry `(x, a)` of `transitionTable M` is `M.tr a x`. -/
theorem transitionTable_apply {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ) (x : σ) (a : α) :
    transitionTable M x a = M.tr a x := by rfl

/-- An automaton ${\bf A} = (A, \Sigma, \delta)$ is a *key automaton* if every row
$a \mapsto \delta(a, x)$ and every column $x \mapsto \delta(a, x)$ of its transition table
is injective (`main.tex:113-114`). -/
def IsKeyAutomaton {α : Type u} {σ : Type v} (M : Cslib.FLTS α σ) : Prop :=
  (∀ x : σ, Function.Injective fun a ↦ M.tr a x) ∧
    (∀ a : α, Function.Injective fun x ↦ M.tr a x)

/-- Characterization of `IsKeyAutomaton` via row and column injectivity. -/
theorem isKeyAutomaton_iff {α : Type u} {σ : Type v} {M : Cslib.FLTS α σ} :
    IsKeyAutomaton M ↔
      (∀ x : σ, Function.Injective fun a ↦ M.tr a x) ∧
        (∀ a : α, Function.Injective fun x ↦ M.tr a x) := Iff.rfl

/-- Distinct-element formulation of `IsKeyAutomaton` matching `main.tex:113-114`. -/
theorem isKeyAutomaton_iff_ne {α : Type u} {σ : Type v} {M : Cslib.FLTS α σ} :
    IsKeyAutomaton M ↔
      (∀ a b : α, ∀ x : σ, a ≠ b → M.tr a x ≠ M.tr b x) ∧
        (∀ a : α, ∀ x y : σ, x ≠ y → M.tr a x ≠ M.tr a y) := by
  constructor
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun a b x hab h ↦ hab (hrow x h), fun a x y hxy h ↦ hxy (hcol a h)⟩
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun x a b h ↦ by_contra fun hab ↦ hrow a b x hab h,
      fun a x y h ↦ by_contra fun hxy ↦ hcol a x y hxy h⟩

/-- A key automaton ${\bf A} = (A, A, \delta)$ with equal state and input sets
(`main.tex:92, 113-116`). -/
structure KeyAutomaton (α : Type u) where
  /-- The underlying deterministic automaton without outputs (`Cslib.FLTS α α`). -/
  toFLTS : Cslib.FLTS α α
  /-- Row and column injectivity of the transition function. -/
  isKey : IsKeyAutomaton toFLTS

/-- Extensionality for `KeyAutomaton`: two key automata with identical transitions are equal. -/
@[ext]
theorem KeyAutomaton.ext {α : Type u} {A B : KeyAutomaton α}
    (h : ∀ a x : α, A.toFLTS.tr a x = B.toFLTS.tr a x) : A = B := by
  cases A with
  | mk fA hA =>
    cases B with
    | mk fB hB =>
      cases fA with
      | mk trA =>
        cases fB with
        | mk trB =>
          have htr : trA = trB := funext fun a ↦ funext fun x ↦ h a x
          subst htr
          rfl

private theorem flts_eq_of_tr_eq {α : Type u} {σ : Type v} {A B : Cslib.FLTS α σ}
    (h : ∀ a x, A.tr a x = B.tr a x) : A = B := by
  cases A with
  | mk trA =>
    cases B with
    | mk trB =>
      have htr : trA = trB := funext fun a ↦ funext fun x ↦ h a x
      subst htr
      rfl

/-- For a finite carrier `α`, an automaton `M : Cslib.FLTS α α` is a key automaton if and only if
its transition table forms a Latin square (`main.tex:114-115`). -/
theorem isKeyAutomaton_iff_isLatinSquare {α : Type u} [Finite α] (M : Cslib.FLTS α α) :
    IsKeyAutomaton M ↔ IsLatinSquare (transitionTable M) := by
  rw [isLatinSquare_iff]
  constructor
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun x ↦ Finite.injective_iff_bijective.mp (hrow x),
      fun a ↦ Finite.injective_iff_bijective.mp (hcol a)⟩
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun x ↦ (hrow x).injective, fun a ↦ (hcol a).injective⟩

/-- The transition table of any finite key automaton is a Latin square (`main.tex:114-115`). -/
theorem KeyAutomaton.isLatinSquare_transitionTable {α : Type u} [Finite α]
    (A : KeyAutomaton α) : IsLatinSquare (transitionTable A.toFLTS) :=
  (isKeyAutomaton_iff_isLatinSquare A.toFLTS).mp A.isKey

/-- For a finite key automaton `A`, the state transition `a ↦ δ(a, x)` is a bijection for every
input `x`. -/
theorem KeyAutomaton.tr_left_bijective {α : Type u} [Finite α]
    (A : KeyAutomaton α) (x : α) : Function.Bijective fun a ↦ A.toFLTS.tr a x :=
  A.isLatinSquare_transitionTable.row_bijective x

/-- For a finite key automaton `A`, the input map `x ↦ δ(a, x)` is a bijection for every
state `a`. -/
theorem KeyAutomaton.tr_right_bijective {α : Type u} [Finite α]
    (A : KeyAutomaton α) (a : α) : Function.Bijective fun x ↦ A.toFLTS.tr a x :=
  A.isLatinSquare_transitionTable.col_bijective a

/-- The corresponding quasigroup $Q = (A, *)$ ordered to a finite key automaton
${\bf A} = (A, A, \delta)$, defined by $a * b = \delta(b, a)$ (`main.tex:95, 116, 253, 280`). -/
def KeyAutomaton.toQuasigroup {α : Type u} [Finite α] (A : KeyAutomaton α) : Quasigroup α where
  mul a b := A.toFLTS.tr b a
  existsUnique_right a b := (Function.bijective_iff_existsUnique _).mp (A.tr_left_bijective a) b
  existsUnique_left a b := (Function.bijective_iff_existsUnique _).mp (A.tr_right_bijective a) b

/-- Defining equation of `A.toQuasigroup`: `a * b = δ(b, a)`. -/
@[simp]
theorem KeyAutomaton.toQuasigroup_mul {α : Type u} [Finite α]
    (A : KeyAutomaton α) (a b : α) : A.toQuasigroup.mul a b = A.toFLTS.tr b a := by rfl

/-- The Cayley table of `A.toQuasigroup` is identical to `transitionTable A.toFLTS`. -/
theorem KeyAutomaton.cayleyTable_toQuasigroup {α : Type u} [Finite α]
    (A : KeyAutomaton α) : A.toQuasigroup.cayleyTable = transitionTable A.toFLTS := by
  ext x a
  rw [Quasigroup.cayleyTable_apply, transitionTable_apply, KeyAutomaton.toQuasigroup_mul]

/-- The key automaton ${\bf A} = (A, A, \delta)$ associated to a quasigroup $Q = (A, *)$
by $\delta(a, b) = b * a$ (`main.tex:115-117`). -/
def Quasigroup.toKeyAutomaton {α : Type u} (Q : Quasigroup α) : KeyAutomaton α where
  toFLTS := ⟨fun a b ↦ Q.mul b a⟩
  isKey := ⟨fun _ _ _ h ↦ Q.mul_left_cancel h, fun _ _ _ h ↦ Q.mul_right_cancel h⟩

/-- Defining equation of `Q.toKeyAutomaton`: `δ(a, b) = b * a`. -/
@[simp]
theorem Quasigroup.toKeyAutomaton_tr {α : Type u} (Q : Quasigroup α) (a b : α) :
    Q.toKeyAutomaton.toFLTS.tr a b = Q.mul b a := by rfl

/-- Canonical one-to-one correspondence between finite key automata and quasigroups on `α`
under $\delta(a, b) = b * a$ (`main.tex:115-117`). -/
def keyAutomatonEquivQuasigroup (α : Type u) [Finite α] : KeyAutomaton α ≃ Quasigroup α where
  toFun := KeyAutomaton.toQuasigroup
  invFun := Quasigroup.toKeyAutomaton
  left_inv A := by ext a b; rfl
  right_inv Q := by ext a b; rfl

/-- Automaton ${\bf B} = (A, A, \delta^{-1})$ is an *inverse key automaton* of
${\bf A} = (A, A, \delta)$ if $\delta^{-1}(\delta(a, b), b) = a$ for every $a, b \in A$
(`main.tex:118-119`). -/
def IsInverseKeyAutomaton {α : Type u} (A B : Cslib.FLTS α α) : Prop :=
  ∀ a b : α, B.tr (A.tr a b) b = a

/-- **Proposition 1** (`main.tex:122-124`):
Every (finite) key automaton has exactly one inverse key automaton. -/
theorem prop1_existsUnique_inverseKeyAutomaton {α : Type u} [Finite α] (A : KeyAutomaton α) :
    ∃! B : Cslib.FLTS α α, IsInverseKeyAutomaton A.toFLTS B := by
  let B : Cslib.FLTS α α :=
    ⟨fun c b ↦ (Equiv.ofBijective _ (A.tr_left_bijective b)).symm c⟩
  refine ⟨B, ?_, ?_⟩
  · intro a b
    exact (Equiv.ofBijective _ (A.tr_left_bijective b)).symm_apply_apply a
  · intro C hC
    apply flts_eq_of_tr_eq
    intro c b
    rcases (A.tr_left_bijective b).surjective c with ⟨a, rfl⟩
    rw [hC a b]
    exact ((Equiv.ofBijective _ (A.tr_left_bijective b)).symm_apply_apply a).symm

/-- Right-inverse identity for any inverse key automaton of a finite key automaton:
$\delta(\delta^{-1}(a, b), b) = a$. -/
theorem tr_inv_tr_eq {α : Type u} [Finite α] {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) (a b : α) :
    A.toFLTS.tr (B.tr a b) b = a := by
  rcases (A.tr_left_bijective b).surjective a with ⟨x, rfl⟩
  rw [hB x b]

/-- Stepwise equivalence $\delta(a, x) = b \iff \delta^{-1}(b, x) = a$ for a finite key automaton
and its inverse key automaton. -/
theorem tr_eq_iff_inv_tr_eq {α : Type u} [Finite α] {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) (a b x : α) :
    A.toFLTS.tr a x = b ↔ B.tr b x = a := by
  constructor
  · intro h
    rw [← h, hB a x]
  · intro h
    rw [← h, tr_inv_tr_eq hB b x]

/-- **Proposition 2** (`main.tex:136-138`):
Every inverse key automaton of a (finite) key automaton is also a key automaton. -/
theorem prop2_isKeyAutomaton_of_isInverse {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) : IsKeyAutomaton B := by
  constructor
  · intro b a c h
    dsimp only at h
    calc
      a = A.toFLTS.tr (B.tr a b) b := (tr_inv_tr_eq hB a b).symm
      _ = A.toFLTS.tr (B.tr c b) b := by rw [h]
      _ = c := tr_inv_tr_eq hB c b
  · intro a b c h
    dsimp only at h
    have h1 : A.toFLTS.tr (B.tr a b) b = A.toFLTS.tr (B.tr a b) c := by
      calc
        A.toFLTS.tr (B.tr a b) b = a := tr_inv_tr_eq hB a b
        _ = A.toFLTS.tr (B.tr a c) c := (tr_inv_tr_eq hB a c).symm
        _ = A.toFLTS.tr (B.tr a b) c := by rw [h]
    exact A.isKey.2 (B.tr a b) h1

/-- The canonical inverse key automaton ${\bf A}^{-1}$ of a finite key automaton ${\bf A}$
(`main.tex:118-119`, Propositions 1 and 2). -/
noncomputable def KeyAutomaton.inv {α : Type u} [Finite α] (A : KeyAutomaton α) :
    KeyAutomaton α where
  toFLTS := ⟨fun c b ↦ (Equiv.ofBijective _ (A.tr_left_bijective b)).symm c⟩
  isKey := by
    refine prop2_isKeyAutomaton_of_isInverse (A := A) ?_
    intro a b
    exact (Equiv.ofBijective _ (A.tr_left_bijective b)).symm_apply_apply a

/-- `A.inv` satisfies the defining relation `IsInverseKeyAutomaton A.toFLTS A.inv.toFLTS`. -/
theorem KeyAutomaton.isInverseKeyAutomaton_inv {α : Type u} [Finite α] (A : KeyAutomaton α) :
    IsInverseKeyAutomaton A.toFLTS A.inv.toFLTS := by
  intro a b
  exact (Equiv.ofBijective _ (A.tr_left_bijective b)).symm_apply_apply a

/-- Any automaton satisfying `IsInverseKeyAutomaton A.toFLTS B` equals `A.inv.toFLTS`. -/
theorem KeyAutomaton.eq_inv_of_isInverse {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) : B = A.inv.toFLTS :=
  (prop1_existsUnique_inverseKeyAutomaton A).unique hB A.isInverseKeyAutomaton_inv

/-- **Corollary 3** (`main.tex:159-161`):
If ${\bf B}$ is the inverse key automaton of the key automaton ${\bf A}$, then ${\bf A}$ is the
inverse key automaton of ${\bf B}$. -/
theorem cor3_isInverseKeyAutomaton_symm {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) :
    IsInverseKeyAutomaton B A.toFLTS :=
  fun a b ↦ tr_inv_tr_eq hB a b

/-- Taking the inverse key automaton is an involution: $({\bf A}^{-1})^{-1} = {\bf A}$. -/
@[simp]
theorem KeyAutomaton.inv_inv {α : Type u} [Finite α] (A : KeyAutomaton α) :
    A.inv.inv = A := by
  ext a b
  have h : A.toFLTS = A.inv.inv.toFLTS :=
    KeyAutomaton.eq_inv_of_isInverse (cor3_isInverseKeyAutomaton_symm A.isInverseKeyAutomaton_inv)
  exact (congrArg (fun M : Cslib.FLTS α α ↦ M.tr a b) h).symm

/-- **Proposition 4** (`main.tex:164-169`):
Given a key automaton ${\bf A} = (A, A, \delta)$, its inverse key automaton
${\bf A}^{-1} = (A, A, \delta^{-1})$, a state $a \in A$, and a word $w = a_1\cdots a_n$,
we have $\delta(a, a_1\cdots a_n) = b_1\cdots b_{n-1} b_n$ if and only if
$\delta^{-1}(b_n, a_n\cdots a_1) = b_{n-1}\cdots b_1 a$. -/
theorem prop4_trace_iff_inv_trace {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    (a bLast : α) (w bs : List α) :
    automatonTrace A.toFLTS a w = bs ++ [bLast] ↔
      automatonTrace B bLast w.reverse = bs.reverse ++ [a] := by
  induction w generalizing a bs with
  | nil =>
    simp
  | cons x xs ih =>
    cases bs with
    | nil =>
      cases xs with
      | nil =>
        simp [tr_eq_iff_inv_tr_eq hB]
      | cons y ys =>
        simp only [automatonTrace_cons, List.nil_append, List.cons.injEq, List.reverse_cons]
        constructor
        · rintro ⟨_, hnil⟩
          simp at hnil
        · intro hrev
          have hlen := congrArg List.length hrev
          simp at hlen
    | cons b₁ bs' =>
      rw [automatonTrace_cons, List.cons_append, List.cons.injEq]
      rw [List.reverse_cons, automatonTrace_concat, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      constructor
      · rintro ⟨hhead, htail⟩
        rw [hhead] at htail
        have hrev := (ih b₁ bs').mp htail
        have hxs_ne : xs ≠ [] := by
          intro hnil
          subst hnil
          simp at htail
        have hmtr : B.mtr bLast xs.reverse = b₁ := by
          have hlast := getLast_automatonTrace_eq_mtr B bLast
            (List.reverse_ne_nil_iff.mpr hxs_ne)
          rw [← hlast]
          simp [hrev]
        rw [hrev, hmtr, (tr_eq_iff_inv_tr_eq hB a b₁ x).mp hhead]
        simp [List.append_assoc]
      · intro hrev_all
        have hrev_all' :
            automatonTrace B bLast xs.reverse ++ [B.tr (B.mtr bLast xs.reverse) x] =
              (bs'.reverse ++ [b₁]) ++ [a] := by
          simpa [List.append_assoc] using hrev_all
        have hrev : automatonTrace B bLast xs.reverse = bs'.reverse ++ [b₁] :=
          List.append_inj_left' hrev_all' rfl
        have hlast_step : B.tr (B.mtr bLast xs.reverse) x = a :=
          List.singleton_injective (List.append_inj_right' hrev_all' rfl)
        have hxs_ne : xs ≠ [] := by
          intro hnil
          subst hnil
          simp at hrev
        have hmtr : B.mtr bLast xs.reverse = b₁ := by
          have hlast := getLast_automatonTrace_eq_mtr B bLast
            (List.reverse_ne_nil_iff.mpr hxs_ne)
          rw [← hlast]
          simp [hrev]
        rw [hmtr] at hlast_step
        have hhead : A.toFLTS.tr a x = b₁ := (tr_eq_iff_inv_tr_eq hB a b₁ x).mpr hlast_step
        refine ⟨hhead, ?_⟩
        rw [hhead]
        exact (ih b₁ bs').mpr hrev

/-- `Cslib.FLTS.mtr` form of Proposition 5 (holds for all words `w : List α`, including empty):
`A.toFLTS.mtr a w = b ↔ B.mtr b w.reverse = a`. -/
theorem mtr_eq_iff_inv_mtr {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B) (a b : α) (w : List α) :
    A.toFLTS.mtr a w = b ↔ B.mtr b w.reverse = a := by
  induction w generalizing a with
  | nil =>
    simp [Cslib.FLTS.mtr_nil_eq, eq_comm]
  | cons x xs ih =>
    rw [flts_mtr_cons, ih, List.reverse_cons, Cslib.FLTS.mtr_concat_eq,
      ← tr_eq_iff_inv_tr_eq hB]
    exact eq_comm

/-- **Proposition 5** (`main.tex:189-195`):
Given a key automaton ${\bf A} = (A, A, \delta)$, its inverse key automaton
${\bf A}^{-1} = (A, A, \delta^{-1})$, a state $a \in A$, and a nonempty string $w = a_1\cdots a_n$,
we have $\overrightarrow{\delta(a, a_1\cdots a_n)} = b_n$ if and only if
$\overrightarrow{\delta^{-1}(b_n, a_n\cdots a_1)} = a$. -/
theorem prop5_lastLetter_trace_iff {α : Type u} [Finite α]
    {A : KeyAutomaton α} {B : Cslib.FLTS α α}
    (hB : IsInverseKeyAutomaton A.toFLTS B)
    (a b : α) (w : List α) (hw : w ≠ []) :
    (automatonTrace A.toFLTS a w).getLast ((automatonTrace_ne_nil_iff A.toFLTS a).mpr hw) = b ↔
      (automatonTrace B b w.reverse).getLast
        ((automatonTrace_ne_nil_iff B b).mpr (List.reverse_ne_nil_iff.mpr hw)) = a := by
  rw [getLast_automatonTrace_eq_mtr A.toFLTS a hw,
    getLast_automatonTrace_eq_mtr B b (List.reverse_ne_nil_iff.mpr hw)]
  exact mtr_eq_iff_inv_mtr hB a b w

/-- **Theorem 8 (forward equality)** (`main.tex:243-247`):
The left inverse quasigroup $Q_{LI}$ of the quasigroup $Q$ ordered to a finite key automaton
${\bf A}$ is the quasigroup ordered to the inverse key automaton ${\bf A}^{-1}$. -/
theorem thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv {α : Type u} [Finite α]
    (A : KeyAutomaton α) :
    A.toQuasigroup.leftInv = A.inv.toQuasigroup := by
  ext b c
  have hspec : A.toQuasigroup.IsLeftInverseOp (fun x y ↦ A.inv.toFLTS.tr y x) := by
    rw [Quasigroup.isLeftInverseOp_iff]
    intro x y z
    simpa [KeyAutomaton.toQuasigroup_mul, eq_comm] using
      tr_eq_iff_inv_tr_eq A.isInverseKeyAutomaton_inv y z x
  rw [Quasigroup.leftInv_mul, KeyAutomaton.toQuasigroup_mul]
  exact congrFun (congrFun (A.toQuasigroup.isLeftInverseOp_unique hspec).symm b) c

/-- **Theorem 8 (iff / "and vice versa" characterization)** (`main.tex:243-247`):
For finite key automata ${\bf A}, {\bf B}$, the quasigroup ordered to ${\bf B}$ is the left
inverse quasigroup of the quasigroup ordered to ${\bf A}$ if and only if ${\bf B}$ is the inverse
key automaton of ${\bf A}$. -/
theorem thm8_leftInv_iff_isInverseKeyAutomaton {α : Type u} [Finite α]
    (A B : KeyAutomaton α) :
    B.toQuasigroup = A.toQuasigroup.leftInv ↔ IsInverseKeyAutomaton A.toFLTS B.toFLTS := by
  rw [thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv A]
  constructor
  · intro h
    have hBA : B = A.inv := (keyAutomatonEquivQuasigroup α).injective h
    rw [hBA]
    exact A.isInverseKeyAutomaton_inv
  · intro h
    have hflts : B.toFLTS = A.inv.toFLTS := KeyAutomaton.eq_inv_of_isInverse h
    have hBA : B = A.inv := KeyAutomaton.ext fun a x ↦
      congrArg (fun M : Cslib.FLTS α α ↦ M.tr a x) hflts
    rw [hBA]

/-- **Theorem 8 (quasigroup-to-automaton direction)** (`main.tex:243-247`):
The key automaton ordered to $Q_{LI}$ is the inverse key automaton of the key automaton ordered
to $Q$. -/
theorem thm8_toKeyAutomaton_leftInv_eq_inv {α : Type u} [Finite α] (Q : Quasigroup α) :
    Q.leftInv.toKeyAutomaton = Q.toKeyAutomaton.inv := by
  apply (keyAutomatonEquivQuasigroup α).injective
  change Q.leftInv.toKeyAutomaton.toQuasigroup = Q.toKeyAutomaton.inv.toQuasigroup
  rw [← thm8_leftInv_toQuasigroup_eq_toQuasigroup_inv Q.toKeyAutomaton]
  ext a b
  have h1 : Q.leftInv.toKeyAutomaton.toQuasigroup.mul a b = Q.leftInv.mul a b := by
    rw [KeyAutomaton.toQuasigroup_mul, Quasigroup.toKeyAutomaton_tr]
  have h2 : Q.toKeyAutomaton.toQuasigroup = Q := by
    ext x y
    rw [KeyAutomaton.toQuasigroup_mul, Quasigroup.toKeyAutomaton_tr]
  rw [h1, h2]

/-- `Cslib.FLTS.mtr` form of Proposition 9 (holds for all words `w : List α`, including empty):
`A.toFLTS.mtr a w = A.toQuasigroup.foldLeft a w`. -/
theorem mtr_eq_foldLeft {α : Type u} [Finite α]
    (A : KeyAutomaton α) (a : α) (w : List α) :
    A.toFLTS.mtr a w = A.toQuasigroup.foldLeft a w := by
  induction w generalizing a with
  | nil => simp [Cslib.FLTS.mtr_nil_eq, Quasigroup.foldLeft_nil]
  | cons x xs ih =>
    rw [flts_mtr_cons, Quasigroup.foldLeft_cons, KeyAutomaton.toQuasigroup_mul, ih]

/-- **Proposition 9 (direct equality)** (`main.tex:270-276`):
Given the quasigroup $Q = (A, *)$ ordered to the finite key automaton ${\bf A} = (A, A, \delta)$,
a state $a \in A$, and a nonempty word $w = a_1\cdots a_n$, we have
$\overrightarrow{\delta(a, a_1\cdots a_n)} = a_n * (a_{n-1} * (\cdots * (a_1 * a)\cdots))$. -/
theorem prop9_lastLetter_trace_eq_foldLeft {α : Type u} [Finite α]
    (A : KeyAutomaton α) (a : α) (w : List α) (hw : w ≠ []) :
    (automatonTrace A.toFLTS a w).getLast ((automatonTrace_ne_nil_iff A.toFLTS a).mpr hw) =
      A.toQuasigroup.foldLeft a w := by
  rw [getLast_automatonTrace_eq_mtr A.toFLTS a hw]
  exact mtr_eq_foldLeft A a w

/-- **Proposition 9 (equivalence form)** (`main.tex:270-276`):
$\overrightarrow{\delta(a, a_1\cdots a_n)} = b$ if and only if
$a_n * (a_{n-1} * (\cdots * (a_1 * a)\cdots)) = b$. -/
theorem prop9_lastLetter_trace_eq_iff_foldLeft_eq {α : Type u} [Finite α]
    (A : KeyAutomaton α) (a b : α) (w : List α) (hw : w ≠ []) :
    (automatonTrace A.toFLTS a w).getLast ((automatonTrace_ne_nil_iff A.toFLTS a).mpr hw) = b ↔
      A.toQuasigroup.foldLeft a w = b := by
  rw [prop9_lastLetter_trace_eq_foldLeft A a w hw]

/-- Counterexample for the unswapped equation $a * b = \delta(a, b)$ printed at `main.tex:239`
(contrasted with the paper's standing convention $\delta(a, b) = b * a$ at `main.tex:95, 116, 253,
280`): on `ZMod 3` with $\delta(a, b) = a - b$ and $\delta^{-1}(c, b) = c + b$, defining
$a *_{\mathrm{raw}} b := \delta(a, b)$ and $c \odot_{\mathrm{raw}} d := \delta^{-1}(c, d)$
yields valid quasigroups for which both Theorem 8 ($Q_{\mathrm{raw}, LI} = R_{\mathrm{raw}}$)
and Proposition 9 ($\overrightarrow{\delta(a, a_1)} = a_1 *_{\mathrm{raw}} a$) fail. -/
theorem counterexample_unswapped_convention_thm8_and_prop9 :
    ∃ (A : KeyAutomaton (ZMod 3)) (Qraw Rraw : Quasigroup (ZMod 3)),
      (∀ a b, Qraw.mul a b = A.toFLTS.tr a b) ∧
      (∀ a b, Rraw.mul a b = A.inv.toFLTS.tr a b) ∧
      Qraw.leftInv ≠ Rraw ∧
      ∃ (a : ZMod 3) (w : List (ZMod 3)) (hw : w ≠ []),
        (automatonTrace A.toFLTS a w).getLast ((automatonTrace_ne_nil_iff A.toFLTS a).mpr hw) ≠
          Qraw.foldLeft a w := by
  let A : KeyAutomaton (ZMod 3) :=
    { toFLTS := ⟨fun a b ↦ a - b⟩
      isKey :=
        ⟨fun x a b h ↦ by simpa using h,
         fun a x y h ↦ by simpa using h⟩ }
  let Qraw : Quasigroup (ZMod 3) :=
    { mul := fun a b ↦ a - b
      existsUnique_right := fun a b ↦ ⟨a - b, sub_sub_cancel a b, fun x hx ↦ by
        have h : a - x = b := hx
        exact eq_sub_of_add_eq' (eq_add_of_sub_eq h).symm⟩
      existsUnique_left := fun a b ↦ ⟨b + a, add_sub_cancel_right b a, fun y hy ↦ by
        have h : y - a = b := hy
        exact eq_add_of_sub_eq h⟩ }
  let Rraw : Quasigroup (ZMod 3) :=
    { mul := fun a b ↦ a + b
      existsUnique_right := fun a b ↦ ⟨b - a, add_sub_cancel a b, fun x hx ↦ by
        have h : a + x = b := hx
        exact eq_sub_of_add_eq' h⟩
      existsUnique_left := fun a b ↦ ⟨b - a, sub_add_cancel b a, fun y hy ↦ by
        have h : y + a = b := hy
        exact eq_sub_of_add_eq h⟩ }
  have hinv_spec : IsInverseKeyAutomaton A.toFLTS ⟨fun a b ↦ a + b⟩ := by
    intro a b
    exact sub_add_cancel a b
  have hinv_eq : A.inv.toFLTS = ⟨fun a b ↦ a + b⟩ :=
    (KeyAutomaton.eq_inv_of_isInverse hinv_spec).symm
  refine ⟨A, Qraw, Rraw, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro a b
    rw [hinv_eq]
  · intro heq
    have h01 : Qraw.leftInv.mul 0 1 = Rraw.mul 0 1 :=
      congrArg (fun Q : Quasigroup (ZMod 3) ↦ Q.mul 0 1) heq
    have hldiv : Qraw.leftInv.mul 0 1 = (2 : ZMod 3) := by
      rw [Quasigroup.leftInv_mul]
      have hmul : Qraw.mul 0 2 = (1 : ZMod 3) := by decide
      exact ((Qraw.mul_eq_iff_eq_ldiv).mp hmul).symm
    have hR : Rraw.mul 0 1 = (1 : ZMod 3) := by decide
    rw [hldiv, hR] at h01
    exact absurd h01 (by decide)
  · refine ⟨0, [1], by simp, ?_⟩
    simp only [automatonTrace_singleton, List.getLast_singleton, Quasigroup.foldLeft_singleton]
    change (0 - 1 : ZMod 3) ≠ (1 - 0 : ZMod 3)
    decide

end Papers.arxiv_2208_14727
