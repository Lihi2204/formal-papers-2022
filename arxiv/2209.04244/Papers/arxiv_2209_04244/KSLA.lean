module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_04244.AlphabetTheory
public import Mathlib.Logic.Relation

import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# `k`-Symbolic Lookback Automata (`k`-SLA)

This module formalizes Definition 2 (`k`-SLA), runs, languages, determinism, totality,
cleanliness, dead states, and prefix-closed input specifiers from Sections 2 and 5 of
arXiv:2209.04244v1 (*Window Expressions for Stream Data Processing*).

## Main definitions

* `Papers.arxiv_2209_04244.blockList`, `Papers.arxiv_2209_04244.wordSlice`,
  `Papers.arxiv_2209_04244.wordSuffix`: Lookback `(k + 1)`-blocks, inclusive substrings
  `w[i:j]`, and `k`-suffixes `w[:k]`.
* `Papers.arxiv_2209_04244.KSLA`: A `k`-symbolic lookback automaton `S = (𝒜, Q, q₀, F, δ)`
  with lookback variables indexed by `Fin (k + 1)` (`0` = `x_{-k}`, `Fin.last k` = `x_0`).
* `Papers.arxiv_2209_04244.KSLA.Reachable`, `Papers.arxiv_2209_04244.KSLA.Accepts`,
  `Papers.arxiv_2209_04244.KSLA.language`: Runs on words of length `≥ k + 1` (with `n - k + 1`
  states `(q₀, ..., q_{n-k})`) and accepted languages.
* `Papers.arxiv_2209_04244.KSLA.IsDeterministic`, `Papers.arxiv_2209_04244.KSLA.IsTotal`,
  `Papers.arxiv_2209_04244.KSLA.IsClean`, `Papers.arxiv_2209_04244.KSLA.IsDeadState`,
  `Papers.arxiv_2209_04244.KSLA.IsInputSpecifier`.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Words, Substrings, Suffixes, and Lookback Blocks -/

section Words

variable {α : Type*}

/-- Inclusive contiguous substring `w[i:j]` of `w : List α` (`main.tex:264-267`). -/
def wordSlice (w : List α) (i j : ℕ) : List α :=
  (w.drop i).take (j + 1 - i)

/-- Suffix `w[:k]` of `w` of length `k` (`main.tex:267-268`). -/
def wordSuffix (k : ℕ) (w : List α) : List α :=
  w.drop (w.length - k)

/-- Inclusive substring `w[i:j]` of an infinite stream `w : ℕ → α`. -/
def streamSlice (w : ℕ → α) (i j : ℕ) : List α :=
  List.ofFn (fun t : Fin (j + 1 - i) ↦ w (i + t.val))

/-- The `(k + 1)`-lookback valuation `v_V(w[pos - k : pos])` at position `pos ≥ k` in an
infinite stream `w : ℕ → α`. Index `0` is `x_{-k}` (`w (pos - k)`) and `Fin.last k` is `x_0`
(`w pos`). -/
def streamBlock (k : ℕ) (w : ℕ → α) (pos : ℕ) : Fin (k + 1) → α :=
  fun j ↦ w (pos - k + j.val)

/-- Sequence of overlapping `(k + 1)`-blocks of a finite word `w : List α`.
Its length is `w.length - k`; in particular it is nonempty iff `k + 1 ≤ w.length`.
Block `t` corresponds to the valuation `v_V(w[t : t + k])`. -/
def blockList (k : ℕ) (w : List α) : List (Fin (k + 1) → α) :=
  List.ofFn (fun t : Fin (w.length - k) ↦
    fun j : Fin (k + 1) ↦ w[t.val + j.val]'(by omega))

/-- Length of `wordSlice w i j` when `i ≤ j < w.length`. -/
theorem length_wordSlice {w : List α} {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    (wordSlice w i j).length = j + 1 - i := by
  simp only [wordSlice, List.length_take, List.length_drop]
  omega

/-- Indexing into `wordSlice w i j`. -/
theorem getElem_wordSlice {w : List α} {i j t : ℕ}
    (ht : t < (wordSlice w i j).length) :
    (wordSlice w i j)[t] = w[i + t]'(by
      simp only [wordSlice, List.length_take, List.length_drop] at ht
      omega) := by
  simp [wordSlice]

/-- Length of `wordSuffix k w` when `k ≤ w.length`. -/
theorem length_wordSuffix {k : ℕ} {w : List α} (hk : k ≤ w.length) :
    (wordSuffix k w).length = k := by
  simp only [wordSuffix, List.length_drop]
  omega

/-- Indexing into `wordSuffix k w`. -/
theorem getElem_wordSuffix {k : ℕ} {w : List α} {t : ℕ}
    (ht : t < (wordSuffix k w).length) :
    (wordSuffix k w)[t] = w[w.length - k + t]'(by
      simp only [wordSuffix, List.length_drop] at ht
      omega) := by
  simp [wordSuffix]

/-- Length of `streamSlice w i j`. -/
theorem length_streamSlice (w : ℕ → α) (i j : ℕ) :
    (streamSlice w i j).length = j + 1 - i := by
  simp [streamSlice]

/-- Indexing into `streamSlice w i j`. -/
theorem getElem_streamSlice (w : ℕ → α) (i j t : ℕ) (ht : t < j + 1 - i) :
    (streamSlice w i j)[t]'(by simpa [streamSlice] using ht) = w (i + t) := by
  simp [streamSlice]

/-- Evaluation of `streamBlock k w pos` at lookback variable `j`. -/
theorem streamBlock_apply (k : ℕ) (w : ℕ → α) (pos : ℕ) (j : Fin (k + 1)) :
    streamBlock k w pos j = w (pos - k + j.val) := by
  rfl

/-- Length of `blockList k w`. -/
theorem length_blockList (k : ℕ) (w : List α) :
    (blockList k w).length = w.length - k := by
  simp [blockList]

/-- Indexing into `blockList k w`. -/
theorem getElem_blockList (k : ℕ) (w : List α) (t : ℕ) (ht : t < (blockList k w).length)
    (j : Fin (k + 1)) :
    ((blockList k w)[t]'ht) j = w[t + j.val]'(by rw [length_blockList] at ht; omega) := by
  have h := List.getElem_ofFn
    (f := fun t : Fin (w.length - k) ↦ fun j : Fin (k + 1) ↦ w[t.val + j.val]'(by omega))
    (i := t) (h := by simpa [length_blockList] using ht)
  exact congr_fun h j

/-- `blockList` is empty iff `w.length < k + 1`. -/
theorem blockList_eq_nil_iff (k : ℕ) (w : List α) :
    blockList k w = [] ↔ w.length < k + 1 := by
  rw [← List.length_eq_zero_iff, length_blockList]
  omega

/-- `blockList` is nonempty iff `k + 1 ≤ w.length`. -/
theorem blockList_ne_nil_iff (k : ℕ) (w : List α) :
    blockList k w ≠ [] ↔ k + 1 ≤ w.length := by
  rw [ne_eq, blockList_eq_nil_iff]
  omega

/-- `blockList` of a `(k + 1)`-element word is a singleton list. -/
theorem blockList_of_length_eq {k : ℕ} {w : List α} (hw : w.length = k + 1) :
    blockList k w = [fun j : Fin (k + 1) ↦ w[j.val]'(by omega)] := by
  apply List.ext_getElem
  · simp [blockList, hw]
  · intro i h₁ h₂
    have hi : i = 0 := by simp at h₂; omega
    subst hi
    funext j
    rw [getElem_blockList]
    simp

/-- Key composition law for `k`-concatenation: overlapping at a shared `k`-word `v` splits
`blockList` into exact list append. -/
theorem blockList_kConcat {k : ℕ} (u v w : List α) (hv : v.length = k) :
    blockList k (u ++ v ++ w) = blockList k (u ++ v) ++ blockList k (v ++ w) := by
  apply List.ext_getElem
  · simp only [length_blockList, List.length_append, hv]
    omega
  · intro t h₁ h₂
    funext j
    rw [getElem_blockList]
    have hlen_uv : (blockList k (u ++ v)).length = u.length := by
      simp [length_blockList, hv]
    by_cases ht : t < u.length
    · have ht' : t < (blockList k (u ++ v)).length := by omega
      rw [List.getElem_append_left ht', getElem_blockList]
      rw [List.getElem_append_left (by simp [hv]; omega)]
    · have ht' : (blockList k (u ++ v)).length ≤ t := by omega
      rw [List.getElem_append_right ht', getElem_blockList]
      simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ t + j.val)]
      congr 1
      omega

/-- `blockList` of `streamSlice w i j` consists of the stream blocks at positions
`i + k, ..., j`. -/
theorem blockList_streamSlice {k : ℕ} (w : ℕ → α) {i j : ℕ} (hij : i + k ≤ j) :
    blockList k (streamSlice w i j) =
      List.ofFn (fun t : Fin (j + 1 - i - k) ↦ streamBlock k w (i + k + t.val)) := by
  apply List.ext_getElem
  · simp [blockList, streamSlice]
  · intro t h₁ h₂
    funext m
    rw [getElem_blockList]
    have htm : t + m.val < j + 1 - i := by
      rw [length_blockList, length_streamSlice] at h₁
      omega
    rw [getElem_streamSlice w i j (t + m.val) htm]
    simp only [List.getElem_ofFn, streamBlock]
    congr 1
    omega

/-- Mapping `Prod.fst` over a `blockList` commutes with `blockList`. -/
theorem blockList_map_fst {α β : Type*} (k : ℕ) (w : List (α × β)) :
    blockList k (w.map Prod.fst) = (blockList k w).map (fun b j ↦ (b j).1) := by
  apply List.ext_getElem
  · simp [blockList]
  · intro t h₁ h₂
    funext j
    rw [getElem_blockList, List.getElem_map, List.getElem_map, getElem_blockList]

/-- Mapping a function over a word commutes with `blockList`. -/
theorem blockList_map {α β : Type*} (k : ℕ) (f : α → β) (w : List α) :
    blockList k (w.map f) = (blockList k w).map (fun b j ↦ f (b j)) := by
  apply List.ext_getElem
  · simp [blockList]
  · intro t h₁ h₂
    funext j
    rw [getElem_blockList, List.getElem_map, List.getElem_map, getElem_blockList]

/-- `blockList` of `wordSlice w i j` for `i + k ≤ j < w.length`. -/
theorem blockList_wordSlice {k : ℕ} {w : List α} {i j : ℕ}
    (hij : i + k ≤ j) (hj : j < w.length) :
    blockList k (wordSlice w i j) =
      List.ofFn (fun t : Fin (j + 1 - i - k) ↦
        fun m : Fin (k + 1) ↦ w[i + t.val + m.val]'(by omega)) := by
  apply List.ext_getElem
  · simp [blockList, length_wordSlice (by omega : i ≤ j) hj]
  · intro t h₁ h₂
    funext m
    rw [getElem_blockList, getElem_wordSlice]
    simp only [List.getElem_ofFn]
    congr 1
    omega

/-- Appending a single letter extends `blockList` by one trailing `(k + 1)`-block. -/
theorem blockList_concat {k : ℕ} (w : List α) (a : α) (hw : k ≤ w.length) :
    blockList k (w ++ [a]) =
      blockList k w ++
        [fun j : Fin (k + 1) ↦ (w ++ [a])[w.length - k + j.val]'(by simp; omega)] := by
  apply List.ext_getElem
  · simp only [length_blockList, List.length_append, List.length_singleton]
    omega
  · intro t h₁ h₂
    funext j
    rw [getElem_blockList]
    have ht1 : t < w.length + 1 - k := by
      simpa [length_blockList] using h₁
    by_cases ht : t < w.length - k
    · have ht' : t < (blockList k w).length := by simpa [length_blockList] using ht
      rw [List.getElem_append_left ht', getElem_blockList]
      rw [List.getElem_append_left (by omega)]
    · have ht_eq : t = w.length - k := by omega
      have hge : (blockList k w).length ≤ t := by simp [length_blockList]; omega
      rw [List.getElem_append_right hge]
      simp [ht_eq]

/-- Reconstructing `w` from its prefix `w.take k` and `blockList k w` shows that two words of
length `≥ k + 1` with the same `blockList k` are equal. -/
theorem eq_of_blockList_eq {k : ℕ} {w₁ w₂ : List α}
    (hw₁ : k + 1 ≤ w₁.length) (h : blockList k w₁ = blockList k w₂) : w₁ = w₂ := by
  have hlen : w₁.length - k = w₂.length - k := by
    have := congr_arg List.length h
    simpa [length_blockList] using this
  have hlen_eq : w₁.length = w₂.length := by omega
  apply List.ext_getElem hlen_eq
  intro i hi₁ hi₂
  by_cases hi : i < k + 1
  · have h0₁ : 0 < (blockList k w₁).length := by rw [length_blockList]; omega
    have h0₂ : 0 < (blockList k w₂).length := by rw [length_blockList, ← hlen_eq]; omega
    have hb : (blockList k w₁)[0]'h0₁ = (blockList k w₂)[0]'h0₂ := by
      have := congr_arg (fun l ↦ l[0]?) h
      simpa [List.getElem?_eq_getElem h0₁, List.getElem?_eq_getElem h0₂] using this
    have hbj := congr_fun hb ⟨i, hi⟩
    rw [getElem_blockList, getElem_blockList] at hbj
    simpa using hbj
  · have ht₁ : i - k < (blockList k w₁).length := by rw [length_blockList]; omega
    have ht₂ : i - k < (blockList k w₂).length := by rw [length_blockList, ← hlen_eq]; omega
    have hb : (blockList k w₁)[i - k]'ht₁ = (blockList k w₂)[i - k]'ht₂ := by
      have := congr_arg (fun l ↦ l[i - k]?) h
      simpa [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂] using this
    have hbj := congr_fun hb (Fin.last k)
    rw [getElem_blockList, getElem_blockList] at hbj
    have hidx : i - k + k = i := by omega
    simpa [hidx] using hbj

end Words

/-! ### `k`-Symbolic Lookback Automata -/

/-- A `k`-Symbolic Lookback Automaton (`k`-SLA) `S = (𝒜, Q, q₀, F, δ)` over alphabet theory
`𝒜` with `k + 1` lookback variables `Fin (k + 1)` (Definition 2, `main.tex:303-311`).
Finiteness of `Q` is carried as `[Fintype Q]` / `[Finite Q]` on results requiring it. -/
@[ext]
structure KSLA {α Ψ : Type*} (k : ℕ) (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (Q : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Set of final (accepting) states `F ⊆ Q`. -/
  final : Set Q
  /-- Transition guard function `δ : Q × Q → Ψ`. -/
  delta : Q → Q → Ψ

namespace KSLA

variable {α Ψ Q : Type*} {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-- Inductive run relation on a sequence of `(k + 1)`-lookback blocks:
`S.Reachable q bs q'` holds iff `S` can transition from `q` to `q'` along `bs`. -/
def Reachable (S : KSLA k 𝒜 Q) : Q → List (Fin (k + 1) → α) → Q → Prop
  | q, [], q' => q = q'
  | q, b :: bs, q' => ∃ q₁, 𝒜.models b (S.delta q q₁) ∧ S.Reachable q₁ bs q'

/-- `Reachable` on the empty block list is equality. -/
@[simp]
theorem reachable_nil (S : KSLA k 𝒜 Q) (q q' : Q) :
    S.Reachable q [] q' ↔ q = q' :=
  show S.Reachable q [] q' ↔ q = q' from Iff.rfl

/-- `Reachable` on a cons list. -/
@[simp]
theorem reachable_cons (S : KSLA k 𝒜 Q) (q q' : Q) (b : Fin (k + 1) → α)
    (bs : List (Fin (k + 1) → α)) :
    S.Reachable q (b :: bs) q' ↔ ∃ q₁, 𝒜.models b (S.delta q q₁) ∧ S.Reachable q₁ bs q' :=
  show S.Reachable q (b :: bs) q' ↔ _ from Iff.rfl

/-- `Reachable` on a single block is a single satisfied transition guard. -/
theorem reachable_singleton (S : KSLA k 𝒜 Q) (q q' : Q) (b : Fin (k + 1) → α) :
    S.Reachable q [b] q' ↔ 𝒜.models b (S.delta q q') := by
  show S.Reachable q [b] q' ↔ 𝒜.models b (S.delta q q')
  simp [Reachable]

/-- `Reachable` splits across list concatenation. -/
theorem reachable_append (S : KSLA k 𝒜 Q) (q q' : Q)
    (bs₁ bs₂ : List (Fin (k + 1) → α)) :
    S.Reachable q (bs₁ ++ bs₂) q' ↔
      ∃ qₘ, S.Reachable q bs₁ qₘ ∧ S.Reachable qₘ bs₂ q' := by
  induction bs₁ generalizing q with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, reachable_cons, ih]
    constructor
    · rintro ⟨q₁, h1, qₘ, h2, h3⟩
      exact ⟨qₘ, ⟨q₁, h1, h2⟩, h3⟩
    · rintro ⟨qₘ, ⟨q₁, h1, h2⟩, h3⟩
      exact ⟨q₁, h1, qₘ, h2, h3⟩

/-- `Reachable` is equivalent to the existence of an explicit run sequence
`(r 0, r 1, ..., r bs.length)` of length `bs.length + 1` (matching `main.tex:344-350` with the
corrected end index `n - k`). -/
theorem reachable_iff_exists_seq (S : KSLA k 𝒜 Q) (q q' : Q)
    (bs : List (Fin (k + 1) → α)) :
    S.Reachable q bs q' ↔
      ∃ r : Fin (bs.length + 1) → Q, r 0 = q ∧ r (Fin.last bs.length) = q' ∧
        ∀ t : Fin bs.length, 𝒜.models (bs[t.val]) (S.delta (r t.castSucc) (r t.succ)) := by
  induction bs generalizing q with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ q, rfl, rfl, fun t ↦ Fin.elim0 t⟩
    · rintro ⟨r, h0, hl, _⟩
      simp only [List.length_nil] at hl
      have : (0 : Fin 1) = Fin.last 0 := rfl
      rw [reachable_nil, ← h0, this, hl]
  | cons b bs ih =>
    constructor
    · rintro ⟨q₁, hb, hrest⟩
      obtain ⟨r, hr0, hrl, hrstep⟩ := (ih q₁).mp hrest
      refine ⟨Fin.cons q r, rfl, ?_, ?_⟩
      · simp only [List.length_cons]
        have hlast : (Fin.last (bs.length + 1) : Fin (bs.length + 2)) = (Fin.last bs.length).succ :=
          rfl
        rw [hlast, Fin.cons_succ]
        exact hrl
      · intro t
        refine Fin.cases ?_ ?_ t
        · simpa [hr0] using hb
        · intro t'
          simpa using hrstep t'
    · rintro ⟨r, hr0, hrl, hrstep⟩
      refine ⟨r 1, ?_, (ih (r 1)).mpr ⟨fun i ↦ r i.succ, rfl, ?_, ?_⟩⟩
      · have h0 := hrstep 0
        simpa [hr0] using h0
      · simpa [Fin.last] using hrl
      · intro t
        exact hrstep t.succ

/-- Word-level run relation `q --w--> q'` for a word `w` of length `≥ k + 1`. -/
def WordRun (S : KSLA k 𝒜 Q) (q : Q) (w : List α) (q' : Q) : Prop :=
  k + 1 ≤ w.length ∧ S.Reachable q (blockList k w) q'

/-- Acceptance of a word `w : List α` by `S` (`main.tex:350-354`): words of length `< k + 1`
are always rejected, and words of length `≥ k + 1` are accepted iff some run from `S.init`
ends in `S.final`. -/
def Accepts (S : KSLA k 𝒜 Q) (w : List α) : Prop :=
  ∃ qf ∈ S.final, S.WordRun S.init w qf

/-- The language `L(S) ⊆ α*` accepted by `S` (`main.tex:364-365`). -/
def language (S : KSLA k 𝒜 Q) : Set (List α) :=
  { w | S.Accepts w }

/-- Acceptance characterization in terms of `Reachable`. -/
theorem accepts_iff (S : KSLA k 𝒜 Q) (w : List α) :
    S.Accepts w ↔ ∃ qf ∈ S.final, k + 1 ≤ w.length ∧ S.Reachable S.init (blockList k w) qf :=
  show S.Accepts w ↔ _ from Iff.rfl

/-- Language membership characterization in terms of `Reachable`. -/
theorem mem_language_iff (S : KSLA k 𝒜 Q) (w : List α) :
    w ∈ S.language ↔ ∃ qf ∈ S.final, k + 1 ≤ w.length ∧ S.Reachable S.init (blockList k w) qf :=
  show w ∈ S.language ↔ _ from Iff.rfl

/-- Every word accepted by a `k`-SLA has length at least `k + 1` (`main.tex:352-354`). -/
theorem length_ge_of_mem_language (S : KSLA k 𝒜 Q) {w : List α} (hw : w ∈ S.language) :
    k + 1 ≤ w.length := by
  rcases hw with ⟨_, _, hlen, _⟩
  exact hlen

/-- Non-emptiness of `L(S)`. -/
def LangNonempty (S : KSLA k 𝒜 Q) : Prop :=
  (S.language).Nonempty

/-- Unfolding characterization of `LangNonempty`. -/
theorem langNonempty_iff (S : KSLA k 𝒜 Q) :
    S.LangNonempty ↔ (S.language).Nonempty :=
  show S.LangNonempty ↔ (S.language).Nonempty from Iff.rfl

/-- A `k`-SLA is deterministic if for every `q` and distinct `q₁ ≠ q₂`, the conjunction
`δ(q, q₁) ∧ δ(q, q₂)` is unsatisfiable (`main.tex:358-360`). -/
def IsDeterministic (S : KSLA k 𝒜 Q) : Prop :=
  ∀ q q₁ q₂ : Q, q₁ ≠ q₂ → ¬ 𝒜.Satisfiable (𝒜.and (S.delta q q₁) (S.delta q q₂))

/-- Equivalent characterization of determinism in terms of unique transitions. -/
theorem isDeterministic_iff (S : KSLA k 𝒜 Q) :
    S.IsDeterministic ↔
      ∀ q q₁ q₂ b, 𝒜.models b (S.delta q q₁) → 𝒜.models b (S.delta q q₂) → q₁ = q₂ := by
  constructor
  · intro hdet q q₁ q₂ b h₁ h₂
    by_contra hne
    exact hdet q q₁ q₂ hne ⟨b, (𝒜.models_and b _ _).mpr ⟨h₁, h₂⟩⟩
  · intro h q q₁ q₂ hne ⟨b, hb⟩
    have ⟨h₁, h₂⟩ := (𝒜.models_and b _ _).mp hb
    exact hne (h q q₁ q₂ b h₁ h₂)

/-- A `k`-SLA is total (complete) if every state has at least one enabled transition for every
`(k + 1)`-lookback valuation. -/
def IsTotal (S : KSLA k 𝒜 Q) : Prop :=
  ∀ q : Q, ∀ b : Fin (k + 1) → α, ∃ q', 𝒜.models b (S.delta q q')

/-- Characterization of totality. -/
theorem isTotal_iff (S : KSLA k 𝒜 Q) :
    S.IsTotal ↔ ∀ q : Q, ∀ b : Fin (k + 1) → α, ∃ q', 𝒜.models b (S.delta q q') :=
  show S.IsTotal ↔ _ from Iff.rfl

/-- A `k`-SLA is clean if every transition guard is either `⊥` or satisfiable
(`main.tex:361-362`). -/
def IsClean (S : KSLA k 𝒜 Q) : Prop :=
  ∀ q q' : Q, S.delta q q' = 𝒜.bot ∨ 𝒜.Satisfiable (S.delta q q')

/-- Cleaning a `k`-SLA replaces every unsatisfiable transition guard by `⊥`
(`main.tex:362-364`). -/
noncomputable def clean (S : KSLA k 𝒜 Q) : KSLA k 𝒜 Q where
  init := S.init
  final := S.final
  delta q q' := by
    classical
    exact if 𝒜.Satisfiable (S.delta q q') then S.delta q q' else 𝒜.bot

/-- `S.clean` is clean. -/
theorem isClean_clean (S : KSLA k 𝒜 Q) : S.clean.IsClean := by
  classical
  intro q q'
  by_cases h : 𝒜.Satisfiable (S.delta q q')
  · right
    simp [clean, h]
  · left
    simp [clean, h]

/-- `S.clean` has the exact same transition satisfaction relation as `S`. -/
theorem models_delta_clean (S : KSLA k 𝒜 Q) (q q' : Q) (b : Fin (k + 1) → α) :
    𝒜.models b (S.clean.delta q q') ↔ 𝒜.models b (S.delta q q') := by
  classical
  simp only [clean]
  by_cases h : 𝒜.Satisfiable (S.delta q q')
  · simp [h]
  · simp only [h, ↓reduceIte]
    constructor
    · intro hb
      exact False.elim (𝒜.models_bot b hb)
    · intro hb
      exact False.elim (h ⟨b, hb⟩)

/-- `S.clean` accepts the exact same language as `S` (`main.tex:362-364`). -/
theorem language_clean (S : KSLA k 𝒜 Q) : S.clean.language = S.language := by
  have hreach : ∀ q bs q', S.clean.Reachable q bs q' ↔ S.Reachable q bs q' := by
    intro q bs
    induction bs generalizing q with
    | nil => intro q'; rfl
    | cons b bs ih =>
      intro q'
      simp only [reachable_cons, models_delta_clean, ih]
  ext w
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    exact ⟨qf, hqf, hlen, (hreach _ _ _).mp hr⟩
  · rintro ⟨qf, hqf, hlen, hr⟩
    exact ⟨qf, hqf, hlen, (hreach _ _ _).mpr hr⟩

/-- Uniqueness of reachable states in a deterministic `k`-SLA. -/
theorem reachable_unique (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic)
    {q q₁ q₂ : Q} {bs : List (Fin (k + 1) → α)}
    (h₁ : S.Reachable q bs q₁) (h₂ : S.Reachable q bs q₂) : q₁ = q₂ := by
  induction bs generalizing q with
  | nil => exact h₁.symm.trans h₂
  | cons b bs ih =>
    rcases h₁ with ⟨r₁, hb₁, hr₁⟩
    rcases h₂ with ⟨r₂, hb₂, hr₂⟩
    have hr : r₁ = r₂ := (S.isDeterministic_iff.mp hdet) q r₁ r₂ b hb₁ hb₂
    subst hr
    exact ih hr₁ hr₂

/-- Existence of a unique reachable state in a deterministic, total `k`-SLA. -/
theorem existsUnique_reachable (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) (htot : S.IsTotal)
    (q : Q) (bs : List (Fin (k + 1) → α)) : ∃! q', S.Reachable q bs q' := by
  induction bs generalizing q with
  | nil => exact ⟨q, rfl, fun _ h ↦ h.symm⟩
  | cons b bs ih =>
    obtain ⟨q₁, hq₁⟩ := htot q b
    obtain ⟨q', hq', huniq⟩ := ih q₁
    refine ⟨q', ⟨q₁, hq₁, hq'⟩, ?_⟩
    intro q₂ ⟨r₁, hr₁, hr₂⟩
    have heq : r₁ = q₁ := (S.isDeterministic_iff.mp hdet) q r₁ q₁ b hr₁ hq₁
    subst heq
    exact huniq q₂ hr₂

/-- Deterministic single-step successor function for a total `k`-SLA. -/
noncomputable def step (S : KSLA k 𝒜 Q) (htot : S.IsTotal)
    (q : Q) (b : Fin (k + 1) → α) : Q :=
  Classical.choose (htot q b)

/-- Characterization of `step`. -/
theorem models_delta_step (S : KSLA k 𝒜 Q) (htot : S.IsTotal)
    (q : Q) (b : Fin (k + 1) → α) :
    𝒜.models b (S.delta q (S.step htot q b)) :=
  show 𝒜.models b (S.delta q (S.step htot q b)) from Classical.choose_spec (htot q b)

/-- `step` uniquely characterizes enabled transitions in a deterministic total `k`-SLA. -/
theorem step_eq_iff (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) (htot : S.IsTotal)
    (q q' : Q) (b : Fin (k + 1) → α) :
    S.step htot q b = q' ↔ 𝒜.models b (S.delta q q') := by
  constructor
  · rintro rfl
    exact S.models_delta_step htot q b
  · intro h
    exact (S.isDeterministic_iff.mp hdet) q _ q' b (S.models_delta_step htot q b) h

/-- Iterated state transition `runBlocks` of a total `k`-SLA along a list of blocks. -/
noncomputable def runBlocks (S : KSLA k 𝒜 Q) (htot : S.IsTotal)
    (q : Q) (bs : List (Fin (k + 1) → α)) : Q :=
  bs.foldl (S.step htot) q

/-- `runBlocks` on empty block list. -/
@[simp]
theorem runBlocks_nil (S : KSLA k 𝒜 Q) (htot : S.IsTotal) (q : Q) :
    S.runBlocks htot q [] = q := by rfl

/-- `runBlocks` on a cons list. -/
@[simp]
theorem runBlocks_cons (S : KSLA k 𝒜 Q) (htot : S.IsTotal) (q : Q)
    (b : Fin (k + 1) → α) (bs : List (Fin (k + 1) → α)) :
    S.runBlocks htot q (b :: bs) = S.runBlocks htot (S.step htot q b) bs := by rfl

/-- `runBlocks` distributes over list append. -/
theorem runBlocks_append (S : KSLA k 𝒜 Q) (htot : S.IsTotal) (q : Q)
    (bs₁ bs₂ : List (Fin (k + 1) → α)) :
    S.runBlocks htot q (bs₁ ++ bs₂) =
      S.runBlocks htot (S.runBlocks htot q bs₁) bs₂ :=
  List.foldl_append (f := S.step htot)

/-- `Reachable` in a deterministic total `k`-SLA is equivalent to `runBlocks = q'`. -/
theorem reachable_iff_runBlocks (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) (htot : S.IsTotal)
    (q q' : Q) (bs : List (Fin (k + 1) → α)) :
    S.Reachable q bs q' ↔ S.runBlocks htot q bs = q' := by
  induction bs generalizing q with
  | nil => simp [eq_comm]
  | cons b bs ih =>
    simp only [reachable_cons, runBlocks_cons, ih]
    constructor
    · rintro ⟨q₁, h1, h2⟩
      have heq : S.step htot q b = q₁ := (S.step_eq_iff hdet htot q q₁ b).mpr h1
      rw [heq]
      exact h2
    · intro h
      exact ⟨S.step htot q b, S.models_delta_step htot q b, h⟩

/-- Acceptance in a deterministic total `k`-SLA is equivalent to `k + 1 ≤ w.length` and
`runBlocks S.init (blockList k w) ∈ S.final`. -/
theorem accepts_iff_runBlocks (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) (htot : S.IsTotal)
    (w : List α) :
    S.Accepts w ↔ k + 1 ≤ w.length ∧ S.runBlocks htot S.init (blockList k w) ∈ S.final := by
  constructor
  · rintro ⟨qf, hqf, hlen, hreach⟩
    rw [S.reachable_iff_runBlocks hdet htot] at hreach
    exact ⟨hlen, hreach ▸ hqf⟩
  · rintro ⟨hlen, hfin⟩
    exact ⟨_, hfin, hlen, (S.reachable_iff_runBlocks hdet htot _ _ _).mpr rfl⟩

/-- Syntactic reachability along transitions whose guard is not `⊥` (`main.tex:1160-1162`). -/
def NonBotPath (S : KSLA k 𝒜 Q) : Q → Q → Prop :=
  Relation.ReflTransGen (fun q₁ q₂ ↦ S.delta q₁ q₂ ≠ 𝒜.bot)

/-- Unfolding characterization of `NonBotPath`. -/
theorem nonBotPath_iff (S : KSLA k 𝒜 Q) (q₁ q₂ : Q) :
    S.NonBotPath q₁ q₂ ↔ Relation.ReflTransGen (fun a b ↦ S.delta a b ≠ 𝒜.bot) q₁ q₂ :=
  show S.NonBotPath q₁ q₂ ↔ _ from Iff.rfl

/-- A state `q` is a dead state if there is no path from `q` to any final state using only
transitions with guard `≠ ⊥` (`main.tex:1160-1162`). -/
def IsDeadState (S : KSLA k 𝒜 Q) (q : Q) : Prop :=
  ¬ ∃ qf ∈ S.final, S.NonBotPath q qf

/-- Unfolding characterization of `IsDeadState`. -/
theorem isDeadState_iff (S : KSLA k 𝒜 Q) (q : Q) :
    S.IsDeadState q ↔ ¬ ∃ qf ∈ S.final, S.NonBotPath q qf :=
  show S.IsDeadState q ↔ _ from Iff.rfl

/-- No final state is a dead state. -/
theorem not_isDeadState_of_mem_final (S : KSLA k 𝒜 Q) {q : Q} (hq : q ∈ S.final) :
    ¬ S.IsDeadState q :=
  fun h ↦ h ⟨q, hq, Relation.ReflTransGen.refl⟩

/-- If `q` can reach a non-dead state `q'` along some block sequence, then `q` is not dead. -/
theorem not_isDeadState_of_reachable (S : KSLA k 𝒜 Q) {q q' : Q}
    {bs : List (Fin (k + 1) → α)} (hreach : S.Reachable q bs q')
    (hnd : ¬ S.IsDeadState q') : ¬ S.IsDeadState q := by
  induction bs generalizing q with
  | nil =>
    cases hreach
    exact hnd
  | cons b bs ih =>
    rcases hreach with ⟨q₁, hb, hrest⟩
    have hnd₁ : ¬ S.IsDeadState q₁ := ih hrest
    intro hd
    apply hnd₁
    intro ⟨qf, hqf, hpath⟩
    apply hd
    refine ⟨qf, hqf, Relation.ReflTransGen.head ?_ hpath⟩
    intro hbot
    exact 𝒜.models_bot b (hbot ▸ hb)

/-- An input specifier is a deterministic total prefix-closed `k`-SLA whose rejecting states
cannot transition back into the accepting zone (`main.tex:1093-1100`). -/
structure IsInputSpecifier (S : KSLA k 𝒜 Q) : Prop where
  /-- Determinism of `S`. -/
  det : S.IsDeterministic
  /-- Totality of `S`. -/
  total : S.IsTotal
  /-- Initial state lies in the accepting zone. -/
  init_final : S.init ∈ S.final
  /-- Once `S` leaves the accepting zone, it can never return. -/
  reject_closed : ∀ q q', q ∉ S.final → 𝒜.Satisfiable (S.delta q q') → q' ∉ S.final

/-- An infinite stream `w : ℕ → α` conforms to an input specifier `S` if every prefix
`w[0:n]` (`n ≥ k`) is accepted by `S` (`main.tex:1099-1100`). -/
def ConformsTo (S : KSLA k 𝒜 Q) (w : ℕ → α) : Prop :=
  ∀ n : ℕ, k ≤ n → S.Accepts (streamSlice w 0 n)

/-- Unfolding characterization of `ConformsTo`. -/
theorem conformsTo_iff (S : KSLA k 𝒜 Q) (w : ℕ → α) :
    S.ConformsTo w ↔ ∀ n : ℕ, k ≤ n → S.Accepts (streamSlice w 0 n) :=
  show S.ConformsTo w ↔ _ from Iff.rfl

/-- For an input specifier `S`, if a prefix `w[0:m]` ends in an accepting state, then every
shorter prefix `w[0:n]` (`k ≤ n ≤ m`) also ends in an accepting state. -/
theorem accepts_prefix_of_isInputSpecifier (S : KSLA k 𝒜 Q) (hspec : S.IsInputSpecifier)
    {w : ℕ → α} {n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    (hm : S.Accepts (streamSlice w 0 m)) :
    S.Accepts (streamSlice w 0 n) := by
  rw [S.accepts_iff_runBlocks hspec.det hspec.total] at hm ⊢
  refine ⟨by simp [length_streamSlice]; omega, ?_⟩
  by_contra hnot
  have hblocks : blockList k (streamSlice w 0 m) =
      blockList k (streamSlice w 0 n) ++
        List.ofFn (fun t : Fin (m - n) ↦ streamBlock k w (n + 1 + t.val)) := by
    rw [blockList_streamSlice w (by omega), blockList_streamSlice w (by omega)]
    apply List.ext_getElem
    · simp; omega
    · intro t h₁ h₂
      simp only [List.length_ofFn] at h₁
      by_cases ht : t < n + 1 - 0 - k
      · rw [List.getElem_append_left (by simpa using ht)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
  have hstay : ∀ (bs : List (Fin (k + 1) → α)) (q : Q),
      q ∉ S.final → S.runBlocks hspec.total q bs ∉ S.final := by
    intro bs
    induction bs with
    | nil => intro q hq; exact hq
    | cons b bs ih =>
      intro q hq
      apply ih
      exact hspec.reject_closed q (S.step hspec.total q b) hq
        ⟨b, S.models_delta_step hspec.total q b⟩
  have hfin := hm.2
  rw [hblocks, S.runBlocks_append] at hfin
  exact hstay _ _ hnot hfin

end KSLA

end Papers.arxiv_2209_04244
