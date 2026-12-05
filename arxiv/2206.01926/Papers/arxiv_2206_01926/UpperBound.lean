module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Chattopadhyay, Arnab Chakrabarti,
   "Optimal Codeword Construction for DNA-based Finite Automata", arXiv:2206.01926,
   https://arxiv.org/abs/2206.01926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2206_01926.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.NormNum

/-!
# Palindrome Counting, Theoretical Upper Bounds, and DNA FSM Encoding

This module formalizes Sections 4.1, 4.6, and the theoretical bounds of Section 5.2 (Table 1)
of Anupam Chattopadhyay and Arnab Chakrabarti,
*"Optimal Codeword Construction for DNA-based Finite Automata"* (`arXiv:2206.01926`,
`main.tex`):

- Exact enumeration of Watson-Crick palindromes (`|Σ|^⌈l/2⌉`) and non-palindromes
  (`|Σ|^l - |Σ|^⌈l/2⌉`), together with a formalization note and counterexample for the
  `⌊l/2⌋` expression at odd `l` in `main.tex:488` (whereas `main.tex:586` and Table 1 row
  `(7, 5)` use `⌈l/2⌉`).
- Exact sharp upper bound `|L| ≤ (|Σ|^l - |Σ|^⌈l/2⌉) / (2 * (p - l + 1))` for every
  `(p, l)`-distinguished language `L`, its corollary matching the literal `⌊l/2⌋` inequality
  of `main.tex:492`, the degenerate `l = 1` emptiness theorem (`main.tex:496`), antitonicity
  in `p` (`main.tex:652`), and all seven Table 1 theoretical bounds (`main.tex:654-671`,
  including a formalization note for the swapped state counts in rows `(8, 4)` and `(8, 6)`).
- DNA FSM encoding `DNAFSMEncoding` over `Cslib.Automata.DA.FinAcc` (with an equivalence to
  Mathlib's `DFA`), proving the symbol, state, and transition count bounds (`main.tex:498-504`,
  including counterexample `transition_bound_literal_typo_counterexample` to the `(l - p + 1)`
  sign typo at `main.tex:503`), sticky-end injectivity/non-palindromicity/complement-disjointness,
  and step-by-step DNA tape simulation (`main.tex:466-468, 600-602`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_01926

/-! ## Exact Palindrome and Non-Palindrome Enumeration -/

section PalindromeCounting

variable {α : Type*}

/-- Bijection between Watson-Crick palindromes of length `l` over a paired alphabet `P` and
their free prefix of length `⌈l/2⌉ = (l + 1) / 2`. For even `l = 2k`, the first `k` letters
determine the remaining `k`; for odd `l = 2k + 1`, the first `k + 1` letters (including the
unconstrained middle letter under `main.tex:437`) determine the remaining `k`. -/
def palindromeEquiv (P : PairedAlphabet α) (l : ℕ) :
    { w : Fin l → α // IsPalindrome P w } ≃ (Fin ((l + 1) / 2) → α) where
  toFun w j := w.1 ⟨j.1, by omega⟩
  invFun f :=
    ⟨fun i ↦
      if h : i.1 < (l + 1) / 2 then f ⟨i.1, h⟩
      else P.comp (f ⟨l - 1 - i.1, by omega⟩), by
      intro i
      have hi : i.1 < (l + 1) / 2 := by omega
      have hmir : ¬ (l - 1 - i.1 < (l + 1) / 2) := by omega
      simp only [hi, hmir, ↓reduceDIte]
      have hidx : l - 1 - (l - 1 - i.1) = i.1 := by omega
      have hfeq : f ⟨l - 1 - (l - 1 - i.1), by omega⟩ = f ⟨i.1, hi⟩ := by
        congr 1
        exact Fin.ext hidx
      rw [hfeq, P.comp_comp]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    by_cases h : i.1 < (l + 1) / 2
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hlt : l - 1 - i.1 < l / 2 := by omega
      have hpal := w.2 ⟨l - 1 - i.1, hlt⟩
      have hidx : l - 1 - (l - 1 - i.1) = i.1 := by omega
      have hweq : w.1 ⟨l - 1 - (l - 1 - i.1), by omega⟩ = w.1 i :=
        congrArg w.1 (Fin.ext hidx)
      rw [hweq] at hpal
      rw [hpal, P.comp_comp]
  right_inv f := by
    funext j
    simp [j.2]

/-- Exact count of length-`l` Watson-Crick palindromes: `|Σ|^⌈l/2⌉ = |Σ|^((l + 1) / 2)`. -/
theorem card_palindromes [Fintype α] [DecidableEq α] (P : PairedAlphabet α) (l : ℕ) :
    (Finset.univ.filter fun w : Fin l → α ↦ IsPalindrome P w).card =
      (Fintype.card α) ^ ((l + 1) / 2) := by
  have h1 : (Finset.univ.filter fun w : Fin l → α ↦ IsPalindrome P w).card =
      Fintype.card { w : Fin l → α // IsPalindrome P w } :=
    (Fintype.card_subtype (fun w : Fin l → α ↦ IsPalindrome P w)).symm
  rw [h1, Fintype.card_congr (palindromeEquiv P l), Fintype.card_fun, Fintype.card_fin]

/-- Exact count of length-`l` non-palindromes: `|Σ|^l - |Σ|^⌈l/2⌉` (matching `main.tex:586`
and Table 1 row `(7, 5)`). -/
theorem card_nonPalindromes [Fintype α] [DecidableEq α] (P : PairedAlphabet α) (l : ℕ) :
    (nonPalindromes P l).card = (Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) := by
  have hdisj : Disjoint (Finset.univ.filter fun w : Fin l → α ↦ IsPalindrome P w)
      (nonPalindromes P l) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_filter] at hw₁
    rw [mem_nonPalindromes] at hw₂
    exact hw₂ hw₁.2
  have hunion : (Finset.univ.filter fun w : Fin l → α ↦ IsPalindrome P w) ∪
      nonPalindromes P l = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_nonPalindromes, iff_true]
    exact em (IsPalindrome P w)
  have htot :
      (Finset.univ.filter fun w : Fin l → α ↦ IsPalindrome P w).card +
        (nonPalindromes P l).card = (Finset.univ : Finset (Fin l → α)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv : (Finset.univ : Finset (Fin l → α)).card = (Fintype.card α) ^ l := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [card_palindromes, huniv] at htot
  omega

/-- For even `l`, `(l + 1) / 2 = l / 2`, so the non-palindrome count agrees with the `⌊l/2⌋`
expression in `main.tex:488`. -/
theorem card_nonPalindromes_of_even [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (hl : Even l) :
    (nonPalindromes P l).card = (Fintype.card α) ^ l - (Fintype.card α) ^ (l / 2) := by
  rcases hl with ⟨k, rfl⟩
  have hdiv : (k + k + 1) / 2 = (k + k) / 2 := by omega
  rw [card_nonPalindromes, hdiv]

/-- Formalization Note 1 (general odd-`l` discrepancy for `main.tex:488`): for any nonempty
finite paired alphabet `P` (hence `|Σ| ≥ 2`) and any odd `l`, the exact number of
non-palindromes `|Σ|^l - |Σ|^⌈l/2⌉` is strictly smaller than `|Σ|^l - |Σ|^⌊l/2⌋`. -/
theorem nonPalindromes_card_lt_floor_formula_of_odd [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairedAlphabet α) {l : ℕ} (hl : Odd l) :
    (nonPalindromes P l).card < (Fintype.card α) ^ l - (Fintype.card α) ^ (l / 2) := by
  have h2 : 2 ≤ Fintype.card α := by
    obtain ⟨a⟩ := ‹Nonempty α›
    have hcard : ({a, P.comp a} : Finset α).card = 2 := Finset.card_pair (P.comp_ne a).symm
    calc
      2 = ({a, P.comp a} : Finset α).card := hcard.symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
  rcases hl with ⟨k, rfl⟩
  have hceil : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hfloor : (2 * k + 1) / 2 = k := by omega
  rw [card_nonPalindromes, hceil, hfloor]
  have hlt1 : (Fintype.card α) ^ k < (Fintype.card α) ^ (k + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hle2 : (Fintype.card α) ^ (k + 1) ≤ (Fintype.card α) ^ (2 * k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Concrete counterexample to the literal equality `|Σ|^l - |Σ|^⌊l/2⌋` of `main.tex:488` at
`l = 5` on the DNA alphabet `{A, C, G, T}`: there are `960` non-palindromes (matching
`4^5 - 4^3 = 960` in `main.tex:586` and Table 1 row `(7, 5)`), not `4^5 - 4^2 = 1008`. -/
theorem nonPalindromes_dna_five_counterexample :
    (nonPalindromes dnaPairedAlphabet 5).card = 960 ∧
      (nonPalindromes dnaPairedAlphabet 5).card ≠ 4 ^ 5 - 4 ^ (5 / 2) := by
  rw [card_nonPalindromes, card_dnaBase]
  decide

end PalindromeCounting

/-! ## Theoretical Upper Bounds on `(p, l)`-Distinguished Languages -/

section UpperBounds

variable {α : Type*}

/-- The sharp theoretical upper bound `⌊(k^l - k^⌈l/2⌉) / (2 * (p - l + 1))⌋` on the
cardinality of a `(p, l)`-distinguished language over a paired alphabet of size `k`. -/
@[expose]
def sharpUpperBound (k p l : ℕ) : ℕ :=
  (k ^ l - k ^ ((l + 1) / 2)) / (2 * (p - l + 1))

/-- Core counting inequality (`main.tex:488-493`, sharp `⌈l/2⌉` form): every `(p, l)`-valid
word in a `(p, l)`-distinguished language `L` contributes `2 * (p - l + 1)` pairwise disjoint
non-palindromic length-`l` words via `sub_l(w) ∪ comp_l(w)`. -/
theorem two_mul_mul_card_le_nonPalindromes [Fintype α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)}
    (hL : IsDistinguished P hlp L) :
    2 * (p - l + 1) * L.card ≤ (Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) := by
  let U : (Fin p → α) → Finset (Fin l → α) :=
    fun w ↦ subwords hlp w ∪ compSubwords P hlp w
  have hdisj : (L : Set (Fin p → α)).PairwiseDisjoint U := fun w hw w' hw' hne ↦
    hL.2 w hw w' hw' hne
  have hsub : L.biUnion U ⊆ nonPalindromes P l := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, hw, huw⟩
    rw [mem_nonPalindromes]
    exact (hL.1 w hw).not_palindrome_mem_union huw
  have hcard_union : (L.biUnion U).card = 2 * (p - l + 1) * L.card := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ w ∈ L, (U w).card = 2 * (p - l + 1) := fun w hw ↦ (hL.1 w hw).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    2 * (p - l + 1) * L.card = (L.biUnion U).card := hcard_union.symm
    _ ≤ (nonPalindromes P l).card := Finset.card_le_card hsub
    _ = (Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) := card_nonPalindromes P l

/-- Sharp natural-number upper bound (`main.tex:492` repaired with `⌈l/2⌉`, matching §4.4 and
Table 1): `|L| ≤ (|Σ|^l - |Σ|^⌈l/2⌉) / (2 * (p - l + 1))`. -/
theorem distinguished_card_le_sharp [Fintype α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)}
    (hL : IsDistinguished P hlp L) :
    L.card ≤ sharpUpperBound (Fintype.card α) p l := by
  unfold sharpUpperBound
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr
    (by simpa [mul_comm] using two_mul_mul_card_le_nonPalindromes P hlp hL)

/-- Sharp rational upper bound matching the fraction form of `main.tex:492` with `⌈l/2⌉`. -/
theorem distinguished_card_le_sharp_rat [Fintype α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)}
    (hL : IsDistinguished P hlp L) :
    (L.card : ℚ) ≤
      ((Fintype.card α : ℚ) ^ l - (Fintype.card α : ℚ) ^ ((l + 1) / 2)) /
        (2 * ((p - l + 1 : ℕ) : ℚ)) := by
  have hmul := two_mul_mul_card_le_nonPalindromes P hlp hL
  have hpow_le : (Fintype.card α) ^ ((l + 1) / 2) ≤ (Fintype.card α) ^ l := by
    by_cases h0 : Fintype.card α = 0
    · by_cases hl0 : l = 0
      · subst hl0; simp
      · have hpos : (l + 1) / 2 ≠ 0 := by omega
        simp [h0, zero_pow hl0, zero_pow hpos]
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  have hden_pos : (0 : ℚ) < 2 * ((p - l + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcast :
      ((2 * (p - l + 1) * L.card : ℕ) : ℚ) ≤
        (((Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) : ℕ) : ℚ) := by
    exact_mod_cast hmul
  rw [Nat.cast_sub hpow_le] at hcast
  push_cast at hcast ⊢
  linarith

/-- Paper's literal upper bound inequality (`main.tex:492`) with `⌊l/2⌋`: valid for all
`l ≤ p` as a direct corollary of the sharp `⌈l/2⌉` bound since `⌊l/2⌋ ≤ ⌈l/2⌉`. -/
theorem distinguished_card_le_paper_floor [Fintype α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)}
    (hL : IsDistinguished P hlp L) :
    L.card ≤ ((Fintype.card α) ^ l - (Fintype.card α) ^ (l / 2)) / (2 * (p - l + 1)) := by
  have hle : (Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) ≤
      (Fintype.card α) ^ l - (Fintype.card α) ^ (l / 2) := by
    by_cases h0 : Fintype.card α = 0
    · by_cases hl0 : l = 0
      · subst hl0; simp
      · simp [h0, zero_pow hl0]
    · exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by omega) (by omega)) _
  exact le_trans (distinguished_card_le_sharp P hlp hL) (Nat.div_le_div_right hle)

/-- Rational form of the paper's literal inequality (`main.tex:492`) with `⌊l/2⌋` for any
nonempty finite paired alphabet. -/
theorem distinguished_card_le_paper_floor_rat [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)}
    (hL : IsDistinguished P hlp L) :
    (L.card : ℚ) ≤
      ((Fintype.card α : ℚ) ^ l - (Fintype.card α : ℚ) ^ (l / 2)) /
        (2 * ((p - l + 1 : ℕ) : ℚ)) := by
  have hsharp := distinguished_card_le_sharp_rat P hlp hL
  have hden_pos : (0 : ℚ) < 2 * ((p - l + 1 : ℕ) : ℚ) := by positivity
  refine le_trans hsharp ?_
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have h1 : (1 : ℚ) ≤ (Fintype.card α : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hpow : (Fintype.card α : ℚ) ^ (l / 2) ≤ (Fintype.card α : ℚ) ^ ((l + 1) / 2) :=
    pow_le_pow_right₀ h1 (by omega)
  linarith

/-- At `l = 1`, every length-`1` word is a Watson-Crick palindrome (`main.tex:437`), so no
`(p, 1)`-valid word exists and every `(p, 1)`-distinguished language is empty (`main.tex:496`). -/
theorem isDistinguished_one_eq_empty [DecidableEq α] (P : PairedAlphabet α) {p : ℕ}
    (hlp : 1 ≤ p) {L : Finset (Fin p → α)} (hL : IsDistinguished P hlp L) :
    L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hvalid := hL.1 w hw
  have hmem : subwordAt hlp w ⟨0, by omega⟩ ∈ subwords hlp w := subwordAt_mem_subwords hlp w _
  exact hvalid.2 _ hmem (isPalindrome_of_length_one P _)

/-- For a fixed subword length `l`, the theoretical upper bound `sharpUpperBound k p l` is
antitone (non-increasing) in word length `p` (`main.tex:652`). -/
theorem sharpUpperBound_antitone_p {k l p₁ p₂ : ℕ} (hlp₁ : l ≤ p₁) (hp : p₁ ≤ p₂) :
    sharpUpperBound k p₂ l ≤ sharpUpperBound k p₁ l := by
  unfold sharpUpperBound
  exact Nat.div_le_div_left (by omega) (by omega)

/-- The authors' tightness conjecture (`main.tex:495-496`): for the DNA paired alphabet and
all `2 ≤ l ≤ p`, the sharp theoretical upper bound `sharpUpperBound 4 p l` is attained by
some `(p, l)`-distinguished language. Stated explicitly as a `Prop` (not an axiom). -/
def TightnessConjecture : Prop :=
  ∀ p l : ℕ, 2 ≤ l → (hlp : l ≤ p) →
    ∃ L : Finset (Fin p → DNABase),
      IsDistinguished dnaPairedAlphabet hlp L ∧ L.card = sharpUpperBound 4 p l

/-! ## Table 1 Theoretical Upper Bounds (`main.tex:654-671`) -/

/-- All seven theoretical upper bounds reported in Table 1 (`main.tex:661-667`) for the DNA
alphabet (`|Σ| = 4`): `(6,4) ↦ 40`, `(7,4) ↦ 30`, `(7,5) ↦ 160`, `(8,4) ↦ 24`,
`(8,6) ↦ 672`, `(9,4) ↦ 20`, and `(10,4) ↦ 17`. -/
theorem table1_upper_bounds_dna :
    sharpUpperBound 4 6 4 = 40 ∧
    sharpUpperBound 4 7 4 = 30 ∧
    sharpUpperBound 4 7 5 = 160 ∧
    sharpUpperBound 4 8 4 = 24 ∧
    sharpUpperBound 4 8 6 = 672 ∧
    sharpUpperBound 4 9 4 = 20 ∧
    sharpUpperBound 4 10 4 = 17 := by
  decide

/-- Concrete evaluation `sharpUpperBound 4 6 4 = 40` (`main.tex:661`). -/
theorem sharpUpperBound_dna_6_4 : sharpUpperBound 4 6 4 = 40 := by decide

/-- Concrete evaluation `sharpUpperBound 4 2 2 = 6`. -/
theorem sharpUpperBound_dna_2_2 : sharpUpperBound 4 2 2 = 6 := by decide

/-- Formalization Note 3 (`main.tex:664-665`): in Table 1, rows `(p, l) = (8, 4)` and
`(8, 6)` list swapped state counts `3` and `5`, whereas `p - l + 1` equals `5` for `(8, 4)`
(matching §5.1 `main.tex:638` and upper bound `240 / (2 * 5) = 24`) and `3` for `(8, 6)`
(matching upper bound `4032 / (2 * 3) = 672`). -/
theorem table1_state_count_swap_note :
    8 - 4 + 1 = 5 ∧ 8 - 4 + 1 ≠ 3 ∧
    8 - 6 + 1 = 3 ∧ 8 - 6 + 1 ≠ 5 ∧
    sharpUpperBound 4 8 4 = 24 ∧
    sharpUpperBound 4 8 6 = 672 := by
  decide

end UpperBounds

/-! ## DNA Finite State Machine Encoding, Bounds, and Simulation -/

section DNAFSM

variable {α : Type*} {S Γ : Type*}

/-- Equivalence between Cslib's finite-acceptance deterministic automaton
`Cslib.Automata.DA.FinAcc S Γ` and Mathlib's `DFA Γ S`, preserving start state, transitions,
and accepting states (`main.tex:421-432`). -/
def finAccEquivDFA : Cslib.Automata.DA.FinAcc S Γ ≃ DFA Γ S where
  toFun M := { step := M.tr, start := M.start, accept := M.accept }
  invFun D := { tr := D.step, start := D.start, accept := D.accept }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Cslib.FLTS.mtr` agrees with `DFA.evalFrom` under `finAccEquivDFA`. -/
theorem finAcc_mtr_eq_dfa_evalFrom (M : Cslib.Automata.DA.FinAcc S Γ) (s : S) (xs : List Γ) :
    M.mtr s xs = (finAccEquivDFA M).evalFrom s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change M.mtr s ([a] ++ xs) = _
    rw [Cslib.FLTS.mtr_append_eq]
    have hstep : M.mtr s [a] = M.tr s a := by
      simpa using Cslib.FLTS.mtr_concat_eq (flts := M.toFLTS) (s := s) (μs := []) (μ := a)
    rw [hstep, ih]
    rfl

/-- `Cslib.Automata.Acceptor.Accepts` agrees with `DFA.accepts` under `finAccEquivDFA`. -/
theorem finAcc_accepts_iff_dfa_accepts (M : Cslib.Automata.DA.FinAcc S Γ) (xs : List Γ) :
    Cslib.Automata.Acceptor.Accepts M xs ↔ xs ∈ (finAccEquivDFA M).accepts := by
  change M.mtr M.start xs ∈ M.accept ↔ (finAccEquivDFA M).evalFrom M.start xs ∈ M.accept
  rw [finAcc_mtr_eq_dfa_evalFrom]

/-- A `(p, l)` DNA encoding of a deterministic finite state machine `M` (`main.tex:466, 498-504`):
a `(p, l)`-distinguished language `codewords`, a reserved terminating codeword `terminal`, an
injective encoding of input symbols into `codewords \ {terminal}`, and an injective encoding
of FSM states into the `p - l + 1` subword offsets. -/
@[ext]
structure DNAFSMEncoding [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (M : Cslib.Automata.DA.FinAcc S Γ) where
  /-- The underlying `(p, l)`-distinguished language of DNA codewords. -/
  codewords : Finset (Fin p → α)
  /-- Proof that `codewords` is `(p, l)`-distinguished. -/
  distinguished : IsDistinguished P hlp codewords
  /-- The reserved terminating symbol codeword (`main.tex:466, 504`). -/
  terminal : Fin p → α
  /-- The terminating codeword belongs to `codewords`. -/
  terminal_mem : terminal ∈ codewords
  /-- Injective assignment of distinct DNA codewords to input symbols. -/
  encodeSymbol : Γ ↪ Fin p → α
  /-- Every input symbol codeword belongs to `codewords`. -/
  encodeSymbol_mem : ∀ a : Γ, encodeSymbol a ∈ codewords
  /-- No input symbol reuses the terminating codeword. -/
  encodeSymbol_ne_terminal : ∀ a : Γ, encodeSymbol a ≠ terminal
  /-- Injective assignment of FSM states to length-`l` subword positions `Fin (p - l + 1)`. -/
  encodeState : S ↪ Fin (p - l + 1)

namespace DNAFSMEncoding

variable [DecidableEq α] {P : PairedAlphabet α} {p l : ℕ} {hlp : l ≤ p}
variable {M : Cslib.Automata.DA.FinAcc S Γ} (enc : DNAFSMEncoding P hlp M)

/-- Input alphabet bound `|Γ| ≤ |L| - 1` (`main.tex:500`, equation (1)). -/
theorem card_symbols_le [Fintype Γ] : Fintype.card Γ ≤ enc.codewords.card - 1 := by
  have himg : (Finset.univ.image enc.encodeSymbol) ⊆ enc.codewords.erase enc.terminal := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, -, rfl⟩
    exact Finset.mem_erase.mpr ⟨enc.encodeSymbol_ne_terminal a, enc.encodeSymbol_mem a⟩
  calc
    Fintype.card Γ = (Finset.univ.image enc.encodeSymbol).card := by
      rw [Finset.card_image_of_injective _ enc.encodeSymbol.injective, Finset.card_univ]
    _ ≤ (enc.codewords.erase enc.terminal).card := Finset.card_le_card himg
    _ = enc.codewords.card - 1 := Finset.card_erase_of_mem enc.terminal_mem

/-- State count bound `|S| ≤ p - l + 1` (`main.tex:501`, equation (2)). -/
theorem card_states_le [Fintype S] (enc : DNAFSMEncoding P hlp M) :
    Fintype.card S ≤ p - l + 1 := by
  simpa using Fintype.card_le_of_injective enc.encodeState enc.encodeState.injective

/-- Transition count bound `|S × Γ| ≤ (|L| - 1) * (p - l + 1)` (`main.tex:503`, repairing
the sign typo `(l - p + 1)` to `(p - l + 1)`). -/
theorem card_transitions_le [Fintype S] [Fintype Γ] (enc : DNAFSMEncoding P hlp M) :
    Fintype.card (S × Γ) ≤ (enc.codewords.card - 1) * (p - l + 1) := by
  rw [Fintype.card_prod, mul_comm]
  exact Nat.mul_le_mul enc.card_symbols_le enc.card_states_le

/-- Combined theoretical bound on input symbols from `sharpUpperBound`:
`|Γ| ≤ sharpUpperBound |Σ| p l - 1`. -/
theorem card_symbols_le_sharpUpperBound [Fintype α] [Fintype Γ]
    (enc : DNAFSMEncoding P hlp M) :
    Fintype.card Γ ≤ sharpUpperBound (Fintype.card α) p l - 1 :=
  le_trans enc.card_symbols_le (Nat.sub_le_sub_right
    (distinguished_card_le_sharp P hlp enc.distinguished) 1)

/-- The length-`p` codeword associated to either an input symbol (`some a`) or the terminating
symbol (`none`). -/
def symbolWord (x : Option Γ) : Fin p → α :=
  x.elim enc.terminal enc.encodeSymbol

theorem symbolWord_mem (x : Option Γ) : enc.symbolWord x ∈ enc.codewords := by
  cases x with
  | none => exact enc.terminal_mem
  | some a => exact enc.encodeSymbol_mem a

theorem symbolWord_injective : Function.Injective enc.symbolWord := by
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd hxy.symm (enc.encodeSymbol_ne_terminal _)
  · exact absurd hxy (enc.encodeSymbol_ne_terminal _)
  · exact congrArg some (enc.encodeSymbol.injective hxy)

/-- The length-`l` sticky end encoding a `(state, symbol/terminal)` pair (`main.tex:466, 471`). -/
def stickyEnd (s : S) (x : Option Γ) : Fin l → α :=
  subwordAt hlp (enc.symbolWord x) (enc.encodeState s)

/-- All `(state, symbol)` and `(state, terminal)` sticky ends are pairwise distinct
(`main.tex:466, 476`). -/
theorem stickyEnd_injective :
    Function.Injective (fun sx : S × Option Γ ↦ enc.stickyEnd sx.1 sx.2) := by
  rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ heq
  dsimp only at heq
  have hx : x₁ = x₂ := by
    by_contra hne
    have hwne : enc.symbolWord x₁ ≠ enc.symbolWord x₂ :=
      fun h ↦ hne (enc.symbolWord_injective h)
    have hdisj := (enc.distinguished.2 _ (enc.symbolWord_mem x₁) _ (enc.symbolWord_mem x₂)
      hwne).mono Finset.subset_union_left Finset.subset_union_left
    have hmem₁ : enc.stickyEnd s₁ x₁ ∈ subwords hlp (enc.symbolWord x₁) :=
      subwordAt_mem_subwords hlp _ _
    have hmem₂ : enc.stickyEnd s₂ x₂ ∈ subwords hlp (enc.symbolWord x₂) :=
      subwordAt_mem_subwords hlp _ _
    rw [heq] at hmem₁
    exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂
  subst hx
  have hinj := ((isValidWord_iff P hlp _).mp (enc.distinguished.1 _ (enc.symbolWord_mem x₁))).1
  have hs : s₁ = s₂ := enc.encodeState.injective (hinj heq)
  subst hs
  rfl

/-- No `(state, symbol/terminal)` sticky end is a Watson-Crick palindrome (`main.tex:474`). -/
theorem stickyEnd_not_palindrome (s : S) (x : Option Γ) :
    ¬ IsPalindrome P (enc.stickyEnd s x) :=
  (enc.distinguished.1 _ (enc.symbolWord_mem x)).2 _ (subwordAt_mem_subwords hlp _ _)

/-- No `(state, symbol/terminal)` sticky end is the complement of any sticky end
(`main.tex:478`). -/
theorem stickyEnd_ne_comp (s₁ s₂ : S) (x₁ x₂ : Option Γ) :
    enc.stickyEnd s₁ x₁ ≠ wordComp P (enc.stickyEnd s₂ x₂) := by
  intro heq
  have hmem₁ : enc.stickyEnd s₁ x₁ ∈ subwords hlp (enc.symbolWord x₁) :=
    subwordAt_mem_subwords hlp _ _
  have hmem₂ : wordComp P (enc.stickyEnd s₂ x₂) ∈ compSubwords P hlp (enc.symbolWord x₂) :=
    Finset.mem_image_of_mem _ (subwordAt_mem_subwords hlp _ _)
  rw [← heq] at hmem₂
  have hR3 := ((isDistinguished_iff_rules P hlp enc.codewords).mp enc.distinguished).2.2.2
    _ (enc.symbolWord_mem x₁) _ (enc.symbolWord_mem x₂)
  exact Finset.disjoint_left.mp hR3 hmem₁ hmem₂

/-! ### Step-by-Step Restriction-Ligation DNA Tape Simulation (`main.tex:466-468, 600-602`) -/

/-- Encodes an input string `xs : List Γ` as a DNA base-strand tape of length-`p` codewords
followed by the reserved terminating codeword `enc.terminal` (`main.tex:468`). -/
def encodeTape (xs : List Γ) : List (Fin p → α) :=
  xs.map enc.encodeSymbol ++ [enc.terminal]

/-- Decodes a single restriction-ligation step on a DNA tape configuration `(k, tape)` using
the uniquely exposed sticky end `subwordAt hlp w k`: when `subwordAt hlp w k` equals
`enc.stickyEnd s (some a)`, the transition molecule consumes `w` and aligns the next enzyme
cut to state offset `enc.encodeState (M.tr s a)` (`main.tex:468, 601`). -/
noncomputable def simulateStep (cfg : Fin (p - l + 1) × List (Fin p → α)) :
    Fin (p - l + 1) × List (Fin p → α) :=
  match cfg.2 with
  | [] => cfg
  | w :: rest =>
    @dite _ (∃ sx : S × Γ, subwordAt hlp w cfg.1 = enc.stickyEnd sx.1 (some sx.2))
      (Classical.propDecidable _)
      (fun h ↦
        let sx := Classical.choose h
        (enc.encodeState (M.tr sx.1 sx.2), rest))
      (fun _ ↦ cfg)

/-- Iterates `simulateStep` for `n` restriction-ligation cycles. -/
noncomputable def simulate (n : ℕ) (cfg : Fin (p - l + 1) × List (Fin p → α)) :
    Fin (p - l + 1) × List (Fin p → α) :=
  enc.simulateStep^[n] cfg

/-- Single-step correctness: on `(encodeState s, encodeSymbol a :: rest)`, the exposed sticky
end uniquely identifies `(s, a)`, so `simulateStep` transitions to
`(encodeState (M.tr s a), rest)`. -/
theorem simulateStep_cons (s : S) (a : Γ) (rest : List (Fin p → α)) :
    enc.simulateStep (enc.encodeState s, enc.encodeSymbol a :: rest) =
      (enc.encodeState (M.tr s a), rest) := by
  unfold simulateStep
  have hex : ∃ sx : S × Γ,
      subwordAt hlp (enc.encodeSymbol a) (enc.encodeState s) = enc.stickyEnd sx.1 (some sx.2) :=
    ⟨(s, a), rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hpair : (s, some a) = ((Classical.choose hex).1, some (Classical.choose hex).2) :=
    enc.stickyEnd_injective hspec
  have hs : (Classical.choose hex).1 = s := (congrArg Prod.fst hpair).symm
  have ha : (Classical.choose hex).2 = a :=
    Option.some.inj (congrArg Prod.snd hpair).symm
  rw [hs, ha]

/-- Multi-step correctness of DNA automaton simulation (`main.tex:468, 601`): starting from
`(encodeState s, encodeTape xs)` and running `xs.length` restriction-ligation steps reaches
`(encodeState (M.mtr s xs), [terminal])`. -/
theorem simulate_encodeTape (s : S) (xs : List Γ) :
    enc.simulate xs.length (enc.encodeState s, enc.encodeTape xs) =
      (enc.encodeState (M.mtr s xs), [enc.terminal]) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have hstep : M.mtr s (a :: xs) = M.mtr (M.tr s a) xs := by
      change M.mtr s ([a] ++ xs) = _
      rw [Cslib.FLTS.mtr_append_eq]
      have h1 : M.mtr s [a] = M.tr s a := by
        simpa using Cslib.FLTS.mtr_concat_eq (flts := M.toFLTS) (s := s) (μs := []) (μ := a)
      rw [h1]
    simp only [simulate, List.length_cons, Function.iterate_succ_apply, encodeTape, List.map_cons,
      List.cons_append]
    rw [enc.simulateStep_cons s a (xs.map enc.encodeSymbol ++ [enc.terminal])]
    rw [hstep]
    exact ih (M.tr s a)

/-- Terminal detection soundness (`main.tex:468`): after simulating `xs.length` steps on
`encodeTape xs`, the exposed terminal sticky end lies in the accepting detection set
`{ enc.stickyEnd s none | s ∈ M.accept }` if and only if `M` accepts `xs`. -/
theorem accepts_iff_terminal_stickyEnd (xs : List Γ) :
    Cslib.Automata.Acceptor.Accepts M xs ↔
      ∃ s ∈ M.accept,
        subwordAt hlp enc.terminal
            (enc.simulate xs.length (enc.encodeState M.start, enc.encodeTape xs)).1 =
          enc.stickyEnd s none := by
  rw [enc.simulate_encodeTape M.start xs]
  change M.mtr M.start xs ∈ M.accept ↔
    ∃ s ∈ M.accept, enc.stickyEnd (M.mtr M.start xs) none = enc.stickyEnd s none
  constructor
  · intro hacc
    exact ⟨M.mtr M.start xs, hacc, rfl⟩
  · rintro ⟨s, hs, heq⟩
    have hpair : (M.mtr M.start xs, (none : Option Γ)) = (s, none) :=
      enc.stickyEnd_injective heq
    have hseq : M.mtr M.start xs = s := congrArg Prod.fst hpair
    rw [hseq]
    exact hs

end DNAFSMEncoding

/-- Formalization Note 2 (`main.tex:503`): counterexample to the literal sign typo
`(|L_{p,l}| - 1) * (l - p + 1)` at `p = 6, l = 4, |L_{6,4}| = sharpUpperBound 4 6 4 = 40`,
where the literal formula evaluates to `-39 < 0 < 117 = 3 * 39`, whereas the repaired bound
`(|L_{p,l}| - 1) * (p - l + 1)` equals `117`. -/
theorem transition_bound_literal_typo_counterexample :
    ((sharpUpperBound 4 6 4 : ℤ) - 1) * ((4 : ℤ) - 6 + 1) = -39 ∧
      ((sharpUpperBound 4 6 4 : ℤ) - 1) * ((4 : ℤ) - 6 + 1) <
        (Fintype.card (Fin 3 × Fin 39) : ℤ) ∧
      (Fintype.card (Fin 3 × Fin 39) : ℤ) ≤
        ((sharpUpperBound 4 6 4 : ℤ) - 1) * ((6 : ℤ) - 4 + 1) := by
  rw [sharpUpperBound_dna_6_4]
  decide

end DNAFSM

end Papers.arxiv_2206_01926
