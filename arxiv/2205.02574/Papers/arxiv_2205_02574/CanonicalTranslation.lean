module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová, "A Fibonacci
   analogue of the two's complement numeration system", arXiv:2205.02574 (v5),
   https://arxiv.org/abs/2205.02574, DOI: https://doi.org/10.1051/ita/2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02574.FibonacciComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Tree Translation, Word Equivalence, and Defect Map $\Delta$

This module formalizes the canonical translation of ternary words $u \in \Delta^*$ into binary
prefix-state pairs $(w_u, s_u) \in \Sigma^{|u|} \times \mathcal{S}$, the word equivalence relation
$\equiv$ on $\Delta^*$, and the defect map $\Delta : \Delta^* \to \mathbb{Z}$ from Section 6 of
Labbé and Lepšová's paper (`arXiv:2205.02574v5`).

## Main declarations

* `Papers.arxiv_2205_02574.lem_append0_change_at_most_1_one`,
  `Papers.arxiv_2205_02574.lem_append0_change_at_most_1_two`,
  `Papers.arxiv_2205_02574.lem_append0_change_at_most_1_three`,
  `Papers.arxiv_2205_02574.lem_append0_change_at_most_1`: round-off bounds on
  $\mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w 0)$ for ternary words of equal
  unsigned Fibonacci valuation.
* `Papers.arxiv_2205_02574.stateWordOfMod5`, `Papers.arxiv_2205_02574.decodeDigitAndState`,
  `Papers.arxiv_2205_02574.lem_tree_structure`: decoding bijection
  $\{0, \dots, 9\} \leftrightarrow \Sigma \times \mathcal{S}$ and single-step tree extension.
* `Papers.arxiv_2205_02574.canonicalW`, `Papers.arxiv_2205_02574.canonicalS`,
  `Papers.arxiv_2205_02574.canonicalLambda`, `Papers.arxiv_2205_02574.canonicalLambdaPos`,
  `Papers.arxiv_2205_02574.prop_uniqueness_new`,
  `Papers.arxiv_2205_02574.eq_uniqueness_reformulated`: canonical translation maps and their
  uniqueness.
* `Papers.arxiv_2205_02574.berstelWordEquiv`,
  `Papers.arxiv_2205_02574.instDecidableRelBerstelWordEquiv`,
  `Papers.arxiv_2205_02574.berstelWordSetoid`,
  `Papers.arxiv_2205_02574.canonicalS_insufficient_example`: behavioral word equivalence $\equiv$
  and the Section 6 example showing $s_u = s_v$ alone is insufficient.
* `Papers.arxiv_2205_02574.deltaMap`, `Papers.arxiv_2205_02574.lem_expression_for_Delta`,
  `Papers.arxiv_2205_02574.valF_canonicalLambda_cons_canonicalS`,
  `Papers.arxiv_2205_02574.deltaMap_bounds_prelim`,
  `Papers.arxiv_2205_02574.lem_equivalence_vs_Delta`,
  `Papers.arxiv_2205_02574.eq_identity_for_Delta_ua`,
  `Papers.arxiv_2205_02574.lem_children_inherit_equivalence`: the defect map
  $\Delta : \Delta^* \to \{0, \dots, 9\}$, its characterization of $u \equiv v$, and right
  congruence.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 6, Lemma 6.2 —
    `lem_append0_change_at_most_1_one`, `lem_append0_change_at_most_1_two`,
    `lem_append0_change_at_most_1_three`, `lem_append0_change_at_most_1`
  * Section 6, Lemma 6.3 — `stateWordOfMod5`,
    `decodeDigitAndState`, `lem_tree_structure`
  * Section 6, Proposition 6.4 and Equation (8) — `canonicalW`, `canonicalS`, `canonicalLambda`,
    `canonicalLambdaPos`, `prop_uniqueness_new`, `eq_uniqueness_reformulated`
  * Section 6, Definition 6.5 and Section 6 example
    (`main.tex:2680–2701`) — `berstelWordEquiv`, `berstelWordEquiv_iff`,
    `instDecidableRelBerstelWordEquiv`, `berstelWordEquiv_refl`, `berstelWordEquiv_symm`,
    `berstelWordEquiv_trans`, `berstelWordSetoid`, `quotient_berstelWordSetoid_eq_iff`,
    `canonicalS_insufficient_example`
  * Section 6, Definition 6.6 — `deltaMap`, `deltaMap_def`, `deltaMap_nil`
  * Section 6, Lemma 6.7 — `lem_expression_for_Delta`,
    `valF_canonicalLambda_cons_canonicalS`, `deltaMap_bounds_prelim`
  * Section 6, Lemma 6.8 — `lem_equivalence_vs_Delta`
  * Section 6, Equation (9) and Lemma 6.9 — `eq_identity_for_Delta_ua`,
    `lem_children_inherit_equivalence`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Round-off bounds when appending `0` in the Fibonacci numeration system -/

/-- Auxiliary right-to-left digit accessor returning the digit of `u` at position `i` from the
least-significant end (and `0` for `i ≥ u.length`). -/
private def digitFromRight {n : ℕ} : List (Fin n) → ℕ → ℕ
  | [], _ => 0
  | a :: u, i => if i = u.length then a.val else digitFromRight u i

private theorem digitFromRight_eq_zero_of_le {n : ℕ} (u : List (Fin n)) {i : ℕ}
    (hi : u.length ≤ i) : digitFromRight u i = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.length_cons] at hi
    have hne : i ≠ u.length := by omega
    simp [digitFromRight, hne, ih (by omega)]

private theorem digitFromRight_cons_eq_add {n : ℕ} (a : Fin n) (u : List (Fin n)) (i : ℕ) :
    digitFromRight (a :: u) i = (if i = u.length then a.val else 0) + digitFromRight u i := by
  simp only [digitFromRight]
  split_ifs with h
  · subst h; rw [digitFromRight_eq_zero_of_le u le_rfl, add_zero]
  · rw [zero_add]

private theorem digitFromRight_le_two (u : List (Fin 3)) (i : ℕ) : digitFromRight u i ≤ 2 := by
  induction u with
  | nil => exact Nat.zero_le 2
  | cons a u ih => simp only [digitFromRight]; split_ifs <;> [omega; exact ih]

private theorem digitFromRight_append_right {n : ℕ} (w s : List (Fin n)) {i : ℕ}
    (hi : i < s.length) : digitFromRight (w ++ s) i = digitFromRight s i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hne : i ≠ (w ++ s).length := by rw [List.length_append]; omega
    simp only [List.cons_append, digitFromRight, hne, ↓reduceIte, ih]

private theorem sum_range_ite_eq (m k c : ℕ) (hk : k < m) :
    ∑ i ∈ Finset.range m, (if i = k then c else 0) = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have hne : m ≠ k := by omega
      simp only [hne, ↓reduceIte, add_zero, ih h]
    · subst h
      have hzero : ∑ i ∈ Finset.range k, (if i = k then c else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hi)
          simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
      simp only [↓reduceIte]

private theorem mul_sum_range (c : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    c * ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, c * f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]

private theorem sum_range_le_sum_range {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i ≤ g i) :
    ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact add_le_add (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

private theorem valF_eq_sum_digitFromRight {n : ℕ} (u : List (Fin n)) {m : ℕ}
    (hm : u.length ≤ m) : valF u = ∑ i ∈ Finset.range m, digitFromRight u i * fibSeq i := by
  induction u with
  | nil => simp [digitFromRight]
  | cons a u ih =>
    simp only [List.length_cons] at hm
    have hcongr : ∀ i ∈ Finset.range m, digitFromRight (a :: u) i * fibSeq i =
        (if i = u.length then a.val * fibSeq u.length else 0) + digitFromRight u i * fibSeq i := by
      intro i _; rw [digitFromRight_cons_eq_add, Nat.right_distrib]
      split_ifs with h <;> [subst h; rw [zero_mul]]; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
      sum_range_ite_eq m u.length _ (by omega)]
    simp [valF_cons, ih (by omega)]

private theorem valF_snoc_zero_eq_sum_digitFromRight {n : ℕ} [NeZero n] (u : List (Fin n))
    {m : ℕ} (hm : u.length ≤ m) :
    valF (u ++ [0]) = ∑ i ∈ Finset.range m, digitFromRight u i * fibSeq (i + 1) := by
  induction u with
  | nil => simp [digitFromRight]
  | cons a u ih =>
    simp only [List.length_cons] at hm
    have hcongr : ∀ i ∈ Finset.range m, digitFromRight (a :: u) i * fibSeq (i + 1) =
        (if i = u.length then a.val * fibSeq (u.length + 1) else 0) +
          digitFromRight u i * fibSeq (i + 1) := by
      intro i _; rw [digitFromRight_cons_eq_add, Nat.right_distrib]
      split_ifs with h <;> [subst h; rw [zero_mul]]; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
      sum_range_ite_eq m u.length _ (by omega)]
    simp [valF_cons, ih (by omega)]

private theorem cast_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((∑ i ∈ Finset.range n, f i : ℕ) : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, ih]

private theorem fibSeq_mul_valF_snoc_zero_sub (u w : List (Fin 3)) {k : ℕ}
    (hu : u.length ≤ 2 * k) (hw : w.length ≤ 2 * k) :
    (fibSeq (2 * k + 1) : ℤ) * ((valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ)) -
      (fibSeq (2 * k + 2) : ℤ) * ((valF u : ℤ) - (valF w : ℤ)) =
        ∑ i ∈ Finset.range (2 * k), ((digitFromRight u i : ℤ) - (digitFromRight w i : ℤ)) *
          (-1 : ℤ) ^ i * (fibSeq (2 * k - 1 - i) : ℤ) := by
  rw [valF_snoc_zero_eq_sum_digitFromRight u hu, valF_snoc_zero_eq_sum_digitFromRight w hw,
    valF_eq_sum_digitFromRight u hu, valF_eq_sum_digitFromRight w hw]
  simp only [cast_sum_range, Nat.cast_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, mul_sum_range, mul_sum_range,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdoc := fibSeq_mul_shift_sub (Finset.mem_range.mp hi)
  have hring : (fibSeq (2 * k + 1) : ℤ) * ((digitFromRight u i : ℤ) * (fibSeq (i + 1) : ℤ) -
        (digitFromRight w i : ℤ) * (fibSeq (i + 1) : ℤ)) -
      (fibSeq (2 * k + 2) : ℤ) * ((digitFromRight u i : ℤ) * (fibSeq i : ℤ) -
        (digitFromRight w i : ℤ) * (fibSeq i : ℤ)) =
      ((digitFromRight u i : ℤ) - (digitFromRight w i : ℤ)) *
        ((fibSeq (2 * k + 1) : ℤ) * (fibSeq (i + 1) : ℤ) -
          (fibSeq (2 * k + 2) : ℤ) * (fibSeq i : ℤ)) := by ring
  rw [hring, hdoc]; ring

private theorem sum_range_fibSeq_reflect (n : ℕ) :
    ∑ i ∈ Finset.range n, (fibSeq (n - 1 - i) : ℤ) = (fibSeq (n + 1) : ℤ) - 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hcongr : ∀ i ∈ Finset.range n,
        (fibSeq (n + 1 - 1 - (i + 1)) : ℤ) = (fibSeq (n - 1 - i) : ℤ) := by
      intro i _; congr 2; omega
    rw [Finset.sum_congr rfl hcongr, ih, show n + 1 - 1 - 0 = n by omega]
    have hrec : (fibSeq (n + 2) : ℤ) = (fibSeq (n + 1) : ℤ) + (fibSeq n : ℤ) := by
      exact_mod_cast fibSeq_add_two n
    linarith

private theorem neg_one_pow_eq_one_or_neg_one (i : ℕ) : (-1 : ℤ) ^ i = 1 ∨ (-1 : ℤ) ^ i = -1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rcases ih with h | h <;> [exact Or.inr (by rw [pow_succ, h]; ring);
      exact Or.inl (by rw [pow_succ, h]; ring)]

private theorem abs_digitFromRight_sub_mul_le (u w : List (Fin 3)) (i m : ℕ) :
    -2 * (fibSeq m : ℤ) ≤
        ((digitFromRight u i : ℤ) - (digitFromRight w i : ℤ)) * (-1 : ℤ) ^ i * (fibSeq m : ℤ) ∧
      ((digitFromRight u i : ℤ) - (digitFromRight w i : ℤ)) * (-1 : ℤ) ^ i * (fibSeq m : ℤ) ≤
        2 * (fibSeq m : ℤ) := by
  have hu : (digitFromRight u i : ℤ) ≤ 2 := by exact_mod_cast digitFromRight_le_two u i
  have hw : (digitFromRight w i : ℤ) ≤ 2 := by exact_mod_cast digitFromRight_le_two w i
  have hu0 : (0 : ℤ) ≤ (digitFromRight u i : ℤ) := Nat.cast_nonneg _
  have hw0 : (0 : ℤ) ≤ (digitFromRight w i : ℤ) := Nat.cast_nonneg _
  have hf : (0 : ℤ) ≤ (fibSeq m : ℤ) := Nat.cast_nonneg _
  rcases neg_one_pow_eq_one_or_neg_one i with hpow | hpow <;> rw [hpow] <;>
    constructor <;> nlinarith

private theorem sum_range_digitFromRight_sub_bounds (u w : List (Fin 3)) (n s : ℕ) :
    -2 * ((fibSeq (n + 1) : ℤ) - 2) ≤ ∑ i ∈ Finset.range n,
        ((digitFromRight u (i + s) : ℤ) - (digitFromRight w (i + s) : ℤ)) *
          (-1 : ℤ) ^ (i + s) * (fibSeq (n - 1 - i) : ℤ) ∧
      (∑ i ∈ Finset.range n, ((digitFromRight u (i + s) : ℤ) - (digitFromRight w (i + s) : ℤ)) *
        (-1 : ℤ) ^ (i + s) * (fibSeq (n - 1 - i) : ℤ)) ≤ 2 * ((fibSeq (n + 1) : ℤ) - 2) := by
  have hlow : -2 * ∑ i ∈ Finset.range n, (fibSeq (n - 1 - i) : ℤ) ≤
      ∑ i ∈ Finset.range n, ((digitFromRight u (i + s) : ℤ) - (digitFromRight w (i + s) : ℤ)) *
        (-1 : ℤ) ^ (i + s) * (fibSeq (n - 1 - i) : ℤ) := by
    rw [mul_sum_range]
    exact sum_range_le_sum_range fun i _ ↦ (abs_digitFromRight_sub_mul_le u w (i + s) (n - 1 - i)).1
  have hhigh : (∑ i ∈ Finset.range n,
        ((digitFromRight u (i + s) : ℤ) - (digitFromRight w (i + s) : ℤ)) *
          (-1 : ℤ) ^ (i + s) * (fibSeq (n - 1 - i) : ℤ)) ≤
      2 * ∑ i ∈ Finset.range n, (fibSeq (n - 1 - i) : ℤ) := by
    rw [mul_sum_range]
    exact sum_range_le_sum_range fun i _ ↦ (abs_digitFromRight_sub_mul_le u w (i + s) (n - 1 - i)).2
  rw [sum_range_fibSeq_reflect] at hlow hhigh
  exact ⟨hlow, hhigh⟩

private theorem sum_range_add_three_split (u w : List (Fin 3)) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 3), ((digitFromRight u i : ℤ) - (digitFromRight w i : ℤ)) *
        (-1 : ℤ) ^ i * (fibSeq (n + 3 - 1 - i) : ℤ)) =
      (∑ i ∈ Finset.range n, ((digitFromRight u (i + 3) : ℤ) - (digitFromRight w (i + 3) : ℤ)) *
        (-1 : ℤ) ^ (i + 3) * (fibSeq (n - 1 - i) : ℤ)) +
        ((digitFromRight u 2 : ℤ) - (digitFromRight w 2 : ℤ)) * (fibSeq n : ℤ) -
        ((digitFromRight u 1 : ℤ) - (digitFromRight w 1 : ℤ)) * (fibSeq (n + 1) : ℤ) +
        ((digitFromRight u 0 : ℤ) - (digitFromRight w 0 : ℤ)) * (fibSeq (n + 2) : ℤ) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have hcongr : ∀ i ∈ Finset.range n,
      ((digitFromRight u (i + 1 + 1 + 1) : ℤ) - (digitFromRight w (i + 1 + 1 + 1) : ℤ)) *
          (-1 : ℤ) ^ (i + 1 + 1 + 1) * (fibSeq (n + 3 - 1 - (i + 1 + 1 + 1)) : ℤ) =
        ((digitFromRight u (i + 3) : ℤ) - (digitFromRight w (i + 3) : ℤ)) *
          (-1 : ℤ) ^ (i + 3) * (fibSeq (n - 1 - i) : ℤ) := fun i _ ↦ by
    rw [show i + 1 + 1 + 1 = i + 3 by omega, show n + 3 - 1 - (i + 3) = n - 1 - i by omega]
  rw [Finset.sum_congr rfl hcongr, show n + 3 - 1 - (1 + 1) = n by omega,
    show n + 3 - 1 - (0 + 1) = n + 1 by omega, show n + 3 - 1 - 0 = n + 2 by omega]
  ring

/-- First round-off bound when appending $0$: if
$\mathrm{val}_{\mathcal{F}}(u) = \mathrm{val}_{\mathcal{F}}(w)$, then
$\mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w 0) \in \{-1, 0, 1\}$. -/
theorem lem_append0_change_at_most_1_one {u w : List (Fin 3)} (h : valF u = valF w) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  set k := max u.length w.length + 1
  have hid := fibSeq_mul_valF_snoc_zero_sub u w (k := k) (by omega) (by omega)
  rw [h, sub_self, mul_zero, sub_zero] at hid
  have hb := sum_range_digitFromRight_sub_bounds u w (2 * k) 0
  simp only [add_zero] at hb; rw [← hid] at hb
  have hfpos : (0 : ℤ) < (fibSeq (2 * k + 1) : ℤ) := by exact_mod_cast fibSeq_pos (2 * k + 1)
  set d : ℤ := (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ)
  have hd_ge : -1 ≤ d := by nlinarith
  have hd_le : d ≤ 1 := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private theorem lem_append0_change_at_most_1_two_aux {u w : List (Fin 3)}
    (h : valF u = valF (w ++ [0, 0, 0])) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [0, 0, 0, 0]) : ℤ) ∈ ({0, 1} : Set ℤ) := by
  have h1 := lem_append0_change_at_most_1_one h; rw [List.append_assoc] at h1
  set k := max u.length (w ++ [0, 0, 0]).length + 2
  have hid := fibSeq_mul_valF_snoc_zero_sub u (w ++ [0, 0, 0]) (k := k) (by omega) (by omega)
  rw [h, sub_self, mul_zero, sub_zero, List.append_assoc] at hid
  set n := 2 * k - 3
  rw [show 2 * k = n + 3 by omega, sum_range_add_three_split,
    digitFromRight_append_right w [0, 0, 0] (by decide : 0 < 3),
    digitFromRight_append_right w [0, 0, 0] (by decide : 1 < 3),
    digitFromRight_append_right w [0, 0, 0] (by decide : 2 < 3)] at hid
  change _ = _ + ((digitFromRight u 2 : ℤ) - 0) * _ - ((digitFromRight u 1 : ℤ) - 0) * _ +
    ((digitFromRight u 0 : ℤ) - 0) * _ at hid
  simp only [sub_zero] at hid
  have htail := (sum_range_digitFromRight_sub_bounds u (w ++ [0, 0, 0]) n 3).1
  have hp0 : 0 ≤ (digitFromRight u 0 : ℤ) * (fibSeq (n + 2) : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : (digitFromRight u 1 : ℤ) * (fibSeq (n + 1) : ℤ) ≤ 2 * (fibSeq (n + 1) : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast digitFromRight_le_two u 1) (Nat.cast_nonneg _)
  have hp2 : 0 ≤ (digitFromRight u 2 : ℤ) * (fibSeq n : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrec1 : (fibSeq (n + 3 + 1) : ℤ) = (fibSeq (n + 3) : ℤ) + (fibSeq (n + 2) : ℤ) := by
    exact_mod_cast fibSeq_add_two (n + 2)
  have hrec2 : (fibSeq (n + 3) : ℤ) = (fibSeq (n + 2) : ℤ) + (fibSeq (n + 1) : ℤ) := by
    exact_mod_cast fibSeq_add_two (n + 1)
  have hrec3 : (fibSeq (n + 2) : ℤ) = (fibSeq (n + 1) : ℤ) + (fibSeq n : ℤ) := by
    exact_mod_cast fibSeq_add_two n
  have hrec4 : (fibSeq (n + 1) : ℤ) = (fibSeq n : ℤ) + (fibSeq (n - 1) : ℤ) := by
    have h4 := congrArg (Nat.cast (R := ℤ)) (fibSeq_add_two (n - 1))
    rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h4
  have hmono : (fibSeq (n - 1) : ℤ) ≤ (fibSeq n : ℤ) := by
    exact_mod_cast fibSeq_mono (Nat.sub_le n 1)
  have hfpos : (0 : ℤ) < (fibSeq (n + 3 + 1) : ℤ) := by exact_mod_cast fibSeq_pos (n + 3 + 1)
  set d : ℤ := (valF (u ++ [0]) : ℤ) - (valF (w ++ ([0, 0, 0] ++ [0])) : ℤ)
  have hd_pos : -(fibSeq (n + 3 + 1) : ℤ) < (fibSeq (n + 3 + 1) : ℤ) * d := by linarith
  have hd_gt : -1 < d := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  exact h1.resolve_left (by omega)

/-- Second round-off bound when appending $0$: if $\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(w)$ and $w \in \Delta^* 000$, then
$\mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w 0) \in \{0, 1\}$. -/
theorem lem_append0_change_at_most_1_two {u w : List (Fin 3)} (h : valF u = valF w)
    (hw : [(0 : Fin 3), 0, 0] <:+ w) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({0, 1} : Set ℤ) := by
  obtain ⟨w', rfl⟩ := hw
  rw [List.append_assoc]
  exact lem_append0_change_at_most_1_two_aux h

private theorem lem_append0_change_at_most_1_three_aux {u w : List (Fin 3)}
    (h : valF u = valF (w ++ [1, 0, 1])) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [1, 0, 1, 0]) : ℤ) ∈ ({-1, 0} : Set ℤ) := by
  have h1 := lem_append0_change_at_most_1_one h; rw [List.append_assoc] at h1
  set k := max u.length (w ++ [1, 0, 1]).length + 2
  have hid := fibSeq_mul_valF_snoc_zero_sub u (w ++ [1, 0, 1]) (k := k) (by omega) (by omega)
  rw [h, sub_self, mul_zero, sub_zero, List.append_assoc] at hid
  set n := 2 * k - 3
  rw [show 2 * k = n + 3 by omega, sum_range_add_three_split,
    digitFromRight_append_right w [1, 0, 1] (by decide : 0 < 3),
    digitFromRight_append_right w [1, 0, 1] (by decide : 1 < 3),
    digitFromRight_append_right w [1, 0, 1] (by decide : 2 < 3)] at hid
  change _ = _ + ((digitFromRight u 2 : ℤ) - 1) * _ - ((digitFromRight u 1 : ℤ) - 0) * _ +
    ((digitFromRight u 0 : ℤ) - 1) * _ at hid
  simp only [sub_zero] at hid
  have htail := (sum_range_digitFromRight_sub_bounds u (w ++ [1, 0, 1]) n 3).2
  have hp0 : ((digitFromRight u 0 : ℤ) - 1) * (fibSeq (n + 2) : ℤ) ≤ (fibSeq (n + 2) : ℤ) := by
    have hu0 : (digitFromRight u 0 : ℤ) ≤ 2 := by exact_mod_cast digitFromRight_le_two u 0
    have hf : (0 : ℤ) ≤ (fibSeq (n + 2) : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hp1 : 0 ≤ (digitFromRight u 1 : ℤ) * (fibSeq (n + 1) : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp2 : ((digitFromRight u 2 : ℤ) - 1) * (fibSeq n : ℤ) ≤ (fibSeq n : ℤ) := by
    have hu2 : (digitFromRight u 2 : ℤ) ≤ 2 := by exact_mod_cast digitFromRight_le_two u 2
    have hf : (0 : ℤ) ≤ (fibSeq n : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hrec1 : (fibSeq (n + 3 + 1) : ℤ) = (fibSeq (n + 3) : ℤ) + (fibSeq (n + 2) : ℤ) := by
    exact_mod_cast fibSeq_add_two (n + 2)
  have hrec2 : (fibSeq (n + 3) : ℤ) = (fibSeq (n + 2) : ℤ) + (fibSeq (n + 1) : ℤ) := by
    exact_mod_cast fibSeq_add_two (n + 1)
  have hrec3 : (fibSeq (n + 2) : ℤ) = (fibSeq (n + 1) : ℤ) + (fibSeq n : ℤ) := by
    exact_mod_cast fibSeq_add_two n
  have hfpos : (0 : ℤ) < (fibSeq (n + 3 + 1) : ℤ) := by exact_mod_cast fibSeq_pos (n + 3 + 1)
  set d : ℤ := (valF (u ++ [0]) : ℤ) - (valF (w ++ ([1, 0, 1] ++ [0])) : ℤ)
  have hd_lt_mul : (fibSeq (n + 3 + 1) : ℤ) * d < (fibSeq (n + 3 + 1) : ℤ) := by linarith
  have hd_lt : d < 1 := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  rcases h1 with h1 | h1 | h1 <;> [exact Or.inl h1; exact Or.inr h1; omega]

/-- Third round-off bound when appending $0$: if $\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(w)$ and $w \in \Delta^* 101$, then
$\mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w 0) \in \{-1, 0\}$. -/
theorem lem_append0_change_at_most_1_three {u w : List (Fin 3)} (h : valF u = valF w)
    (hw : [(1 : Fin 3), 0, 1] <:+ w) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({-1, 0} : Set ℤ) := by
  obtain ⟨w', rfl⟩ := hw
  rw [List.append_assoc]
  exact lem_append0_change_at_most_1_three_aux h

/-- Combined round-off bounds when appending $0$ to ternary words of equal unsigned Fibonacci
valuation: $\mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w 0) \in \{-1, 0, 1\}$,
tightening to $\{0, 1\}$ when $w$ ends in $000$ and $\{-1, 0\}$ when $w$ ends in $101$. -/
theorem lem_append0_change_at_most_1 {u w : List (Fin 3)} (h : valF u = valF w) :
    (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({-1, 0, 1} : Set ℤ) ∧
      ([(0 : Fin 3), 0, 0] <:+ w →
        (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({0, 1} : Set ℤ)) ∧
      ([(1 : Fin 3), 0, 1] <:+ w →
        (valF (u ++ [0]) : ℤ) - (valF (w ++ [0]) : ℤ) ∈ ({-1, 0} : Set ℤ)) :=
  ⟨lem_append0_change_at_most_1_one h,
    lem_append0_change_at_most_1_two h,
    lem_append0_change_at_most_1_three h⟩

/-! ### 2. Tree structure and canonical translation (`canonicalW`, `canonicalS`,
`canonicalLambda`) -/

/-- Explicit bijection from $\{0, 1, 2, 3, 4\}$ onto the five state words in
$\mathcal{S} = \{000, 001, 010, 100, 101\}$. -/
@[expose] def stateWordOfMod5 : ℕ → List (Fin 2)
  | 0 => [0, 0, 0]
  | 1 => [0, 0, 1]
  | 2 => [0, 1, 0]
  | 3 => [1, 0, 0]
  | _ => [1, 0, 1]

/-- For every `r : ℕ`, `stateWordOfMod5 r` belongs to `berstelStateWords`. -/
theorem stateWordOfMod5_mem (r : ℕ) : stateWordOfMod5 r ∈ berstelStateWords := by
  rcases r with _ | _ | _ | _ | r <;>
    first | decide | (change [1, 0, 1] ∈ berstelStateWords; decide)

/-- For every `r < 5`, `valF (stateWordOfMod5 r) = r`. -/
theorem valF_stateWordOfMod5 {r : ℕ} (hr : r < 5) : valF (stateWordOfMod5 r) = r := by
  rcases r with _ | _ | _ | _ | _ | r <;> [rfl; rfl; rfl; rfl; rfl; omega]

/-- Every state word `t ∈ berstelStateWords` has `valF t < 5` and is recovered by
`stateWordOfMod5 (valF t)`. -/
theorem stateWordOfMod5_valF {t : List (Fin 2)} (ht : t ∈ berstelStateWords) :
    valF t < 5 ∧ stateWordOfMod5 (valF t) = t := by
  rw [berstelStateWords_eq] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit inverse of $(b, t) \mapsto \mathrm{val}_{\mathcal{F}}(b t)$ on
$\{0, \dots, 9\} \to \Sigma \times \mathcal{S}$. -/
@[expose] def decodeDigitAndState (m : ℕ) : Fin 2 × List (Fin 2) :=
  (if m < 5 then 0 else 1, stateWordOfMod5 (m % 5))

/-- The state component of `decodeDigitAndState m` always lies in `berstelStateWords`. -/
theorem decodeDigitAndState_snd_mem (m : ℕ) : (decodeDigitAndState m).2 ∈ berstelStateWords :=
  stateWordOfMod5_mem (m % 5)

/-- For every $m < 10$, `decodeDigitAndState m` decodes to $(b, t) \in \Sigma \times \mathcal{S}$
with $\mathrm{val}_{\mathcal{F}}(b t) = m$. -/
theorem valF_decodeDigitAndState {m : ℕ} (hm : m < 10) :
    valF ((decodeDigitAndState m).1 :: (decodeDigitAndState m).2) = m := by
  have hmod : m % 5 < 5 := Nat.mod_lt m (by decide)
  have hlen : (stateWordOfMod5 (m % 5)).length = 3 :=
    (mem_berstelStateWords_iff.mp (stateWordOfMod5_mem (m % 5))).1
  simp only [decodeDigitAndState, valF_cons, hlen, fibSeq_three, valF_stateWordOfMod5 hmod]
  split_ifs with hlt <;> [simp only [Fin.val_zero, zero_mul, zero_add];
    simp only [Fin.val_one, one_mul]] <;> omega

/-- Injectivity of $(b, t) \mapsto \mathrm{val}_{\mathcal{F}}(b t)$ on $\Sigma \times \mathcal{S}$:
every pair $(b, t)$ with $t \in \mathcal{S}$ is recovered by `decodeDigitAndState`. -/
theorem decodeDigitAndState_valF (b : Fin 2) {t : List (Fin 2)} (ht : t ∈ berstelStateWords) :
    decodeDigitAndState (valF (b :: t)) = (b, t) := by
  rw [berstelStateWords_eq] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> rfl

/-- Key range bound for the tree step: if $\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(w s)$ with $s \in \mathcal{S}$, then for every $a \in \Delta$,
$\mathrm{val}_{\mathcal{F}}(w 0000) \le \mathrm{val}_{\mathcal{F}}(u a)$ and
$\mathrm{val}_{\mathcal{F}}(u a) - \mathrm{val}_{\mathcal{F}}(w 0000) < 10$. -/
private theorem valF_snoc_sub_valF_zeros_lt_ten {u : List (Fin 3)} {w s : List (Fin 2)}
    (hs : s ∈ berstelStateWords) (hval : valF u = valF (w ++ s)) (a : Fin 3) :
    valF (w ++ [0, 0, 0, 0]) ≤ valF (u ++ [a]) ∧
      valF (u ++ [a]) - valF (w ++ [0, 0, 0, 0]) < 10 := by
  have hua : valF (u ++ [a]) = valF (u ++ [0]) + a.val := valF_snoc u a
  have hws0 : valF ((w ++ s) ++ [0]) = valF (w ++ [0, 0, 0, 0]) + valF (s ++ [0]) := by
    have h1 := valF_append_zeros_add w (s ++ [0])
    have hslen : (s ++ [(0 : Fin 2)]).length = 4 := by
      rw [List.length_append, (mem_berstelStateWords_iff.mp hs).1, List.length_singleton]
    rwa [hslen, ← List.append_assoc] at h1
  set w3 : List (Fin 3) := w.map Fin.castSucc
  have hval3 : valF u = valF (w3 ++ s.map Fin.castSucc) := by
    rw [hval, ← valF_map_castSucc (w ++ s), List.map_append]
  have hws0_3 : valF ((w ++ s) ++ [0]) = valF ((w3 ++ s.map Fin.castSucc) ++ [0]) := by
    rw [← valF_map_castSucc ((w ++ s) ++ [0]), List.map_append, List.map_append]; rfl
  have hsum_range :
      0 ≤ (valF (s ++ [0]) : ℤ) +
          ((valF (u ++ [0]) : ℤ) - (valF ((w3 ++ s.map Fin.castSucc) ++ [0]) : ℤ)) ∧
        (valF (s ++ [0]) : ℤ) +
          ((valF (u ++ [0]) : ℤ) - (valF ((w3 ++ s.map Fin.castSucc) ++ [0]) : ℤ)) ≤ 7 := by
    rw [berstelStateWords_eq] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · have h2 := lem_append0_change_at_most_1_two_aux (u := u) (w := w3) hval3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      have hassoc : (w3 ++ List.map Fin.castSucc [0, 0, 0]) ++ [0] = w3 ++ [0, 0, 0, 0] := by
        simp [List.append_assoc]
      rw [show valF ([(0 : Fin 2), 0, 0] ++ [0]) = 0 from rfl, hassoc]; omega
    · have h1 := lem_append0_change_at_most_1_one hval3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rw [show valF ([(0 : Fin 2), 0, 1] ++ [0]) = 2 from rfl]; omega
    · have h1 := lem_append0_change_at_most_1_one hval3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rw [show valF ([(0 : Fin 2), 1, 0] ++ [0]) = 3 from rfl]; omega
    · have h1 := lem_append0_change_at_most_1_one hval3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rw [show valF ([(1 : Fin 2), 0, 0] ++ [0]) = 5 from rfl]; omega
    · have h3 := lem_append0_change_at_most_1_three_aux (u := u) (w := w3) hval3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      have hassoc : (w3 ++ List.map Fin.castSucc [1, 0, 1]) ++ [0] = w3 ++ [1, 0, 1, 0] := by
        simp [List.append_assoc]
      rw [show valF ([(1 : Fin 2), 0, 1] ++ [0]) = 7 from rfl, hassoc]; omega
  have ha : a.val ≤ 2 := by omega
  omega

/-- Single-step tree translation: if $u \in \Delta^*$, $w \in \Sigma^*$, and $s \in \mathcal{S}$
satisfy $\mathrm{val}_{\mathcal{F}}(u) = \mathrm{val}_{\mathcal{F}}(w s)$, then for every
$a \in \Delta$ there exists a unique pair $(b, t) \in \Sigma \times \mathcal{S}$ such that
$\mathrm{val}_{\mathcal{F}}(u a) = \mathrm{val}_{\mathcal{F}}(w b t)$. -/
theorem lem_tree_structure {u : List (Fin 3)} {w : List (Fin 2)} {s : List (Fin 2)}
    (hs : s ∈ berstelStateWords) (hval : valF u = valF (w ++ s)) (a : Fin 3) :
    ∃! bt : Fin 2 × List (Fin 2),
      bt.2 ∈ berstelStateWords ∧ valF (u ++ [a]) = valF (w ++ [bt.1] ++ bt.2) := by
  obtain ⟨hle, hlt⟩ := valF_snoc_sub_valF_zeros_lt_ten hs hval a
  set m := valF (u ++ [a]) - valF (w ++ [0, 0, 0, 0])
  refine ⟨decodeDigitAndState m, ⟨decodeDigitAndState_snd_mem m, ?_⟩, ?_⟩
  · have hsplit := valF_append_zeros_add w ((decodeDigitAndState m).1 :: (decodeDigitAndState m).2)
    have hlen4 : ((decodeDigitAndState m).1 :: (decodeDigitAndState m).2).length = 4 := by
      simp [(mem_berstelStateWords_iff.mp (decodeDigitAndState_snd_mem m)).1]
    rw [hlen4] at hsplit
    change valF (w ++ ((decodeDigitAndState m).1 :: (decodeDigitAndState m).2)) =
      valF (w ++ [0, 0, 0, 0]) + valF ((decodeDigitAndState m).1 :: (decodeDigitAndState m).2)
      at hsplit
    rw [List.append_assoc, List.singleton_append, hsplit, valF_decodeDigitAndState hlt]; omega
  · rintro ⟨b, t⟩ ⟨ht, hbt_val⟩
    have hsplit := valF_append_zeros_add w (b :: t)
    have hlen4 : (b :: t).length = 4 := by simp [(mem_berstelStateWords_iff.mp ht).1]
    rw [hlen4] at hsplit
    change valF (w ++ (b :: t)) = valF (w ++ [0, 0, 0, 0]) + valF (b :: t) at hsplit
    rw [List.append_assoc, List.singleton_append, hsplit] at hbt_val
    have hm_eq : m = valF (b :: t) := by omega
    rw [hm_eq, decodeDigitAndState_valF b ht]

/-- Recursive helper constructing `(canonicalW u, canonicalS u)` on `u.reverse`. -/
@[expose] def canonicalWSRev : List (Fin 3) → List (Fin 2) × List (Fin 2)
  | [] => ([], [0, 0, 0])
  | a :: revU =>
    let ws := canonicalWSRev revU
    let bt := decodeDigitAndState (valF (revU.reverse ++ [a]) - valF (ws.1 ++ [0, 0, 0, 0]))
    (ws.1 ++ [bt.1], bt.2)

/-- The canonical length-preserving prefix translation map $w : \Delta^* \to \Sigma^*$. -/
@[expose] def canonicalW (u : List (Fin 3)) : List (Fin 2) := (canonicalWSRev u.reverse).1

/-- The canonical state-word map $s : \Delta^* \to \mathcal{S}$ satisfying
$\mathrm{val}_{\mathcal{F}}(u) = \mathrm{val}_{\mathcal{F}}(w_u s_u)$. -/
@[expose] def canonicalS (u : List (Fin 3)) : List (Fin 2) := (canonicalWSRev u.reverse).2

/-- The canonical transition output digit $\lambda_{ua} \in \Sigma$ satisfying
$w_{ua} = w_u \lambda_{ua}$. -/
@[expose] def canonicalLambda (u : List (Fin 3)) (a : Fin 3) : Fin 2 :=
  (decodeDigitAndState (valF (u ++ [a]) - valF (canonicalW u ++ [0, 0, 0, 0]))).1

/-- The canonical letter map $\lambda : \Delta^+ \to \Sigma$ on nonempty ternary words
$v = u a \in \Delta^+$, satisfying $w_{ua} = w_u \lambda_{ua}$. -/
@[expose] def canonicalLambdaPos (v : {v : List (Fin 3) // v ≠ []}) : Fin 2 :=
  canonicalLambda v.1.dropLast (v.1.getLast v.2)

/-- Base value $w_\varepsilon = \varepsilon$. -/
@[simp, grind =] theorem canonicalW_nil : canonicalW [] = [] := rfl

/-- Base value $s_\varepsilon = 000$. -/
@[simp, grind =] theorem canonicalS_nil : canonicalS [] = [0, 0, 0] := rfl

/-- Step recurrence $w_{ua} = w_u \lambda_{ua}$. -/
@[simp, grind =] theorem canonicalW_snoc (u : List (Fin 3)) (a : Fin 3) :
    canonicalW (u ++ [a]) = canonicalW u ++ [canonicalLambda u a] := by
  simp [canonicalW, canonicalLambda, canonicalWSRev, List.reverse_reverse]

/-- Evaluation of `canonicalLambdaPos` on `u ++ [a]`. -/
@[simp] theorem canonicalLambdaPos_snoc (u : List (Fin 3)) (a : Fin 3)
    (hne : u ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a [])) :
    canonicalLambdaPos ⟨u ++ [a], hne⟩ = canonicalLambda u a := by
  simp [canonicalLambdaPos]

/-- Step recurrence for $s_{ua}$. -/
theorem canonicalS_snoc (u : List (Fin 3)) (a : Fin 3) :
    canonicalS (u ++ [a]) =
      (decodeDigitAndState (valF (u ++ [a]) - valF (canonicalW u ++ [0, 0, 0, 0]))).2 := by
  simp [canonicalS, canonicalW, canonicalWSRev, List.reverse_reverse]

/-- For every $u \in \Delta^*$, $|w_u| = |u|$. -/
@[simp] theorem length_canonicalW (u : List (Fin 3)) : (canonicalW u).length = u.length := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih => simp [canonicalW_snoc, ih]

/-- For every $u \in \Delta^*$, $s_u \in \mathcal{S}$. -/
theorem canonicalS_mem_berstelStateWords (u : List (Fin 3)) :
    canonicalS u ∈ berstelStateWords := by
  induction u using List.reverseRecOn with
  | nil => decide
  | append_singleton u a _ => rw [canonicalS_snoc]; exact decodeDigitAndState_snd_mem _

/-- Every canonical state word $s_u$ has length $3$. -/
@[simp] theorem length_canonicalS (u : List (Fin 3)) : (canonicalS u).length = 3 :=
  (mem_berstelStateWords_iff.mp (canonicalS_mem_berstelStateWords u)).1

/-- Fundamental valuation invariance $\mathrm{val}_{\mathcal{F}}(u) =
\mathrm{val}_{\mathcal{F}}(w_u s_u)$ for all $u \in \Delta^*$. -/
theorem valF_canonicalW_append_canonicalS (u : List (Fin 3)) :
    valF u = valF (canonicalW u ++ canonicalS u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    obtain ⟨hle, hlt⟩ :=
      valF_snoc_sub_valF_zeros_lt_ten (canonicalS_mem_berstelStateWords u) ih a
    set m := valF (u ++ [a]) - valF (canonicalW u ++ [0, 0, 0, 0])
    have hsplit :=
      valF_append_zeros_add (canonicalW u) (canonicalLambda u a :: canonicalS (u ++ [a]))
    have hlen4 : (canonicalLambda u a :: canonicalS (u ++ [a])).length = 4 := by
      simp [length_canonicalS]
    rw [hlen4] at hsplit
    change valF (canonicalW u ++ (canonicalLambda u a :: canonicalS (u ++ [a]))) =
      valF (canonicalW u ++ [0, 0, 0, 0]) + valF (canonicalLambda u a :: canonicalS (u ++ [a]))
      at hsplit
    have hdec : valF (canonicalLambda u a :: canonicalS (u ++ [a])) = m := by
      rw [canonicalLambda, canonicalS_snoc]; exact valF_decodeDigitAndState hlt
    rw [canonicalW_snoc, List.append_assoc, List.singleton_append, hsplit, hdec]; omega

/-- Stepwise valuation decomposition $\mathrm{val}_{\mathcal{F}}(u a) =
\mathrm{val}_{\mathcal{F}}(w_{ua} s_{ua}) = \mathrm{val}_{\mathcal{F}}(w_u \lambda_{ua} s_{ua})$. -/
theorem eq_uniqueness_reformulated (u : List (Fin 3)) (a : Fin 3) :
    valF (u ++ [a]) = valF (canonicalW (u ++ [a]) ++ canonicalS (u ++ [a])) ∧
      valF (canonicalW (u ++ [a]) ++ canonicalS (u ++ [a])) =
        valF (canonicalW u ++ [canonicalLambda u a] ++ canonicalS (u ++ [a])) := by
  refine ⟨valF_canonicalW_append_canonicalS (u ++ [a]), ?_⟩; rw [canonicalW_snoc]

/-- Existence and uniqueness of the canonical length-preserving prefix-extending map
$w : \Delta^* \to \Sigma^*$, state-word map $s : \Delta^* \to \mathcal{S}$, and letter output map
$\lambda : \Delta^+ \to \Sigma$ satisfying $w_{ua} = w_u \lambda_{ua}$. -/
theorem prop_uniqueness_new :
    (∀ u : List (Fin 3),
        (canonicalW u).length = u.length ∧
          canonicalS u ∈ berstelStateWords ∧
          (∀ a : Fin 3, canonicalW u <+: canonicalW (u ++ [a])) ∧
          valF u = valF (canonicalW u ++ canonicalS u)) ∧
      (∀ (w' : List (Fin 3) → List (Fin 2)) (s' : List (Fin 3) → List (Fin 2)),
        (∀ u, (w' u).length = u.length) →
        (∀ u, s' u ∈ berstelStateWords) →
        (∀ u a, w' u <+: w' (u ++ [a])) →
        (∀ u, valF u = valF (w' u ++ s' u)) →
        w' = canonicalW ∧ s' = canonicalS) ∧
      (∃! lam : {v : List (Fin 3) // v ≠ []} → Fin 2,
        ∀ (u : List (Fin 3)) (a : Fin 3),
          canonicalW (u ++ [a]) =
            canonicalW u ++
              [lam ⟨u ++ [a], List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a [])⟩]) := by
  refine ⟨fun u ↦ ⟨length_canonicalW u, canonicalS_mem_berstelStateWords u,
      fun a ↦ ⟨[canonicalLambda u a], (canonicalW_snoc u a).symm⟩,
      valF_canonicalW_append_canonicalS u⟩, ?_, ?_⟩
  · intro w' s' hlen' hs' hpref' hval'
    have hboth : ∀ u, w' u = canonicalW u ∧ s' u = canonicalS u := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        have hw0 : w' [] = [] := List.eq_nil_of_length_eq_zero (hlen' [])
        have hs0_val : valF (s' []) = 0 := by
          have h := hval' []; rwa [hw0, List.nil_append, valF_nil, eq_comm] at h
        have hs0_eq := (stateWordOfMod5_valF (hs' [])).2
        rw [hs0_val] at hs0_eq; exact ⟨hw0, hs0_eq.symm⟩
      | append_singleton u a ih =>
        obtain ⟨hw_u, _⟩ := ih
        obtain ⟨t, ht⟩ := hpref' u a
        have ht_len : t.length = 1 := by
          have h1 := hlen' (u ++ [a])
          simp only [← ht, List.length_append, List.length_singleton, hlen' u] at h1; omega
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ht_len
        have hex := lem_tree_structure (canonicalS_mem_berstelStateWords u)
          (valF_canonicalW_append_canonicalS u) a
        have hc1 : (c, s' (u ++ [a])) = (canonicalLambda u a, canonicalS (u ++ [a])) := by
          refine hex.unique ⟨hs' (u ++ [a]), ?_⟩ ⟨canonicalS_mem_berstelStateWords (u ++ [a]), ?_⟩
          · rw [← hw_u, ht, hval' (u ++ [a])]
          · rw [← canonicalW_snoc, ← valF_canonicalW_append_canonicalS (u ++ [a])]
        injection hc1 with hc hs_ua
        exact ⟨by rw [← ht, hw_u, hc, canonicalW_snoc], hs_ua⟩
    exact ⟨funext fun u ↦ (hboth u).1, funext fun u ↦ (hboth u).2⟩
  · refine ⟨canonicalLambdaPos, fun u a ↦ ?_, fun lam hlam ↦ funext fun v ↦ ?_⟩
    · rw [canonicalLambdaPos_snoc, canonicalW_snoc]
    · have hv_eq : v.1.dropLast ++ [v.1.getLast v.2] = v.1 := List.dropLast_append_getLast v.2
      have hsub :
          (⟨v.1.dropLast ++ [v.1.getLast v.2],
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ [])⟩ :
              {w : List (Fin 3) // w ≠ []}) = v :=
        Subtype.ext hv_eq
      have hstep := hlam v.1.dropLast (v.1.getLast v.2)
      rw [canonicalW_snoc, List.append_cancel_left_eq, List.cons.injEq] at hstep
      rw [← hsub, canonicalLambdaPos_snoc]
      exact hstep.1.symm

/-! ### 3. Word equivalence $\equiv$ and the defect map $\Delta : \Delta^* \to \mathbb{Z}$ -/

/-- Behavioral equivalence relation $u \equiv v$ on ternary words $u, v \in \Delta^*$, defined by
$s_u = s_v$ together with $\lambda_{ua} = \lambda_{va}$ and $s_{ua} = s_{va}$ for every
$a \in \Delta$. -/
def berstelWordEquiv (u v : List (Fin 3)) : Prop :=
  canonicalS u = canonicalS v ∧
    ∀ a : Fin 3, canonicalLambda u a = canonicalLambda v a ∧
      canonicalS (u ++ [a]) = canonicalS (v ++ [a])

/-- Definitional unfolding of `berstelWordEquiv`. -/
@[simp, grind =] theorem berstelWordEquiv_iff (u v : List (Fin 3)) :
    berstelWordEquiv u v ↔
      canonicalS u = canonicalS v ∧
        ∀ a : Fin 3, canonicalLambda u a = canonicalLambda v a ∧
          canonicalS (u ++ [a]) = canonicalS (v ++ [a]) := by
  rfl

/-- Decidability of `berstelWordEquiv`. -/
instance instDecidableRelBerstelWordEquiv : DecidableRel berstelWordEquiv := fun u v ↦
  decidable_of_iff _ (berstelWordEquiv_iff u v).symm

/-- Reflexivity of `berstelWordEquiv`. -/
theorem berstelWordEquiv_refl (u : List (Fin 3)) : berstelWordEquiv u u :=
  ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Symmetry of `berstelWordEquiv`. -/
theorem berstelWordEquiv_symm {u v : List (Fin 3)} (h : berstelWordEquiv u v) :
    berstelWordEquiv v u :=
  ⟨h.1.symm, fun a ↦ ⟨(h.2 a).1.symm, (h.2 a).2.symm⟩⟩

/-- Transitivity of `berstelWordEquiv`. -/
theorem berstelWordEquiv_trans {u v w : List (Fin 3)} (huv : berstelWordEquiv u v)
    (hvw : berstelWordEquiv v w) : berstelWordEquiv u w :=
  ⟨huv.1.trans hvw.1, fun a ↦ ⟨(huv.2 a).1.trans (hvw.2 a).1, (huv.2 a).2.trans (hvw.2 a).2⟩⟩

/-- Setoid packaging of the word equivalence relation `berstelWordEquiv` on $\Delta^*$. -/
def berstelWordSetoid : Setoid (List (Fin 3)) where
  r := berstelWordEquiv
  iseqv := ⟨berstelWordEquiv_refl, berstelWordEquiv_symm, berstelWordEquiv_trans⟩

/-- Equivalence of quotient classes in `Quotient berstelWordSetoid` reduces to
`berstelWordEquiv`. -/
@[simp] theorem quotient_berstelWordSetoid_eq_iff {u v : List (Fin 3)} :
    Quotient.mk berstelWordSetoid u = Quotient.mk berstelWordSetoid v ↔ berstelWordEquiv u v :=
  Quotient.eq

/-- Non-sufficiency of state-word equality $s_u = s_v$ alone: although $s_1 = 001 = s_{22}$ and
words $1$ and $22$ share identical one-step outputs and child states (so $1 \equiv 22$),
$s_{02} = 010 = s_{10}$ while $(s_{020}, s_{021}, s_{022}) \ne (s_{100}, s_{101}, s_{102})$ (so
$02 \not\equiv 10$). -/
theorem canonicalS_insufficient_example :
    canonicalS [1] = canonicalS [2, 2] ∧
      (∀ a : Fin 3,
        canonicalLambda [1] a = canonicalLambda [2, 2] a ∧
          canonicalS ([1] ++ [a]) = canonicalS ([2, 2] ++ [a])) ∧
      berstelWordEquiv [1] [2, 2] ∧
      canonicalS [0, 2] = [0, 1, 0] ∧
      canonicalS [1, 0] = [0, 1, 0] ∧
      (canonicalS [0, 2, 0], canonicalS [0, 2, 1], canonicalS [0, 2, 2]) ≠
        (canonicalS [1, 0, 0], canonicalS [1, 0, 1], canonicalS [1, 0, 2]) ∧
      ¬ berstelWordEquiv [0, 2] [1, 0] := by
  decide

/-- The defect map $\Delta : \Delta^* \to \mathbb{Z}$ measuring the discrepancy in translating
$u 0$ as $w_u 0000$, defined by
$\Delta(u) = \mathrm{val}_{\mathcal{F}}(u 0) - \mathrm{val}_{\mathcal{F}}(w_u 0000)$. -/
@[expose] def deltaMap (u : List (Fin 3)) : ℤ :=
  (valF (u ++ [0]) : ℤ) - (valF (canonicalW u ++ [0, 0, 0, 0]) : ℤ)

/-- Definitional unfolding of `deltaMap`. -/
theorem deltaMap_def (u : List (Fin 3)) :
    deltaMap u = (valF (u ++ [0]) : ℤ) - (valF (canonicalW u ++ [0, 0, 0, 0]) : ℤ) :=
  rfl

/-- Base value $\Delta(\varepsilon) = 0$. -/
@[simp, grind =] theorem deltaMap_nil : deltaMap [] = 0 :=
  rfl

/-- Expression for $\Delta(u)$ in terms of one-step output and child state:
$\Delta(u) = \mathrm{val}_{\mathcal{F}}(\lambda_{ua} s_{ua}) - a$ for all $u \in \Delta^*$ and
$a \in \Delta$. -/
theorem lem_expression_for_Delta (u : List (Fin 3)) (a : Fin 3) :
    deltaMap u = (valF (canonicalLambda u a :: canonicalS (u ++ [a])) : ℤ) - (a.val : ℤ) := by
  have hua := valF_snoc u a
  have hrep := (eq_uniqueness_reformulated u a).1.trans (eq_uniqueness_reformulated u a).2
  rw [List.append_assoc, List.singleton_append] at hrep
  have hsplit := valF_append_zeros_add (canonicalW u)
    (canonicalLambda u a :: canonicalS (u ++ [a]))
  have hlen4 : (canonicalLambda u a :: canonicalS (u ++ [a])).length = 4 := by
    simp [length_canonicalS]
  rw [hlen4] at hsplit
  change valF (canonicalW u ++ (canonicalLambda u a :: canonicalS (u ++ [a]))) =
      valF (canonicalW u ++ [0, 0, 0, 0]) +
        valF (canonicalLambda u a :: canonicalS (u ++ [a])) at hsplit
  rw [deltaMap_def]
  omega

/-- Fundamental identity $\mathrm{val}_{\mathcal{F}}(\lambda_{ua} s_{ua}) = \Delta(u) + a$ for all
$u \in \Delta^*$ and $a \in \Delta$. -/
theorem valF_canonicalLambda_cons_canonicalS (u : List (Fin 3)) (a : Fin 3) :
    (valF (canonicalLambda u a :: canonicalS (u ++ [a])) : ℤ) = deltaMap u + (a.val : ℤ) := by
  linarith [lem_expression_for_Delta u a]

private theorem valF_cons_le_nine (b : Fin 2) {s : List (Fin 2)} (hs : s ∈ berstelStateWords) :
    valF (b :: s) ≤ 9 := by
  rw [berstelStateWords_eq] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;> decide

/-- Preliminary range bound on $\Delta$: since $\Delta(u) =
\mathrm{val}_{\mathcal{F}}(\lambda_{u0} s_{u0})$, every $u \in \Delta^*$ satisfies
$0 \le \Delta(u) \le 9$. -/
theorem deltaMap_bounds_prelim (u : List (Fin 3)) : 0 ≤ deltaMap u ∧ deltaMap u ≤ 9 := by
  have h0 := lem_expression_for_Delta u 0
  have hle9 : (valF (canonicalLambda u 0 :: canonicalS (u ++ [0])) : ℤ) ≤ 9 := by
    exact_mod_cast valF_cons_le_nine (canonicalLambda u 0)
      (canonicalS_mem_berstelStateWords (u ++ [0]))
  have hnonneg : (0 : ℤ) ≤ (valF (canonicalLambda u 0 :: canonicalS (u ++ [0])) : ℤ) :=
    Nat.cast_nonneg _
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h0
  omega

/-- Characterization of word equivalence in terms of state words and the defect map $\Delta$:
$u \equiv v$ if and only if $s_u = s_v$ and $\Delta(u) = \Delta(v)$. -/
theorem lem_equivalence_vs_Delta (u v : List (Fin 3)) :
    berstelWordEquiv u v ↔ canonicalS u = canonicalS v ∧ deltaMap u = deltaMap v := by
  constructor
  · rintro ⟨hs, hstep⟩
    refine ⟨hs, ?_⟩
    obtain ⟨hlam0, hs0⟩ := hstep 0
    rw [lem_expression_for_Delta u 0, lem_expression_for_Delta v 0, hlam0, hs0]
  · rintro ⟨hs, hdelta⟩
    refine ⟨hs, fun a ↦ ?_⟩
    have hval_u := valF_canonicalLambda_cons_canonicalS u a
    have hval_v := valF_canonicalLambda_cons_canonicalS v a
    have heq_val : valF (canonicalLambda u a :: canonicalS (u ++ [a])) =
        valF (canonicalLambda v a :: canonicalS (v ++ [a])) := by omega
    exact Prod.mk.inj <|
      (decodeDigitAndState_valF (canonicalLambda u a)
        (canonicalS_mem_berstelStateWords (u ++ [a]))).symm.trans
        (heq_val ▸ decodeDigitAndState_valF (canonicalLambda v a)
          (canonicalS_mem_berstelStateWords (v ++ [a])))

/-- Recurrence identity for the defect map $\Delta$ on $u a$:
$\Delta(u a) = \mathrm{val}_{\mathcal{F}}(s_{ua}) + \mathrm{val}_{\mathcal{F}}(s_u) + a -
\mathrm{val}_{\mathcal{F}}(\lambda_{ua} 00)$. -/
theorem eq_identity_for_Delta_ua (u : List (Fin 3)) (a : Fin 3) :
    deltaMap (u ++ [a]) =
      (valF (canonicalS (u ++ [a])) : ℤ) + (valF (canonicalS u) : ℤ) + (a.val : ℤ) -
        (valF [canonicalLambda u a, 0, 0] : ℤ) := by
  have hua0 := valF_snoc_snoc u a 0
  simp only [Fin.val_zero, add_zero] at hua0
  have hua := valF_canonicalW_append_canonicalS (u ++ [a])
  have hu := valF_canonicalW_append_canonicalS u
  have hsplit_ua : valF (canonicalW (u ++ [a]) ++ canonicalS (u ++ [a])) =
      valF (canonicalW (u ++ [a]) ++ [0, 0, 0]) + valF (canonicalS (u ++ [a])) := by
    have h1 := valF_append_zeros_add (canonicalW (u ++ [a])) (canonicalS (u ++ [a]))
    rwa [length_canonicalS] at h1
  have hsplit_u : valF (canonicalW u ++ canonicalS u) =
      valF (canonicalW u ++ [0, 0, 0]) + valF (canonicalS u) := by
    have h1 := valF_append_zeros_add (canonicalW u) (canonicalS u)
    rwa [length_canonicalS] at h1
  have hwua4 := valF_snoc_zero_zero (canonicalW (u ++ [a]) ++ [(0 : Fin 2), 0])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hwua4
  have hwua2 : valF (canonicalW (u ++ [a]) ++ [0, 0]) =
      valF (canonicalW u ++ [0, 0, 0]) + valF [canonicalLambda u a, 0, 0] := by
    have h1 := valF_append_zeros_add (canonicalW u) [canonicalLambda u a, 0, 0]
    change valF (canonicalW u ++ [canonicalLambda u a, 0, 0]) =
      valF (canonicalW u ++ [0, 0, 0]) + valF [canonicalLambda u a, 0, 0] at h1
    rw [canonicalW_snoc, List.append_assoc]
    exact h1
  rw [deltaMap_def, List.append_assoc]
  change (valF (u ++ [a, 0]) : ℤ) - (valF (canonicalW (u ++ [a]) ++ [0, 0, 0, 0]) : ℤ) = _
  omega

/-- Right-congruence of word equivalence $\equiv$: if $u, v \in \Delta^*$ satisfy $u \equiv v$, then
$u a \equiv v a$ for every $a \in \Delta$. -/
theorem lem_children_inherit_equivalence {u v : List (Fin 3)}
    (heq : berstelWordEquiv u v) (a : Fin 3) :
    berstelWordEquiv (u ++ [a]) (v ++ [a]) := by
  rw [lem_equivalence_vs_Delta]
  refine ⟨(heq.2 a).2, ?_⟩
  rw [eq_identity_for_Delta_ua u a, eq_identity_for_Delta_ua v a, heq.1, (heq.2 a).1, (heq.2 a).2]

end Papers.arxiv_2205_02574
