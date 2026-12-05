module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks, Dean C. Wills, "Two eggs
   any style -- generalizing egg-drop experiments", arXiv:2208.09576,
   https://arxiv.org/abs/2208.09576, DOI: https://doi.org/10.2478/rmm-2025-0001. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs

/-!
# Bailey-Type Ballot Counts, Reflection Bijection, and Theorem 3.6

Formalization of Definition 3.5 (`\label{stay.alive}`), Figure 6 (`\label{reflect}`),
Theorem 3.6 (`\label{bailey.variant.thm}`, `\label{bailey.variant}`), and Remark 3.7 from
Subsection 3.3 of Harold R. Parks and Dean C. Wills, "Two eggs any style -- generalizing
egg-drop experiments" (`arXiv:2208.09576v1`), under standard Lean axioms.

## Main declarations

- `trueCount`, `falseCount`, `prefixTrueCount`, `prefixFalseCount`, `ballotSeqSet`,
  `ballotSeqCount`: Definition 3.5 (`\label{stay.alive}`), counting sequences of `m` `+1`s
  (`true`) and `n` `-1`s (`false`) whose nonempty partial sums strictly exceed `-k`.
- `mem_ballotSeqSet_iff_partialSum`: explicit `±1` partial-sum characterization matching
  Definition 3.5 verbatim.
- `firstHitIndex`, `reflectAfterHit`, `fig6_reflect_example`: reflection involution over
  `y = x + k` and concrete verification on the Figure 6 (`\label{reflect}`) paths.
- `ballotSeqCount_eq_of_pos`: Theorem 3.6 (`\label{bailey.variant.thm}`, `\label{bailey.variant}`)
  for `1 ≤ k` and `n ≤ m + k`.
- `ballotSeqCount_zero_zero_zero`, `ballotSeqCount_zero_one_zero`, `not_theorem_3_6_at_zero`:
  `k = 0` counterexamples (empty and nonempty) refuting the unguarded `k ≥ 0` form of
  Theorem 3.6.
- `ballotSeqCount_one_self_eq_catalan`: Remark 3.7 (`G_1(m, m) = catalan m`).
- `ballotSeqCount_step`, `ballotSeqCount_catalan_term`, `dvd_mul_choose_bonus`,
  `ballotSeqCount_catalan_term_rat`: first-step recurrence and exact generalized Catalan
  evaluation used in the proof of Theorem 3.8.
-/

public section

namespace Papers.arxiv_2208_09576

/-! ### Definition 3.5: Ballot Sequences `G_k(m, n)` -/

/-- Count of `true` entries (`+1` steps) in a binary word `w : Fin N → Bool`. -/
def trueCount {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter (fun j ↦ w j = true)).card

/-- Count of `false` entries (`-1` steps) in a binary word `w : Fin N → Bool`. -/
def falseCount {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter (fun j ↦ w j = false)).card

/-- Prefix count of `true` entries (`+1` steps) up to index `i` (inclusive). -/
def prefixTrueCount {N : ℕ} (w : Fin N → Bool) (i : Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ i.1 ∧ w j = true)).card

/-- Prefix count of `false` entries (`-1` steps) up to index `i` (inclusive). -/
def prefixFalseCount {N : ℕ} (w : Fin N → Bool) (i : Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ i.1 ∧ w j = false)).card

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.filter (fun x ↦ p x = true)).card + (s.filter (fun x ↦ p x = false)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun x ↦ p x = true)
  simpa only [Bool.not_eq_true] using h

private theorem trueCount_add_falseCount {N : ℕ} (w : Fin N → Bool) :
    trueCount w + falseCount w = N := by
  have h := card_filter_add_card_filter_not (Finset.univ : Finset (Fin N)) w
  simpa [trueCount, falseCount] using h

private theorem prefixTrueCount_add_prefixFalseCount {N : ℕ} (w : Fin N → Bool) (i : Fin N) :
    prefixTrueCount w i + prefixFalseCount w i = i.1 + 1 := by
  have hi_lt : i.1 < N := i.2
  let s := (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ i.1)
  have h := card_filter_add_card_filter_not s w
  have hs_card : s.card = i.1 + 1 := by
    have himg : s = (Finset.range (i.1 + 1)).attach.image
        (fun x ↦ (⟨x.1, by have hx := Finset.mem_range.mp x.2; omega⟩ : Fin N)) := by
      ext j
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.1, by omega, Fin.ext rfl⟩,
        fun ⟨x, hx, hxj⟩ ↦ by subst hxj; exact Nat.le_of_lt_succ hx⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have h1 : (s.filter (fun j ↦ w j = true)).card = prefixTrueCount w i := by
    simp only [s, prefixTrueCount, Finset.filter_filter]
  have h2 : (s.filter (fun j ↦ w j = false)).card = prefixFalseCount w i := by
    simp only [s, prefixFalseCount, Finset.filter_filter]
  omega

private theorem prefixTrueCount_last {N : ℕ} (w : Fin N → Bool) (hN : 1 ≤ N) :
    prefixTrueCount w ⟨N - 1, by omega⟩ = trueCount w := by
  simp only [prefixTrueCount, trueCount]
  congr 1; ext j
  have hj : j.1 < N := j.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

private theorem prefixFalseCount_last {N : ℕ} (w : Fin N → Bool) (hN : 1 ≤ N) :
    prefixFalseCount w ⟨N - 1, by omega⟩ = falseCount w := by
  simp only [prefixFalseCount, falseCount]
  congr 1; ext j
  have hj : j.1 < N := j.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

private theorem card_filter_le_zero {N : ℕ} (w : Fin N → Bool) (b : Bool) (h0 : 0 < N) :
    ((Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ 0 ∧ w j = b)).card =
      if w ⟨0, h0⟩ = b then 1 else 0 := by
  have hset : (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ 0 ∧ w j = b) =
      if w ⟨0, h0⟩ = b then {⟨0, h0⟩} else ∅ := by
    ext j
    split_ifs with hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hj0, _⟩ ↦ Fin.ext (Nat.eq_zero_of_le_zero hj0),
        fun hj ↦ by subst hj; exact ⟨le_rfl, hw⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hj0, hwb⟩
      have : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
      subst this; exact hw hwb
  rw [hset]
  split_ifs <;> simp

private theorem prefixTrueCount_zero {N : ℕ} (w : Fin N → Bool) (h0 : 0 < N) :
    prefixTrueCount w ⟨0, h0⟩ = if w ⟨0, h0⟩ = true then 1 else 0 :=
  card_filter_le_zero w true h0

private theorem prefixFalseCount_zero {N : ℕ} (w : Fin N → Bool) (h0 : 0 < N) :
    prefixFalseCount w ⟨0, h0⟩ = if w ⟨0, h0⟩ = false then 1 else 0 :=
  card_filter_le_zero w false h0

private theorem card_filter_le_succ {N : ℕ} (w : Fin N → Bool) (b : Bool) (r : ℕ)
    (hr : r + 1 < N) :
    ((Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ r + 1 ∧ w j = b)).card =
      ((Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ r ∧ w j = b)).card +
        if w ⟨r + 1, hr⟩ = b then 1 else 0 := by
  let s1 := (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ r ∧ w j = b)
  let s2 := if w ⟨r + 1, hr⟩ = b then ({⟨r + 1, hr⟩} : Finset (Fin N)) else ∅
  have hunion : (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ r + 1 ∧ w j = b) =
      s1 ∪ s2 := by
    ext j
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hw
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hwb⟩
        by_cases heq : j.1 = r + 1
        · exact Or.inr (Fin.ext heq)
        · exact Or.inl ⟨by omega, hwb⟩
      · rintro (⟨hj, hwb⟩ | rfl)
        · exact ⟨by omega, hwb⟩
        · exact ⟨le_rfl, hw⟩
    · simp only [Finset.notMem_empty, or_false]
      refine ⟨fun ⟨hj, hwb⟩ ↦ ⟨?_, hwb⟩, fun ⟨hj, hwb⟩ ↦ ⟨by omega, hwb⟩⟩
      have hne : j ≠ ⟨r + 1, hr⟩ := fun h ↦ hw (h ▸ hwb)
      have hval : j.1 ≠ r + 1 := fun h ↦ hne (Fin.ext h)
      omega
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    simp only [s2] at hj2
    split_ifs at hj2 with hw
    · simp only [Finset.mem_singleton] at hj2
      subst hj2; have hle : r + 1 ≤ r := hj1.1; omega
    · simp at hj2
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  simp only [s2]; split_ifs <;> simp

private theorem prefixTrueCount_succ {N : ℕ} (w : Fin N → Bool) (r : ℕ) (hr : r + 1 < N) :
    prefixTrueCount w ⟨r + 1, hr⟩ =
      prefixTrueCount w ⟨r, by omega⟩ + if w ⟨r + 1, hr⟩ = true then 1 else 0 :=
  card_filter_le_succ w true r hr

private theorem prefixFalseCount_succ {N : ℕ} (w : Fin N → Bool) (r : ℕ) (hr : r + 1 < N) :
    prefixFalseCount w ⟨r + 1, hr⟩ =
      prefixFalseCount w ⟨r, by omega⟩ + if w ⟨r + 1, hr⟩ = false then 1 else 0 :=
  card_filter_le_succ w false r hr

/-- Definition 3.5 (`\label{stay.alive}`): the finite set of sequences of `m` `+1`s (`true`) and
`n` `-1`s (`false`) whose nonempty partial sums are all strictly greater than `-k`
(equivalently, `prefixFalseCount w i < prefixTrueCount w i + k` for every `i : Fin (m + n)`). -/
def ballotSeqSet (k m n : ℕ) : Finset (Fin (m + n) → Bool) :=
  (Finset.univ : Finset (Fin (m + n) → Bool)).filter
    (fun w ↦ trueCount w = m ∧ ∀ i : Fin (m + n), prefixFalseCount w i < prefixTrueCount w i + k)

/-- `G_k(m, n)` (Definition 3.5, `\label{stay.alive}`): cardinality of `ballotSeqSet k m n`. -/
def ballotSeqCount (k m n : ℕ) : ℕ :=
  (ballotSeqSet k m n).card

/-- Explicit `±1` partial-sum characterization of `ballotSeqSet k m n`, matching Definition 3.5
(`\label{stay.alive}`) verbatim. -/
theorem mem_ballotSeqSet_iff_partialSum {k m n : ℕ} {w : Fin (m + n) → Bool} :
    w ∈ ballotSeqSet k m n ↔
      trueCount w = m ∧
        ∀ i : Fin (m + n),
          (-(k : ℤ)) < ∑ j ∈ (Finset.univ : Finset (Fin (m + n))).filter (fun j ↦ j.1 ≤ i.1),
            if w j then (1 : ℤ) else -1 := by
  simp only [ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  let s := (Finset.univ : Finset (Fin (m + n))).filter (fun j ↦ j.1 ≤ i.1)
  have hsum : (∑ j ∈ s, if w j then (1 : ℤ) else -1) =
      (prefixTrueCount w i : ℤ) - (prefixFalseCount w i : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ w j = true)]
    have h1 : (∑ j ∈ s.filter (fun j ↦ w j = true), if w j then (1 : ℤ) else -1) =
        (prefixTrueCount w i : ℤ) := by
      calc (∑ j ∈ s.filter (fun j ↦ w j = true), if w j then (1 : ℤ) else -1)
          = ∑ _j ∈ s.filter (fun j ↦ w j = true), (1 : ℤ) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        _ = ((s.filter (fun j ↦ w j = true)).card : ℤ) := by simp
        _ = (prefixTrueCount w i : ℤ) := by simp [s, prefixTrueCount, Finset.filter_filter]
    have h2 : (∑ j ∈ s.filter (fun j ↦ ¬ w j = true), if w j then (1 : ℤ) else -1) =
        -(prefixFalseCount w i : ℤ) := by
      calc (∑ j ∈ s.filter (fun j ↦ ¬ w j = true), if w j then (1 : ℤ) else -1)
          = ∑ _j ∈ s.filter (fun j ↦ ¬ w j = true), (-1 : ℤ) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        _ = -((s.filter (fun j ↦ ¬ w j = true)).card : ℤ) := by simp
        _ = -(prefixFalseCount w i : ℤ) := by
            congr 2
            simp only [s, prefixFalseCount, Finset.filter_filter, Bool.not_eq_true]
    omega
  change prefixFalseCount w i < prefixTrueCount w i + k ↔
    (-(k : ℤ)) < ∑ j ∈ s, if w j then (1 : ℤ) else -1
  rw [hsum]
  omega

/-- Empty sequence case of Definition 3.5: `G_k(0, 0) = 1` for every `k ≥ 0`. -/
theorem ballotSeqCount_zero_zero (k : ℕ) : ballotSeqCount k 0 0 = 1 := by
  have hset : ballotSeqSet k 0 0 = Finset.univ := by
    ext w
    simp only [ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨by simp [trueCount], fun i ↦ Fin.elim0 i⟩
  rw [ballotSeqCount, hset, Finset.card_univ, Fintype.card_fun]
  simp

/-! ### Reflection Bijection (Figure 6, `\label{reflect}`) and Theorem 3.6 -/

/-- All binary words of length `N` with `a` `true`s. -/
private def wordSetN (N a : ℕ) : Finset (Fin N → Bool) :=
  (Finset.univ : Finset (Fin N → Bool)).filter (fun w ↦ trueCount w = a)

private theorem card_wordSetN (N a : ℕ) : (wordSetN N a).card = Nat.choose N a := by
  have himg : wordSetN N a = ((Finset.univ : Finset (Fin N)).powersetCard a).image
      (fun S (j : Fin N) ↦ decide (j ∈ S)) := by
    ext w
    simp only [wordSetN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · intro hw
      refine ⟨(Finset.univ : Finset (Fin N)).filter (fun j ↦ w j = true),
        ⟨Finset.subset_univ _, hw⟩, ?_⟩
      ext j; simp
    · rintro ⟨S, ⟨_, hS⟩, rfl⟩
      have hfilt : (Finset.univ : Finset (Fin N)).filter
          (fun j ↦ decide (j ∈ S) = true) = S := by
        ext j; simp
      simpa [trueCount, hfilt] using hS
  rw [himg, Finset.card_image_of_injective _ (fun S₁ S₂ h ↦ by
    ext j
    have := congrFun h j
    simpa using this), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem ballotSeqCount_eq_of_lt {k m n : ℕ} (hnk : n < k) :
    ballotSeqCount k m n = Nat.choose (m + n) n := by
  have heq : ballotSeqSet k m n = wordSetN (m + n) m := by
    ext w
    simp only [ballotSeqSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]
    intro hw i
    have hle : prefixFalseCount w i ≤ falseCount w := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    have hf : falseCount w = n := by
      have hsum := trueCount_add_falseCount w
      omega
    omega
  rw [ballotSeqCount, heq, card_wordSetN, Nat.choose_symm_add]

private theorem ballotSeqCount_eq_zero_of_eq {k m : ℕ} (hk : 1 ≤ k) :
    ballotSeqCount k m (m + k) = 0 := by
  rw [ballotSeqCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hN : 1 ≤ m + (m + k) := by omega
  have hlast := hw.2 ⟨m + (m + k) - 1, by omega⟩
  rw [prefixFalseCount_last w hN, prefixTrueCount_last w hN] at hlast
  have hf := trueCount_add_falseCount w
  omega

/-- First index `i : Fin N` where `prefixTrueCount w i + k ≤ prefixFalseCount w i` (first contact
of the lattice path with `y = x + k`), given a witness `hex`. -/
def firstHitIndex {N : ℕ} (k : ℕ) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i) : Fin N :=
  ((Finset.univ : Finset (Fin N)).filter
    (fun i ↦ prefixTrueCount w i + k ≤ prefixFalseCount w i)).min'
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

private theorem firstHitIndex_spec {N : ℕ} (k : ℕ) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i) :
    prefixTrueCount w (firstHitIndex k w hex) + k ≤ prefixFalseCount w (firstHitIndex k w hex) := by
  unfold firstHitIndex
  exact (Finset.mem_filter.mp (Finset.min'_mem
    ((Finset.univ : Finset (Fin N)).filter
      (fun i ↦ prefixTrueCount w i + k ≤ prefixFalseCount w i)) _)).2

private theorem firstHitIndex_min {N : ℕ} (k : ℕ) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i)
    (j : Fin N) (hj : j < firstHitIndex k w hex) :
    prefixFalseCount w j < prefixTrueCount w j + k := by
  by_contra hle
  push Not at hle
  have hmin : firstHitIndex k w hex ≤ j := Finset.min'_le _ j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  exact Nat.not_le_of_gt hj hmin

private theorem firstHitIndex_eq_of_eq {N : ℕ} (k : ℕ) (w₁ w₂ : Fin N → Bool)
    (hex₁ : ∃ i : Fin N, prefixTrueCount w₁ i + k ≤ prefixFalseCount w₁ i)
    (hex₂ : ∃ i : Fin N, prefixTrueCount w₂ i + k ≤ prefixFalseCount w₂ i)
    (hagree : ∀ j : Fin N, j ≤ firstHitIndex k w₁ hex₁ → w₁ j = w₂ j) :
    firstHitIndex k w₁ hex₁ = firstHitIndex k w₂ hex₂ := by
  have hpref_eq : ∀ j : Fin N, j ≤ firstHitIndex k w₁ hex₁ →
      prefixTrueCount w₁ j = prefixTrueCount w₂ j ∧
        prefixFalseCount w₁ j = prefixFalseCount w₂ j := by
    intro j hj
    constructor
    · simp only [prefixTrueCount]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨htj, hw⟩ ↦ ⟨htj, hagree t (le_trans htj hj) ▸ hw⟩,
        fun ⟨htj, hw⟩ ↦ ⟨htj, (hagree t (le_trans htj hj)).symm ▸ hw⟩⟩
    · simp only [prefixFalseCount]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨htj, hw⟩ ↦ ⟨htj, hagree t (le_trans htj hj) ▸ hw⟩,
        fun ⟨htj, hw⟩ ↦ ⟨htj, (hagree t (le_trans htj hj)).symm ▸ hw⟩⟩
  set i₁ := firstHitIndex k w₁ hex₁
  have hi₂_le : firstHitIndex k w₂ hex₂ ≤ i₁ := by
    apply Finset.min'_le
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hpref_eq i₁ le_rfl with ⟨ht, hf⟩
    rw [← ht, ← hf]
    exact firstHitIndex_spec k w₁ hex₁
  apply le_antisymm _ hi₂_le
  by_contra hgt
  push Not at hgt
  have hlt := firstHitIndex_min k w₁ hex₁ (firstHitIndex k w₂ hex₂) hgt
  rcases hpref_eq (firstHitIndex k w₂ hex₂) hi₂_le with ⟨ht, hf⟩
  rw [ht, hf] at hlt
  have hge := firstHitIndex_spec k w₂ hex₂
  omega

private theorem firstHitIndex_exact {N : ℕ} {k : ℕ} (hk : 1 ≤ k) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i) :
    prefixFalseCount w (firstHitIndex k w hex) =
      prefixTrueCount w (firstHitIndex k w hex) + k := by
  have hge := firstHitIndex_spec k w hex
  set i₀ := firstHitIndex k w hex
  change prefixTrueCount w i₀ + k ≤ prefixFalseCount w i₀ at hge
  change prefixFalseCount w i₀ = prefixTrueCount w i₀ + k
  have hi₀_lt : i₀.1 < N := i₀.2
  rcases Nat.eq_zero_or_pos i₀.1 with h0 | hpos
  · have hN0 : 0 < N := by omega
    have hi0 : i₀ = ⟨0, hN0⟩ := Fin.ext h0
    rw [hi0] at hge ⊢
    rw [prefixTrueCount_zero w hN0, prefixFalseCount_zero w hN0] at hge ⊢
    cases hw0 : w ⟨0, hN0⟩ <;>
      simp only [hw0, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hge ⊢ <;> omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hr_lt : r < N := by omega
    have hprev := firstHitIndex_min k w hex ⟨r, hr_lt⟩ (by change r < i₀.1; omega)
    have hr1_lt : r + 1 < N := by omega
    have hi0 : i₀ = ⟨r + 1, hr1_lt⟩ := Fin.ext hr
    rw [hi0] at hge ⊢
    rw [prefixTrueCount_succ w r hr1_lt, prefixFalseCount_succ w r hr1_lt] at hge ⊢
    cases hwr : w ⟨r + 1, hr1_lt⟩ <;>
      simp only [hwr, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hge ⊢ <;> omega

/-- Reflection of a word `w` after its first contact `i₀` with `y = x + k` (Figure 6,
`\label{reflect}`). -/
def reflectAfterHit {N : ℕ} (k : ℕ) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i) (j : Fin N) : Bool :=
  if j ≤ firstHitIndex k w hex then w j else !w j

/-- Figure 6 (`\label{reflect}`): concrete verification of the reflection involution on the
black path `w` (`m = 5` `+1` steps, `n = 3` `-1` steps, `k = 1`), whose first contact with
`y = x + 1` occurs at index `2` (`prefixTrueCount = 1`, `prefixFalseCount = 2`), yielding the
gray path `w'` with `trueCount w' = 2` and `falseCount w' = 6`. -/
theorem fig6_reflect_example :
    let w : Fin (5 + 3) → Bool := ![true, false, false, true, true, true, false, true]
    let w' : Fin (5 + 3) → Bool := ![true, false, false, false, false, false, true, false]
    ∃ hex : ∃ i : Fin (5 + 3), prefixTrueCount w i + 1 ≤ prefixFalseCount w i,
      trueCount w = 5 ∧ falseCount w = 3 ∧
      firstHitIndex 1 w hex = ⟨2, by decide⟩ ∧
      prefixTrueCount w ⟨2, by decide⟩ = 1 ∧
      prefixFalseCount w ⟨2, by decide⟩ = 2 ∧
      reflectAfterHit 1 w hex = w' ∧
      trueCount w' = 2 ∧ falseCount w' = 6 := by
  intro w w'
  have hex : ∃ i : Fin (5 + 3), prefixTrueCount w i + 1 ≤ prefixFalseCount w i :=
    ⟨⟨2, by decide⟩, by decide⟩
  have hhit : firstHitIndex 1 w hex = ⟨2, by decide⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ (⟨2, by decide⟩ : Fin (5 + 3))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
    · by_contra hlt
      push Not at hlt
      have hspec := firstHitIndex_spec 1 w hex
      have h0 : ¬ (prefixTrueCount w ⟨0, by decide⟩ + 1 ≤ prefixFalseCount w ⟨0, by decide⟩) := by
        decide
      have h1 : ¬ (prefixTrueCount w ⟨1, by decide⟩ + 1 ≤ prefixFalseCount w ⟨1, by decide⟩) := by
        decide
      have hval : (firstHitIndex 1 w hex).1 = 0 ∨ (firstHitIndex 1 w hex).1 = 1 := by
        change (firstHitIndex 1 w hex).1 < 2 at hlt; omega
      rcases hval with h | h
      · have h0' : firstHitIndex 1 w hex = ⟨0, by decide⟩ := Fin.ext h
        exact h0 (h0' ▸ hspec)
      · have h1' : firstHitIndex 1 w hex = ⟨1, by decide⟩ := Fin.ext h
        exact h1 (h1' ▸ hspec)
  refine ⟨hex, by decide, by decide, hhit, by decide, by decide, ?_, by decide, by decide⟩
  funext j
  simp only [reflectAfterHit, hhit]
  revert j
  decide

private theorem trueCount_reflectAfterHit {N : ℕ} {k : ℕ} (hk : 1 ≤ k) (w : Fin N → Bool)
    (hex : ∃ i : Fin N, prefixTrueCount w i + k ≤ prefixFalseCount w i) :
    trueCount (reflectAfterHit k w hex) + trueCount w + k = N := by
  set i₀ := firstHitIndex k w hex
  have hi₀_lt : i₀.1 < N := i₀.2
  let leftPart := (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 ≤ i₀.1)
  let rightPart := (Finset.univ : Finset (Fin N)).filter (fun j ↦ ¬ j.1 ≤ i₀.1)
  have hsplit_true : ∀ u : Fin N → Bool, trueCount u =
      (leftPart.filter (fun j ↦ u j = true)).card +
        (rightPart.filter (fun j ↦ u j = true)).card := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · simp only [trueCount]; congr 1; ext j
      simp only [leftPart, rightPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hj : j.1 ≤ i₀.1 <;> simp [hj]
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [leftPart, rightPart, Finset.mem_filter] at h1 h2; omega
  have hsplit_w := hsplit_true w
  have hsplit_ref := hsplit_true (reflectAfterHit k w hex)
  have hleft_eq : (leftPart.filter (fun j ↦ reflectAfterHit k w hex j = true)).card =
      prefixTrueCount w i₀ := by
    congr 1; ext j
    simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and, reflectAfterHit, i₀]
    constructor
    · rintro ⟨hj, hr⟩; have hj' : j ≤ firstHitIndex k w hex := hj
      simp only [hj', ↓reduceIte] at hr; exact ⟨hj, hr⟩
    · rintro ⟨hj, hw⟩; have hj' : j ≤ firstHitIndex k w hex := hj
      simp only [hj', ↓reduceIte]; exact ⟨hj, hw⟩
  have hleft_w : (leftPart.filter (fun j ↦ w j = true)).card = prefixTrueCount w i₀ := by
    simp only [leftPart, prefixTrueCount, Finset.filter_filter]
  have hright_ref : (rightPart.filter (fun j ↦ reflectAfterHit k w hex j = true)).card =
      (rightPart.filter (fun j ↦ w j = false)).card := by
    congr 1; ext j
    simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and, reflectAfterHit, i₀]
    constructor
    · rintro ⟨hj, hr⟩; have hj' : ¬ j ≤ firstHitIndex k w hex := hj
      simp only [hj', ↓reduceIte, Bool.not_eq_true'] at hr; exact ⟨hj, hr⟩
    · rintro ⟨hj, hw⟩; have hj' : ¬ j ≤ firstHitIndex k w hex := hj
      simp only [hj', ↓reduceIte, Bool.not_eq_true']; exact ⟨hj, hw⟩
  have hright_sum := card_filter_add_card_filter_not rightPart w
  have hright_card : rightPart.card = N - (i₀.1 + 1) := by
    have htot := card_filter_add_card_filter_not
      (Finset.univ : Finset (Fin N)) (fun j ↦ decide (j.1 ≤ i₀.1))
    have hleft_tot : leftPart.card = i₀.1 + 1 := by
      have := prefixTrueCount_add_prefixFalseCount w i₀
      have h2 : (leftPart.filter (fun j ↦ w j = false)).card = prefixFalseCount w i₀ := by
        simp only [leftPart, prefixFalseCount, Finset.filter_filter]
      have h3 := card_filter_add_card_filter_not leftPart w
      omega
    have htot1 : ((Finset.univ : Finset (Fin N)).filter
        (fun j ↦ decide (j.1 ≤ i₀.1) = true)).card = leftPart.card := by
      simp only [leftPart, decide_eq_true_eq]
    have htot2 : ((Finset.univ : Finset (Fin N)).filter
        (fun j ↦ decide (j.1 ≤ i₀.1) = false)).card = rightPart.card := by
      simp only [rightPart, decide_eq_false_iff_not]
    rw [htot1, htot2, Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hexact := firstHitIndex_exact hk w hex
  change prefixFalseCount w i₀ = prefixTrueCount w i₀ + k at hexact
  have hpref_sum := prefixTrueCount_add_prefixFalseCount w i₀
  omega

/-- Theorem 3.6 (`\label{bailey.variant.thm}`, `\label{bailey.variant}`): for `1 ≤ k` and
`n ≤ m + k`, `G_k(m, n) = Nat.choose (m + n) n` if `n < k`, and
`Nat.choose (m + n) n - Nat.choose (m + n) (n - k)` otherwise. -/
theorem ballotSeqCount_eq_of_pos {k m n : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m + k) :
    ballotSeqCount k m n =
      if n < k then Nat.choose (m + n) n
      else Nat.choose (m + n) n - Nat.choose (m + n) (n - k) := by
  split_ifs with hnk
  · exact ballotSeqCount_eq_of_lt hnk
  · push Not at hnk
    by_cases heq : n = m + k
    · subst heq
      rw [ballotSeqCount_eq_zero_of_eq hk, Nat.add_sub_cancel_right,
        Nat.add_comm m k, Nat.choose_symm_add, Nat.sub_self]
    · have hlt : n < m + k := lt_of_le_of_ne hnm heq
      have hsub : ballotSeqSet k m n ⊆ wordSetN (m + n) m := by
        intro w hw
        simp only [ballotSeqSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.1
      have hcard_sdiff := Finset.card_sdiff_of_subset hsub
      let badSet := wordSetN (m + n) m \ ballotSeqSet k m n
      have hbad_mem : ∀ w ∈ badSet,
          ∃ i : Fin (m + n), prefixTrueCount w i + k ≤ prefixFalseCount w i := by
        intro w hw
        simp only [badSet, Finset.mem_sdiff, wordSetN, ballotSeqSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw
        by_contra hnone
        push Not at hnone
        exact hw.2 ⟨hw.1, hnone⟩
      let targetSet := wordSetN (m + n) (n - k)
      have htarget_hit : ∀ w' ∈ targetSet,
          ∃ i : Fin (m + n), prefixTrueCount w' i + k ≤ prefixFalseCount w' i := by
        intro w' hw'
        simp only [targetSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
        have hN : 1 ≤ m + n := by omega
        refine ⟨⟨m + n - 1, by omega⟩, ?_⟩
        rw [prefixTrueCount_last w' hN, prefixFalseCount_last w' hN]
        have hf := trueCount_add_falseCount w'
        omega
      have hbad_card : badSet.card = targetSet.card := by
        refine Finset.card_bij (fun w hw ↦ reflectAfterHit k w (hbad_mem w hw)) ?_ ?_ ?_
        · intro w hw
          simp only [targetSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and]
          have hw_true : trueCount w = m := by
            simp only [badSet, Finset.mem_sdiff, wordSetN, Finset.mem_filter, Finset.mem_univ,
              true_and] at hw
            exact hw.1
          have hsum := trueCount_reflectAfterHit hk w (hbad_mem w hw)
          omega
        · intro w₁ hw₁ w₂ hw₂ hfeq
          set w₁' := reflectAfterHit k w₁ (hbad_mem w₁ hw₁)
          set w₂' := reflectAfterHit k w₂ (hbad_mem w₂ hw₂)
          have hw₁'_mem : w₁' ∈ targetSet := by
            simp only [targetSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and]
            have hw1_t : trueCount w₁ = m := by
              simp only [badSet, Finset.mem_sdiff, wordSetN, Finset.mem_filter, Finset.mem_univ,
                true_and] at hw₁
              exact hw₁.1
            have hsum := trueCount_reflectAfterHit hk w₁ (hbad_mem w₁ hw₁)
            change trueCount w₁' + trueCount w₁ + k = m + n at hsum
            omega
          have hi_eq1 : firstHitIndex k w₁ (hbad_mem w₁ hw₁) =
              firstHitIndex k w₁' (htarget_hit w₁' hw₁'_mem) := by
            apply firstHitIndex_eq_of_eq
            intro j hj
            dsimp only [w₁', reflectAfterHit]
            simp only [hj, ↓reduceIte]
          have hi_eq2 : firstHitIndex k w₂ (hbad_mem w₂ hw₂) =
              firstHitIndex k w₂' (htarget_hit w₂' (hfeq ▸ hw₁'_mem)) := by
            apply firstHitIndex_eq_of_eq
            intro j hj
            dsimp only [w₂', reflectAfterHit]
            simp only [hj, ↓reduceIte]
          ext j
          have hj_eq := congrFun hfeq j
          dsimp only [w₁', w₂', reflectAfterHit] at hj_eq
          have hidx_same : firstHitIndex k w₁ (hbad_mem w₁ hw₁) =
              firstHitIndex k w₂ (hbad_mem w₂ hw₂) := by
            rw [hi_eq1, hi_eq2]
            congr 1
          by_cases h1 : j ≤ firstHitIndex k w₁ (hbad_mem w₁ hw₁)
          · have h2 : j ≤ firstHitIndex k w₂ (hbad_mem w₂ hw₂) := hidx_same ▸ h1
            simp only [h1, h2, ↓reduceIte] at hj_eq
            exact hj_eq
          · have h2 : ¬ (j ≤ firstHitIndex k w₂ (hbad_mem w₂ hw₂)) :=
              fun h ↦ h1 (hidx_same.symm ▸ h)
            simp only [h1, h2, ↓reduceIte] at hj_eq
            cases b1 : w₁ j <;> cases b2 : w₂ j <;> simp [b1, b2] at hj_eq ⊢
        · intro w' hw'
          let w := reflectAfterHit k w' (htarget_hit w' hw')
          have hw'_true : trueCount w' = n - k := by
            simp only [targetSet, wordSetN, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
            exact hw'
          have hw_true : trueCount w = m := by
            have hsum := trueCount_reflectAfterHit hk w' (htarget_hit w' hw')
            change trueCount w + trueCount w' + k = m + n at hsum
            omega
          have hpref_agree :
              prefixTrueCount w (firstHitIndex k w' (htarget_hit w' hw')) =
              prefixTrueCount w' (firstHitIndex k w' (htarget_hit w' hw')) ∧
              prefixFalseCount w (firstHitIndex k w' (htarget_hit w' hw')) =
              prefixFalseCount w' (firstHitIndex k w' (htarget_hit w' hw')) := by
            constructor
            · simp only [prefixTrueCount]; congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨ht, hwt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hwt⟩ ↦ ⟨ht, ?_⟩⟩
              · have ht' : t ≤ firstHitIndex k w' (htarget_hit w' hw') := ht
                dsimp only [w, reflectAfterHit] at hwt
                simp only [ht', ↓reduceIte] at hwt; exact hwt
              · have ht' : t ≤ firstHitIndex k w' (htarget_hit w' hw') := ht
                dsimp only [w, reflectAfterHit]
                simp only [ht', ↓reduceIte]; exact hwt
            · simp only [prefixFalseCount]; congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨ht, hwf⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hwf⟩ ↦ ⟨ht, ?_⟩⟩
              · have ht' : t ≤ firstHitIndex k w' (htarget_hit w' hw') := ht
                dsimp only [w, reflectAfterHit] at hwf
                simp only [ht', ↓reduceIte] at hwf; exact hwf
              · have ht' : t ≤ firstHitIndex k w' (htarget_hit w' hw') := ht
                dsimp only [w, reflectAfterHit]
                simp only [ht', ↓reduceIte]; exact hwf
          have hw_bad : w ∈ badSet := by
            simp only [badSet, Finset.mem_sdiff, wordSetN, ballotSeqSet, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨hw_true, fun ⟨_, hall⟩ ↦ ?_⟩
            have hspec := firstHitIndex_spec k w' (htarget_hit w' hw')
            have hlt_i := hall (firstHitIndex k w' (htarget_hit w' hw'))
            rw [hpref_agree.1, hpref_agree.2] at hlt_i
            omega
          have hi_eq : firstHitIndex k w' (htarget_hit w' hw') =
              firstHitIndex k w (hbad_mem w hw_bad) := by
            apply firstHitIndex_eq_of_eq
            intro j hj
            dsimp only [w, reflectAfterHit]
            simp only [hj, ↓reduceIte]
          refine ⟨w, hw_bad, ?_⟩
          ext j
          dsimp only [reflectAfterHit]
          by_cases h1 : j ≤ firstHitIndex k w' (htarget_hit w' hw')
          · have h2 : j ≤ firstHitIndex k w (hbad_mem w hw_bad) := hi_eq ▸ h1
            simp only [h2, ↓reduceIte]
            dsimp only [w, reflectAfterHit]
            simp only [h1, ↓reduceIte]
          · have h2 : ¬ (j ≤ firstHitIndex k w (hbad_mem w hw_bad)) :=
              fun h ↦ h1 (hi_eq.symm ▸ h)
            simp only [h2, ↓reduceIte]
            dsimp only [w, reflectAfterHit]
            simp only [h1, ↓reduceIte, Bool.not_not]
      have hle_card : (ballotSeqSet k m n).card ≤ (wordSetN (m + n) m).card :=
        Finset.card_le_card hsub
      change badSet.card = (wordSetN (m + n) m).card - (ballotSeqSet k m n).card at hcard_sdiff
      rw [hbad_card, card_wordSetN, card_wordSetN, Nat.choose_symm_add] at hcard_sdiff
      rw [card_wordSetN, Nat.choose_symm_add] at hle_card
      change Nat.choose (m + n) (n - k) = Nat.choose (m + n) n - ballotSeqCount k m n at hcard_sdiff
      change ballotSeqCount k m n ≤ Nat.choose (m + n) n at hle_card
      omega

/-- Empty-sequence boundary counterexample at `k = 0`: `G_0(0, 0) = 1` by Definition 3.5, whereas
the `k = 0` specialization of Theorem 3.6 yields `Nat.choose 0 0 - Nat.choose 0 0 = 0`. -/
theorem ballotSeqCount_zero_zero_zero : ballotSeqCount 0 0 0 = 1 :=
  ballotSeqCount_zero_zero 0

/-- Nonempty-sequence boundary counterexample at `k = 0`: `G_0(1, 0) = 1` (the single sequence
`[+1]` has partial sum `1 > 0`), whereas the `k = 0` specialization of Theorem 3.6 yields
`Nat.choose 1 0 - Nat.choose 1 0 = 0`. -/
theorem ballotSeqCount_zero_one_zero : ballotSeqCount 0 1 0 = 1 := by
  decide

/-- Disproof of Theorem 3.6 without the hypothesis `1 ≤ k`: at `k = 0, m = 1, n = 0` (and also
at `k = 0, m = 0, n = 0`), `ballotSeqCount 0 1 0 = 1` while the right-hand side equals `0`. -/
theorem not_theorem_3_6_at_zero :
    ¬ (∀ k m n : ℕ, n ≤ m + k →
      ballotSeqCount k m n =
        if n < k then Nat.choose (m + n) n
        else Nat.choose (m + n) n - Nat.choose (m + n) (n - k)) := by
  intro h
  have h1 := h 0 1 0 (by omega)
  rw [ballotSeqCount_zero_one_zero] at h1
  simp at h1

/-- Remark 3.7: `G_1(m, m)` equals the `m`-th Catalan number `catalan m`. -/
theorem ballotSeqCount_one_self_eq_catalan (m : ℕ) :
    ballotSeqCount 1 m m = catalan m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ballotSeqCount_zero_zero]
  · rw [ballotSeqCount_eq_of_pos le_rfl (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), ← two_mul]
    have hcat := succ_mul_catalan_eq_centralBinom m
    rw [Nat.centralBinom_eq_two_mul_choose] at hcat
    have hdiv : m * Nat.choose (2 * m) m = (m + 1) * Nat.choose (2 * m) (m - 1) := by
      have hsucc := Nat.choose_succ_right_eq (2 * m) (m - 1)
      have hsub : 2 * m - (m - 1) = m + 1 := by omega
      have hadd : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hsub, hadd] at hsucc
      linarith
    have hsub_id : (m + 1) * Nat.choose (2 * m) m - m * Nat.choose (2 * m) m =
        Nat.choose (2 * m) m := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    have hmul : (m + 1) * (Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)) =
        (m + 1) * catalan m := by
      rw [Nat.mul_sub, hcat, ← hdiv, hsub_id]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hmul

/-! ### First-Step Recurrence and Generalized Catalan Evaluation -/

private theorem trueCount_cast {M N : ℕ} (hMN : M = N) (w : Fin N → Bool) :
    trueCount (fun j : Fin M ↦ w ⟨j.1, hMN ▸ j.2⟩) = trueCount w := by
  subst hMN; rfl

private theorem prefixTrueCount_cast {M N : ℕ} (hMN : M = N) (w : Fin N → Bool)
    (i : Fin M) (i' : Fin N) (hi : i.1 = i'.1) :
    prefixTrueCount (fun j : Fin M ↦ w ⟨j.1, hMN ▸ j.2⟩) i = prefixTrueCount w i' := by
  subst hMN
  have : i = i' := Fin.ext hi
  subst this; rfl

private theorem prefixFalseCount_cast {M N : ℕ} (hMN : M = N) (w : Fin N → Bool)
    (i : Fin M) (i' : Fin N) (hi : i.1 = i'.1) :
    prefixFalseCount (fun j : Fin M ↦ w ⟨j.1, hMN ▸ j.2⟩) i = prefixFalseCount w i' := by
  subst hMN
  have : i = i' := Fin.ext hi
  subst this; rfl

private theorem trueCount_finCons {M : ℕ} (b0 : Bool) (v : Fin M → Bool) :
    trueCount (@Fin.cons M (fun _ ↦ Bool) b0 v) = (if b0 = true then 1 else 0) + trueCount v := by
  let s := (Finset.univ : Finset (Fin (M + 1))).filter
    (fun j ↦ @Fin.cons M (fun _ ↦ Bool) b0 v j = true)
  let sTail := ((Finset.univ : Finset (Fin M)).filter (fun t ↦ v t = true)).image Fin.succ
  have hsTail_card : sTail.card = trueCount v :=
    Finset.card_image_of_injective _ (Fin.succ_injective M)
  by_cases hb0 : b0 = true
  · have hunion : s = insert 0 sTail := by
      ext j
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp [s, hb0]
      · simp only [s, sTail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ,
          Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image]
        exact ⟨fun hvt ↦ ⟨t, hvt, rfl⟩, fun ⟨t', hvt', heq⟩ ↦ Fin.succ_injective M heq ▸ hvt'⟩
    have hnot : (0 : Fin (M + 1)) ∉ sTail := by simp [sTail, Fin.succ_ne_zero]
    rw [show trueCount (@Fin.cons M (fun _ ↦ Bool) b0 v) = s.card from rfl, hunion,
      Finset.card_insert_of_notMem hnot, hsTail_card]
    simp only [hb0, ↓reduceIte, Nat.add_comm]
  · have heq : s = sTail := by
      ext j
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp [s, sTail, hb0, Fin.succ_ne_zero]
      · simp only [s, sTail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ,
          Finset.mem_image]
        exact ⟨fun hvt ↦ ⟨t, hvt, rfl⟩, fun ⟨t', hvt', heq⟩ ↦ Fin.succ_injective M heq ▸ hvt'⟩
    rw [show trueCount (@Fin.cons M (fun _ ↦ Bool) b0 v) = s.card from rfl, heq, hsTail_card]
    simp [hb0]

private theorem card_filter_le_finCons_succ {M : ℕ} (b0 b : Bool) (v : Fin M → Bool) (i : Fin M) :
    ((Finset.univ : Finset (Fin (M + 1))).filter
      (fun j ↦ j.1 ≤ i.succ.1 ∧ @Fin.cons M (fun _ ↦ Bool) b0 v j = b)).card =
      (if b0 = b then 1 else 0) +
        ((Finset.univ : Finset (Fin M)).filter (fun t ↦ t.1 ≤ i.1 ∧ v t = b)).card := by
  let s := (Finset.univ : Finset (Fin (M + 1))).filter
    (fun j ↦ j.1 ≤ i.succ.1 ∧ @Fin.cons M (fun _ ↦ Bool) b0 v j = b)
  let sTail := ((Finset.univ : Finset (Fin M)).filter
    (fun t ↦ t.1 ≤ i.1 ∧ v t = b)).image Fin.succ
  have hsTail_card : sTail.card =
      ((Finset.univ : Finset (Fin M)).filter (fun t ↦ t.1 ≤ i.1 ∧ v t = b)).card :=
    Finset.card_image_of_injective _ (Fin.succ_injective M)
  by_cases hb0 : b0 = b
  · have hunion : s = insert 0 sTail := by
      ext j
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp [s, hb0]
      · simp only [s, sTail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ,
          Fin.val_succ, Nat.add_le_add_iff_right, Finset.mem_insert, Fin.succ_ne_zero, false_or,
          Finset.mem_image]
        exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨t', ht', heq⟩ ↦ Fin.succ_injective M heq ▸ ht'⟩
    have hnot : (0 : Fin (M + 1)) ∉ sTail := by simp [sTail, Fin.succ_ne_zero]
    rw [show s.card = (insert 0 sTail).card from congrArg Finset.card hunion,
      Finset.card_insert_of_notMem hnot, hsTail_card]
    simp only [hb0, ↓reduceIte, Nat.add_comm]
  · have heq : s = sTail := by
      ext j
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp [s, sTail, hb0, Fin.succ_ne_zero]
      · simp only [s, sTail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ,
          Fin.val_succ, Nat.add_le_add_iff_right, Finset.mem_image]
        exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨t', ht', heq⟩ ↦ Fin.succ_injective M heq ▸ ht'⟩
    rw [show s.card = sTail.card from congrArg Finset.card heq, hsTail_card]
    simp [hb0]

private theorem prefixTrueCount_finCons_succ {M : ℕ} (b0 : Bool) (v : Fin M → Bool) (i : Fin M) :
    prefixTrueCount (@Fin.cons M (fun _ ↦ Bool) b0 v) i.succ =
      (if b0 = true then 1 else 0) + prefixTrueCount v i :=
  card_filter_le_finCons_succ b0 true v i

private theorem prefixFalseCount_finCons_succ {M : ℕ} (b0 : Bool) (v : Fin M → Bool) (i : Fin M) :
    prefixFalseCount (@Fin.cons M (fun _ ↦ Bool) b0 v) i.succ =
      (if b0 = false then 1 else 0) + prefixFalseCount v i :=
  card_filter_le_finCons_succ b0 false v i

/-- First-step recurrence for `ballotSeqCount e a b` when `1 ≤ e` and `1 ≤ a + b`. -/
theorem ballotSeqCount_step {e a b : ℕ} (he : 1 ≤ e) (hab : 1 ≤ a + b) :
    ballotSeqCount e a b =
      (if 2 ≤ e ∧ 1 ≤ b then ballotSeqCount (e - 1) a (b - 1) else 0) +
      (if 1 ≤ a then ballotSeqCount (e + 1) (a - 1) b else 0) := by
  let S := ballotSeqSet e a b
  let S0 := S.filter (fun w ↦ w ⟨0, hab⟩ = false)
  let S1 := S.filter (fun w ↦ w ⟨0, hab⟩ = true)
  have hcard : S.card = S0.card + S1.card := by
    have h := card_filter_add_card_filter_not S (fun w ↦ w ⟨0, hab⟩)
    simp only [S0, S1] at h ⊢
    omega
  have hS0 : S0.card = if 2 ≤ e ∧ 1 ≤ b then ballotSeqCount (e - 1) a (b - 1) else 0 := by
    split_ifs with heb
    · obtain ⟨he2, hb⟩ := heb
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hb)
      have hb_sub : b'.succ - 1 = b' := rfl
      rw [hb_sub]
      have himg : S0 = (ballotSeqSet (e - 1) a b').image
          (fun v (j : Fin (a + b'.succ)) ↦
            @Fin.cons (a + b') (fun _ ↦ Bool) false v ⟨j.1, by have := j.2; omega⟩) := by
        ext w
        simp only [S0, S, ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hw_true, hw_pref⟩, hw0⟩
          let w' : Fin ((a + b') + 1) → Bool := fun j ↦ w ⟨j.1, by have := j.2; omega⟩
          have hw'_eq : @Fin.cons (a + b') (fun _ ↦ Bool) false (Fin.tail w') = w' := by
            have hw'0 : w' 0 = false := hw0
            rw [← hw'0]; exact Fin.cons_self_tail w'
          refine ⟨Fin.tail w', ⟨?_, ?_⟩, ?_⟩
          · have ht := trueCount_finCons false (Fin.tail w')
            rw [hw'_eq] at ht
            have htw : trueCount w' = trueCount w := trueCount_cast (by omega) w
            simp at ht; omega
          · intro i
            have hi_w := hw_pref ⟨i.1 + 1, by have := i.2; omega⟩
            have hpt := prefixTrueCount_finCons_succ false (Fin.tail w') i
            have hpf := prefixFalseCount_finCons_succ false (Fin.tail w') i
            rw [hw'_eq] at hpt hpf
            have hpt_eq : prefixTrueCount w' i.succ =
                prefixTrueCount w ⟨i.1 + 1, by have := i.2; omega⟩ :=
              prefixTrueCount_cast (by omega) w i.succ _ rfl
            have hpf_eq : prefixFalseCount w' i.succ =
                prefixFalseCount w ⟨i.1 + 1, by have := i.2; omega⟩ :=
              prefixFalseCount_cast (by omega) w i.succ _ rfl
            simp at hpt hpf; omega
          · ext j
            exact congrFun hw'_eq ⟨j.1, by have := j.2; omega⟩
        · rintro ⟨v, ⟨hv_true, hv_pref⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, by simp⟩
          · have ht := trueCount_finCons false v
            have htw : trueCount (fun j : Fin (a + b'.succ) ↦
                @Fin.cons (a + b') (fun _ ↦ Bool) false v ⟨j.1, by have := j.2; omega⟩) =
                trueCount (@Fin.cons (a + b') (fun _ ↦ Bool) false v) :=
              trueCount_cast (by omega) _
            simp at ht; omega
          · intro j
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · have hj_eq : j = ⟨0, hab⟩ := Fin.ext hj0
              rw [hj_eq, prefixTrueCount_zero _ hab, prefixFalseCount_zero _ hab]
              simp; omega
            · obtain ⟨tNat, htNat⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos)
              let t : Fin (a + b') := ⟨tNat, by have := j.2; omega⟩
              have hj_eq : j = ⟨t.1 + 1, by have := t.2; omega⟩ := Fin.ext htNat
              rw [hj_eq]
              have hpt := prefixTrueCount_finCons_succ false v t
              have hpf := prefixFalseCount_finCons_succ false v t
              have hpt_eq : prefixTrueCount (fun u : Fin (a + b'.succ) ↦
                  @Fin.cons (a + b') (fun _ ↦ Bool) false v ⟨u.1, by have := u.2; omega⟩)
                  ⟨t.1 + 1, by have := t.2; omega⟩ =
                  prefixTrueCount (@Fin.cons (a + b') (fun _ ↦ Bool) false v) t.succ :=
                prefixTrueCount_cast (by omega) _ _ t.succ rfl
              have hpf_eq : prefixFalseCount (fun u : Fin (a + b'.succ) ↦
                  @Fin.cons (a + b') (fun _ ↦ Bool) false v ⟨u.1, by have := u.2; omega⟩)
                  ⟨t.1 + 1, by have := t.2; omega⟩ =
                  prefixFalseCount (@Fin.cons (a + b') (fun _ ↦ Bool) false v) t.succ :=
                prefixFalseCount_cast (by omega) _ _ t.succ rfl
              have hi_v := hv_pref t
              simp at hpt hpf; omega
      rw [himg, Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
        funext t; exact congrFun h ⟨t.1 + 1, by have := t.2; omega⟩)]
      rfl
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [S0, S, ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_cases hb : 1 ≤ b
      · have he1 : e = 1 := by omega
        have h0 := hw.1.2 ⟨0, hab⟩
        rw [prefixFalseCount_zero w hab, prefixTrueCount_zero w hab] at h0
        simp [hw.2, he1] at h0
      · have hfalse1 : 1 ≤ falseCount w :=
          Finset.card_pos.mpr ⟨⟨0, hab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩
        have hsum := trueCount_add_falseCount w
        omega
  have hS1 : S1.card = if 1 ≤ a then ballotSeqCount (e + 1) (a - 1) b else 0 := by
    split_ifs with ha
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha)
      have ha_sub : a'.succ - 1 = a' := rfl
      rw [ha_sub]
      have himg : S1 = (ballotSeqSet (e + 1) a' b).image
          (fun v (j : Fin (a'.succ + b)) ↦
            @Fin.cons (a' + b) (fun _ ↦ Bool) true v ⟨j.1, by have := j.2; omega⟩) := by
        ext w
        simp only [S1, S, ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hw_true, hw_pref⟩, hw0⟩
          let w' : Fin ((a' + b) + 1) → Bool := fun j ↦ w ⟨j.1, by have := j.2; omega⟩
          have hw'_eq : @Fin.cons (a' + b) (fun _ ↦ Bool) true (Fin.tail w') = w' := by
            have hw'0 : w' 0 = true := hw0
            rw [← hw'0]; exact Fin.cons_self_tail w'
          refine ⟨Fin.tail w', ⟨?_, ?_⟩, ?_⟩
          · have ht := trueCount_finCons true (Fin.tail w')
            rw [hw'_eq] at ht
            have htw : trueCount w' = trueCount w := trueCount_cast (by omega) w
            simp at ht; omega
          · intro i
            have hi_w := hw_pref ⟨i.1 + 1, by have := i.2; omega⟩
            have hpt := prefixTrueCount_finCons_succ true (Fin.tail w') i
            have hpf := prefixFalseCount_finCons_succ true (Fin.tail w') i
            rw [hw'_eq] at hpt hpf
            have hpt_eq : prefixTrueCount w' i.succ =
                prefixTrueCount w ⟨i.1 + 1, by have := i.2; omega⟩ :=
              prefixTrueCount_cast (by omega) w i.succ _ rfl
            have hpf_eq : prefixFalseCount w' i.succ =
                prefixFalseCount w ⟨i.1 + 1, by have := i.2; omega⟩ :=
              prefixFalseCount_cast (by omega) w i.succ _ rfl
            simp at hpt hpf; omega
          · ext j
            exact congrFun hw'_eq ⟨j.1, by have := j.2; omega⟩
        · rintro ⟨v, ⟨hv_true, hv_pref⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, by simp⟩
          · have ht := trueCount_finCons true v
            have htw : trueCount (fun j : Fin (a'.succ + b) ↦
                @Fin.cons (a' + b) (fun _ ↦ Bool) true v ⟨j.1, by have := j.2; omega⟩) =
                trueCount (@Fin.cons (a' + b) (fun _ ↦ Bool) true v) :=
              trueCount_cast (by omega) _
            simp at ht; omega
          · intro j
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · have hj_eq : j = ⟨0, hab⟩ := Fin.ext hj0
              rw [hj_eq, prefixTrueCount_zero _ hab, prefixFalseCount_zero _ hab]
              simp
            · obtain ⟨tNat, htNat⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos)
              let t : Fin (a' + b) := ⟨tNat, by have := j.2; omega⟩
              have hj_eq : j = ⟨t.1 + 1, by have := t.2; omega⟩ := Fin.ext htNat
              rw [hj_eq]
              have hpt := prefixTrueCount_finCons_succ true v t
              have hpf := prefixFalseCount_finCons_succ true v t
              have hpt_eq : prefixTrueCount (fun u : Fin (a'.succ + b) ↦
                  @Fin.cons (a' + b) (fun _ ↦ Bool) true v ⟨u.1, by have := u.2; omega⟩)
                  ⟨t.1 + 1, by have := t.2; omega⟩ =
                  prefixTrueCount (@Fin.cons (a' + b) (fun _ ↦ Bool) true v) t.succ :=
                prefixTrueCount_cast (by omega) _ _ t.succ rfl
              have hpf_eq : prefixFalseCount (fun u : Fin (a'.succ + b) ↦
                  @Fin.cons (a' + b) (fun _ ↦ Bool) true v ⟨u.1, by have := u.2; omega⟩)
                  ⟨t.1 + 1, by have := t.2; omega⟩ =
                  prefixFalseCount (@Fin.cons (a' + b) (fun _ ↦ Bool) true v) t.succ :=
                prefixFalseCount_cast (by omega) _ _ t.succ rfl
              have hi_v := hv_pref t
              simp at hpt hpf; omega
      rw [himg, Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
        funext t; exact congrFun h ⟨t.1 + 1, by have := t.2; omega⟩)]
      rfl
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [S1, S, ballotSeqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have htrue1 : 1 ≤ trueCount w :=
        Finset.card_pos.mpr ⟨⟨0, hab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩
      omega
  rw [ballotSeqCount, hcard, hS0, hS1]

private theorem mul_ballotSeqCount_catalan_term {k m : ℕ} (hk : 1 ≤ k) :
    (2 * m + k) * ballotSeqCount k m (m + k - 1) = k * Nat.choose (2 * m + k) m := by
  have hle : m + k - 1 ≤ m + k := by omega
  rw [ballotSeqCount_eq_of_pos hk hle]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.ne_of_gt hk]
  · simp only [show ¬ (m + k - 1 < k) by omega, ↓reduceIte]
    have hsub1 : m + (m + k - 1) = 2 * m + k - 1 := by omega
    have hsub2 : m + k - 1 - k = m - 1 := by omega
    rw [hsub1, hsub2]
    have hadd_1 : 2 * m + k - 1 + 1 = 2 * m + k := by omega
    have h1 : (2 * m + k) * Nat.choose (2 * m + k - 1) (m + k - 1) =
        (m + k) * Nat.choose (2 * m + k) m := by
      have hsymm : Nat.choose (2 * m + k - 1) (m + k - 1) = Nat.choose (2 * m + k - 1) m := by
        rw [← Nat.choose_symm (by omega : m + k - 1 ≤ 2 * m + k - 1)]
        congr 1; omega
      rw [hsymm]
      have hsucc1 := Nat.choose_succ_right_eq (2 * m + k - 1) m
      have hsub_m : 2 * m + k - 1 - m = m + k - 1 := by omega
      rw [hsub_m] at hsucc1
      have hpas : Nat.choose (2 * m + k) (m + 1) =
          Nat.choose (2 * m + k - 1) m + Nat.choose (2 * m + k - 1) (m + 1) := by
        have hp := Nat.choose_succ_succ (2 * m + k - 1) m
        rwa [Nat.succ_eq_add_one, hadd_1, Nat.succ_eq_add_one] at hp
      have hsucc2 := Nat.choose_succ_right_eq (2 * m + k) m
      have hsub_m2 : 2 * m + k - m = m + k := by omega
      rw [hsub_m2, hpas] at hsucc2
      nlinarith
    have h2 : (2 * m + k) * Nat.choose (2 * m + k - 1) (m - 1) =
        m * Nat.choose (2 * m + k) m := by
      have hsucc := Nat.choose_succ_right_eq (2 * m + k - 1) (m - 1)
      have hsub_m : 2 * m + k - 1 - (m - 1) = m + k := by omega
      have hm_1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hsub_m, hm_1] at hsucc
      have hpas : Nat.choose (2 * m + k) m =
          Nat.choose (2 * m + k - 1) (m - 1) + Nat.choose (2 * m + k - 1) m := by
        have hp := Nat.choose_succ_succ (2 * m + k - 1) (m - 1)
        rwa [Nat.succ_eq_add_one, hadd_1, Nat.succ_eq_add_one, hm_1] at hp
      nlinarith
    rw [Nat.mul_sub, h1, h2]
    have hdistrib : (m + k) * Nat.choose (2 * m + k) m =
        m * Nat.choose (2 * m + k) m + k * Nat.choose (2 * m + k) m := by ring
    omega

/-- Exact divisibility for the generalized Catalan summand appearing in Theorem 3.8:
`(2 * m + k) ∣ k * Nat.choose (2 * m + k) m` whenever `1 ≤ k`. -/
theorem dvd_mul_choose_bonus {k m : ℕ} (hk : 1 ≤ k) :
    (2 * m + k) ∣ k * Nat.choose (2 * m + k) m :=
  ⟨ballotSeqCount k m (m + k - 1), (mul_ballotSeqCount_catalan_term hk).symm⟩

/-- Generalized Catalan evaluation for `G_k(m, m + k - 1)` when `1 ≤ k`. -/
theorem ballotSeqCount_catalan_term {k m : ℕ} (hk : 1 ≤ k) :
    ballotSeqCount k m (m + k - 1) = k * Nat.choose (2 * m + k) m / (2 * m + k) := by
  rw [← mul_ballotSeqCount_catalan_term hk, Nat.mul_div_cancel_left _ (by omega)]

/-- Rational-valued generalized Catalan identity for `G_k(m, m + k - 1)` when `1 ≤ k`, showing
that the integer division in `ballotSeqCount_catalan_term` is exact. -/
theorem ballotSeqCount_catalan_term_rat {k m : ℕ} (hk : 1 ≤ k) :
    (ballotSeqCount k m (m + k - 1) : ℚ) =
      ((k : ℚ) / (2 * m + k : ℚ)) * (Nat.choose (2 * m + k) m : ℚ) := by
  have hmul : ((2 * m + k : ℕ) : ℚ) * (ballotSeqCount k m (m + k - 1) : ℚ) =
      (k : ℚ) * (Nat.choose (2 * m + k) m : ℚ) := by
    exact_mod_cast mul_ballotSeqCount_catalan_term hk
  have hne : (2 * m + k : ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  push_cast at hmul
  linarith

end Papers.arxiv_2208_09576
