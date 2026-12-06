module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichDefs

/-!
# Definitions & Level-Color Characterization for Konan's `(5, 2)` Companion Identity

Combinatorial predicates (`IsKonanFiveTwoVerbatim`, `IsKonanFiveTwoOverpartition`,
`konanFiveTwoOverpartitions`), the `(k, t)` transition relation `konanLevelStep`, the `n = 10`
disproof of the verbatim un-gated statement (`konan_five_two_verbatim_false_at_ten`), and the
exact level-color characterization (`isKonanFiveTwoOverpartition_iff_distinct_levelStep`) for
Section 5 (`lines 441–456`) of Isaac Konan, *The arithmetical combinatorics of $k,l$-regular
partitions*, `arXiv:2207.12366`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition

/-! ### Verbatim Theorem 5.4 Predicate and Equivalence with `IsAABMuOverpartition` -/

/-- Verbatim frequency predicate from lines 445–454 of `main.tex`,
without head-triggering on lines 446–451. -/
def IsKonanFiveTwoVerbatim {n : ℕ} (x : Partition n × Finset ℕ) : Prop :=
  x ∈ overpartitions n ∧ (barredFreq x 1 = 0 ∧ barredFreq x 2 = 0) ∧
    (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) →
      unbarredFreq x i + barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
        barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) →
      unbarredFreq x i + barredFreq x (i - 1) + barredFreq x i + unbarredFreq x (i + 1) +
        barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 0 →
      unbarredFreq x i + unbarredFreq x (i + 1) + barredFreq x i + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
        barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
        unbarredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) →
      barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) + unbarredFreq x (i + 2) +
        barredFreq x (i + 2) + unbarredFreq x (i + 3) + barredFreq x (i + 3) +
        unbarredFreq x (i + 4) + barredFreq x (i + 4) + unbarredFreq x (i + 5) +
        barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 3 →
      barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
        unbarredFreq x (i + 5) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 0 →
      barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
        barredFreq x (i + 4) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i →
      unbarredFreq x (5 * i - 1) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
    (∀ i, 1 ≤ i →
      unbarredFreq x (5 * i - 2) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
    (∀ i, 2 ≤ i →
      unbarredFreq x (5 * i - 4) + barredFreq x (5 * i) + unbarredFreq x (5 * i + 5) ≤ 2)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsKonanFiveTwoVerbatim`. -/
theorem isKonanFiveTwoVerbatim_def {n : ℕ} (x : Partition n × Finset ℕ) :
    IsKonanFiveTwoVerbatim x ↔
      x ∈ overpartitions n ∧ (barredFreq x 1 = 0 ∧ barredFreq x 2 = 0) ∧
        (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) →
          unbarredFreq x i + barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) →
          unbarredFreq x i + barredFreq x (i - 1) + barredFreq x i + unbarredFreq x (i + 1) +
            barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 →
          unbarredFreq x i + unbarredFreq x (i + 1) + barredFreq x i + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
            unbarredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) →
          barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
            unbarredFreq x (i + 5) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 3 →
          barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
            unbarredFreq x (i + 5) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 →
          barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
            barredFreq x (i + 4) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i →
          unbarredFreq x (5 * i - 1) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
        (∀ i, 1 ≤ i →
          unbarredFreq x (5 * i - 2) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
        (∀ i, 2 ≤ i →
          unbarredFreq x (5 * i - 4) + barredFreq x (5 * i) + unbarredFreq x (5 * i + 5) ≤ 2) :=
  Iff.rfl

/-- Without head-triggering on lines 446–451, `IsKonanFiveTwoVerbatim` is equivalent to
`IsAABMuOverpartition` for every weight `n` and overpartition `x`. -/
theorem isKonanFiveTwoVerbatim_iff_isAABMuOverpartition {n : ℕ} (x : Partition n × Finset ℕ) :
    IsKonanFiveTwoVerbatim x ↔ IsAABMuOverpartition x := by
  rw [isKonanFiveTwoVerbatim_def, isAABMuOverpartition_def]
  constructor
  · rintro ⟨hmem, hb12, c23, c14, c0, c124, c3, c0', _, _, _⟩
    refine ⟨hmem, hb12, c23, c14, c0, c124, fun i hi hr ↦ ?_⟩
    rcases hr with hr0 | hr3
    · have ha := c0' i hi hr0
      have hb := c0 i hi hr0
      have hc := c0 (i + 5) (by omega) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at ha hb hc
      omega
    · have ha := c3 i hi hr3
      have hb := c23 i hi (Or.inr hr3)
      have hc := c124 (i + 4) (by omega) (Or.inr (Or.inl (by omega)))
      simp only [Nat.add_assoc, Nat.reduceAdd] at ha hb hc
      omega
  · rintro ⟨hmem, hb12, c23, c14, c0, c124, c03⟩
    refine ⟨hmem, hb12, c23, c14, c0, c124,
      fun i hi hr ↦ by have := c03 i hi (Or.inr hr); omega,
      fun i hi hr ↦ by have := c03 i hi (Or.inl hr); omega,
      fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := c14 (5 * i - 1) (by omega) (Or.inr (by omega))
      have h2 := c23 (5 * i + 3) (by omega) (Or.inr (by omega))
      simp only [Nat.add_assoc, Nat.reduceAdd] at h2
      omega
    · have h1 := c23 (5 * i - 2) (by omega) (Or.inr (by omega))
      have h2 := c23 (5 * i + 3) (by omega) (Or.inr (by omega))
      simp only [Nat.add_assoc, Nat.reduceAdd] at h2
      omega
    · have h1 := c14 (5 * i - 4) (by omega) (Or.inl (by omega))
      have h2 := c03 (5 * i) (by omega) (Or.inl (by omega))
      omega

/-- Computable decidability of `Papers.arxiv_2207_12366.IsKonanFiveTwoVerbatim`. -/
instance instDecidableIsKonanFiveTwoVerbatim {n : ℕ} (x : Partition n × Finset ℕ) :
    Decidable (IsKonanFiveTwoVerbatim x) :=
  decidable_of_iff' _ (isKonanFiveTwoVerbatim_iff_isAABMuOverpartition x)

/-- The `Finset` of overpartitions of `n` satisfying the verbatim frequency inequalities. -/
@[expose] def konanFiveTwoVerbatimOverpartitions (n : ℕ) : Finset (Partition n × Finset ℕ) :=
  (overpartitions n).filter IsKonanFiveTwoVerbatim

@[simp]
theorem mem_konanFiveTwoVerbatimOverpartitions {n : ℕ} {x : Partition n × Finset ℕ} :
    x ∈ konanFiveTwoVerbatimOverpartitions n ↔ x ∈ overpartitions n ∧ IsKonanFiveTwoVerbatim x :=
  Finset.mem_filter

/-- Exact count `(konanFiveTwoVerbatimOverpartitions 10).card = 6`. -/
theorem card_konanFiveTwoVerbatimOverpartitions_ten :
    (konanFiveTwoVerbatimOverpartitions 10).card = 6 := by
  have hcnt : (konanFiveTwoVerbatimOverpartitions 10).card =
      ((genDistinctLists 1 10).flatMap liftBoolMasks).countP
        (fun l ↦ l.all (fun a ↦ !(a.2 && (a.1 == 1 || a.1 == 2))) &&
          decide ((l.map toAABLevelColor).IsChain aabLevelStep)) := by
    refine card_overpartitions_filter_eq_countP IsKonanFiveTwoVerbatim
      (fun _ _ h ↦ (isDistinctOverpartition_iff.mp
        ((isKonanFiveTwoVerbatim_iff_isAABMuOverpartition _).mp h).isDistinctOverpartition).2)
      _ fun x ↦ ?_
    rw [isKonanFiveTwoVerbatim_iff_isAABMuOverpartition,
      isAABMuOverpartition_iff_distinct_levelStep]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact and_congr_left' (forall₂_congr fun a _ ↦ by cases a.2 <;> simp)
  rw [hcnt]; decide

/-- Disproof of the verbatim frequency statement at `n = 10` (`7 ≠ 6`). -/
theorem konan_five_two_verbatim_false_at_ten :
    (regularPartitions 10 5 2).card ≠ (konanFiveTwoVerbatimOverpartitions 10).card := by
  rw [card_regularPartitions_ten_five_two, card_konanFiveTwoVerbatimOverpartitions_ten]; decide

/-! ### Repaired Frequency Predicate and `(k, t)` Level-Color Characterization -/

/-- Repaired frequency predicate for Section 5 Theorem 5.4: overpartitions with
`f_{\overline{1}} = f_{\overline{2}} = 0`, head-triggered sliding windows for lines 446–451
(which imply `f_i + f_{\overline{i}} ≤ 1`, explicitly recorded here), and the three
triple-avoidance inequalities lines 452–454. -/
@[expose] def IsKonanFiveTwoOverpartition {n : ℕ} (x : Partition n × Finset ℕ) : Prop :=
  x ∈ overpartitions n ∧
    (∀ i, 1 ≤ i → unbarredFreq x i + barredFreq x i ≤ 1) ∧
    (barredFreq x 1 = 0 ∧ barredFreq x 2 = 0) ∧
    (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) → 1 ≤ unbarredFreq x i →
      unbarredFreq x i + barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
        barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) → 1 ≤ unbarredFreq x i →
      unbarredFreq x i + barredFreq x (i - 1) + barredFreq x i + unbarredFreq x (i + 1) +
        barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ unbarredFreq x i →
      unbarredFreq x i + unbarredFreq x (i + 1) + barredFreq x i + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
        barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
        unbarredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) → 1 ≤ barredFreq x i →
      barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) + unbarredFreq x (i + 2) +
        barredFreq x (i + 2) + unbarredFreq x (i + 3) + barredFreq x (i + 3) +
        unbarredFreq x (i + 4) + barredFreq x (i + 4) + unbarredFreq x (i + 5) +
        barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 3 → 1 ≤ barredFreq x i →
      barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
        unbarredFreq x (i + 5) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ barredFreq x i →
      barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
        barredFreq x (i + 4) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i →
      unbarredFreq x (5 * i - 1) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
    (∀ i, 1 ≤ i →
      unbarredFreq x (5 * i - 2) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
    (∀ i, 2 ≤ i →
      unbarredFreq x (5 * i - 4) + barredFreq x (5 * i) + unbarredFreq x (5 * i + 5) ≤ 2)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsKonanFiveTwoOverpartition`. -/
theorem isKonanFiveTwoOverpartition_def {n : ℕ} (x : Partition n × Finset ℕ) :
    IsKonanFiveTwoOverpartition x ↔
      x ∈ overpartitions n ∧
        (∀ i, 1 ≤ i → unbarredFreq x i + barredFreq x i ≤ 1) ∧
        (barredFreq x 1 = 0 ∧ barredFreq x 2 = 0) ∧
        (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) → 1 ≤ unbarredFreq x i →
          unbarredFreq x i + barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) → 1 ≤ unbarredFreq x i →
          unbarredFreq x i + barredFreq x (i - 1) + barredFreq x i + unbarredFreq x (i + 1) +
            barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ unbarredFreq x i →
          unbarredFreq x i + unbarredFreq x (i + 1) + barredFreq x i + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
            unbarredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) → 1 ≤ barredFreq x i →
          barredFreq x i + unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) + unbarredFreq x (i + 3) +
            barredFreq x (i + 3) + unbarredFreq x (i + 4) + barredFreq x (i + 4) +
            unbarredFreq x (i + 5) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 3 → 1 ≤ barredFreq x i →
          barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
            unbarredFreq x (i + 5) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ barredFreq x i →
          barredFreq x i + barredFreq x (i + 1) + unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) + unbarredFreq x (i + 4) +
            barredFreq x (i + 4) + unbarredFreq x (i + 6) + barredFreq x (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i →
          unbarredFreq x (5 * i - 1) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
        (∀ i, 1 ≤ i →
          unbarredFreq x (5 * i - 2) + barredFreq x (5 * i + 3) + barredFreq x (5 * i + 7) ≤ 2) ∧
        (∀ i, 2 ≤ i →
          unbarredFreq x (5 * i - 4) + barredFreq x (5 * i) + unbarredFreq x (5 * i + 5) ≤ 2) :=
  Iff.rfl

/-- Every overpartition satisfying `IsKonanFiveTwoOverpartition` is a distinct overpartition. -/
theorem IsKonanFiveTwoOverpartition.isDistinctOverpartition {n : ℕ}
    {x : Partition n × Finset ℕ} (hx : IsKonanFiveTwoOverpartition x) :
    IsDistinctOverpartition x := by
  refine isDistinctOverpartition_iff_freq.mpr ⟨hx.1, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [barredFreq_zero_of_mem hx.1]
  · exact hx.2.1 i hi

/-- The `(k, t)` transition step for `IsKonanFiveTwoOverpartition`, permitting `aabLevelStep` as
well as `(\overline{5k-7}, \overline{5k-3})` (`0 → 7` at same level) and `(\overline{5k-5}, 5k)`
(`4 → 2` at next level). -/
@[expose] def konanLevelStep (u v : ℕ × Fin 10) : Prop :=
  aabLevelStep u v ∨ (v.1 = u.1 ∧ u.2.1 = 0 ∧ v.2.1 = 7) ∨ (v.1 = u.1 + 1 ∧ u.2.1 = 4 ∧ v.2.1 = 2)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.konanLevelStep`. -/
theorem konanLevelStep_def (u v : ℕ × Fin 10) :
    konanLevelStep u v ↔
      aabLevelStep u v ∨
        (v.1 = u.1 ∧ u.2.1 = 0 ∧ v.2.1 = 7) ∨ (v.1 = u.1 + 1 ∧ u.2.1 = 4 ∧ v.2.1 = 2) :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.konanLevelStep`. -/
instance instDecidableRelKonanLevelStep : DecidableRel konanLevelStep :=
  fun u v ↦ inferInstanceAs <| Decidable (aabLevelStep u v ∨ _)

/-- Transitivity of `Papers.arxiv_2207_12366.konanLevelStep`. -/
theorem konanLevelStep_trans {u v w : ℕ × Fin 10} (huv : konanLevelStep u v)
    (hvw : konanLevelStep v w) : konanLevelStep u w := by
  have hv_ge : u.1 ≤ v.1 := by
    rcases huv with ha | ⟨h, _⟩ | ⟨h, _⟩ <;> [rcases ha with ha | ⟨ha, _⟩; skip; skip] <;> omega
  have hw_ge : v.1 ≤ w.1 := by
    rcases hvw with ha | ⟨h, _⟩ | ⟨h, _⟩ <;> [rcases ha with ha | ⟨ha, _⟩; skip; skip] <;> omega
  rcases huv with ha | ⟨hv1, hu0, hv7⟩ | ⟨hv1, hu4, hv2⟩
  · rcases hvw with hb | ⟨hw1, hv0, _⟩ | ⟨hw1, _, _⟩
    · exact Or.inl (aabLevelStep_trans ha hb)
    · have h2 : u.1 + 2 ≤ v.1 := by
        rcases ha with h2 | ⟨_, hcol⟩
        · exact h2
        · exfalso
          by_cases hp : aabIsPrimary u.2
          · simp only [hp] at hcol
            have hlt0 : u.2.1 ≤ v.2.1 := hcol
            rcases u with ⟨_, ⟨ut, hut⟩⟩
            dsimp only at hlt0 hp
            interval_cases ut <;> simp [aabIsPrimary_def] at hp <;> omega
          · simp only [hp] at hcol
            have hlt0 : u.2.1 < v.2.1 := hcol
            omega
      exact Or.inl (Or.inl (by omega))
    · have hv1' : u.1 + 1 ≤ v.1 := by rcases ha with h | ⟨h, _⟩ <;> omega
      exact Or.inl (Or.inl (by omega))
  · rcases hvw with hb | ⟨_, hv0, _⟩ | ⟨_, hv4, _⟩
    · rcases hb with h2 | ⟨hw1, hcol⟩
      · exact Or.inl (Or.inl (by omega))
      · have hp7 : aabIsPrimary v.2 = false := by
          rcases v with ⟨_, ⟨vt, hvt⟩⟩; dsimp only at hv7; subst hv7; simp [aabIsPrimary_def]
        rw [hp7] at hcol
        simp only [Bool.false_eq_true, ↓reduceIte] at hcol
        have hp0 : aabIsPrimary u.2 = false := by
          rcases u with ⟨_, ⟨ut, hut⟩⟩; dsimp only at hu0; subst hu0; simp [aabIsPrimary_def]
        have hlt : u.2 < w.2 := lt_trans (show u.2 < v.2 from by
          change u.2.1 < v.2.1; omega) hcol
        exact Or.inl (Or.inr ⟨by omega, by simp [hp0, hlt]⟩)
    · omega
    · omega
  · rcases hvw with hb | ⟨_, hv0, _⟩ | ⟨_, hv4, _⟩
    · have hw1 : v.1 + 1 ≤ w.1 := by rcases hb with h | ⟨h, _⟩ <;> omega
      exact Or.inl (Or.inl (by omega))
    · omega
    · omega

/-- Every `konanLevelStep` between valid `(k, t)` pairs strictly increases part size. -/
theorem fst_ofAABLevelColor_lt_of_konanLevelStep {u v : ℕ × Fin 10}
    (hu : if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1) (hstep : konanLevelStep u v) :
    (ofAABLevelColor u).1 < (ofAABLevelColor v).1 := by
  rcases hstep with ha | ⟨hv1, hu0, hv7⟩ | ⟨hv1, hu4, hv2⟩
  · exact fst_ofAABLevelColor_lt_of_step hu ha
  · have hnp : aabIsPrimary u.2 = false := by
      rcases u with ⟨_, ⟨ut, hut⟩⟩; dsimp only at hu0; subst hu0; simp [aabIsPrimary_def]
    simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hu
    rcases u with ⟨ku, ⟨tu, htu⟩⟩; rcases v with ⟨kv, ⟨tv, htv⟩⟩
    dsimp only at hu0 hv7 hv1 hu ⊢; subst hv1 hu0 hv7
    simp [ofAABLevelColor_def]; omega
  · have hnp : aabIsPrimary u.2 = false := by
      rcases u with ⟨_, ⟨ut, hut⟩⟩; dsimp only at hu4; subst hu4; simp [aabIsPrimary_def]
    simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hu
    rcases u with ⟨ku, ⟨tu, htu⟩⟩; rcases v with ⟨kv, ⟨tv, htv⟩⟩
    dsimp only at hu4 hv2 hv1 hu ⊢; subst hv1 hu4 hv2
    simp [ofAABLevelColor_def]; omega

private def kTrigFalse (r i : ℕ) : List (ℕ × Bool) :=
  match r with
  | 0 => [(i + 1, false), (i, true), (i + 1, true), (i + 2, false), (i + 2, true),
      (i + 3, false), (i + 3, true), (i + 4, false), (i + 4, true), (i + 5, false)]
  | 1 => [(i - 1, true), (i, true), (i + 1, false), (i + 1, true), (i + 2, false),
      (i + 2, true), (i + 3, false), (i + 3, true), (i + 4, false)]
  | 2 => [(i, true), (i + 1, false), (i + 1, true), (i + 2, false), (i + 2, true),
      (i + 3, false), (i + 3, true), (i + 4, false), (i + 4, true)]
  | 3 => [(i, true), (i + 1, false), (i + 1, true), (i + 2, false), (i + 2, true),
      (i + 3, false), (i + 3, true), (i + 4, false), (i + 4, true)]
  | _ => [(i - 1, true), (i, true), (i + 1, false), (i + 1, true), (i + 2, false),
      (i + 2, true), (i + 3, false), (i + 3, true), (i + 4, false)]

private def kTrigTrue (r i : ℕ) : List (ℕ × Bool) :=
  match r with
  | 0 => [(i + 1, true), (i + 2, false), (i + 2, true), (i + 3, false), (i + 3, true),
      (i + 4, false), (i + 4, true), (i + 6, false), (i + 5, true)]
  | 3 => [(i + 1, true), (i + 2, false), (i + 2, true), (i + 3, false), (i + 3, true),
      (i + 4, false), (i + 5, false), (i + 6, false), (i + 5, true)]
  | _ => [(i + 1, false), (i + 1, true), (i + 2, false), (i + 2, true), (i + 3, false),
      (i + 3, true), (i + 4, false), (i + 4, true), (i + 5, false), (i + 5, true)]

private def kTriggerTail (x : ℕ × Bool) : List (ℕ × Bool) :=
  if !x.2 then kTrigFalse (x.1 % 5) x.1 else kTrigTrue (x.1 % 5) x.1

private def memKTrigFalse (r i py : ℕ) (by_ : Bool) : Bool :=
  match r with
  | 0 => if by_ then Nat.ble i py && Nat.ble py (i + 4)
      else Nat.ble (i + 1) py && Nat.ble py (i + 5)
  | 1 => if by_ then Nat.ble (i - 1) py && Nat.ble py (i + 3)
      else Nat.ble (i + 1) py && Nat.ble py (i + 4)
  | 2 => if by_ then Nat.ble i py && Nat.ble py (i + 4)
      else Nat.ble (i + 1) py && Nat.ble py (i + 4)
  | 3 => if by_ then Nat.ble i py && Nat.ble py (i + 4)
      else Nat.ble (i + 1) py && Nat.ble py (i + 4)
  | _ => if by_ then Nat.ble (i - 1) py && Nat.ble py (i + 3)
      else Nat.ble (i + 1) py && Nat.ble py (i + 4)

private def memKTrigTrue (r i py : ℕ) (by_ : Bool) : Bool :=
  match r with
  | 0 => if by_ then (py == i + 1) || (py == i + 2) || (py == i + 3) ||
        (py == i + 4) || (py == i + 5)
      else (py == i + 2) || (py == i + 3) || (py == i + 4) || (py == i + 6)
  | 3 => if by_ then (py == i + 1) || (py == i + 2) || (py == i + 3) || (py == i + 5)
      else Nat.ble (i + 2) py && Nat.ble py (i + 6)
  | _ => Nat.ble (i + 1) py && Nat.ble py (i + 5)

private def memKTriggerTail (x y : ℕ × Bool) : Bool :=
  if !x.2 then memKTrigFalse (x.1 % 5) x.1 y.1 y.2 else memKTrigTrue (x.1 % 5) x.1 y.1 y.2

private def kPairForbidden (x y : ℕ × Bool) : Bool :=
  memKTriggerTail x y || memKTriggerTail y x

private theorem memKTriggerTail_iff (x y : ℕ × Bool) :
    memKTriggerTail x y = true ↔ y ∈ kTriggerTail x := by
  rcases x with ⟨i, bx⟩; rcases y with ⟨py, by_⟩
  have hmod : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  cases bx <;> cases by_ <;> rcases hmod with h | h | h | h | h
  all_goals
    rw [memKTriggerTail, kTriggerTail, h]
    clear h
    dsimp [memKTrigFalse, memKTrigTrue, kTrigFalse, kTrigTrue]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]; omega

private theorem kTriggerTail_bounds {x y : ℕ × Bool} (h : memKTriggerTail x y = true) :
    x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 6 := by
  obtain hy := (memKTriggerTail_iff x y).mp h
  rcases x with ⟨i, bx⟩; rcases y with ⟨py, by_⟩
  have hmod : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  cases bx <;> rcases hmod with h | h | h | h | h
  all_goals
    rw [kTriggerTail, h] at hy
    clear h
    dsimp [kTrigFalse, kTrigTrue] at hy
    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hy
    omega

private theorem step_iff_no_kPair_q0 :
    ∀ (r : Fin 5) (bx : Bool) (d : Fin 11) (by_ : Bool),
      let p1 := r.1; let p2 := p1 + 1 + d.1
      (0 < p1 → ¬ (bx = true ∧ (p1 = 1 ∨ p1 = 2)) →
        decide (konanLevelStep (toAABLevelColor (p1, bx)) (toAABLevelColor (p2, by_))) =
          !kPairForbidden (p1, bx) (p2, by_)) := by
  intro r bx; cases bx <;> revert r <;> decide

private theorem step_iff_no_kPair_q1 :
    ∀ (r : Fin 5) (bx : Bool) (d : Fin 11) (by_ : Bool),
      let p1 := 5 + r.1; let p2 := p1 + 1 + d.1
      decide (konanLevelStep (toAABLevelColor (p1, bx)) (toAABLevelColor (p2, by_))) =
        !kPairForbidden (p1, bx) (p2, by_) := by
  intro r bx; cases bx <;> revert r <;> decide

private theorem toAABLevelColor_shift5' (k p : ℕ) (b : Bool) :
    toAABLevelColor (5 * k + p, b) =
      ((toAABLevelColor (p, b)).1 + k, (toAABLevelColor (p, b)).2) := by
  have hmod : (5 * k + p) % 5 = p % 5 := by omega
  cases b <;> simp only [toAABLevelColor_def] <;> rw [hmod] <;> split_ifs <;>
    exact Prod.ext (by omega) rfl

private theorem kTriggerTail_shift5 (k : ℕ) (x : ℕ × Bool) (hx : 1 ≤ x.1) :
    kTriggerTail (5 * k + x.1, x.2) = (kTriggerTail x).map (fun z ↦ (5 * k + z.1, z.2)) := by
  rcases x with ⟨px, bx⟩
  dsimp only at hx ⊢
  have hmod : (5 * k + px) % 5 = px % 5 := by omega
  have hsub : 5 * k + px - 1 = 5 * k + (px - 1) := by omega
  have hr_cases : px % 5 = 0 ∨ px % 5 = 1 ∨ px % 5 = 2 ∨ px % 5 = 3 ∨ px % 5 = 4 := by omega
  cases bx <;> rcases hr_cases with hr | hr | hr | hr | hr
  all_goals
    have hmod' := hmod.trans hr
    rw [kTriggerTail, hmod', kTriggerTail, hr]
    clear hr hmod hmod'
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      kTrigFalse, kTrigTrue, List.map_cons, List.map_nil, hsub, add_assoc]

private theorem memKTriggerTail_shift5 (k : ℕ) (x y : ℕ × Bool) (hx : 1 ≤ x.1) :
    memKTriggerTail (5 * k + x.1, x.2) (5 * k + y.1, y.2) = memKTriggerTail x y := by
  rw [Bool.eq_iff_iff, memKTriggerTail_iff, memKTriggerTail_iff, kTriggerTail_shift5 k x hx]
  constructor
  · intro h
    obtain ⟨z, hz, hze⟩ := List.mem_map.mp h
    have h1 := congrArg Prod.fst hze
    have h2 := congrArg Prod.snd hze
    dsimp only at h1 h2
    rwa [show y = z from Prod.ext (by omega) h2.symm]
  · intro h
    exact List.mem_map_of_mem h

private theorem konanLevelStep_iff_no_kPairForbidden {x y : ℕ × Bool} (hx : 0 < x.1)
    (hlt : x.1 < y.1) (hvx : ¬ (x.2 = true ∧ (x.1 = 1 ∨ x.1 = 2)))
    (hvy : ¬ (y.2 = true ∧ (y.1 = 1 ∨ y.1 = 2))) :
    konanLevelStep (toAABLevelColor x) (toAABLevelColor y) ↔ kPairForbidden x y = false := by
  by_cases hd : 11 ≤ y.1 - (x.1 + 1)
  · have hst : konanLevelStep (toAABLevelColor x) (toAABLevelColor y) := by
      have hkx : 5 * (toAABLevelColor x).1 ≤ x.1 + 7 := by
        have heqx := (ofAABLevelColor_toAABLevelColor hx hvx).2
        rcases hkt : toAABLevelColor x with ⟨kx, ⟨tx, htx⟩⟩; rw [hkt] at heqx
        interval_cases tx <;> simp only [ofAABLevelColor_def] at heqx <;>
          have := congrArg Prod.fst heqx <;> dsimp at this <;> omega
      have hky : y.1 ≤ 5 * (toAABLevelColor y).1 - 1 := by
        have heqy := (ofAABLevelColor_toAABLevelColor (by omega) hvy).2
        rcases hkt : toAABLevelColor y with ⟨ky, ⟨ty, hty⟩⟩; rw [hkt] at heqy
        interval_cases tx : ty <;> subst tx <;> simp only [ofAABLevelColor_def] at heqy <;>
          have := congrArg Prod.fst heqy <;> dsimp at this <;> omega
      exact Or.inl (Or.inl (by omega))
    have hnf : kPairForbidden x y = false := Bool.eq_false_iff.mpr fun hf ↦ by
      rcases (Bool.or_eq_true _ _).mp hf with h1 | h2
      · have := kTriggerTail_bounds h1; omega
      · have := kTriggerTail_bounds h2; omega
    simp [hst, hnf]
  · push Not at hd
    let d : Fin 11 := ⟨y.1 - (x.1 + 1), hd⟩
    let r : Fin 5 := ⟨x.1 % 5, Nat.mod_lt _ (by decide)⟩
    have dec_iff {P : Prop} [Decidable P] {b : Bool} (h : decide P = !b) : P ↔ b = false := by
      cases hb : b <;> simpa [hb] using h
    rcases hq : x.1 / 5 with _ | q'
    · have hx_eq : x.1 = r.1 := by dsimp [r]; omega
      rw [show x = (r.1, x.2) from Prod.ext hx_eq rfl,
        show y = (r.1 + 1 + d.1, y.2) from Prod.ext (by dsimp [d]; omega) rfl]
      exact dec_iff (step_iff_no_kPair_q0 r x.2 d y.2 (by omega) (by simpa [hx_eq] using hvx))
    · let p1 := 5 + r.1; let p2 := p1 + 1 + d.1
      have hxk : x = (5 * q' + p1, x.2) := Prod.ext (by dsimp only [p1, r]; omega) rfl
      have hyk : y = (5 * q' + p2, y.2) := Prod.ext (by dsimp only [p1, p2, d, r]; omega) rfl
      have hst_eq : konanLevelStep (toAABLevelColor x) (toAABLevelColor y) ↔
          konanLevelStep (toAABLevelColor (p1, x.2)) (toAABLevelColor (p2, y.2)) := by
        rw [hxk, hyk, toAABLevelColor_shift5' q' p1, toAABLevelColor_shift5' q' p2]
        simp only [konanLevelStep, aabLevelStep_def]
        constructor <;> rintro ((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨by omega, h2⟩)
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      have hforb_eq : kPairForbidden x y = kPairForbidden (p1, x.2) (p2, y.2) := by
        rw [hxk, hyk]; dsimp only [kPairForbidden]
        rw [memKTriggerTail_shift5 q' (p1, x.2) (p2, y.2) (by dsimp [p1]; omega),
          memKTriggerTail_shift5 q' (p2, y.2) (p1, x.2) (by dsimp [p1, p2]; omega)]
      rw [hst_eq, hforb_eq]; exact dec_iff (step_iff_no_kPair_q1 r x.2 d y.2)

/-- Level-color characterization of `IsKonanFiveTwoOverpartition` on distinct overpartitions. -/
theorem isKonanFiveTwoOverpartition_iff_distinct_levelStep {n : ℕ}
    (x : {μ : Partition n × Finset ℕ // IsDistinctOverpartition μ}) :
    IsKonanFiveTwoOverpartition x.1 ↔
      (∀ a ∈ (distinctOverpartEquivList n x).1, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2))) ∧
        ((distinctOverpartEquivList n x).1.map toAABLevelColor).IsChain konanLevelStep ∧
        (∀ i, 1 ≤ i → ¬ ((5 * i - 1, false) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i + 3, true) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i + 7, true) ∈ (distinctOverpartEquivList n x).1)) ∧
        (∀ i, 1 ≤ i → ¬ ((5 * i - 2, false) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i + 3, true) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i + 7, true) ∈ (distinctOverpartEquivList n x).1)) ∧
        (∀ i, 2 ≤ i → ¬ ((5 * i - 4, false) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i, true) ∈ (distinctOverpartEquivList n x).1 ∧
          (5 * i + 5, false) ∈ (distinctOverpartEquivList n x).1)) := by
  have hl_pw := (distinctOverpartEquivList n x).2.1
  have hl_pos := (distinctOverpartEquivList n x).2.2.1
  have hx_mem : x.1 ∈ overpartitions n := (isDistinctOverpartition_iff.mp x.2).1
  have hdist_freq := (isDistinctOverpartition_iff_freq.mp x.2).2
  have hu := unbarredFreq_distinctOverpartEquivList x
  have hb := barredFreq_distinctOverpartEquivList x
  set l := (distinctOverpartEquivList n x).1
  have hnot_zero : (0, true) ∉ l := fun h ↦ by have := hl_pos (0, true) h; omega
  have hsum_zero {trig : ℕ × Bool} (htrig : trig ∈ l) (hnot : trig ∉ kTriggerTail trig) :
      ((kTriggerTail trig).map fun z ↦ if z ∈ l then 1 else 0).sum = 0 ↔
        ∀ z ∈ kTriggerTail trig, z ∉ l := by
    simp only [List.sum_eq_zero_iff, List.mem_map, forall_exists_index, and_imp]
    refine ⟨fun h z hz hzl ↦ by have := h 1 z hz (by simp [hzl]); omega,
      fun h v z hz hv ↦ by simp only [h z hz, ↓reduceIte] at hv; exact hv.symm⟩
  have htrig_not_mem (p : ℕ) (bp : Bool) (hp : 1 ≤ p) : (p, bp) ∉ kTriggerTail (p, bp) := by
    have hr : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    cases bp <;> rcases hr with hr | hr | hr | hr | hr
    all_goals
      rw [kTriggerTail, hr]; clear hr
      dsimp [kTrigFalse, kTrigTrue]
      simp [List.mem_cons, Prod.mk.injEq]
  rw [isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans, List.pairwise_map]
  have hwin_eq :
      ((∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) → 1 ≤ unbarredFreq x.1 i →
          unbarredFreq x.1 i + barredFreq x.1 i + unbarredFreq x.1 (i + 1) +
            barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) +
            unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) +
            barredFreq x.1 (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) → 1 ≤ unbarredFreq x.1 i →
          unbarredFreq x.1 i + barredFreq x.1 (i - 1) + barredFreq x.1 i +
            unbarredFreq x.1 (i + 1) + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
            barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
            unbarredFreq x.1 (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ unbarredFreq x.1 i →
          unbarredFreq x.1 i + unbarredFreq x.1 (i + 1) + barredFreq x.1 i +
            barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) +
            unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) +
            barredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) → 1 ≤ barredFreq x.1 i →
          barredFreq x.1 i + unbarredFreq x.1 (i + 1) + barredFreq x.1 (i + 1) +
            unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) +
            barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) + barredFreq x.1 (i + 4) +
            unbarredFreq x.1 (i + 5) + barredFreq x.1 (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 3 → 1 ≤ barredFreq x.1 i →
          barredFreq x.1 i + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
            barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
            unbarredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 5) + unbarredFreq x.1 (i + 6) +
            barredFreq x.1 (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 → 1 ≤ barredFreq x.1 i →
          barredFreq x.1 i + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
            barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
            unbarredFreq x.1 (i + 4) + barredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 6) +
            barredFreq x.1 (i + 5) ≤ 1)) ↔
      (∀ a ∈ l, ∀ b ∈ l, a.1 < b.1 → kPairForbidden a b = false) := by
    have hz0 : barredFreq x.1 0 = 0 := barredFreq_zero_of_mem hx_mem
    have htrigger_iff (a : ℕ × Bool) (ha : a ∈ l) :
        (∀ z ∈ kTriggerTail a, z ∉ l) ↔ match a with
          | (i, false) =>
            if i % 5 = 2 ∨ i % 5 = 3 then
              unbarredFreq x.1 i + barredFreq x.1 i + unbarredFreq x.1 (i + 1) +
                barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) +
                unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) +
                barredFreq x.1 (i + 4) ≤ 1
            else if i % 5 = 1 ∨ i % 5 = 4 then
              unbarredFreq x.1 i + barredFreq x.1 (i - 1) + barredFreq x.1 i +
                unbarredFreq x.1 (i + 1) + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
                barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
                unbarredFreq x.1 (i + 4) ≤ 1
            else
              unbarredFreq x.1 i + unbarredFreq x.1 (i + 1) + barredFreq x.1 i +
                barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) +
                unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) +
                barredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 5) ≤ 1
          | (i, true) =>
            if i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4 then
              barredFreq x.1 i + unbarredFreq x.1 (i + 1) + barredFreq x.1 (i + 1) +
                unbarredFreq x.1 (i + 2) + barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) +
                barredFreq x.1 (i + 3) + unbarredFreq x.1 (i + 4) + barredFreq x.1 (i + 4) +
                unbarredFreq x.1 (i + 5) + barredFreq x.1 (i + 5) ≤ 1
            else if i % 5 = 3 then
              barredFreq x.1 i + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
                barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
                unbarredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 5) + unbarredFreq x.1 (i + 6) +
                barredFreq x.1 (i + 5) ≤ 1
            else
              barredFreq x.1 i + barredFreq x.1 (i + 1) + unbarredFreq x.1 (i + 2) +
                barredFreq x.1 (i + 2) + unbarredFreq x.1 (i + 3) + barredFreq x.1 (i + 3) +
                unbarredFreq x.1 (i + 4) + barredFreq x.1 (i + 4) + unbarredFreq x.1 (i + 6) +
                barredFreq x.1 (i + 5) ≤ 1 := by
      rcases a with ⟨i, ba⟩
      have hi1 : 1 ≤ i := hl_pos (i, ba) ha
      rw [← hsum_zero ha (htrig_not_mem i ba hi1)]
      have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      cases ba
      · rcases hr with hr | hr | hr | hr | hr
        · have hne23 : ¬ (i % 5 = 2 ∨ i % 5 = 3) := by omega
          have hne14 : ¬ (i % 5 = 1 ∨ i % 5 = 4) := by omega
          rw [kTriggerTail, hr]; dsimp [kTrigFalse]
          simp only [hne23, hne14, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr hne23 hne14; omega
        · have hne23 : ¬ (i % 5 = 2 ∨ i % 5 = 3) := by omega
          have h14 : i % 5 = 1 ∨ i % 5 = 4 := Or.inl hr
          rw [kTriggerTail, hr]; dsimp [kTrigFalse]
          simp only [hne23, h14, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr hne23 h14; omega
        · have h23 : i % 5 = 2 ∨ i % 5 = 3 := Or.inl hr
          rw [kTriggerTail, hr]; dsimp [kTrigFalse]
          simp only [h23, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr h23; omega
        · have h23 : i % 5 = 2 ∨ i % 5 = 3 := Or.inr hr
          rw [kTriggerTail, hr]; dsimp [kTrigFalse]
          simp only [h23, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr h23; omega
        · have hne23 : ¬ (i % 5 = 2 ∨ i % 5 = 3) := by omega
          have h14 : i % 5 = 1 ∨ i % 5 = 4 := Or.inr hr
          rw [kTriggerTail, hr]; dsimp [kTrigFalse]
          simp only [hne23, h14, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr hne23 h14; omega
      · rcases hr with hr | hr | hr | hr | hr
        · have hne124 : ¬ (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) := by omega
          have hne3 : i % 5 ≠ 3 := by omega
          rw [kTriggerTail, hr]; dsimp [kTrigTrue]
          simp only [hne124, hne3, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr hne124 hne3; omega
        · have h124 : i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4 := Or.inl hr
          rw [kTriggerTail, hr]; dsimp [kTrigTrue]
          simp only [h124, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr h124; omega
        · have h124 : i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4 := Or.inr (Or.inl hr)
          rw [kTriggerTail, hr]; dsimp [kTrigTrue]
          simp only [h124, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr h124; omega
        · have hne124 : ¬ (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) := by omega
          rw [kTriggerTail, hr]; dsimp [kTrigTrue]
          simp only [hne124, ↓reduceIte]
          simp only [hr, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, hu, hb, ha]
          clear hr hne124; omega
        · have h124 : i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4 := Or.inr (Or.inr hr)
          rw [kTriggerTail, hr]; dsimp [kTrigTrue]
          simp only [h124, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, hu, hb, ha]
          clear hr h124; omega
    constructor
    · rintro ⟨w23, w14, w0, w124, w3, w0'⟩ a ha b hb' hab
      have hnt (a : ℕ × Bool) (ha : a ∈ l) : ∀ z ∈ kTriggerTail a, z ∉ l := by
        rcases a with ⟨i, ba⟩; have hi1 : 1 ≤ i := hl_pos (i, ba) ha
        cases ba
        · have hf1 : 1 ≤ unbarredFreq x.1 i := by rw [hu i]; simp [ha]
          refine (htrigger_iff (i, false) ha).mpr ?_
          dsimp only
          split_ifs with h1 h2
          · exact w23 i hi1 h1 hf1
          · exact w14 i hi1 h2 hf1
          · exact w0 i hi1 (by omega) hf1
        · have hf1 : 1 ≤ barredFreq x.1 i := by rw [hb i]; simp [ha]
          refine (htrigger_iff (i, true) ha).mpr ?_
          dsimp only
          split_ifs with h1 h2
          · exact w124 i hi1 h1 hf1
          · exact w3 i hi1 h2 hf1
          · exact w0' i hi1 (by omega) hf1
      exact Bool.eq_false_iff.mpr fun hf ↦ by
        rcases (Bool.or_eq_true _ _).mp hf with h1 | h2
        · exact hnt a ha b ((memKTriggerTail_iff a b).mp h1) hb'
        · exact hnt b hb' a ((memKTriggerTail_iff b a).mp h2) ha
    · intro hno
      have hnt (a : ℕ × Bool) (ha : a ∈ l) : ∀ z ∈ kTriggerTail a, z ∉ l := by
        intro z hz hzl
        rcases lt_trichotomy a.1 z.1 with hlt | heq | hgt
        · exact Bool.false_ne_true ((hno a ha z hzl hlt).symm.trans
            (Bool.or_eq_true _ _ |>.mpr (Or.inl ((memKTriggerTail_iff a z).mpr hz))))
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzl
          have hij : idx = j := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hl_pw idx j hidx hj h1) heq
            · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hl_pw j idx hj hidx h2) heq.symm
          subst hij
          exact htrig_not_mem _ _ (hl_pos _ ha) hz
        · exact Bool.false_ne_true ((hno z hzl a ha hgt).symm.trans
            (Bool.or_eq_true _ _ |>.mpr (Or.inr ((memKTriggerTail_iff a z).mpr hz))))
      refine ⟨fun i hi hr h1 ↦ ?_, fun i hi hr h1 ↦ ?_, fun i hi hr h1 ↦ ?_,
        fun i hi hr h1 ↦ ?_, fun i hi hr h1 ↦ ?_, fun i hi hr h1 ↦ ?_⟩
      · have ha : (i, false) ∈ l := by rw [hu i] at h1; by_contra hn; simp [hn] at h1
        simpa [hr] using (htrigger_iff (i, false) ha).mp (hnt _ ha)
      · have ha : (i, false) ∈ l := by rw [hu i] at h1; by_contra hn; simp [hn] at h1
        have hne : ¬ (i % 5 = 2 ∨ i % 5 = 3) := by omega
        simpa [hr, hne] using (htrigger_iff (i, false) ha).mp (hnt _ ha)
      · have ha : (i, false) ∈ l := by rw [hu i] at h1; by_contra hn; simp [hn] at h1
        have hne1 : ¬ (i % 5 = 2 ∨ i % 5 = 3) := by omega
        have hne2 : ¬ (i % 5 = 1 ∨ i % 5 = 4) := by omega
        simpa [hne1, hne2] using (htrigger_iff (i, false) ha).mp (hnt _ ha)
      · have ha : (i, true) ∈ l := by rw [hb i] at h1; by_contra hn; simp [hn] at h1
        simpa [hr] using (htrigger_iff (i, true) ha).mp (hnt _ ha)
      · have ha : (i, true) ∈ l := by rw [hb i] at h1; by_contra hn; simp [hn] at h1
        have hne : ¬ (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) := by omega
        simpa [hr, hne] using (htrigger_iff (i, true) ha).mp (hnt _ ha)
      · have ha : (i, true) ∈ l := by rw [hb i] at h1; by_contra hn; simp [hn] at h1
        have hne1 : ¬ (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) := by omega
        have hne2 : ¬ (i % 5 = 3) := by omega
        simpa [hne1, hne2] using (htrigger_iff (i, true) ha).mp (hnt _ ha)
  have h12_eq : (barredFreq x.1 1 = 0 ∧ barredFreq x.1 2 = 0) ↔
      ∀ a ∈ l, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2)) := by
    rw [hb 1, hb 2]; constructor
    · rintro ⟨h1, h2⟩ ⟨p, b⟩ hm ⟨rfl, rfl | rfl⟩
      · simp only [hm, ↓reduceIte, one_ne_zero] at h1
      · simp only [hm, ↓reduceIte, one_ne_zero] at h2
    · intro hv
      simp [show (1, true) ∉ l from fun h ↦ hv _ h ⟨rfl, Or.inl rfl⟩,
        show (2, true) ∉ l from fun h ↦ hv _ h ⟨rfl, Or.inr rfl⟩]
  have h3a_eq :
      (∀ i, 1 ≤ i → unbarredFreq x.1 (5 * i - 1) + barredFreq x.1 (5 * i + 3) +
          barredFreq x.1 (5 * i + 7) ≤ 2) ↔
      (∀ i, 1 ≤ i → ¬ ((5 * i - 1, false) ∈ l ∧ (5 * i + 3, true) ∈ l ∧ (5 * i + 7, true) ∈ l)) :=
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ by
      rw [hu, hb, hb]
      by_cases h1 : (5 * i - 1, false) ∈ l <;>
        by_cases h2 : (5 * i + 3, true) ∈ l <;>
        by_cases h3 : (5 * i + 7, true) ∈ l <;> simp [h1, h2, h3]
  have h3b_eq :
      (∀ i, 1 ≤ i → unbarredFreq x.1 (5 * i - 2) + barredFreq x.1 (5 * i + 3) +
          barredFreq x.1 (5 * i + 7) ≤ 2) ↔
      (∀ i, 1 ≤ i → ¬ ((5 * i - 2, false) ∈ l ∧ (5 * i + 3, true) ∈ l ∧ (5 * i + 7, true) ∈ l)) :=
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ by
      rw [hu, hb, hb]
      by_cases h1 : (5 * i - 2, false) ∈ l <;>
        by_cases h2 : (5 * i + 3, true) ∈ l <;>
        by_cases h3 : (5 * i + 7, true) ∈ l <;> simp [h1, h2, h3]
  have h3c_eq :
      (∀ i, 2 ≤ i → unbarredFreq x.1 (5 * i - 4) + barredFreq x.1 (5 * i) +
          unbarredFreq x.1 (5 * i + 5) ≤ 2) ↔
      (∀ i, 2 ≤ i → ¬ ((5 * i - 4, false) ∈ l ∧ (5 * i, true) ∈ l ∧ (5 * i + 5, false) ∈ l)) :=
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ by
      rw [hu, hb, hu]
      by_cases h1 : (5 * i - 4, false) ∈ l <;>
        by_cases h2 : (5 * i, true) ∈ l <;>
        by_cases h3 : (5 * i + 5, false) ∈ l <;> simp [h1, h2, h3]
  rw [isKonanFiveTwoOverpartition_def]
  constructor
  · rintro ⟨_, _, hb12, w23, w14, w0, w124, w3, w0', t1, t2, t3⟩
    have hv := h12_eq.mp hb12
    have hno := hwin_eq.mp ⟨w23, w14, w0, w124, w3, w0'⟩
    refine ⟨hv, List.pairwise_iff_getElem.mpr fun idx j hidx hj hij ↦ ?_,
      h3a_eq.mp t1, h3b_eq.mp t2, h3c_eq.mp t3⟩
    have ha := List.getElem_mem hidx; have hb' := List.getElem_mem hj
    have hlt := List.pairwise_iff_getElem.mp hl_pw idx j hidx hj hij
    exact (konanLevelStep_iff_no_kPairForbidden (hl_pos _ ha) hlt (hv _ ha) (hv _ hb')).mpr
      (hno _ ha _ hb' hlt)
  · rintro ⟨hv, hpw, t1, t2, t3⟩
    have hno : ∀ a ∈ l, ∀ b ∈ l, a.1 < b.1 → kPairForbidden a b = false := by
      intro a ha b hb' hab
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      rw [List.pairwise_iff_getElem] at hl_pw hpw
      have hij : idx < j := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
        · exact Nat.lt_irrefl _ hab
        · exact Nat.lt_asymm hab (hl_pw j idx hj hidx hji)
      exact (konanLevelStep_iff_no_kPairForbidden (hl_pos _ ha) hab (hv _ ha) (hv _ hb')).mp
        (hpw idx j hidx hj hij)
    obtain ⟨w23, w14, w0, w124, w3, w0'⟩ := hwin_eq.mpr hno
    exact ⟨hx_mem, fun i _ ↦ hdist_freq i, h12_eq.mpr hv, w23, w14, w0, w124, w3, w0',
      h3a_eq.mpr t1, h3b_eq.mpr t2, h3c_eq.mpr t3⟩

private def konanLevelStepBool (u v : ℕ × Fin 10) : Bool :=
  Nat.ble (u.1 + 2) v.1 ||
    (v.1 == u.1 + 1 &&
      (if aabIsPrimary u.2 then Nat.ble u.2.1 v.2.1 else Nat.ble (u.2.1 + 1) v.2.1)) ||
    (v.1 == u.1 && u.2.1 == 0 && v.2.1 == 7) ||
    (v.1 == u.1 + 1 && u.2.1 == 4 && v.2.1 == 2)

private theorem konanLevelStepBool_eq (u v : ℕ × Fin 10) :
    konanLevelStepBool u v = true ↔ konanLevelStep u v := by
  simp only [konanLevelStepBool, konanLevelStep, aabLevelStep_def, Bool.or_eq_true,
    Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
  cases aabIsPrimary u.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq, or_assoc, and_assoc]
  · rw [Fin.lt_def]; constructor <;> intro h <;> omega
  · rw [Fin.le_def]

private def isChainKonanBool : List (ℕ × Fin 10) → Bool
  | [] => true
  | [_] => true
  | u :: v :: t => konanLevelStepBool u v && isChainKonanBool (v :: t)

private theorem isChainKonanBool_eq :
    ∀ l : List (ℕ × Fin 10), isChainKonanBool l = true ↔ l.IsChain konanLevelStep
  | [] => by simp [isChainKonanBool]
  | [_] => by simp [isChainKonanBool]
  | u :: v :: t => by
    rw [isChainKonanBool, Bool.and_eq_true, List.isChain_cons_cons, konanLevelStepBool_eq,
      isChainKonanBool_eq (v :: t)]

private theorem list_elem_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    l.elem a = false ↔ a ∉ l := by
  simp

private theorem list_elem_eq_true_iff {α : Type*} [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    l.elem a = true ↔ a ∈ l := by
  simp

/-- Computable decidability of `Papers.arxiv_2207_12366.IsKonanFiveTwoOverpartition`. -/
instance instDecidableIsKonanFiveTwoOverpartition {n : ℕ} (x : Partition n × Finset ℕ) :
    Decidable (IsKonanFiveTwoOverpartition x) :=
  if hμ : IsDistinctOverpartition x then
    let l := (distinctOverpartEquivList n ⟨x, hμ⟩).1
    have hle : ∀ a ∈ l, a.1 ≤ n := fun a ha ↦ by
      have hs : (l.map Prod.fst).sum = n := (distinctOverpartEquivList n ⟨x, hμ⟩).2.2.2
      exact (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans_eq hs
    have b1 : (∀ i, 1 ≤ i → ¬ ((5 * i - 1, false) ∈ l ∧ (5 * i + 3, true) ∈ l ∧
        (5 * i + 7, true) ∈ l)) ↔
        ∀ i : Fin (n + 1), 1 ≤ i.1 → ¬ (l.elem (5 * i.1 - 1, false) = true ∧
          l.elem (5 * i.1 + 3, true) = true ∧ l.elem (5 * i.1 + 7, true) = true) := by
      simp only [list_elem_eq_true_iff]
      exact ⟨fun h i hi ↦ h i.1 hi, fun h i hi ⟨h1, h2, h3⟩ ↦
        if hin : i ≤ n then h ⟨i, Nat.lt_succ_of_le hin⟩ hi ⟨h1, h2, h3⟩
        else by have := hle _ h2; omega⟩
    have b2 : (∀ i, 1 ≤ i → ¬ ((5 * i - 2, false) ∈ l ∧ (5 * i + 3, true) ∈ l ∧
        (5 * i + 7, true) ∈ l)) ↔
        ∀ i : Fin (n + 1), 1 ≤ i.1 → ¬ (l.elem (5 * i.1 - 2, false) = true ∧
          l.elem (5 * i.1 + 3, true) = true ∧ l.elem (5 * i.1 + 7, true) = true) := by
      simp only [list_elem_eq_true_iff]
      exact ⟨fun h i hi ↦ h i.1 hi, fun h i hi ⟨h1, h2, h3⟩ ↦
        if hin : i ≤ n then h ⟨i, Nat.lt_succ_of_le hin⟩ hi ⟨h1, h2, h3⟩
        else by have := hle _ h2; omega⟩
    have b3 : (∀ i, 2 ≤ i → ¬ ((5 * i - 4, false) ∈ l ∧ (5 * i, true) ∈ l ∧
        (5 * i + 5, false) ∈ l)) ↔
        ∀ i : Fin (n + 1), 2 ≤ i.1 → ¬ (l.elem (5 * i.1 - 4, false) = true ∧
          l.elem (5 * i.1, true) = true ∧ l.elem (5 * i.1 + 5, false) = true) := by
      simp only [list_elem_eq_true_iff]
      exact ⟨fun h i hi ↦ h i.1 hi, fun h i hi ⟨h1, h2, h3⟩ ↦
        if hin : i ≤ n then h ⟨i, Nat.lt_succ_of_le hin⟩ hi ⟨h1, h2, h3⟩
        else by have := hle _ h2; omega⟩
    have d1 : Decidable (∀ a ∈ l, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2))) := inferInstance
    have d2 : Decidable ((l.map toAABLevelColor).IsChain konanLevelStep) := inferInstance
    have d3 : Decidable (∀ i : Fin (n + 1), 1 ≤ i.1 →
        ¬ (l.elem (5 * i.1 - 1, false) = true ∧ l.elem (5 * i.1 + 3, true) = true ∧
          l.elem (5 * i.1 + 7, true) = true)) :=
      inferInstance
    have d4 : Decidable (∀ i : Fin (n + 1), 1 ≤ i.1 →
        ¬ (l.elem (5 * i.1 - 2, false) = true ∧ l.elem (5 * i.1 + 3, true) = true ∧
          l.elem (5 * i.1 + 7, true) = true)) :=
      inferInstance
    have d5 : Decidable (∀ i : Fin (n + 1), 2 ≤ i.1 →
        ¬ (l.elem (5 * i.1 - 4, false) = true ∧ l.elem (5 * i.1, true) = true ∧
          l.elem (5 * i.1 + 5, false) = true)) :=
      inferInstance
    have hiff := (isKonanFiveTwoOverpartition_iff_distinct_levelStep ⟨x, hμ⟩).trans
      (and_congr_right' (and_congr_right' (and_congr b1 (and_congr b2 b3))))
    let dec := @instDecidableAnd _ _ d1 (@instDecidableAnd _ _ d2
      (@instDecidableAnd _ _ d3 (@instDecidableAnd _ _ d4 d5)))
    match dec with
    | isTrue h => isTrue (hiff.mpr h)
    | isFalse h => isFalse (fun hx ↦ h (hiff.mp hx))
  else isFalse fun h ↦ hμ h.isDistinctOverpartition

/-- The `Finset` of overpartitions of `n` satisfying `IsKonanFiveTwoOverpartition`. -/
@[expose] def konanFiveTwoOverpartitions (n : ℕ) : Finset (Partition n × Finset ℕ) :=
  (overpartitions n).filter IsKonanFiveTwoOverpartition

@[simp]
theorem mem_konanFiveTwoOverpartitions {n : ℕ} {x : Partition n × Finset ℕ} :
    x ∈ konanFiveTwoOverpartitions n ↔ x ∈ overpartitions n ∧ IsKonanFiveTwoOverpartition x :=
  Finset.mem_filter

private def isKonanFiveTwoListBool (l : List (ℕ × Bool)) : Bool :=
  l.all (fun a ↦ !(a.2 && (a.1 == 1 || a.1 == 2))) &&
    isChainKonanBool (l.map toAABLevelColor) &&
    ((List.range 10).map (· + 1)).all (fun i ↦
      !(l.elem (5 * i - 1, false) && l.elem (5 * i + 3, true) && l.elem (5 * i + 7, true)) &&
      !(l.elem (5 * i - 2, false) && l.elem (5 * i + 3, true) && l.elem (5 * i + 7, true))) &&
    ((List.range 9).map (· + 2)).all (fun i ↦
      !(l.elem (5 * i - 4, false) && l.elem (5 * i, true) && l.elem (5 * i + 5, false)))

/-- Repaired count matches `7` at `n = 10`, with `\overline{3} + \overline{7}` valid in
`konanFiveTwoOverpartitions 10` but invalid under `IsKonanFiveTwoVerbatim`. -/
theorem konan_five_two_repaired_ten_count_and_counterexample :
    (konanFiveTwoOverpartitions 10).card = 7 ∧
      let μ37 := ofOverpartList 10 [(3, true), (7, true)] (by decide) rfl
      IsKonanFiveTwoOverpartition μ37 ∧ ¬ IsKonanFiveTwoVerbatim μ37 := by
  have hcard : (konanFiveTwoOverpartitions 10).card = 7 := by
    have hcnt : (konanFiveTwoOverpartitions 10).card =
        ((genDistinctLists 1 10).flatMap liftBoolMasks).countP isKonanFiveTwoListBool := by
      refine card_overpartitions_filter_eq_countP IsKonanFiveTwoOverpartition
        (fun _ _ h ↦ (isDistinctOverpartition_iff.mp h.isDistinctOverpartition).2)
        isKonanFiveTwoListBool fun x ↦ ?_
      rw [isKonanFiveTwoOverpartition_iff_distinct_levelStep]
      set l := (distinctOverpartEquivList 10 x).1
      have hle : ∀ a ∈ l, a.1 ≤ 10 := fun a ha ↦
        (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans_eq
          (distinctOverpartEquivList 10 x).2.2.2
      simp only [isKonanFiveTwoListBool, Bool.and_eq_true, List.all_eq_true, isChainKonanBool_eq,
        List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Bool.not_eq_true', Bool.and_eq_false_iff, list_elem_eq_false_iff, and_assoc]
      constructor
      · rintro ⟨hv, hch, h3a, h3b, h3c⟩
        refine ⟨fun a ha ↦ ?_, hch, fun r hr ↦ ⟨?_, ?_⟩, fun r hr ↦ ?_⟩
        · have h12 := hv a ha
          rcases a with ⟨a1, a2⟩; cases a2 <;> simp_all
        · by_cases h1 : (5 * (r + 1) - 1, false) ∈ l
          · by_cases h2 : (5 * (r + 1) + 3, true) ∈ l
            · exact Or.inr (fun h3 ↦ h3a (r + 1) (by omega) ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        · by_cases h1 : (5 * (r + 1) - 2, false) ∈ l
          · by_cases h2 : (5 * (r + 1) + 3, true) ∈ l
            · exact Or.inr (fun h3 ↦ h3b (r + 1) (by omega) ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        · by_cases h1 : (5 * (r + 2) - 4, false) ∈ l
          · by_cases h2 : (5 * (r + 2), true) ∈ l
            · exact Or.inr (fun h3 ↦ h3c (r + 2) (by omega) ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
      · rintro ⟨hv, hch, h3ab, h3c⟩
        refine ⟨fun a ha ↦ ?_, hch, fun i hi ⟨h1, h2, h3⟩ ↦ ?_,
          fun i hi ⟨h1, h2, h3⟩ ↦ ?_, fun i hi ⟨h1, h2, h3⟩ ↦ ?_⟩
        · have h12 := hv a ha
          rcases a with ⟨a1, a2⟩; cases a2 <;> simp_all
        · by_cases hin : i ≤ 10
          · rcases (h3ab (i - 1) (by omega)).1 with (hc | hc) | hc
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h1)
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h2)
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h3)
          · have := hle _ h2; omega
        · by_cases hin : i ≤ 10
          · rcases (h3ab (i - 1) (by omega)).2 with (hc | hc) | hc
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h1)
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h2)
            · exact hc (by simpa [Nat.sub_add_cancel hi] using h3)
          · have := hle _ h2; omega
        · by_cases hin : i ≤ 10
          · rcases h3c (i - 2) (by omega) with (hc | hc) | hc
            · exact hc (by simpa [show i - 2 + 2 = i by omega] using h1)
            · exact hc (by simpa [show i - 2 + 2 = i by omega] using h2)
            · exact hc (by simpa [show i - 2 + 2 = i by omega] using h3)
          · have := hle _ h2; omega
    rw [hcnt]; decide
  refine ⟨hcard, ?_⟩
  have hpw37 : ([(3, true), (7, true)] : List (ℕ × Bool)).Pairwise (fun a b ↦ a.1 < b.1) := by
    decide
  have hpos37 : ∀ a ∈ ([(3, true), (7, true)] : List (ℕ × Bool)), 0 < a.1 := by decide
  have hsum37 : (([(3, true), (7, true)] : List (ℕ × Bool)).map Prod.fst).sum = 10 := by decide
  let sub37 := (distinctOverpartEquivList 10).symm ⟨[(3, true), (7, true)], hpw37, hpos37, hsum37⟩
  have hl37 : (distinctOverpartEquivList 10 sub37).1 = [(3, true), (7, true)] :=
    congrArg Subtype.val ((distinctOverpartEquivList 10).apply_symm_apply _)
  have hk_sub37 : IsKonanFiveTwoOverpartition sub37.1 := by
    rw [isKonanFiveTwoOverpartition_iff_distinct_levelStep sub37, hl37]
    refine ⟨by decide, ?_, fun i _ h ↦ ?_, fun i _ h ↦ ?_, fun i _ h ↦ ?_⟩
    · simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · simp at h
    · simp at h
    · simp at h
  have hnv_sub37 : ¬ IsKonanFiveTwoVerbatim sub37.1 := by
    intro hv
    have h3 := (isKonanFiveTwoVerbatim_def _).mp hv |>.2.2.1 3 (by decide) (Or.inr rfl)
    have hf3 : barredFreq sub37.1 3 = 1 := by
      rw [barredFreq_distinctOverpartEquivList sub37 3, hl37]; simp
    have hf7 : barredFreq sub37.1 7 = 1 := by
      rw [barredFreq_distinctOverpartEquivList sub37 7, hl37]; simp
    simp only [Nat.reduceAdd] at h3
    omega
  change IsKonanFiveTwoOverpartition sub37.1 ∧ ¬ IsKonanFiveTwoVerbatim sub37.1
  exact ⟨hk_sub37, hnv_sub37⟩

end Papers.arxiv_2207_12366
