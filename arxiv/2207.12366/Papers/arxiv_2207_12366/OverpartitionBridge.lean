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

public import PaperLib.Combinatorics.Overpartition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Overpartition Frequency Bridge and Distinct-List Enumeration

List constructors, barred/unbarred part-frequency functions, canonical equivalences between distinct
partitions/overpartitions and strictly increasing lists, and exact small-`n` list generators for
Isaac Konan's *The arithmetical combinatorics of $k,l$-regular partitions*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2207_12366.ofNatList`, `Papers.arxiv_2207_12366.ofOverpartList`,
  `Papers.arxiv_2207_12366.mem_overpartitions_ofOverpartList`: explicit list constructors for
  `Nat.Partition` and `Nat.Partition.overpartitions`.
- `Papers.arxiv_2207_12366.barredFreq`, `Papers.arxiv_2207_12366.unbarredFreq`,
  `Papers.arxiv_2207_12366.unbarredFreq_add_barredFreq_of_mem`,
  `Papers.arxiv_2207_12366.sum_freq_eq_card_parts`,
  `Papers.arxiv_2207_12366.sum_freq_mul_eq_self`, `Papers.arxiv_2207_12366.eq_of_freq_eq`:
  overpartition frequency sequences `(f_i, f_{\overline{i}})` and uniqueness from frequencies.
- `Papers.arxiv_2207_12366.distinctsEquivList`,
  `Papers.arxiv_2207_12366.count_eq_one_iff_mem_distinctsEquivList`: canonical equivalence
  between distinct partitions of `n` and strictly increasing lists of positive integers summing to
  `n`.
- `Papers.arxiv_2207_12366.IsDistinctOverpartition`,
  `Papers.arxiv_2207_12366.isDistinctOverpartition_iff_freq`,
  `Papers.arxiv_2207_12366.distinctOverpartEquivList`,
  `Papers.arxiv_2207_12366.unbarredFreq_distinctOverpartEquivList`,
  `Papers.arxiv_2207_12366.barredFreq_distinctOverpartEquivList`,
  `Papers.arxiv_2207_12366.card_parts_eq_length_distinctOverpartEquivList`: equivalence between
  distinct overpartitions and strictly increasing tagged lists `List (ℕ × Bool)`.
- `Papers.arxiv_2207_12366.genDistinctListsAux`, `Papers.arxiv_2207_12366.genDistinctLists`,
  `Papers.arxiv_2207_12366.liftBoolMasks`, `Papers.arxiv_2207_12366.nodup_genDistinctLists`,
  `Papers.arxiv_2207_12366.mem_genDistinctLists`,
  `Papers.arxiv_2207_12366.nodup_liftBoolMasks`,
  `Papers.arxiv_2207_12366.mem_liftBoolMasks_flatMap`,
  `Papers.arxiv_2207_12366.nodup_genDistinctOverpartLists`,
  `Papers.arxiv_2207_12366.card_distincts_filter_eq_countP`,
  `Papers.arxiv_2207_12366.card_overpartitions_filter_eq_countP`: exact duplicate-free list
  enumeration and counting bridge for small weights.
- `Papers.arxiv_2207_12366.exists_isDistinctOverpartition_and_not_four`,
  `Papers.arxiv_2207_12366.length_genDistinctLists_four`: non-vacuity and exact enumeration
  witnesses.

## Source correspondence

Source file: `main.tex`:
- Section 5 (`\label{sec:conclusion}`, lines 408–456): overpartition frequency functions
  `f_i` (`unbarredFreq`) and `f_{\overline{i}} \in \{0, 1\}` (`barredFreq`), sum of frequencies,
  and frequency-uniqueness / bounded-support properties used in Schur-, Alladi-, and
  Alladi–Andrews–Berkovich-type overpartition conditions.
- Sections 3 and 5: strictly increasing list
  encodings and exact finite-list generators for distinct partitions and distinct overpartitions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat.Partition

/-! ### Private List and Multiset Helpers -/

private theorem card_toFinset_filter_eq_countP {α : Type*} [DecidableEq α] (L : List α)
    (hnd : L.Nodup) (q : α → Bool) :
    (L.toFinset.filter fun a ↦ q a = true).card = L.countP q := by
  have hfin : L.toFinset.filter (fun a ↦ q a = true) = (L.filter q).toFinset := by
    ext a
    simp
  rw [hfin, List.toFinset_card_of_nodup (hnd.filter q), List.countP_eq_length_filter]

/-! ### List Constructors for Partitions and Overpartitions -/

/-- Construct a `Nat.Partition n` from a list `l` of positive natural numbers summing to `n`. -/
@[expose] def ofNatList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

/-- Definitional characterization of `Papers.arxiv_2207_12366.ofNatList`. -/
theorem ofNatList_def (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    ofNatList n l hl hs =
      ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩ :=
  rfl

@[simp]
theorem ofNatList_parts (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    (ofNatList n l hl hs).parts = l :=
  rfl

/-- Construct a pair `(p, S) : Nat.Partition n × Finset ℕ` from a list of `(part, overlined?)`
pairs whose first coordinates are positive and sum to `n`. -/
@[expose] def ofOverpartList (n : ℕ) (l : List (ℕ × Bool)) (hl : ∀ a ∈ l, 0 < a.1)
    (hs : (l.map Prod.fst).sum = n) : Nat.Partition n × Finset ℕ :=
  (ofNatList n (l.map Prod.fst) (fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hl b hb) hs,
   ((l.filter Prod.snd).map Prod.fst).toFinset)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.ofOverpartList`. -/
theorem ofOverpartList_def (n : ℕ) (l : List (ℕ × Bool)) (hl : ∀ a ∈ l, 0 < a.1)
    (hs : (l.map Prod.fst).sum = n) :
    ofOverpartList n l hl hs =
      (ofNatList n (l.map Prod.fst) (fun a ha ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact hl b hb) hs,
       ((l.filter Prod.snd).map Prod.fst).toFinset) :=
  rfl

@[simp]
theorem ofOverpartList_fst_parts (n : ℕ) (l : List (ℕ × Bool)) (hl : ∀ a ∈ l, 0 < a.1)
    (hs : (l.map Prod.fst).sum = n) :
    (ofOverpartList n l hl hs).1.parts = l.map Prod.fst :=
  rfl

@[simp]
theorem ofOverpartList_snd (n : ℕ) (l : List (ℕ × Bool)) (hl : ∀ a ∈ l, 0 < a.1)
    (hs : (l.map Prod.fst).sum = n) :
    (ofOverpartList n l hl hs).2 = ((l.filter Prod.snd).map Prod.fst).toFinset :=
  rfl

/-- Every tagged list of positive parts summing to `n` produces an element of
`Nat.Partition.overpartitions n`. -/
theorem mem_overpartitions_ofOverpartList (n : ℕ) (l : List (ℕ × Bool))
    (hl : ∀ a ∈ l, 0 < a.1) (hs : (l.map Prod.fst).sum = n) :
    ofOverpartList n l hl hs ∈ overpartitions n := by
  rw [mem_overpartitions, isOverpartition_iff]
  intro a ha
  simp only [ofOverpartList_snd, List.mem_toFinset, List.mem_map, List.mem_filter,
    ofOverpartList_fst_parts, Multiset.mem_toFinset, Multiset.mem_coe] at ha ⊢
  obtain ⟨b, ⟨hb, _hbsnd⟩, rfl⟩ := ha
  exact ⟨b, hb, rfl⟩

/-! ### Overpartition Frequency Functions -/

/-- The overlined (barred) frequency `f_{\overline{i}} ∈ {0, 1}` of part size `i` in an
overpartition `x = (p, S)`. -/
@[expose] def barredFreq {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ x.2 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2207_12366.barredFreq`. -/
theorem barredFreq_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) :
    barredFreq x i = if i ∈ x.2 then 1 else 0 :=
  rfl

/-- The non-overlined (unbarred) frequency `f_i` of part size `i` in an overpartition `x = (p, S)`,
defined as `p.parts.count i - barredFreq x i`. -/
@[expose] def unbarredFreq {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) : ℕ :=
  x.1.parts.count i - barredFreq x i

/-- Definitional unfolding of `Papers.arxiv_2207_12366.unbarredFreq`. -/
theorem unbarredFreq_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) :
    unbarredFreq x i = x.1.parts.count i - barredFreq x i :=
  rfl

@[simp]
theorem barredFreq_zero_of_mem {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) : barredFreq x 0 = 0 := by
  have hs : x.2 ⊆ x.1.parts.toFinset := isOverpartition_iff.mp (mem_overpartitions.mp hx)
  have hnot : (0 : ℕ) ∉ x.2 := fun h0 ↦
    Nat.lt_irrefl 0 (x.1.parts_pos (Multiset.mem_toFinset.mp (hs h0)))
  rw [barredFreq_def, ite_eq_right hnot]

@[simp]
theorem unbarredFreq_zero {n : ℕ} (x : Nat.Partition n × Finset ℕ) : unbarredFreq x 0 = 0 := by
  rw [unbarredFreq_def, count_parts_zero, Nat.zero_sub]

/-- Every overlined frequency `barredFreq x i` is at most `1`. -/
theorem barredFreq_le_one {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) :
    barredFreq x i ≤ 1 := by
  rw [barredFreq_def]
  split_ifs <;> decide

/-- Characterization of `barredFreq x i = 1` as membership in the overlined set `x.2`. -/
theorem barredFreq_eq_one_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) :
    barredFreq x i = 1 ↔ i ∈ x.2 := by
  rw [barredFreq_def]
  split_ifs with hi <;> simp [hi]

/-- Characterization of `barredFreq x i = 0` as non-membership in the overlined set `x.2`. -/
theorem barredFreq_eq_zero_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (i : ℕ) :
    barredFreq x i = 0 ↔ i ∉ x.2 := by
  rw [barredFreq_def]
  split_ifs with hi <;> simp [hi]

/-- For a genuine overpartition `x ∈ overpartitions n`, the unbarred and barred frequencies of `i`
sum to the total multiplicity of `i` in `x.1.parts`. -/
theorem unbarredFreq_add_barredFreq_of_mem {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) (i : ℕ) :
    unbarredFreq x i + barredFreq x i = x.1.parts.count i := by
  have hs : x.2 ⊆ x.1.parts.toFinset := isOverpartition_iff.mp (mem_overpartitions.mp hx)
  rw [unbarredFreq_def, barredFreq_def]
  by_cases hi : i ∈ x.2
  · have hpos : 1 ≤ x.1.parts.count i :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hs hi))
    simp only [hi, ↓reduceIte]
    omega
  · simp only [hi, ↓reduceIte, tsub_zero, add_zero]

/-- Summing `unbarredFreq x i + barredFreq x i` over `i ∈ [1, N]` for `n ≤ N` recovers the total
number of parts `x.1.parts.card`. -/
theorem sum_freq_eq_card_parts {n N : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) (hN : n ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, (unbarredFreq x i + barredFreq x i) = x.1.parts.card := by
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, (unbarredFreq x i + barredFreq x i) =
        ∑ i ∈ Finset.Icc 1 N, x.1.parts.count i :=
    Finset.sum_congr rfl fun i _hi ↦ unbarredFreq_add_barredFreq_of_mem hx i
  have hsub : x.1.parts.toFinset ⊆ Finset.Icc 1 N := by
    intro i hi
    have him : i ∈ x.1.parts := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨x.1.parts_pos him, (le_of_mem_parts him).trans hN⟩
  rw [hsum, ← Multiset.toFinset_sum_count_eq x.1.parts]
  refine (Finset.sum_subset hsub fun i _hi hnot ↦ ?_).symm
  exact Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hnot)

/-- Summing `(unbarredFreq x i + barredFreq x i) * i` over `i ∈ [1, N]` for `n ≤ N` recovers the
weight `n`. -/
theorem sum_freq_mul_eq_self {n N : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) (hN : n ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, (unbarredFreq x i + barredFreq x i) * i = n := by
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, (unbarredFreq x i + barredFreq x i) * i =
        ∑ i ∈ Finset.Icc 1 N, x.1.parts.count i * i :=
    Finset.sum_congr rfl fun i _hi ↦ by rw [unbarredFreq_add_barredFreq_of_mem hx i]
  have hsub : x.1.parts.toFinset ⊆ Finset.Icc 1 N := by
    intro i hi
    have him : i ∈ x.1.parts := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨x.1.parts_pos him, (le_of_mem_parts him).trans hN⟩
  have hparts : ∑ i ∈ x.1.parts.toFinset, x.1.parts.count i * i = n := by
    simpa [smul_eq_mul, x.1.parts_sum] using (Finset.sum_multiset_count x.1.parts).symm
  rw [hsum]
  calc ∑ i ∈ Finset.Icc 1 N, x.1.parts.count i * i
      = ∑ i ∈ x.1.parts.toFinset, x.1.parts.count i * i := by
        refine (Finset.sum_subset hsub fun i _hi hnot ↦ ?_).symm
        rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hnot), zero_mul]
    _ = n := hparts

/-- Two overpartitions in `overpartitions n` with identical unbarred and barred frequency sequences
are equal. -/
theorem eq_of_freq_eq {n : ℕ} {x y : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) (hy : y ∈ overpartitions n)
    (hu : ∀ i, unbarredFreq x i = unbarredFreq y i)
    (hb : ∀ i, barredFreq x i = barredFreq y i) : x = y := by
  refine Prod.ext (Nat.Partition.ext (parts_eq_of_count_succ fun k ↦ ?_))
    (Finset.ext fun i ↦ ?_)
  · rw [← unbarredFreq_add_barredFreq_of_mem hx (k + 1),
      ← unbarredFreq_add_barredFreq_of_mem hy (k + 1), hu (k + 1), hb (k + 1)]
  · rw [← barredFreq_eq_one_iff x i, ← barredFreq_eq_one_iff y i, hb i]

/-- For an overpartition of `n`, every part size `i > n` has barred frequency `0`. -/
theorem barredFreq_eq_zero_of_lt {n i : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ overpartitions n) (hi : n < i) : barredFreq x i = 0 := by
  have hs : x.2 ⊆ x.1.parts.toFinset := isOverpartition_iff.mp (mem_overpartitions.mp hx)
  have hnot : i ∉ x.2 := fun hmem ↦
    Nat.not_le_of_gt hi (le_of_mem_parts (Multiset.mem_toFinset.mp (hs hmem)))
  rw [barredFreq_def, ite_eq_right hnot]

/-- For any pair `(p, S) : Nat.Partition n × Finset ℕ`, every `i > n` has unbarred frequency `0`. -/
theorem unbarredFreq_eq_zero_of_lt {n i : ℕ} (x : Nat.Partition n × Finset ℕ) (hi : n < i) :
    unbarredFreq x i = 0 := by
  have hnot : i ∉ x.1.parts := fun hmem ↦ Nat.not_le_of_gt hi (le_of_mem_parts hmem)
  rw [unbarredFreq_def, Multiset.count_eq_zero_of_notMem hnot, Nat.zero_sub]

/-! ### Distinct Partitions and Strictly Increasing Lists -/

/-- Canonical bijection between distinct partitions of `n` and strictly increasing lists of positive
natural numbers summing to `n`. -/
@[expose] def distinctsEquivList (n : ℕ) :
    {p : Nat.Partition n // p ∈ distincts n} ≃
      {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n} where
  toFun p :=
    have hnd : (p.1.parts.sort (· ≤ ·)).Nodup := by
      have hp : p.1.parts.Nodup := by
        simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using p.2
      rw [← Multiset.coe_nodup, Multiset.sort_eq]
      exact hp
    ⟨p.1.parts.sort (· ≤ ·),
      ((Multiset.pairwise_sort p.1.parts (· ≤ ·)).and hnd).imp fun {a b} h ↦
        lt_of_le_of_ne h.1 h.2,
      fun a ha ↦ p.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp ha),
      by rw [← Multiset.sum_coe, Multiset.sort_eq, p.1.parts_sum]⟩
  invFun l :=
    ⟨ofNatList n l.1 l.2.2.1 l.2.2.2, by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, ofNatList_parts,
        Multiset.coe_nodup]
      exact l.2.1.imp Nat.ne_of_lt⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.sort_eq p.1.parts (· ≤ ·)))
  right_inv l := by
    refine Subtype.ext ?_
    dsimp only
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l.1 : Multiset ℕ) (· ≤ ·))).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (l.2.1.imp Nat.le_of_lt)

@[simp]
theorem distinctsEquivList_apply_val (n : ℕ) (p : {p : Nat.Partition n // p ∈ distincts n}) :
    (distinctsEquivList n p).1 = p.1.parts.sort (· ≤ ·) :=
  rfl

@[simp]
theorem distinctsEquivList_symm_apply_parts (n : ℕ)
    (l : {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n}) :
    ((distinctsEquivList n).symm l).1.parts = l.1 :=
  rfl

/-- In a distinct partition `p`, part `i` occurs with multiplicity `1` if and only if `i` belongs
to the strictly increasing list `(distinctsEquivList n p).1`. -/
theorem count_eq_one_iff_mem_distinctsEquivList {n : ℕ}
    (p : {p : Nat.Partition n // p ∈ distincts n}) (i : ℕ) :
    p.1.parts.count i = 1 ↔ i ∈ (distinctsEquivList n p).1 := by
  have hnd : p.1.parts.Nodup := by
    simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using p.2
  rw [distinctsEquivList_apply_val, Multiset.mem_sort]
  constructor
  · intro h
    exact Multiset.count_pos.mp (by omega)
  · intro h
    exact Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd i) (Multiset.count_pos.mpr h)

/-! ### Distinct Overpartitions and Tagged Strictly Increasing Lists -/

/-- A pair `x = (p, S)` is a distinct overpartition of `n` if `x ∈ overpartitions n` and `p` has
distinct parts (`p ∈ distincts n`). -/
@[expose] def IsDistinctOverpartition {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  x ∈ overpartitions n ∧ x.1 ∈ distincts n

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsDistinctOverpartition`. -/
theorem isDistinctOverpartition_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsDistinctOverpartition x ↔ x ∈ overpartitions n ∧ x.1 ∈ distincts n :=
  Iff.rfl

@[simp, grind =]
theorem isDistinctOverpartition_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsDistinctOverpartition x ↔ x ∈ overpartitions n ∧ x.1 ∈ distincts n :=
  Iff.rfl

/-- Decidability of `Papers.arxiv_2207_12366.IsDistinctOverpartition`. -/
instance instDecidableIsDistinctOverpartition {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (IsDistinctOverpartition x) :=
  inferInstanceAs (Decidable (x ∈ overpartitions n ∧ x.1 ∈ distincts n))

/-- An overpartition `x` is a distinct overpartition if and only if `x ∈ overpartitions n` and
every part size `i` has combined frequency `unbarredFreq x i + barredFreq x i ≤ 1`. -/
theorem isDistinctOverpartition_iff_freq {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsDistinctOverpartition x ↔
      x ∈ overpartitions n ∧ ∀ i, unbarredFreq x i + barredFreq x i ≤ 1 := by
  rw [isDistinctOverpartition_iff, and_congr_right_iff]
  intro hx
  simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.nodup_iff_count_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [unbarredFreq_add_barredFreq_of_mem hx i]

/-- Canonical bijection between distinct overpartitions of `n` and strictly increasing lists of
tagged positive parts `(part, overlined?) : ℕ × Bool` whose first coordinates sum to `n`. -/
@[expose] def distinctOverpartEquivList (n : ℕ) :
    {x : Nat.Partition n × Finset ℕ // IsDistinctOverpartition x} ≃
      {l : List (ℕ × Bool) //
        l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n} where
  toFun x :=
    have hx := isDistinctOverpartition_iff.mp x.2
    let s := (distinctsEquivList n ⟨x.1.1, hx.2⟩).1
    have hs_pw : s.Pairwise (· < ·) := (distinctsEquivList n ⟨x.1.1, hx.2⟩).2.1
    have hs_pos : ∀ a ∈ s, 0 < a := (distinctsEquivList n ⟨x.1.1, hx.2⟩).2.2.1
    have hs_sum : s.sum = n := (distinctsEquivList n ⟨x.1.1, hx.2⟩).2.2.2
    ⟨s.map fun i ↦ (i, decide (i ∈ x.1.2)),
      List.pairwise_map.mpr hs_pw,
      fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        exact hs_pos i hi,
      by
        rw [List.map_map]
        change (s.map id).sum = n
        rw [List.map_id, hs_sum]⟩
  invFun l :=
    ⟨ofOverpartList n l.1 l.2.2.1 l.2.2.2,
      isDistinctOverpartition_iff.mpr
        ⟨mem_overpartitions_ofOverpartList n l.1 l.2.2.1 l.2.2.2, by
          simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
            ofOverpartList_fst_parts, Multiset.coe_nodup]
          exact (List.pairwise_map.mpr l.2.1).imp Nat.ne_of_lt⟩⟩
  left_inv x := by
    have hx := isDistinctOverpartition_iff.mp x.2
    have hS : x.1.2 ⊆ x.1.1.parts.toFinset := isOverpartition_iff.mp (mem_overpartitions.mp hx.1)
    refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) (Finset.ext fun i ↦ ?_))
    · dsimp
      simp only [List.map_map, Function.comp_def, List.map_id', Multiset.sort_eq]
    · dsimp
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Multiset.mem_sort]
      constructor
      · rintro ⟨⟨j, b⟩, ⟨⟨k, hk, hjk⟩, hb⟩, rfl⟩
        have hk' := Prod.mk.inj hjk
        exact hk'.1 ▸ of_decide_eq_true (hk'.2.trans hb)
      · intro hi
        exact ⟨(i, true), ⟨⟨i, Multiset.mem_toFinset.mp (hS hi), by simp [hi]⟩, rfl⟩, rfl⟩
  right_inv l := by
    refine Subtype.ext ?_
    dsimp only
    have hsort : ((l.1.map Prod.fst : List ℕ) : Multiset ℕ).sort (· ≤ ·) = l.1.map Prod.fst :=
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq ((l.1.map Prod.fst : List ℕ) : Multiset ℕ)
        (· ≤ ·))).eq_of_pairwise' (Multiset.pairwise_sort _ _)
          ((List.pairwise_map.mpr l.2.1).imp Nat.le_of_lt)
    change ((ofOverpartList n l.1 l.2.2.1 l.2.2.2).1.parts.sort (· ≤ ·)).map
        (fun i ↦ (i, decide (i ∈ (ofOverpartList n l.1 l.2.2.1 l.2.2.2).2))) = l.1
    rw [ofOverpartList_fst_parts, hsort, List.map_map]
    conv_rhs => rw [← List.map_id l.1]
    refine List.map_congr_left fun a ha ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    refine Prod.ext rfl ?_
    dsimp only
    have hpair : ∀ (ls : List (ℕ × Bool)), ls.Pairwise (fun u v ↦ u.1 < v.1) →
        ∀ {c b : ℕ × Bool}, c ∈ ls → b ∈ ls → c.1 = b.1 → c = b := by
      intro ls hls
      induction ls with
      | nil => intro c b hc; simp at hc
      | cons x t ih =>
        rw [List.pairwise_cons] at hls
        intro c b hc hb' hfst
        rcases List.mem_cons.mp hc with rfl | hc' <;>
          rcases List.mem_cons.mp hb' with rfl | hb''
        · rfl
        · exfalso; exact Nat.ne_of_lt (hls.1 b hb'') hfst
        · exfalso; exact Nat.ne_of_lt (hls.1 c hc') hfst.symm
        · exact ih hls.2 hc' hb'' hfst
    cases hb : a.2
    · rw [decide_eq_false_iff_not, ofOverpartList_snd]
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      rintro ⟨c, ⟨hc, hcsnd⟩, hcfst⟩
      have hca : c = a := hpair l.1 l.2.1 hc ha hcfst
      subst hca
      rw [hb] at hcsnd
      exact Bool.false_ne_true hcsnd
    · rw [decide_eq_true_eq, ofOverpartList_snd]
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨ha, hb⟩, rfl⟩

@[simp]
theorem distinctOverpartEquivList_apply_val (n : ℕ)
    (x : {x : Nat.Partition n × Finset ℕ // IsDistinctOverpartition x}) :
    (distinctOverpartEquivList n x).1 =
      (x.1.1.parts.sort (· ≤ ·)).map fun i ↦ (i, decide (i ∈ x.1.2)) :=
  rfl

@[simp]
theorem distinctOverpartEquivList_symm_apply (n : ℕ)
    (l : {l : List (ℕ × Bool) //
      l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n}) :
    ((distinctOverpartEquivList n).symm l).1 = ofOverpartList n l.1 l.2.2.1 l.2.2.2 :=
  rfl

/-- Under `distinctOverpartEquivList`, the barred frequency of `i` is `1` if and only if
`(i, true)` appears in the tagged list. -/
theorem barredFreq_distinctOverpartEquivList {n : ℕ}
    (x : {x // IsDistinctOverpartition x}) (i : ℕ) :
    barredFreq x.1 i = if (i, true) ∈ (distinctOverpartEquivList n x).1 then 1 else 0 := by
  have hx := isDistinctOverpartition_iff.mp x.2
  have hS : x.1.2 ⊆ x.1.1.parts.toFinset := isOverpartition_iff.mp (mem_overpartitions.mp hx.1)
  have hmem : (i, true) ∈ (distinctOverpartEquivList n x).1 ↔ i ∈ x.1.2 := by
    simp only [distinctOverpartEquivList_apply_val, List.mem_map, Multiset.mem_sort]
    constructor
    · rintro ⟨j, hj, hji⟩
      have h' := Prod.mk.inj hji
      exact h'.1 ▸ of_decide_eq_true h'.2
    · intro hi
      exact ⟨i, Multiset.mem_toFinset.mp (hS hi), by simp [hi]⟩
  rw [barredFreq_def, if_congr hmem rfl rfl]

/-- Under `distinctOverpartEquivList`, the unbarred frequency of `i` is `1` if and only if
`(i, false)` appears in the tagged list. -/
theorem unbarredFreq_distinctOverpartEquivList {n : ℕ}
    (x : {x // IsDistinctOverpartition x}) (i : ℕ) :
    unbarredFreq x.1 i = if (i, false) ∈ (distinctOverpartEquivList n x).1 then 1 else 0 := by
  have hx := isDistinctOverpartition_iff.mp x.2
  have hnd : x.1.1.parts.Nodup := by
    simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using hx.2
  have hmem : (i, false) ∈ (distinctOverpartEquivList n x).1 ↔
      i ∈ x.1.1.parts ∧ i ∉ x.1.2 := by
    simp only [distinctOverpartEquivList_apply_val, List.mem_map, Multiset.mem_sort]
    constructor
    · rintro ⟨j, hj, hji⟩
      obtain ⟨rfl, hdec⟩ := Prod.mk.inj hji
      exact ⟨hj, of_decide_eq_false hdec⟩
    · rintro ⟨hi, hnot⟩
      exact ⟨i, hi, by simp [hnot]⟩
  rw [unbarredFreq_def, barredFreq_def]
  by_cases hip : i ∈ x.1.1.parts
  · have hcnt : x.1.1.parts.count i = 1 :=
      Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd i) (Multiset.count_pos.mpr hip)
    rw [hcnt]
    by_cases his : i ∈ x.1.2
    · have hnot : (i, false) ∉ (distinctOverpartEquivList n x).1 :=
        fun h ↦ (hmem.mp h).2 his
      rw [ite_eq_left his, ite_eq_right hnot]
    · have hyes : (i, false) ∈ (distinctOverpartEquivList n x).1 := hmem.mpr ⟨hip, his⟩
      rw [ite_eq_right his, ite_eq_left hyes]
  · have hcnt : x.1.1.parts.count i = 0 := Multiset.count_eq_zero_of_notMem hip
    have hnot : (i, false) ∉ (distinctOverpartEquivList n x).1 := fun h ↦ hip (hmem.mp h).1
    rw [hcnt, Nat.zero_sub, ite_eq_right hnot]

/-- The unbarred frequency of `i` in `(distinctOverpartEquivList n).symm l` is `1` iff
`(i, false) ∈ l.1`. -/
theorem unbarredFreq_distinctOverpartEquivList_symm {n : ℕ}
    (l : {l : List (ℕ × Bool) //
      l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n})
    (i : ℕ) :
    unbarredFreq ((distinctOverpartEquivList n).symm l).1 i =
      if (i, false) ∈ l.1 then 1 else 0 := by
  simpa using unbarredFreq_distinctOverpartEquivList ((distinctOverpartEquivList n).symm l) i

/-- The barred frequency of `i` in `(distinctOverpartEquivList n).symm l` is `1` iff
`(i, true) ∈ l.1`. -/
theorem barredFreq_distinctOverpartEquivList_symm {n : ℕ}
    (l : {l : List (ℕ × Bool) //
      l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n})
    (i : ℕ) :
    barredFreq ((distinctOverpartEquivList n).symm l).1 i =
      if (i, true) ∈ l.1 then 1 else 0 := by
  simpa using barredFreq_distinctOverpartEquivList ((distinctOverpartEquivList n).symm l) i

/-- The number of parts of a distinct overpartition equals the length of its tagged list under
`distinctOverpartEquivList`. -/
theorem card_parts_eq_length_distinctOverpartEquivList {n : ℕ}
    (x : {x // IsDistinctOverpartition x}) :
    x.1.1.parts.card = (distinctOverpartEquivList n x).1.length := by
  rw [distinctOverpartEquivList_apply_val, List.length_map, Multiset.length_sort]

/-! ### Exact Small-`n` Enumeration Helpers -/

/-- Structural-recursion helper for `genDistinctLists` so kernel `decide` reduces cleanly in
`module` files. -/
@[expose] def genDistinctListsAux (fuel minPart n : ℕ) : List (List ℕ) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match n with
    | 0 => [[]]
    | m + 1 =>
      (List.range (m + 2 - max 1 minPart)).flatMap fun d ↦
        (genDistinctListsAux fuel' (max 1 minPart + d + 1) (m + 1 - (max 1 minPart + d))).map
          ((max 1 minPart + d) :: ·)

private theorem genDistinctListsAux_eq_of_lt :
    ∀ {f₁ f₂ k n : ℕ}, n < f₁ → n < f₂ →
      genDistinctListsAux f₁ k n = genDistinctListsAux f₂ k n
  | 0, _, _, _, h1, _ => by omega
  | _ + 1, 0, _, _, _, h2 => by omega
  | f₁ + 1, f₂ + 1, k, 0, _, _ => rfl
  | f₁ + 1, f₂ + 1, k, m + 1, h1, h2 => by
    simp only [genDistinctListsAux]
    congr 1
    funext d
    have hlt1 : m + 1 - (max 1 k + d) < f₁ := by omega
    have hlt2 : m + 1 - (max 1 k + d) < f₂ := by omega
    rw [genDistinctListsAux_eq_of_lt hlt1 hlt2]

/-- Generate all strictly increasing lists of natural numbers `≥ max 1 minPart` summing to `n`. -/
@[expose] def genDistinctLists (minPart n : ℕ) : List (List ℕ) :=
  genDistinctListsAux (n + 1) minPart n

@[simp]
theorem genDistinctLists_zero (k : ℕ) : genDistinctLists k 0 = [[]] :=
  rfl

/-- Unfolding of `genDistinctLists k (m + 1)` at successor weight. -/
theorem genDistinctLists_succ (k m : ℕ) :
    genDistinctLists k (m + 1) =
      (List.range (m + 2 - max 1 k)).flatMap fun d ↦
        (genDistinctLists (max 1 k + d + 1) (m + 1 - (max 1 k + d))).map
          ((max 1 k + d) :: ·) := by
  change (List.range (m + 2 - max 1 k)).flatMap (fun d ↦
      (genDistinctListsAux (m + 1) (max 1 k + d + 1) (m + 1 - (max 1 k + d))).map
        ((max 1 k + d) :: ·)) =
    (List.range (m + 2 - max 1 k)).flatMap fun d ↦
      (genDistinctListsAux (m + 1 - (max 1 k + d) + 1) (max 1 k + d + 1)
        (m + 1 - (max 1 k + d))).map ((max 1 k + d) :: ·)
  congr 1
  funext d
  congr 1
  exact genDistinctListsAux_eq_of_lt (by omega) (by omega)

/-- A list `l` appears in `genDistinctLists k n` if and only if `l` is strictly increasing, every
element is at least `max 1 k`, and `l.sum = n`. -/
theorem mem_genDistinctLists {k n : ℕ} {l : List ℕ} :
    l ∈ genDistinctLists k n ↔
      l.Pairwise (· < ·) ∧ (∀ a ∈ l, max 1 k ≤ a) ∧ l.sum = n := by
  induction n using Nat.strong_induction_on generalizing k l with
  | ind n ih =>
    cases n with
    | zero =>
      rw [genDistinctLists_zero, List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨_hpw, hge, hsum⟩
        cases l with
        | nil => rfl
        | cons a t =>
          have ha : max 1 k ≤ a := hge a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      rw [genDistinctLists_succ, List.mem_flatMap]
      constructor
      · rintro ⟨d, hd, hmem⟩
        rw [List.mem_range] at hd
        rw [List.mem_map] at hmem
        obtain ⟨t, ht, rfl⟩ := hmem
        have hlt : m + 1 - (max 1 k + d) < m + 1 := by omega
        obtain ⟨ht_pw, ht_ge, ht_sum⟩ := (ih _ hlt).mp ht
        have hmax : max 1 (max 1 k + d + 1) = max 1 k + d + 1 := by omega
        refine ⟨List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ht_pw⟩, ?_, ?_⟩
        · have hb' := ht_ge b hb
          omega
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have hb'' := ht_ge b hb'
            omega
        · rw [List.sum_cons, ht_sum]
          omega
      · rintro ⟨hl_pw, hl_ge, hl_sum⟩
        cases l with
        | nil => simp at hl_sum
        | cons a t =>
          rw [List.pairwise_cons] at hl_pw
          have ha_ge : max 1 k ≤ a := hl_ge a List.mem_cons_self
          have ha_le : a ≤ m + 1 := by
            simp only [List.sum_cons] at hl_sum
            omega
          refine ⟨a - max 1 k, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
          have ha_eq : max 1 k + (a - max 1 k) = a := by omega
          rw [ha_eq]
          refine ⟨t, (ih _ (by omega)).mpr ⟨hl_pw.2, ?_, ?_⟩, rfl⟩
          · intro b hb
            have hlt : a < b := hl_pw.1 b hb
            omega
          · simp only [List.sum_cons] at hl_sum
            omega

/-- The list `genDistinctLists k n` contains no duplicates. -/
theorem nodup_genDistinctLists (k n : ℕ) : (genDistinctLists k n).Nodup := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [genDistinctLists_zero]
      simp
    | succ m =>
      rw [genDistinctLists_succ, List.nodup_flatMap]
      refine ⟨fun d _hd ↦ ?_, ?_⟩
      · have hlt : m + 1 - (max 1 k + d) < m + 1 := by omega
        exact (ih _ hlt (max 1 k + d + 1)).map fun x y hxy ↦ (List.cons.inj hxy).2
      · refine List.nodup_range.imp fun {d₁ d₂} hne l hl₁ hl₂ ↦ ?_
        rw [List.mem_map] at hl₁ hl₂
        obtain ⟨t₁, _ht₁, rfl⟩ := hl₁
        obtain ⟨t₂, _ht₂, hcons⟩ := hl₂
        have hhead : max 1 k + d₁ = max 1 k + d₂ := (List.cons.inj hcons).1.symm
        omega

/-- Generate all `Bool`-tagged lists `List (ℕ × Bool)` obtained by assigning an overline flag to
each part size in a list `l : List ℕ`. -/
@[expose] def liftBoolMasks : List ℕ → List (List (ℕ × Bool))
  | [] => [[]]
  | a :: t =>
    let rest := liftBoolMasks t
    rest.map ((a, false) :: ·) ++ rest.map ((a, true) :: ·)

@[simp]
theorem liftBoolMasks_nil : liftBoolMasks [] = [[]] :=
  rfl

@[simp]
theorem liftBoolMasks_cons (a : ℕ) (t : List ℕ) :
    liftBoolMasks (a :: t) =
      (liftBoolMasks t).map ((a, false) :: ·) ++ (liftBoolMasks t).map ((a, true) :: ·) :=
  rfl

/-- A tagged list `l : List (ℕ × Bool)` belongs to `liftBoolMasks ks` if and only if its
underlying list of part sizes `l.map Prod.fst` equals `ks`. -/
theorem mem_liftBoolMasks {ks : List ℕ} {l : List (ℕ × Bool)} :
    l ∈ liftBoolMasks ks ↔ l.map Prod.fst = ks := by
  induction ks generalizing l with
  | nil =>
    rw [liftBoolMasks_nil, List.mem_singleton, List.map_eq_nil_iff]
  | cons a t ih =>
    rw [liftBoolMasks_cons, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;>
        simp [ih.mp hr]
    · intro hmap
      cases l with
      | nil => simp at hmap
      | cons p r =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        obtain ⟨rfl, htail⟩ := hmap
        have hr : r ∈ liftBoolMasks t := ih.mpr htail
        cases hb : p.2
        · exact Or.inl ⟨r, hr, congrArg (· :: r) (Prod.ext rfl hb.symm)⟩
        · exact Or.inr ⟨r, hr, congrArg (· :: r) (Prod.ext rfl hb.symm)⟩

/-- For every list `ks`, `liftBoolMasks ks` contains no duplicates. -/
theorem nodup_liftBoolMasks (ks : List ℕ) : (liftBoolMasks ks).Nodup := by
  induction ks with
  | nil =>
    rw [liftBoolMasks_nil]
    simp
  | cons a t ih =>
    rw [liftBoolMasks_cons, List.nodup_append]
    refine ⟨ih.map fun x y h ↦ (List.cons.inj h).2, ih.map fun x y h ↦ (List.cons.inj h).2,
      fun l₁ hl₁ l₂ hl₂ heq ↦ ?_⟩
    rw [List.mem_map] at hl₁ hl₂
    obtain ⟨r₁, _hr₁, rfl⟩ := hl₁
    obtain ⟨r₂, _hr₂, rfl⟩ := hl₂
    have hhead : (a, false) = (a, true) := (List.cons.inj heq).1
    have hbool : false = true := (Prod.mk.inj hhead).2
    exact Bool.false_ne_true hbool

/-- Membership in `(genDistinctLists 1 n).flatMap liftBoolMasks` characterizes strictly
increasing tagged lists of positive parts whose first coordinates sum to `n`. -/
theorem mem_liftBoolMasks_flatMap {n : ℕ} {l : List (ℕ × Bool)} :
    l ∈ (genDistinctLists 1 n).flatMap liftBoolMasks ↔
      l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨ks, hks, hl⟩
    obtain ⟨hpw, hge, hsum⟩ := mem_genDistinctLists.mp hks
    have hmap : l.map Prod.fst = ks := mem_liftBoolMasks.mp hl
    refine ⟨List.pairwise_map.mp (hmap ▸ hpw), fun a ha ↦ ?_, hmap ▸ hsum⟩
    have ha' := hge a.1 (hmap ▸ List.mem_map_of_mem ha)
    omega
  · rintro ⟨hpw, hpos, hsum⟩
    refine ⟨l.map Prod.fst, mem_genDistinctLists.mpr ⟨List.pairwise_map.mpr hpw, ?_, hsum⟩,
      mem_liftBoolMasks.mpr rfl⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hbpos := hpos b hb
    omega

/-- The flattened list `(genDistinctLists 1 n).flatMap liftBoolMasks` of all distinct overpartition
lists of weight `n` contains no duplicates. -/
theorem nodup_genDistinctOverpartLists (n : ℕ) :
    ((genDistinctLists 1 n).flatMap liftBoolMasks).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun ks _hks ↦ nodup_liftBoolMasks ks, ?_⟩
  refine (nodup_genDistinctLists 1 n).imp fun {ks₁ ks₂} hne l hl₁ hl₂ ↦ ?_
  have h1 : l.map Prod.fst = ks₁ := mem_liftBoolMasks.mp hl₁
  have h2 : l.map Prod.fst = ks₂ := mem_liftBoolMasks.mp hl₂
  exact hne (h1.symm.trans h2)

/-- Counting bridge for distinct partitions: for any decidable predicate `P` matching a `Bool`
predicate `q` across `distinctsEquivList n`,
`#((distincts n).filter P) = (genDistinctLists 1 n).countP q`. -/
theorem card_distincts_filter_eq_countP {n : ℕ} (P : Nat.Partition n → Prop) [DecidablePred P]
    (q : List ℕ → Bool)
    (hq : ∀ p : {p : Nat.Partition n // p ∈ distincts n},
      P p.1 ↔ q (distinctsEquivList n p).1 = true) :
    ((distincts n).filter P).card = (genDistinctLists 1 n).countP q := by
  let L := genDistinctLists 1 n
  let T := L.toFinset.filter fun a ↦ q a = true
  have h1 : ((distincts n).filter P).card = Fintype.card {p // p ∈ (distincts n).filter P} :=
    (Fintype.card_coe _).symm
  have h2 : T.card = Fintype.card {l // l ∈ T} := (Fintype.card_coe _).symm
  let e : {p : Nat.Partition n // p ∈ (distincts n).filter P} ≃ {l : List ℕ // l ∈ T} :=
    { toFun := fun p ↦ by
        have hp := Finset.mem_filter.mp p.2
        let l := (distinctsEquivList n ⟨p.1, hp.1⟩).1
        have hl : l ∈ L := mem_genDistinctLists.mpr
          ⟨(distinctsEquivList n ⟨p.1, hp.1⟩).2.1,
           fun a ha ↦ by have ha_pos := (distinctsEquivList n ⟨p.1, hp.1⟩).2.2.1 a ha; omega,
           (distinctsEquivList n ⟨p.1, hp.1⟩).2.2.2⟩
        exact ⟨l, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl, (hq ⟨p.1, hp.1⟩).mp hp.2⟩⟩
      invFun := fun l ↦ by
        have hl := Finset.mem_filter.mp l.2
        obtain ⟨hpw, hge, hsum⟩ := mem_genDistinctLists.mp (List.mem_toFinset.mp hl.1)
        let l' : {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n} :=
          ⟨l.1, hpw, fun a ha ↦ by have ha_pos := hge a ha; omega, hsum⟩
        let p := (distinctsEquivList n).symm l'
        have hP : P p.1 := (hq p).mpr (by simpa [p, l'] using hl.2)
        exact ⟨p.1, Finset.mem_filter.mpr ⟨p.2, hP⟩⟩
      left_inv := fun p ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hp := Finset.mem_filter.mp p.2
        exact congrArg Subtype.val ((distinctsEquivList n).left_inv ⟨p.1, hp.1⟩)
      right_inv := fun l ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hl := Finset.mem_filter.mp l.2
        obtain ⟨hpw, hge, hsum⟩ := mem_genDistinctLists.mp (List.mem_toFinset.mp hl.1)
        let l' : {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n} :=
          ⟨l.1, hpw, fun a ha ↦ by have ha_pos := hge a ha; omega, hsum⟩
        exact congrArg Subtype.val ((distinctsEquivList n).right_inv l') }
  rw [h1, Fintype.card_congr e, ← h2, card_toFinset_filter_eq_countP L
    (nodup_genDistinctLists 1 n) q]

/-- Counting bridge for overpartitions with distinct parts: if every `x ∈ overpartitions n`
satisfying `P x` has `x.1 ∈ distincts n`, and `P` matches `q` across `distinctOverpartEquivList n`,
then `#((overpartitions n).filter P) = ((genDistinctLists 1 n).flatMap liftBoolMasks).countP q`. -/
theorem card_overpartitions_filter_eq_countP {n : ℕ}
    (P : Nat.Partition n × Finset ℕ → Prop) [DecidablePred P]
    (hdist : ∀ x ∈ overpartitions n, P x → x.1 ∈ distincts n)
    (q : List (ℕ × Bool) → Bool)
    (hq : ∀ x : {x : Nat.Partition n × Finset ℕ // IsDistinctOverpartition x},
      P x.1 ↔ q (distinctOverpartEquivList n x).1 = true) :
    ((overpartitions n).filter P).card =
      ((genDistinctLists 1 n).flatMap liftBoolMasks).countP q := by
  let L := (genDistinctLists 1 n).flatMap liftBoolMasks
  let T := L.toFinset.filter fun a ↦ q a = true
  have h1 : ((overpartitions n).filter P).card =
      Fintype.card {x // x ∈ (overpartitions n).filter P} := (Fintype.card_coe _).symm
  have h2 : T.card = Fintype.card {l // l ∈ T} := (Fintype.card_coe _).symm
  let e : {x : Nat.Partition n × Finset ℕ // x ∈ (overpartitions n).filter P} ≃
      {l : List (ℕ × Bool) // l ∈ T} :=
    { toFun := fun x ↦ by
        have hx := Finset.mem_filter.mp x.2
        have hdo : IsDistinctOverpartition x.1 :=
          isDistinctOverpartition_iff.mpr ⟨hx.1, hdist x.1 hx.1 hx.2⟩
        let x' : {x : Nat.Partition n × Finset ℕ // IsDistinctOverpartition x} := ⟨x.1, hdo⟩
        have hl : (distinctOverpartEquivList n x').1 ∈ L :=
          mem_liftBoolMasks_flatMap.mpr (distinctOverpartEquivList n x').2
        exact ⟨(distinctOverpartEquivList n x').1,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl, (hq x').mp hx.2⟩⟩
      invFun := fun l ↦ by
        have hl := Finset.mem_filter.mp l.2
        have hl' := mem_liftBoolMasks_flatMap.mp (List.mem_toFinset.mp hl.1)
        let x := (distinctOverpartEquivList n).symm ⟨l.1, hl'⟩
        have hP : P x.1 := (hq x).mpr (by simpa [x] using hl.2)
        exact ⟨x.1, Finset.mem_filter.mpr ⟨(isDistinctOverpartition_iff.mp x.2).1, hP⟩⟩
      left_inv := fun x ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hx := Finset.mem_filter.mp x.2
        have hdo : IsDistinctOverpartition x.1 :=
          isDistinctOverpartition_iff.mpr ⟨hx.1, hdist x.1 hx.1 hx.2⟩
        exact congrArg Subtype.val ((distinctOverpartEquivList n).left_inv ⟨x.1, hdo⟩)
      right_inv := fun l ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hl := Finset.mem_filter.mp l.2
        have hl' := mem_liftBoolMasks_flatMap.mp (List.mem_toFinset.mp hl.1)
        exact congrArg Subtype.val ((distinctOverpartEquivList n).right_inv ⟨l.1, hl'⟩) }
  rw [h1, Fintype.card_congr e, ← h2, card_toFinset_filter_eq_countP L
    (nodup_genDistinctOverpartLists n) q]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity and non-tautology witness for `IsDistinctOverpartition` at `n = 4`. -/
theorem exists_isDistinctOverpartition_and_not_four :
    (∃ x : Nat.Partition 4 × Finset ℕ, IsDistinctOverpartition x) ∧
      (∃ x : Nat.Partition 4 × Finset ℕ, ¬ IsDistinctOverpartition x) := by
  refine ⟨⟨ofOverpartList 4 [(1, false), (3, true)] (by decide) rfl, ?_⟩,
    ⟨ofOverpartList 4 [(2, false), (2, true)] (by decide) rfl, ?_⟩⟩
  · refine isDistinctOverpartition_iff.mpr
      ⟨mem_overpartitions_ofOverpartList 4 [(1, false), (3, true)] (by decide) rfl, ?_⟩
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · intro h
    have hd := (isDistinctOverpartition_iff.mp h).2
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact absurd hd (by decide)

/-- Exact evaluation of the distinct-partition and distinct-overpartition enumerators at `n = 4`. -/
theorem length_genDistinctLists_four :
    (genDistinctLists 1 4).length = 2 ∧
      ((genDistinctLists 1 4).flatMap liftBoolMasks).length = 6 := by
  decide

end Papers.arxiv_2207_12366
