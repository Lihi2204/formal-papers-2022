module

/- Source paper attribution (adapted work):
   Title: A Geometric(1/2) Distribution Associated with Record Breaking
   Authors: Daniel Q. Naiman, Fred Torcaso
   Source: https://arxiv.org/abs/2210.08426 (arXiv:2210.08426, 2022-10-15)
   Copyright: Copyright (c) 2022 Daniel Q. Naiman and Fred Torcaso
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied. -/

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords

/-!
# Pareto Current Records, Broken Records, and Reverse-Sorted Record Indices

This module formalizes the foundational deterministic theory of Pareto current records and broken
records for real sequences `x : ℕ → ℝ` (Naiman and Torcaso, *A Geometric(1/2) Distribution
Associated with Record Breaking*, `arXiv:2210.08426`). Index chains, cell decompositions, and
finite-prefix measurability are developed in `Papers.«arxiv-2210.08426».CellDecompositions`.

Given `x : ℕ → ℝ` and horizon `n : ℕ`, pairs `(i, x i)` for `0 ≤ i ≤ n` are equipped with the
coordinatewise product partial order `(i, a) ≤ (j, b) ↔ i ≤ j ∧ a ≤ b`. The Pareto-optimal
elements form the set of current records `paretoCurrentRecords x n` with index set
`paretoRecordIndices x n` and cardinality `paretoRecordCount x n`. At step `n ≥ 1`, the records
broken at time `n` form `paretoBrokenRecords x n` of cardinality `paretoBrokenCount x n`.

## Main declarations

- **Current and broken records**: `Papers.«arxiv-2210.08426».paretoCurrentRecords`,
  `Papers.«arxiv-2210.08426».paretoRecordIndices`, `Papers.«arxiv-2210.08426».paretoRecordCount`,
  `Papers.«arxiv-2210.08426».paretoBrokenRecords`, `Papers.«arxiv-2210.08426».paretoBrokenCount`,
  `Papers.«arxiv-2210.08426».paretoRecordCount_add_paretoBrokenCount`,
  `Papers.«arxiv-2210.08426».exists_seq_paretoRecordCount_eq`.
- **Reversed-sequence strict records and order-invariance**:
  `Papers.«arxiv-2210.08426».mem_paretoRecordIndices_iff_isStrictRecord_rev`,
  `Papers.«arxiv-2210.08426».paretoRecordCount_eq_sum_recordIndicator_rev`,
  `Papers.«arxiv-2210.08426».paretoBrokenCount_eq_of_lt_iff`.
- **Reverse-sorted record indices**: `Papers.«arxiv-2210.08426».paretoRevIndices`,
  `Papers.«arxiv-2210.08426».paretoRevIndex`, `Papers.«arxiv-2210.08426».paretoRevIndex_strictAnti`,
  `Papers.«arxiv-2210.08426».paretoRevIndex_value_strictMono`,
  `Papers.«arxiv-2210.08426».paretoRevIndex_gap_lt_of_injOn`.

## Source correspondence

- `Manuscript.tex`:
  - Abstract and Section 1 (Introduction): `paretoCurrentRecords`, `paretoRecordIndices`,
    `paretoRecordCount`, `paretoBrokenRecords`, `paretoBrokenCount`, `paretoRecordCount_pos`,
    `paretoRecordCount_le`, `exists_seq_paretoRecordCount_eq`,
    `paretoCurrentRecords_erase_subset`, `paretoRecordCount_add_paretoBrokenCount`,
    `mem_paretoRecordIndices_iff_isStrictRecord_rev`,
    `paretoRecordCount_eq_sum_recordIndicator_rev`.
  - Some Preliminaries: `paretoRevIndices`, `paretoRevIndex`, `paretoRevIndex_zero`,
    `paretoRevIndex_strictAnti`, `paretoRevIndex_value_strictMono`,
    `paretoRevIndex_gap_lt_of_injOn`.

## Formalization notes

- Line 41 of `Manuscript.tex` omits index `0` in its prose
  restatement of `\mathcal{R}_n`, whereas the Pareto-optimal definition on `{(i, X_i) : i = 0,
  ..., n}`, the stated support `{1, ..., n + 1}`, and all subsequent proofs include `0`.
-/

public section

namespace Papers.arxiv_2210_08426

open Finset Function MeasureTheory Set ProbabilityTheory

/-! ### 1. Current Records, Record Indices, and Broken Records -/

section CurrentAndBroken

/-- The Pareto-optimal current records at time `n` for a real sequence `x : ℕ → ℝ`, i.e., pairs
`(i, x i)` with `0 ≤ i ≤ n` such that no `j ≤ n` with `j ≠ i` dominates `(i, x i)` in the
product order on `ℕ × ℝ`. -/
noncomputable def paretoCurrentRecords (x : ℕ → ℝ) (n : ℕ) : Finset (ℕ × ℝ) := by
  classical
  exact ((Finset.range (n + 1)).image (fun i ↦ (i, x i))).filter fun p ↦
    ∀ j ∈ Finset.range (n + 1), j ≠ p.1 → ¬ (p ≤ (j, x j))

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoCurrentRecords`. -/
theorem paretoCurrentRecords_def (x : ℕ → ℝ) (n : ℕ) :
    paretoCurrentRecords x n = (by
      classical
      exact ((Finset.range (n + 1)).image (fun i ↦ (i, x i))).filter fun p ↦
        ∀ j ∈ Finset.range (n + 1), j ≠ p.1 → ¬ (p ≤ (j, x j))) := (rfl)

/-- The finite set of time indices of current Pareto records at time `n`. -/
noncomputable def paretoRecordIndices (x : ℕ → ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (paretoCurrentRecords x n).image Prod.fst

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoRecordIndices`. -/
theorem paretoRecordIndices_def (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordIndices x n = (by
      classical exact (paretoCurrentRecords x n).image Prod.fst) := (rfl)

/-- The number of current Pareto records at time `n`. -/
noncomputable def paretoRecordCount (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  (paretoCurrentRecords x n).card

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoRecordCount`. -/
theorem paretoRecordCount_def (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordCount x n = (paretoCurrentRecords x n).card := (rfl)

/-- The set of current records at time `n - 1` broken at time `n` (empty when `n = 0`). -/
noncomputable def paretoBrokenRecords (x : ℕ → ℝ) (n : ℕ) : Finset (ℕ × ℝ) := by
  classical
  exact if n = 0 then ∅ else paretoCurrentRecords x (n - 1) \ paretoCurrentRecords x n

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoBrokenRecords`. -/
theorem paretoBrokenRecords_def (x : ℕ → ℝ) (n : ℕ) :
    paretoBrokenRecords x n = (by
      classical
      exact if n = 0 then ∅ else paretoCurrentRecords x (n - 1) \ paretoCurrentRecords x n) :=
  (rfl)

/-- The number of current records broken at time `n`. -/
noncomputable def paretoBrokenCount (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  (paretoBrokenRecords x n).card

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoBrokenCount`. -/
theorem paretoBrokenCount_def (x : ℕ → ℝ) (n : ℕ) :
    paretoBrokenCount x n = (paretoBrokenRecords x n).card := (rfl)

@[simp, grind =]
theorem mem_paretoRecordIndices_iff (x : ℕ → ℝ) (n i : ℕ) :
    i ∈ paretoRecordIndices x n ↔ i ≤ n ∧ ∀ j : ℕ, i < j → j ≤ n → x j < x i := by
  classical
  rw [paretoRecordIndices_def, paretoCurrentRecords_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨p, ⟨⟨k, hk, rfl⟩, hmax⟩, rfl⟩
    refine ⟨hk, fun j hij hjn ↦ ?_⟩
    have hnot := hmax j hjn (ne_of_gt hij)
    by_contra hle
    exact hnot ⟨le_of_lt hij, not_lt.mp hle⟩
  · rintro ⟨hin, hdom⟩
    refine ⟨(i, x i), ⟨⟨i, hin, rfl⟩, fun j hjn hne hle ↦ ?_⟩, rfl⟩
    have hij : i < j := lt_of_le_of_ne hle.1 hne.symm
    exact not_le_of_gt (hdom j hij hjn) hle.2

/-- Expresses `paretoCurrentRecords x n` as the image of `paretoRecordIndices x n` under
`i ↦ (i, x i)`. -/
theorem paretoCurrentRecords_eq_image (x : ℕ → ℝ) (n : ℕ) :
    paretoCurrentRecords x n = (paretoRecordIndices x n).image (fun i ↦ (i, x i)) := by
  classical
  ext p
  rw [paretoCurrentRecords_def, paretoRecordIndices_def, paretoCurrentRecords_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hmax⟩
    exact ⟨i, ⟨(i, x i), ⟨⟨i, hi, rfl⟩, hmax⟩, rfl⟩, rfl⟩
  · rintro ⟨i, ⟨q, ⟨⟨k, hk, rfl⟩, hmax⟩, rfl⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, hmax⟩

/-- The current record count `paretoRecordCount x n` equals `(paretoRecordIndices x n).card`. -/
theorem paretoRecordCount_eq_card_indices (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordCount x n = (paretoRecordIndices x n).card := by
  rw [paretoRecordCount_def, paretoCurrentRecords_eq_image]
  exact Finset.card_image_of_injective _ fun i j h ↦ (Prod.ext_iff.mp h).1

@[simp, grind =]
theorem mem_paretoCurrentRecords_iff (x : ℕ → ℝ) (n : ℕ) (p : ℕ × ℝ) :
    p ∈ paretoCurrentRecords x n ↔
      p.1 ≤ n ∧ p.2 = x p.1 ∧ ∀ j : ℕ, p.1 < j → j ≤ n → x j < x p.1 := by
  rw [paretoCurrentRecords_eq_image]
  simp only [Finset.mem_image, mem_paretoRecordIndices_iff]
  constructor
  · rintro ⟨i, ⟨hin, hdom⟩, rfl⟩
    exact ⟨hin, rfl, hdom⟩
  · rintro ⟨hp1, hp2, hdom⟩
    refine ⟨p.1, ⟨hp1, hdom⟩, ?_⟩
    exact Prod.ext rfl hp2.symm

/-- Membership of `(i, v)` in `paretoCurrentRecords x n` reduces to `i ∈ paretoRecordIndices x n`
and `v = x i`. -/
theorem mem_paretoCurrentRecords_iff_mem_indices (x : ℕ → ℝ) (n : ℕ) (p : ℕ × ℝ) :
    p ∈ paretoCurrentRecords x n ↔ p.1 ∈ paretoRecordIndices x n ∧ p.2 = x p.1 := by
  rw [mem_paretoCurrentRecords_iff, mem_paretoRecordIndices_iff]
  tauto

/-- The latest index `n` is always a current Pareto record index at time `n`. -/
theorem last_mem_paretoRecordIndices (x : ℕ → ℝ) (n : ℕ) :
    n ∈ paretoRecordIndices x n := by
  rw [mem_paretoRecordIndices_iff]
  exact ⟨le_rfl, fun j hnj hjn ↦ (not_le_of_gt hnj hjn).elim⟩

/-- The latest pair `(n, x n)` is always a current Pareto record at time `n`. -/
theorem last_mem_paretoCurrentRecords (x : ℕ → ℝ) (n : ℕ) :
    (n, x n) ∈ paretoCurrentRecords x n := by
  rw [mem_paretoCurrentRecords_iff_mem_indices]
  exact ⟨last_mem_paretoRecordIndices x n, rfl⟩

/-- Every current Pareto record index at time `n` lies in `Finset.range (n + 1)`. -/
theorem paretoRecordIndices_subset_range (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordIndices x n ⊆ Finset.range (n + 1) := by
  intro i hi
  rw [mem_paretoRecordIndices_iff] at hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.1)

/-- Removing `(n, x n)` from the current records at time `n` leaves a subset of the current
records at time `n - 1` when `1 ≤ n`. -/
theorem paretoCurrentRecords_erase_subset (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (paretoCurrentRecords x n).erase (n, x n) ⊆ paretoCurrentRecords x (n - 1) := by
  classical
  intro p hp
  rw [Finset.mem_erase] at hp
  rcases hp with ⟨hpne, hpmem⟩
  rw [mem_paretoCurrentRecords_iff] at hpmem ⊢
  rcases hpmem with ⟨hp1, hp2, hdom⟩
  have hp1_ne : p.1 ≠ n := by
    intro h
    apply hpne
    exact Prod.ext h (hp2.trans (congrArg x h))
  refine ⟨by omega, hp2, fun j hj hjn ↦ hdom j hj (by omega)⟩

/-- At every time `n`, there is at least one current Pareto record. -/
theorem paretoRecordCount_pos (x : ℕ → ℝ) (n : ℕ) :
    0 < paretoRecordCount x n := by
  rw [paretoRecordCount_eq_card_indices]
  exact Finset.card_pos.mpr ⟨n, last_mem_paretoRecordIndices x n⟩

/-- At every time `n`, the number of current Pareto records is at most `n + 1`. -/
theorem paretoRecordCount_le (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordCount x n ≤ n + 1 := by
  rw [paretoRecordCount_eq_card_indices]
  calc
    (paretoRecordIndices x n).card ≤ (Finset.range (n + 1)).card :=
      Finset.card_le_card (paretoRecordIndices_subset_range x n)
    _ = n + 1 := Finset.card_range (n + 1)

/-- Every integer `m` with `1 ≤ m ≤ n + 1` is realized as `paretoRecordCount x n` for an
explicit sequence `x : ℕ → ℝ` that is injective on `Set.Iic n`. -/
theorem exists_injOn_seq_paretoRecordCount_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    ∃ x : ℕ → ℝ, Set.InjOn x (Set.Iic n) ∧ paretoRecordCount x n = m := by
  classical
  let c : ℕ := n + 1 - m
  let x : ℕ → ℝ := fun i ↦ if i < c then (i : ℝ) - (n : ℝ) - 1 else (n : ℝ) + 1 - (i : ℝ)
  have hc_le : c ≤ n := by omega
  refine ⟨x, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    dsimp only [x] at hij
    split_ifs at hij with hi_lt hj_lt
    · have : (i : ℝ) = (j : ℝ) := by linarith
      exact_mod_cast this
    · have hi_le : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hj_le : (j : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    · have hi_le : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hj_le : (j : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    · have : (i : ℝ) = (j : ℝ) := by linarith
      exact_mod_cast this
  · have hidx : paretoRecordIndices x n = (Finset.range (n + 1)).filter (c ≤ ·) := by
      ext i
      simp only [mem_paretoRecordIndices_iff, Finset.mem_filter, Finset.mem_range,
        Nat.lt_succ_iff]
      constructor
      · rintro ⟨hin, hdom⟩
        refine ⟨hin, ?_⟩
        by_contra hlt
        push Not at hlt
        have hxn : x i < x n := by
          dsimp only [x]
          have h1 : ¬ n < c := by omega
          have hi_le : (i : ℝ) ≤ n := by exact_mod_cast hin
          simp only [hlt, ↓reduceIte, h1]
          linarith
        exact not_lt_of_gt (hdom n (by omega) le_rfl) hxn
      · rintro ⟨hin, hci⟩
        refine ⟨hin, fun j hij hjn ↦ ?_⟩
        dsimp only [x]
        have hi_not : ¬ i < c := by omega
        have hj_not : ¬ j < c := by omega
        simp only [hi_not, ↓reduceIte, hj_not]
        have hijr : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        linarith
    rw [paretoRecordCount_eq_card_indices, hidx]
    have hsplit : (Finset.range (n + 1)).filter (c ≤ ·) = Finset.Ico c (n + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Nat.card_Ico]
    omega

/-- Every integer `m` with `1 ≤ m ≤ n + 1` is realized as `paretoRecordCount x n` for some
sequence `x : ℕ → ℝ`. -/
theorem exists_seq_paretoRecordCount_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    ∃ x : ℕ → ℝ, paretoRecordCount x n = m := by
  obtain ⟨x, -, hx⟩ := exists_injOn_seq_paretoRecordCount_eq hm1 hmn
  exact ⟨x, hx⟩

@[simp, grind =]
theorem paretoBrokenRecords_zero (x : ℕ → ℝ) :
    paretoBrokenRecords x 0 = ∅ := by
  simp [paretoBrokenRecords_def]

@[simp, grind =]
theorem paretoBrokenCount_zero (x : ℕ → ℝ) :
    paretoBrokenCount x 0 = 0 := by
  rw [paretoBrokenCount_def, paretoBrokenRecords_zero, Finset.card_empty]

/-- At `n ≥ 1`, the broken records at time `n` are precisely the current records at time `n - 1`
whose value is at most `x n`. -/
theorem paretoBrokenRecords_eq_filter (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    paretoBrokenRecords x n =
      (paretoCurrentRecords x (n - 1)).filter fun p ↦ p.2 ≤ x n := by
  classical
  have hne : n ≠ 0 := by omega
  simp only [paretoBrokenRecords_def, hne, ↓reduceIte]
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_paretoCurrentRecords_iff]
  constructor
  · rintro ⟨⟨hp1, hp2, hdom⟩, hpnot⟩
    refine ⟨⟨hp1, hp2, hdom⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    apply hpnot
    refine ⟨by omega, hp2, fun j hj hjn ↦ ?_⟩
    rcases lt_or_eq_of_le hjn with hjlt | rfl
    · exact hdom j hj (by omega)
    · exact hp2 ▸ hlt
  · rintro ⟨⟨hp1, hp2, hdom⟩, hle⟩
    refine ⟨⟨hp1, hp2, hdom⟩, fun ⟨_, _, hdomn⟩ ↦ ?_⟩
    have hlt := hdomn n (by omega) le_rfl
    linarith

/-- Characterization of membership in `paretoBrokenRecords x n` for `1 ≤ n`. -/
theorem mem_paretoBrokenRecords_iff (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ × ℝ) :
    p ∈ paretoBrokenRecords x n ↔ p ∈ paretoCurrentRecords x (n - 1) ∧ p.2 ≤ x n := by
  rw [paretoBrokenRecords_eq_filter x hn, Finset.mem_filter]

/-- Conservation identity for current and broken records: at every step `n ≥ 1`,
`R_n + B_n = R_{n - 1} + 1`. -/
theorem paretoRecordCount_add_paretoBrokenCount (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    paretoRecordCount x n + paretoBrokenCount x n = paretoRecordCount x (n - 1) + 1 := by
  classical
  have hne : n ≠ 0 := by omega
  simp only [paretoRecordCount_def, paretoBrokenCount_def, paretoBrokenRecords_def, hne, ↓reduceIte]
  have hmem : (n, x n) ∈ paretoCurrentRecords x n := last_mem_paretoCurrentRecords x n
  have hnot : (n, x n) ∉ paretoCurrentRecords x (n - 1) := by
    intro h
    rw [mem_paretoCurrentRecords_iff] at h
    omega
  have hsub := paretoCurrentRecords_erase_subset x hn
  have hcard_erase :
      ((paretoCurrentRecords x n).erase (n, x n)).card + 1 =
        (paretoCurrentRecords x n).card :=
    Finset.card_erase_add_one hmem
  have hsdiff :
      paretoCurrentRecords x (n - 1) \ paretoCurrentRecords x n =
        paretoCurrentRecords x (n - 1) \ (paretoCurrentRecords x n).erase (n, x n) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨hp1, fun h ↦ hp2 h.2⟩
    · rintro ⟨hp1, hp2⟩
      refine ⟨hp1, fun hp ↦ hp2 ⟨?_, hp⟩⟩
      rintro rfl
      exact hnot hp1
  rw [hsdiff]
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  omega

end CurrentAndBroken

/-! ### 2. Reversed-Sequence Strict-Record Correspondence and Order-Invariance -/

section ReversedCorrespondence

/-- Two sequences agreeing on `{0, ..., m}` have the same strict-record predicate at time `m`. -/
theorem isStrictRecord_congr_le {y₁ y₂ : ℕ → ℝ} {m : ℕ}
    (h : ∀ k ≤ m, y₁ k = y₂ k) :
    IsStrictRecord y₁ m ↔ IsStrictRecord y₂ m := by
  simp only [isStrictRecord_iff]
  constructor
  · intro h1 k hkm
    rw [← h k (le_of_lt hkm), ← h m le_rfl]
    exact h1 k hkm
  · intro h2 k hkm
    rw [h k (le_of_lt hkm), h m le_rfl]
    exact h2 k hkm

/-- An index `i ≤ n` belongs to `paretoRecordIndices x n` if and only if `n - i` is a strict
record time for any sequence `y` matching the reversed prefix `k ↦ x (n - k)` on `{0, ..., n}`. -/
theorem mem_paretoRecordIndices_iff_isStrictRecord_of_rev {x y : ℕ → ℝ} {n i : ℕ}
    (hi : i ≤ n) (hrev : ∀ k ≤ n, y k = x (n - k)) :
    i ∈ paretoRecordIndices x n ↔ IsStrictRecord y (n - i) := by
  rw [mem_paretoRecordIndices_iff, isStrictRecord_iff]
  constructor
  · rintro ⟨-, hdom⟩ k hk
    have hkn : k ≤ n := by omega
    rw [hrev k hkn, hrev (n - i) (by omega), show n - (n - i) = i by omega]
    exact hdom (n - k) (by omega) (by omega)
  · intro hrec
    refine ⟨hi, fun j hij hjn ↦ ?_⟩
    have hk : n - j < n - i := by omega
    have hlt := hrec (n - j) hk
    rw [hrev (n - j) (by omega), hrev (n - i) (by omega),
      show n - (n - j) = j by omega, show n - (n - i) = i by omega] at hlt
    exact hlt

/-- Reversed-sequence strict-record correspondence for `paretoRecordIndices`. -/
theorem mem_paretoRecordIndices_iff_isStrictRecord_rev (x : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    i ∈ paretoRecordIndices x n ↔
      IsStrictRecord (fun k ↦ if k ≤ n then x (n - k) else 0) (n - i) :=
  mem_paretoRecordIndices_iff_isStrictRecord_of_rev hi fun k hk ↦ by simp [hk]

/-- The current record count `paretoRecordCount x n` equals the sum of strict-record indicators
over `{0, ..., n}` for any sequence `y` matching the reversed prefix `k ↦ x (n - k)` on
`{0, ..., n}`. -/
theorem paretoRecordCount_eq_sum_recordIndicator_of_rev {x y : ℕ → ℝ} {n : ℕ}
    (hrev : ∀ k ≤ n, y k = x (n - k)) :
    paretoRecordCount x n = ∑ k ∈ Finset.range (n + 1), recordIndicator y k := by
  classical
  rw [paretoRecordCount_eq_card_indices]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), recordIndicator y k =
        ((Finset.range (n + 1)).filter (IsStrictRecord y)).card := by
    have h1 :
        ∑ k ∈ Finset.range (n + 1), recordIndicator y k =
          ∑ k ∈ Finset.range (n + 1), if IsStrictRecord y k then 1 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : IsStrictRecord y k
      · simp [(recordIndicator_eq_one_iff y k).mpr hk, hk]
      · simp [(recordIndicator_eq_zero_iff y k).mpr hk, hk]
    rw [h1, Finset.sum_boole, Nat.cast_id]
  rw [hsum]
  refine Finset.card_bij (fun i _ ↦ n - i) ?_ ?_ ?_
  · intro i hi
    have hin : i ≤ n := (mem_paretoRecordIndices_iff x n i).mp hi |>.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact (mem_paretoRecordIndices_iff_isStrictRecord_of_rev hin hrev).mp hi
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ ≤ n := (mem_paretoRecordIndices_iff x n i₁).mp hi₁ |>.1
    have h2 : i₂ ≤ n := (mem_paretoRecordIndices_iff x n i₂).mp hi₂ |>.1
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
    refine ⟨n - k, ?_, by omega⟩
    rw [mem_paretoRecordIndices_iff_isStrictRecord_of_rev (by omega) hrev,
      show n - (n - k) = k by omega]
    exact hk.2

/-- Reversed-sequence strict-record indicator sum formula for `paretoRecordCount`. -/
theorem paretoRecordCount_eq_sum_recordIndicator_rev (x : ℕ → ℝ) (n : ℕ) :
    paretoRecordCount x n =
      ∑ k ∈ Finset.range (n + 1),
        recordIndicator (fun m ↦ if m ≤ n then x (n - m) else 0) k :=
  paretoRecordCount_eq_sum_recordIndicator_of_rev fun k hk ↦ by simp [hk]

/-- Order-invariance of `paretoRecordIndices` under strict-order-preserving transformations on
`{0, ..., n}`. -/
theorem paretoRecordIndices_eq_of_lt_iff {x y : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, ∀ j ≤ n, x i < x j ↔ y i < y j) :
    paretoRecordIndices x n = paretoRecordIndices y n := by
  ext i
  simp only [mem_paretoRecordIndices_iff]
  constructor <;> rintro ⟨hin, hdom⟩ <;> refine ⟨hin, fun j hij hjn ↦ ?_⟩
  · exact (h j hjn i hin).mp (hdom j hij hjn)
  · exact (h j hjn i hin).mpr (hdom j hij hjn)

/-- Order-invariance of `paretoRecordCount` under strict-order-preserving transformations on
`{0, ..., n}`. -/
theorem paretoRecordCount_eq_of_lt_iff {x y : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, ∀ j ≤ n, x i < x j ↔ y i < y j) :
    paretoRecordCount x n = paretoRecordCount y n := by
  rw [paretoRecordCount_eq_card_indices, paretoRecordCount_eq_card_indices,
    paretoRecordIndices_eq_of_lt_iff h]

/-- Order-invariance of `paretoBrokenCount` under strict-order-preserving transformations on
`{0, ..., n}`. -/
theorem paretoBrokenCount_eq_of_lt_iff {x y : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, ∀ j ≤ n, x i < x j ↔ y i < y j) :
    paretoBrokenCount x n = paretoBrokenCount y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hx := paretoRecordCount_add_paretoBrokenCount x hn
    have hy := paretoRecordCount_add_paretoBrokenCount y hn
    have hcur : paretoRecordCount x n = paretoRecordCount y n :=
      paretoRecordCount_eq_of_lt_iff h
    have hprev : paretoRecordCount x (n - 1) = paretoRecordCount y (n - 1) :=
      paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦ h i (by omega) j (by omega)
    omega

end ReversedCorrespondence

/-! ### 3. Reverse-Sorted Record Indices -/

section ReverseSortedIndices

/-- The current Pareto record indices at time `n` sorted in strictly decreasing order. -/
noncomputable def paretoRevIndices (x : ℕ → ℝ) (n : ℕ) : List ℕ :=
  (paretoRecordIndices x n).sort (· ≥ ·)

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoRevIndices`. -/
theorem paretoRevIndices_def (x : ℕ → ℝ) (n : ℕ) :
    paretoRevIndices x n = (paretoRecordIndices x n).sort (· ≥ ·) := (rfl)

/-- The `p`-th largest current Pareto record index at time `n`, defaulting to `0` when
`p ≥ paretoRecordCount x n`. -/
noncomputable def paretoRevIndex (x : ℕ → ℝ) (n p : ℕ) : ℕ :=
  (paretoRevIndices x n).getD p 0

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoRevIndex`. -/
theorem paretoRevIndex_def (x : ℕ → ℝ) (n p : ℕ) :
    paretoRevIndex x n p = (paretoRevIndices x n).getD p 0 := (rfl)

@[simp]
theorem length_paretoRevIndices (x : ℕ → ℝ) (n : ℕ) :
    (paretoRevIndices x n).length = paretoRecordCount x n := by
  rw [paretoRevIndices_def, Finset.length_sort, paretoRecordCount_eq_card_indices]

/-- The reverse-sorted record index list `paretoRevIndices x n` has no duplicate elements. -/
theorem paretoRevIndices_nodup (x : ℕ → ℝ) (n : ℕ) :
    (paretoRevIndices x n).Nodup :=
  Finset.sort_nodup _ _

/-- The reverse-sorted record index list `paretoRevIndices x n` is strictly decreasing. -/
theorem paretoRevIndices_sortedGT (x : ℕ → ℝ) (n : ℕ) :
    (paretoRevIndices x n).SortedGT :=
  Finset.sortedGT_sort _

@[simp]
theorem mem_paretoRevIndices_iff (x : ℕ → ℝ) (n i : ℕ) :
    i ∈ paretoRevIndices x n ↔ i ∈ paretoRecordIndices x n := by
  rw [paretoRevIndices_def, Finset.mem_sort]

/-- For `p < paretoRecordCount x n`, `paretoRevIndex x n p` agrees with list indexing. -/
theorem paretoRevIndex_eq_getElem {x : ℕ → ℝ} {n p : ℕ} (hp : p < paretoRecordCount x n) :
    paretoRevIndex x n p = (paretoRevIndices x n)[p]'(by simpa) := by
  rw [paretoRevIndex_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa),
    Option.getD_some]

/-- For `p < paretoRecordCount x n`, `paretoRevIndex x n p` belongs to `paretoRecordIndices x n`. -/
theorem paretoRevIndex_mem {x : ℕ → ℝ} {n p : ℕ} (hp : p < paretoRecordCount x n) :
    paretoRevIndex x n p ∈ paretoRecordIndices x n := by
  rw [paretoRevIndex_eq_getElem hp, ← mem_paretoRevIndices_iff]
  exact List.getElem_mem _

/-- For `p < paretoRecordCount x n`, `paretoRevIndex x n p ≤ n`. -/
theorem paretoRevIndex_le {x : ℕ → ℝ} {n p : ℕ} (hp : p < paretoRecordCount x n) :
    paretoRevIndex x n p ≤ n :=
  ((mem_paretoRecordIndices_iff x n _).mp (paretoRevIndex_mem hp)).1

/-- The reverse-sorted record indices satisfy `I_q < I_p` for `p < q < R_n`. -/
theorem paretoRevIndex_strictAnti {x : ℕ → ℝ} {n p q : ℕ} (hpq : p < q)
    (hq : q < paretoRecordCount x n) :
    paretoRevIndex x n q < paretoRevIndex x n p := by
  have hp : p < paretoRecordCount x n := lt_trans hpq hq
  rw [paretoRevIndex_eq_getElem hq, paretoRevIndex_eq_getElem hp]
  exact (paretoRevIndices_sortedGT x n).getElem_gt_getElem_of_lt hpq

/-- The largest current record index at time `n` is always `n` (`I_0^{(n)} = n`). -/
@[simp]
theorem paretoRevIndex_zero (x : ℕ → ℝ) (n : ℕ) :
    paretoRevIndex x n 0 = n := by
  have hmem : n ∈ paretoRevIndices x n :=
    (mem_paretoRevIndices_iff x n n).mpr (last_mem_paretoRecordIndices x n)
  obtain ⟨q, hq_len, hq_eq⟩ := List.mem_iff_getElem.mp hmem
  have hq : q < paretoRecordCount x n := by simpa using hq_len
  have h0 : 0 < paretoRecordCount x n := paretoRecordCount_pos x n
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact (paretoRevIndex_eq_getElem h0).trans hq_eq
  · exfalso
    have hlt := paretoRevIndex_strictAnti hq_pos hq
    have hqn : paretoRevIndex x n q = n := (paretoRevIndex_eq_getElem hq).trans hq_eq
    have h0le : paretoRevIndex x n 0 ≤ n := paretoRevIndex_le h0
    omega

/-- The values at reverse-sorted record indices satisfy `x (I_p) < x (I_q)` for `p < q < R_n`. -/
theorem paretoRevIndex_value_strictMono {x : ℕ → ℝ} {n p q : ℕ} (hpq : p < q)
    (hq : q < paretoRecordCount x n) :
    x (paretoRevIndex x n p) < x (paretoRevIndex x n q) := by
  have hp : p < paretoRecordCount x n := lt_trans hpq hq
  have hmem := (mem_paretoRecordIndices_iff x n _).mp (paretoRevIndex_mem hq)
  exact hmem.2 _ (paretoRevIndex_strictAnti hpq hq) (paretoRevIndex_le hp)

/-- Membership in `paretoRecordIndices x n` is equivalent to appearing as `paretoRevIndex x n p`
for some `p < paretoRecordCount x n`. -/
theorem mem_paretoRecordIndices_iff_exists_paretoRevIndex (x : ℕ → ℝ) (n i : ℕ) :
    i ∈ paretoRecordIndices x n ↔ ∃ p < paretoRecordCount x n, paretoRevIndex x n p = i := by
  constructor
  · intro hi
    rw [← mem_paretoRevIndices_iff] at hi
    obtain ⟨p, hp_len, hp_eq⟩ := List.mem_iff_getElem.mp hi
    have hp : p < paretoRecordCount x n := by simpa using hp_len
    exact ⟨p, hp, (paretoRevIndex_eq_getElem hp).trans hp_eq⟩
  · rintro ⟨p, hp, rfl⟩
    exact paretoRevIndex_mem hp

/-- If `x` is injective on `{0, ..., n}` and there are no current Pareto records strictly between
`j` and `I_p^{(n)}`, then `x j < x (I_p^{(n)})`. -/
theorem lt_paretoRevIndex_of_no_record_between_of_injOn {x : ℕ → ℝ} {n p j : ℕ}
    (hinj : Set.InjOn x (Set.Iic n)) (hp : p < paretoRecordCount x n)
    (hj : j < paretoRevIndex x n p)
    (hbetween : ∀ r ∈ paretoRecordIndices x n, r < paretoRevIndex x n p → r < j) :
    x j < x (paretoRevIndex x n p) := by
  classical
  by_contra hle
  push Not at hle
  let T : Finset ℕ := Finset.Ico j (paretoRevIndex x n p)
  have hTne : T.Nonempty := ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, hj⟩⟩
  obtain ⟨m, hmT, hm_max⟩ := Finset.exists_max_image T x hTne
  have hm_bounds := Finset.mem_Ico.mp hmT
  have hip_le : paretoRevIndex x n p ≤ n := paretoRevIndex_le hp
  have hm_lt_n : m < n := lt_of_lt_of_le hm_bounds.2 hip_le
  have hxj_le_xm : x j ≤ x m := hm_max j (Finset.mem_Ico.mpr ⟨le_rfl, hj⟩)
  have hip_lt_xm : x (paretoRevIndex x n p) < x m := by
    have hne : m ≠ paretoRevIndex x n p := ne_of_lt hm_bounds.2
    have hneq := hinj.ne (Set.mem_Iic.mpr (le_of_lt hm_lt_n)) (Set.mem_Iic.mpr hip_le) hne
    exact lt_of_le_of_ne (le_trans hle hxj_le_xm) hneq.symm
  have hm_rec : m ∈ paretoRecordIndices x n := by
    rw [mem_paretoRecordIndices_iff]
    refine ⟨le_of_lt hm_lt_n, fun u hmu hun ↦ ?_⟩
    rcases lt_trichotomy u (paretoRevIndex x n p) with hu_lt | rfl | hu_gt
    · have huT : u ∈ T := Finset.mem_Ico.mpr ⟨le_trans hm_bounds.1 (le_of_lt hmu), hu_lt⟩
      have hne : u ≠ m := ne_of_gt hmu
      have hneq := hinj.ne (Set.mem_Iic.mpr hun) (Set.mem_Iic.mpr (le_of_lt hm_lt_n)) hne
      exact lt_of_le_of_ne (hm_max u huT) hneq
    · exact hip_lt_xm
    · have hip_dom := ((mem_paretoRecordIndices_iff x n _).mp (paretoRevIndex_mem hp)).2
      exact lt_trans (hip_dom u hu_gt hun) hip_lt_xm
  have hlt := hbetween m hm_rec hm_bounds.2
  omega

/-- Gap domination under injectivity on `{0, ..., n}`: if `p + 1 < R_n` and
`I_{p + 1}^{(n)} < j < I_p^{(n)}`, then `x j < x (I_p^{(n)})`. -/
theorem paretoRevIndex_gap_lt_of_injOn {x : ℕ → ℝ} {n p j : ℕ}
    (hinj : Set.InjOn x (Set.Iic n)) (hp1 : p + 1 < paretoRecordCount x n)
    (hj_lo : paretoRevIndex x n (p + 1) < j) (hj_hi : j < paretoRevIndex x n p) :
    x j < x (paretoRevIndex x n p) := by
  have hp : p < paretoRecordCount x n := lt_of_le_of_lt (Nat.le_succ p) hp1
  refine lt_paretoRevIndex_of_no_record_between_of_injOn hinj hp hj_hi fun r hr hrip ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (mem_paretoRecordIndices_iff_exists_paretoRevIndex x n r).mp hr
  have hpq : p < q := by
    by_contra hpq_not
    push Not at hpq_not
    rcases lt_or_eq_of_le hpq_not with hqp | rfl
    · exact not_lt_of_gt (paretoRevIndex_strictAnti hqp hp) hrip
    · exact lt_irrefl _ hrip
  have hp1_le_q : p + 1 ≤ q := hpq
  rcases lt_or_eq_of_le hp1_le_q with hp1_lt_q | rfl
  · exact lt_trans (paretoRevIndex_strictAnti hp1_lt_q hq) hj_lo
  · exact hj_lo

/-- If `x` is injective on `{0, ..., n}`, every index strictly preceding the smallest current
Pareto record index `I_{R_n - 1}^{(n)}` has strictly smaller value. -/
theorem lt_paretoRevIndex_last_of_injOn {x : ℕ → ℝ} {n j : ℕ}
    (hinj : Set.InjOn x (Set.Iic n))
    (hj : j < paretoRevIndex x n (paretoRecordCount x n - 1)) :
    x j < x (paretoRevIndex x n (paretoRecordCount x n - 1)) := by
  have hpos : 0 < paretoRecordCount x n := paretoRecordCount_pos x n
  have hp : paretoRecordCount x n - 1 < paretoRecordCount x n := Nat.sub_lt hpos Nat.zero_lt_one
  refine lt_paretoRevIndex_of_no_record_between_of_injOn hinj hp hj fun r hr hrip ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (mem_paretoRecordIndices_iff_exists_paretoRevIndex x n r).mp hr
  have hle : q ≤ paretoRecordCount x n - 1 := Nat.le_pred_of_lt hq
  rcases lt_or_eq_of_le hle with hq_lt | rfl
  · exact absurd (paretoRevIndex_strictAnti hq_lt hp) (not_lt_of_gt hrip)
  · exact absurd hrip (lt_irrefl _)

end ReverseSortedIndices

end Papers.arxiv_2210_08426
