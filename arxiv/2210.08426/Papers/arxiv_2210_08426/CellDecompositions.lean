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

public import Papers.arxiv_2210_08426.ParetoRecords

/-!
# Index-Chain Cell Decompositions and Finite-Prefix Measurability

This module formalizes the index-chain cell decompositions of broken-record events and the
measurability of Pareto record statistics on finite prefixes `Fin (n + 1) → ℝ` (Naiman and
Torcaso, *A Geometric(1/2) Distribution Associated with Record Breaking*, `arXiv:2210.08426`).

## Main declarations

- **Index chains, cell events, and exact characterizations**:
  `Papers.«arxiv-2210.08426».paretoIndexChains`, `Papers.«arxiv-2210.08426».paretoCellEvent`,
  `Papers.«arxiv-2210.08426».paretoBrokenCount_eq_zero_iff`,
  `Papers.«arxiv-2210.08426».paretoBrokenCount_eq_one_and_recordCount_eq_one_iff`,
  `Papers.«arxiv-2210.08426».paretoBrokenCount_eq_one_and_two_le_recordCount_iff`,
  `Papers.«arxiv-2210.08426».paretoCellEvent_inj_on_chains`,
  `Papers.«arxiv-2210.08426».paretoBrokenCount_eq_and_recordCount_ge_iff`.
- **Measurability on finite prefixes**:
  `Papers.«arxiv-2210.08426».measurableSet_paretoBrokenCount_eq`,
  `Papers.«arxiv-2210.08426».measurableSet_paretoRecordCount_le`,
  `Papers.«arxiv-2210.08426».measurableSet_paretoCellEvent`.

## Source correspondence

- `Manuscript.tex`:
  - Proof of Theorem (`\label{probability0}`, `\label{prob}`, `\label{probabilityexpression}`):
    `paretoBrokenCount_eq_zero_iff`,
    `paretoBrokenCount_eq_one_and_recordCount_eq_one_iff`,
    `paretoBrokenCount_eq_one_and_two_le_recordCount_iff`,
    `paretoIndexChains`, `paretoCellEvent`, `paretoCellEvent_inj_on_chains`,
    `paretoBrokenCount_eq_and_recordCount_ge_iff`.

## Formalization notes

- The `k = 2` case is handled uniformly by the general `k ≥ 2` reduction (formulated here
  for all `k ≥ 1`).
-/

public section

namespace Papers.arxiv_2210_08426

open Finset Function MeasureTheory Set ProbabilityTheory

/-! ### 4. Index Chains, Cell Events, and Exact Broken-Record Characterizations -/

section CellDecompositions

/-- The index set `\mathcal{I}_j` of chains `(i_1, ..., i_j)` satisfying `k - p ≤ i_p` and
`i_p < i_{p - 1}` for `p = 1, ..., j`, with `i_0 = n - 1` (0-indexed via `Fin j → ℕ`).
Guarded at `n = 0` so there is no `ℕ`-subtraction underflow. -/
def paretoIndexChains (n k j : ℕ) : Finset (Fin j → ℕ) :=
  if 1 ≤ n then
    (Fintype.piFinset fun _ : Fin j ↦ Finset.range n).filter fun t ↦
      ∀ p : Fin j, k ≤ t p + (p.1 + 1) ∧ t p < Fin.cases (n - 1) t p.castSucc
  else
    Fintype.piFinset fun _ : Fin j ↦ (∅ : Finset ℕ)

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoIndexChains`. -/
theorem paretoIndexChains_def (n k j : ℕ) :
    paretoIndexChains n k j =
      if 1 ≤ n then
        (Fintype.piFinset fun _ : Fin j ↦ Finset.range n).filter fun t ↦
          ∀ p : Fin j, k ≤ t p + (p.1 + 1) ∧ t p < Fin.cases (n - 1) t p.castSucc
      else
        Fintype.piFinset fun _ : Fin j ↦ (∅ : Finset ℕ) := (rfl)

@[simp, grind =]
theorem mem_paretoIndexChains_iff (n k j : ℕ) (t : Fin j → ℕ) :
    t ∈ paretoIndexChains n k j ↔
      ∀ p : Fin j, k - (p.1 + 1) ≤ t p ∧ t p < Fin.cases (n - 1) t p.castSucc := by
  rw [paretoIndexChains_def]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩ p
      exact ⟨Nat.sub_le_iff_le_add.mpr (h p).1, (h p).2⟩
    · intro h
      have hbound : ∀ (m : ℕ) (hm : m < j), t ⟨m, hm⟩ < n := by
        intro m
        induction m with
        | zero =>
          intro hm
          have hlt := (h ⟨0, hm⟩).2
          change t ⟨0, hm⟩ < n - 1 at hlt
          omega
        | succ m ih =>
          intro hm
          have hlt := (h ⟨m + 1, hm⟩).2
          have hprev : Fin.cases (n - 1) t (⟨m + 1, hm⟩ : Fin j).castSucc =
              t ⟨m, Nat.lt_of_succ_lt hm⟩ := by
            rw [show (⟨m + 1, hm⟩ : Fin j).castSucc =
              (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin j).succ from rfl, Fin.cases_succ]
          rw [hprev] at hlt
          exact lt_trans hlt (ih (Nat.lt_of_succ_lt hm))
      refine ⟨fun p ↦ hbound p.1 p.2, fun p ↦ ?_⟩
      exact ⟨Nat.sub_le_iff_le_add.mp (h p).1, (h p).2⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [hn, ↓reduceIte, Fintype.mem_piFinset, Finset.notMem_empty]
    constructor
    · intro h p
      exact (h p).elim
    · intro h p
      rcases p with ⟨_ | m, hp⟩
      · have h0 := (h ⟨0, hp⟩).2
        change t ⟨0, hp⟩ < 0 at h0
        omega
      · exfalso
        have h0 := (h ⟨0, by omega⟩).2
        change t ⟨0, by omega⟩ < 0 at h0
        omega

/-- Under `k + 1 ≤ n` and `j ≤ k`, the strict upper bound `t p < prev` in
`paretoIndexChains n k j` coincides with the paper's `t p ≤ prev - 1` whenever the lower
bounds `k - (q.1 + 1) ≤ t q` hold. -/
theorem paretoIndexChains_lt_iff_le_sub_one {n k j : ℕ} (hn : k + 1 ≤ n)
    (hj : j ≤ k) {t : Fin j → ℕ} (ht : ∀ q : Fin j, k - (q.1 + 1) ≤ t q) (p : Fin j) :
    t p < Fin.cases (n - 1) t p.castSucc ↔ t p ≤ Fin.cases (n - 1) t p.castSucc - 1 := by
  have hpos : 1 ≤ Fin.cases (n - 1) t p.castSucc := by
    rcases p with ⟨_ | q, hp_lt⟩
    · change 1 ≤ n - 1
      omega
    · have hprev : Fin.cases (n - 1) t (⟨q + 1, hp_lt⟩ : Fin j).castSucc =
          t ⟨q, Nat.lt_of_succ_lt hp_lt⟩ := by
        rw [show (⟨q + 1, hp_lt⟩ : Fin j).castSucc =
          (⟨q, Nat.lt_of_succ_lt hp_lt⟩ : Fin j).succ from rfl, Fin.cases_succ]
      rw [hprev]
      have hq := ht ⟨q, Nat.lt_of_succ_lt hp_lt⟩
      change k - (q + 1) ≤ t ⟨q, Nat.lt_of_succ_lt hp_lt⟩ at hq
      omega
  omega

/-- The cell event corresponding to a chain `t : Fin k → ℕ` at time `n` with `k` broken records
(requiring `1 ≤ k` and `1 ≤ n`; defined as `False` otherwise). -/
def paretoCellEvent (x : ℕ → ℝ) (n k : ℕ) (t : Fin k → ℕ) : Prop :=
  if h : 1 ≤ k ∧ 1 ≤ n then
    let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
    (∀ p : Fin k, x (idx p.castSucc) < x (idx p.succ)) ∧
    (∀ p : Fin k, ∀ j : ℕ, idx p.succ < j → j < idx p.castSucc →
      x j < x (idx p.castSucc)) ∧
    x (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt h.1 Nat.zero_lt_one)⟩) < x n ∧
    x n < x (idx (Fin.last k))
  else False

/-- Definitional unfolding of `Papers.«arxiv-2210.08426».paretoCellEvent`. -/
theorem paretoCellEvent_def (x : ℕ → ℝ) (n k : ℕ) (t : Fin k → ℕ) :
    paretoCellEvent x n k t =
      (if h : 1 ≤ k ∧ 1 ≤ n then
        let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
        (∀ p : Fin k, x (idx p.castSucc) < x (idx p.succ)) ∧
        (∀ p : Fin k, ∀ j : ℕ, idx p.succ < j → j < idx p.castSucc →
          x j < x (idx p.castSucc)) ∧
        x (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt h.1 Nat.zero_lt_one)⟩) < x n ∧
        x n < x (idx (Fin.last k))
      else False) := (rfl)

@[simp]
theorem not_paretoCellEvent_zero_right (x : ℕ → ℝ) (n : ℕ) (t : Fin 0 → ℕ) :
    ¬ paretoCellEvent x n 0 t := by
  simp [paretoCellEvent_def]

@[simp]
theorem not_paretoCellEvent_zero_left (x : ℕ → ℝ) (k : ℕ) (t : Fin k → ℕ) :
    ¬ paretoCellEvent x 0 k t := by
  simp [paretoCellEvent_def]

@[simp, grind =]
theorem paretoCellEvent_iff (x : ℕ → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (t : Fin k → ℕ) :
    paretoCellEvent x n k t ↔
      let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
      (∀ p : Fin k, x (idx p.castSucc) < x (idx p.succ)) ∧
      (∀ p : Fin k, ∀ j : ℕ, idx p.succ < j → j < idx p.castSucc →
        x j < x (idx p.castSucc)) ∧
      x (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩) < x n ∧
      x n < x (idx (Fin.last k)) := by
  simp only [paretoCellEvent_def, hk, hn, and_self, ↓reduceDIte]

private lemma paretoBrokenCount_eq_card_filter_revIndex {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    paretoBrokenCount x n =
      ((Finset.range (paretoRecordCount x (n - 1))).filter
        fun m ↦ x (paretoRevIndex x (n - 1) m) ≤ x n).card := by
  classical
  rw [paretoBrokenCount_def, paretoBrokenRecords_eq_filter x hn]
  symm
  refine Finset.card_bij
    (fun m _ ↦ (paretoRevIndex x (n - 1) m, x (paretoRevIndex x (n - 1) m))) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    refine Finset.mem_filter.mpr ⟨?_, hm.2⟩
    rw [mem_paretoCurrentRecords_iff_mem_indices]
    exact ⟨paretoRevIndex_mem hm.1, rfl⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    have hidx : paretoRevIndex x (n - 1) m₁ = paretoRevIndex x (n - 1) m₂ :=
      (Prod.ext_iff.mp heq).1
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd hidx (ne_of_gt (paretoRevIndex_strictAnti hlt hm₂.1))
    · rfl
    · exact absurd hidx (ne_of_lt (paretoRevIndex_strictAnti hgt hm₁.1))
  · intro p hp
    rw [Finset.mem_filter, mem_paretoCurrentRecords_iff_mem_indices] at hp
    obtain ⟨m, hm, hm_eq⟩ :=
      (mem_paretoRecordIndices_iff_exists_paretoRevIndex x (n - 1) p.1).mp hp.1.1
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ?_⟩, ?_⟩
    · rw [hm_eq, ← hp.1.2]
      exact hp.2
    · exact Prod.ext hm_eq (hp.1.2.symm ▸ congrArg x hm_eq)

private lemma paretoBrokenCount_eq_iff_bounds_of_lt {x : ℕ → ℝ} {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkr : k + 1 ≤ paretoRecordCount x (n - 1)) :
    paretoBrokenCount x n = k ↔
      x (paretoRevIndex x (n - 1) (k - 1)) ≤ x n ∧
      x n < x (paretoRevIndex x (n - 1) k) := by
  rw [paretoBrokenCount_eq_card_filter_revIndex hn]
  let S : Finset ℕ := (Finset.range (paretoRecordCount x (n - 1))).filter
    fun m ↦ x (paretoRevIndex x (n - 1) m) ≤ x n
  change S.card = k ↔ _
  constructor
  · intro hcard
    have hnot : ¬ x (paretoRevIndex x (n - 1) k) ≤ x n := by
      intro hle
      have hsub : Finset.range (k + 1) ⊆ S := by
        intro m hm
        rw [Finset.mem_range] at hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmk | rfl
        · exact le_trans (le_of_lt (paretoRevIndex_value_strictMono hmk hkr)) hle
        · exact hle
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at hle_card
      omega
    have hle_prev : x (paretoRevIndex x (n - 1) (k - 1)) ≤ x n := by
      by_contra hlt
      push Not at hlt
      have hsub : S ⊆ Finset.range (k - 1) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_range]
        by_contra hm_ge
        push Not at hm_ge
        rcases lt_or_eq_of_le hm_ge with hkm | rfl
        · exact not_le_of_gt (lt_trans hlt (paretoRevIndex_value_strictMono hkm hm.1)) hm.2
        · exact not_le_of_gt hlt hm.2
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at hle_card
      omega
    exact ⟨hle_prev, lt_of_not_ge hnot⟩
  · rintro ⟨hle_prev, hgt_k⟩
    have hSeq : S = Finset.range k := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hmr, hle⟩
        by_contra hm_ge
        push Not at hm_ge
        rcases lt_or_eq_of_le hm_ge with hkm | rfl
        · exact not_le_of_gt (lt_trans hgt_k (paretoRevIndex_value_strictMono hkm hmr)) hle
        · exact not_le_of_gt hgt_k hle
      · intro hmk
        refine ⟨by omega, ?_⟩
        have hm_le : m ≤ k - 1 := by omega
        rcases lt_or_eq_of_le hm_le with hml | rfl
        · exact le_trans (le_of_lt (paretoRevIndex_value_strictMono hml (by omega))) hle_prev
        · exact hle_prev
    rw [hSeq, Finset.card_range]

/-- At `n ≥ 1`, zero records are broken at time `n` if and only if `x n < x (n - 1)`. -/
theorem paretoBrokenCount_eq_zero_iff (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    paretoBrokenCount x n = 0 ↔ x n < x (n - 1) := by
  rw [paretoBrokenCount_eq_card_filter_revIndex hn, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have h0 := h (Finset.mem_range.mpr (paretoRecordCount_pos x (n - 1)))
    rw [paretoRevIndex_zero] at h0
    exact lt_of_not_ge h0
  · intro hlt m hm
    rw [Finset.mem_range] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [paretoRevIndex_zero]
      exact not_le_of_gt hlt
    · have hmono := paretoRevIndex_value_strictMono hm_pos hm
      rw [paretoRevIndex_zero] at hmono
      exact not_le_of_gt (lt_trans hlt hmono)

/-- At `n ≥ 1` under injectivity on `{0, ..., n}`, the event `{B_n = 1, R_{n - 1} = 1}`
holds if and only if `x j < x (n - 1)` for all `j < n - 1` and `x (n - 1) < x n`. -/
theorem paretoBrokenCount_eq_one_and_recordCount_eq_one_iff {x : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hinj : Set.InjOn x (Set.Iic n)) :
    (paretoBrokenCount x n = 1 ∧ paretoRecordCount x (n - 1) = 1) ↔
      (∀ j < n - 1, x j < x (n - 1)) ∧ x (n - 1) < x n := by
  constructor
  · rintro ⟨hB, hR⟩
    have hinj_prev : Set.InjOn x (Set.Iic (n - 1)) :=
      hinj.mono fun j hj ↦ Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hj) (Nat.sub_le n 1))
    have hforall : ∀ j < n - 1, x j < x (n - 1) := by
      intro j hj
      have hj' : j < paretoRevIndex x (n - 1) (paretoRecordCount x (n - 1) - 1) := by
        simpa [hR] using hj
      simpa [hR] using lt_paretoRevIndex_last_of_injOn hinj_prev hj'
    have hnot0 : paretoBrokenCount x n ≠ 0 := by omega
    have hle : x (n - 1) ≤ x n := by
      by_contra hlt
      push Not at hlt
      exact hnot0 ((paretoBrokenCount_eq_zero_iff x hn).mpr hlt)
    have hne : x (n - 1) ≠ x n :=
      hinj.ne (Set.mem_Iic.mpr (Nat.sub_le n 1)) (Set.mem_Iic.mpr le_rfl) (by omega)
    exact ⟨hforall, lt_of_le_of_ne hle hne⟩
  · rintro ⟨hforall, hlt⟩
    have hidx : paretoRecordIndices x (n - 1) = {n - 1} := by
      ext j
      simp only [mem_paretoRecordIndices_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hj_le, hdom⟩
        by_contra hj_ne
        have hj_lt : j < n - 1 := lt_of_le_of_ne hj_le hj_ne
        exact not_lt_of_gt (hdom (n - 1) hj_lt le_rfl) (hforall j hj_lt)
      · rintro rfl
        exact ⟨le_rfl, fun m hm hmn ↦ (not_le_of_gt hm hmn).elim⟩
    have hR : paretoRecordCount x (n - 1) = 1 := by
      rw [paretoRecordCount_eq_card_indices, hidx, Finset.card_singleton]
    have hB : paretoBrokenCount x n = 1 := by
      rw [paretoBrokenCount_eq_card_filter_revIndex hn, hR]
      have hfilt : ((Finset.range 1).filter fun m ↦ x (paretoRevIndex x (n - 1) m) ≤ x n) =
          {0} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hm, _⟩; omega
        · rintro rfl
          refine ⟨Nat.zero_lt_one, ?_⟩
          rw [paretoRevIndex_zero]
          exact le_of_lt hlt
      rw [hfilt, Finset.card_singleton]
    exact ⟨hB, hR⟩

/-- Any `i ≤ n - 2` whose interval `(i, n - 1)` is dominated by `x (n - 1)` and satisfies
`x (n - 1) < x n < x i` must equal `paretoRevIndex x (n - 1) 1`. -/
theorem eq_paretoRevIndex_one_of_gap_lt {x : ℕ → ℝ} {n i : ℕ} (hn : 2 ≤ n)
    (hi : i ≤ n - 2) (hgap : ∀ j ∈ Finset.Ioo i (n - 1), x j < x (n - 1))
    (hlt₁ : x (n - 1) < x n) (hlt₂ : x n < x i) :
    i = paretoRevIndex x (n - 1) 1 := by
  have hi_lt : i < n - 1 := by omega
  have hxi : x (n - 1) < x i := lt_trans hlt₁ hlt₂
  have hirec : i ∈ paretoRecordIndices x (n - 1) := by
    rw [mem_paretoRecordIndices_iff]
    refine ⟨le_of_lt hi_lt, fun j hij hjn ↦ ?_⟩
    rcases lt_or_eq_of_le hjn with hjlt | rfl
    · exact lt_trans (hgap j (Finset.mem_Ioo.mpr ⟨hij, hjlt⟩)) hxi
    · exact hxi
  obtain ⟨p, hp, rfl⟩ := (mem_paretoRecordIndices_iff_exists_paretoRevIndex x (n - 1) i).mp hirec
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hp_eq : p = 0 := by omega
    subst hp_eq
    rw [paretoRevIndex_zero] at hi_lt
    exact lt_irrefl _ hi_lt
  rcases eq_or_lt_of_le hp_pos with rfl | hp1
  · rfl
  · exfalso
    have hlt_prev : paretoRevIndex x (n - 1) p < paretoRevIndex x (n - 1) 1 :=
      paretoRevIndex_strictAnti hp1 hp
    have h1_pos : (0 : ℕ) < 1 := Nat.zero_lt_one
    have h1_lt_R : 1 < paretoRecordCount x (n - 1) := lt_trans hp1 hp
    have hlt_zero : paretoRevIndex x (n - 1) 1 < paretoRevIndex x (n - 1) 0 :=
      paretoRevIndex_strictAnti h1_pos h1_lt_R
    rw [paretoRevIndex_zero] at hlt_zero
    have h1_mem := (mem_paretoRecordIndices_iff x (n - 1) _).mp (paretoRevIndex_mem h1_lt_R)
    have hgt : x (n - 1) < x (paretoRevIndex x (n - 1) 1) := h1_mem.2 (n - 1) hlt_zero le_rfl
    have hlt_gap := hgap (paretoRevIndex x (n - 1) 1) (Finset.mem_Ioo.mpr ⟨hlt_prev, hlt_zero⟩)
    exact not_lt_of_gt hlt_gap hgt

/-- At `n ≥ 2` under injectivity on `{0, ..., n}`, the event `{B_n = 1, R_{n - 1} ≥ 2}`
holds if and only if there exists `i ≤ n - 2` such that `x j < x (n - 1)` for all
`j ∈ Finset.Ioo i (n - 1)` and `x (n - 1) < x n < x i`. -/
theorem paretoBrokenCount_eq_one_and_two_le_recordCount_iff {x : ℕ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hinj : Set.InjOn x (Set.Iic n)) :
    (paretoBrokenCount x n = 1 ∧ 2 ≤ paretoRecordCount x (n - 1)) ↔
      ∃ i ≤ n - 2, (∀ j ∈ Finset.Ioo i (n - 1), x j < x (n - 1)) ∧
        x (n - 1) < x n ∧ x n < x i := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨hB, hR⟩
    have hbounds := (paretoBrokenCount_eq_iff_bounds_of_lt hn1 le_rfl hR).mp hB
    rw [paretoRevIndex_zero] at hbounds
    have hne : x (n - 1) ≠ x n :=
      hinj.ne (Set.mem_Iic.mpr (Nat.sub_le n 1)) (Set.mem_Iic.mpr le_rfl) (by omega)
    have hlt₁ : x (n - 1) < x n := lt_of_le_of_ne hbounds.1 hne
    have hinj_prev : Set.InjOn x (Set.Iic (n - 1)) :=
      hinj.mono fun j hj ↦ Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hj) (Nat.sub_le n 1))
    have hi_lt : paretoRevIndex x (n - 1) 1 < paretoRevIndex x (n - 1) 0 :=
      paretoRevIndex_strictAnti Nat.zero_lt_one hR
    rw [paretoRevIndex_zero] at hi_lt
    refine ⟨paretoRevIndex x (n - 1) 1, by omega, fun j hj ↦ ?_, hlt₁, hbounds.2⟩
    rw [Finset.mem_Ioo] at hj
    have hgap := paretoRevIndex_gap_lt_of_injOn hinj_prev (p := 0) hR hj.1 (by simpa using hj.2)
    simpa using hgap
  · rintro ⟨i, hi, hgap, hlt₁, hlt₂⟩
    have hi_eq := eq_paretoRevIndex_one_of_gap_lt hn hi hgap hlt₁ hlt₂
    have hi_lt : i < n - 1 := by omega
    have hxi : x (n - 1) < x i := lt_trans hlt₁ hlt₂
    have hirec : i ∈ paretoRecordIndices x (n - 1) := by
      rw [mem_paretoRecordIndices_iff]
      refine ⟨le_of_lt hi_lt, fun j hij hjn ↦ ?_⟩
      rcases lt_or_eq_of_le hjn with hjlt | rfl
      · exact lt_trans (hgap j (Finset.mem_Ioo.mpr ⟨hij, hjlt⟩)) hxi
      · exact hxi
    have hsub : {i, n - 1} ⊆ paretoRecordIndices x (n - 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hirec
      · exact last_mem_paretoRecordIndices x (n - 1)
    have hR : 2 ≤ paretoRecordCount x (n - 1) := by
      rw [paretoRecordCount_eq_card_indices]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (ne_of_lt hi_lt)] at hcard
      exact hcard
    have hB : paretoBrokenCount x n = 1 := by
      rw [paretoBrokenCount_eq_iff_bounds_of_lt hn1 le_rfl hR, paretoRevIndex_zero, ← hi_eq]
      exact ⟨le_of_lt hlt₁, hlt₂⟩
    exact ⟨hB, hR⟩

/-- Unique-index variant of `paretoBrokenCount_eq_one_and_two_le_recordCount_iff`. -/
theorem paretoBrokenCount_eq_one_and_two_le_recordCount_iff_existsUnique {x : ℕ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hinj : Set.InjOn x (Set.Iic n)) :
    (paretoBrokenCount x n = 1 ∧ 2 ≤ paretoRecordCount x (n - 1)) ↔
      ∃! i : ℕ, i ≤ n - 2 ∧ (∀ j ∈ Finset.Ioo i (n - 1), x j < x (n - 1)) ∧
        x (n - 1) < x n ∧ x n < x i := by
  rw [paretoBrokenCount_eq_one_and_two_le_recordCount_iff hn hinj]
  constructor
  · rintro ⟨i, hi, hgap, hlt₁, hlt₂⟩
    refine ⟨i, ⟨hi, hgap, hlt₁, hlt₂⟩, fun j ⟨hj, hjgap, hj1, hj2⟩ ↦ ?_⟩
    exact (eq_paretoRevIndex_one_of_gap_lt hn hj hjgap hj1 hj2).trans
      (eq_paretoRevIndex_one_of_gap_lt hn hi hgap hlt₁ hlt₂).symm
  · rintro ⟨i, hi, -⟩
    exact ⟨i, hi⟩

private lemma paretoCellEvent_chain_properties {x : ℕ → ℝ} {n k : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {t : Fin k → ℕ}
    (ht : t ∈ paretoIndexChains n k k) (he : paretoCellEvent x n k t) :
    let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
    StrictAnti idx ∧ StrictMono (x ∘ idx) ∧
      (∀ q : Fin (k + 1), idx q ∈ paretoRecordIndices x (n - 1)) ∧
      (∀ q : Fin (k + 1), idx q = paretoRevIndex x (n - 1) q.1) ∧
      k + 1 ≤ paretoRecordCount x (n - 1) ∧ paretoBrokenCount x n = k := by
  intro idx
  rw [mem_paretoIndexChains_iff] at ht
  rw [paretoCellEvent_iff x hk hn] at he
  rcases he with ⟨hinc, hgap, hxn_lo, hxn_hi⟩
  have hanti : StrictAnti idx := by
    refine Fin.strictAnti_iff_succ_lt.mpr fun p ↦ ?_
    change t p < Fin.cases (n - 1) t p.castSucc
    exact (ht p).2
  have hxmono : StrictMono (x ∘ idx) :=
    Fin.strictMono_iff_lt_succ.mpr fun p ↦ hinc p
  have hmem_rec : ∀ q : Fin (k + 1), idx q ∈ paretoRecordIndices x (n - 1) := by
    intro q
    rw [mem_paretoRecordIndices_iff]
    refine ⟨?_, fun j hqj hjn ↦ ?_⟩
    · have := hanti.antitone (Fin.zero_le q)
      simpa [idx] using this
    · by_cases hex : ∃ r : Fin (k + 1), idx r = j
      · obtain ⟨r, rfl⟩ := hex
        have hrq : r < q := hanti.lt_iff_gt.mp hqj
        exact hxmono hrq
      · have hq0 : q ≠ 0 := by
          rintro rfl
          change n - 1 < j at hqj
          omega
        let S : Finset (Fin (k + 1)) := Finset.univ.filter fun r ↦ j < idx r
        have h0S : (0 : Fin (k + 1)) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change j < n - 1
          rcases eq_or_lt_of_le hjn with rfl | hjlt
          · exact False.elim (hex ⟨0, rfl⟩)
          · exact hjlt
        obtain ⟨r, hrS, hrmax⟩ := Finset.exists_max_image S (fun r : Fin (k + 1) ↦ r.1) ⟨0, h0S⟩
        have hr_lt_q : r < q := by
          by_contra hrq
          push Not at hrq
          have hle := hanti.antitone hrq
          have hj_lt := (Finset.mem_filter.mp hrS).2
          omega
        have hr_lt_k : r.1 < k := lt_of_lt_of_le hr_lt_q (Nat.le_of_lt_succ q.2)
        let p : Fin k := ⟨r.1, hr_lt_k⟩
        have hp_cast : p.castSucc = r := Fin.ext rfl
        have hj_gt_succ : idx p.succ < j := by
          by_contra hj_le
          push Not at hj_le
          rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
          · have hmemS : p.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩
            have hle := hrmax p.succ hmemS
            change r.1 + 1 ≤ r.1 at hle
            omega
          · exact hex ⟨p.succ, hj_eq.symm⟩
        have hj_lt_cast : j < idx p.castSucc := by
          rw [hp_cast]
          exact (Finset.mem_filter.mp hrS).2
        have hxj := hgap p j hj_gt_succ hj_lt_cast
        have hcast_lt_q : p.castSucc < q := hp_cast ▸ hr_lt_q
        exact lt_trans hxj (hxmono hcast_lt_q)
  have hcount : k + 1 ≤ paretoRecordCount x (n - 1) := by
    rw [paretoRecordCount_eq_card_indices, ← Fintype.card_fin (k + 1)]
    refine Finset.card_le_card_of_injOn idx (fun q _ ↦ hmem_rec q) ?_
    intro a _ b _ hab
    exact hanti.injective hab
  have hrev_eq : ∀ q : Fin (k + 1), idx q = paretoRevIndex x (n - 1) q.1 := by
    intro q
    rcases q with ⟨m, hm⟩
    induction m with
    | zero =>
      simp [idx]
    | succ m ih =>
      have hm_lt : m < k + 1 := Nat.lt_of_succ_lt hm
      have ih' : idx ⟨m, hm_lt⟩ = paretoRevIndex x (n - 1) m := ih hm_lt
      obtain ⟨r, hr, heq⟩ := (mem_paretoRecordIndices_iff_exists_paretoRevIndex x (n - 1) _).mp
        (hmem_rec ⟨m + 1, hm⟩)
      have hlt_prev : paretoRevIndex x (n - 1) r < paretoRevIndex x (n - 1) m := by
        rw [heq, ← ih']
        exact hanti (Nat.lt_succ_self m)
      have hm_lt_r : m < r := by
        by_contra hrm
        push Not at hrm
        rcases lt_or_eq_of_le hrm with hr_lt | rfl
        · exact not_lt_of_gt (paretoRevIndex_strictAnti hr_lt (by omega)) hlt_prev
        · exact lt_irrefl _ hlt_prev
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_lt_r) with rfl | hm1_lt_r
      · exact heq.symm
      · exfalso
        have hm_k : m < k := Nat.lt_of_succ_lt_succ hm
        let p : Fin k := ⟨m, hm_k⟩
        have hp_cast : p.castSucc = ⟨m, hm_lt⟩ := rfl
        have hp_succ : p.succ = ⟨m + 1, hm⟩ := rfl
        have hmid_lt : paretoRevIndex x (n - 1) r < paretoRevIndex x (n - 1) (m + 1) :=
          paretoRevIndex_strictAnti hm1_lt_r hr
        have hmid_gt : paretoRevIndex x (n - 1) (m + 1) < paretoRevIndex x (n - 1) m :=
          paretoRevIndex_strictAnti (Nat.lt_succ_self m) (lt_trans hm1_lt_r hr)
        have hmid_mem := (mem_paretoRecordIndices_iff x (n - 1) _).mp
          (paretoRevIndex_mem (lt_trans hm1_lt_r hr))
        have h1 : x (idx p.castSucc) < x (paretoRevIndex x (n - 1) (m + 1)) := by
          rw [hp_cast, ih']
          exact hmid_mem.2 _ hmid_gt (paretoRevIndex_le (by omega))
        have h2 : x (paretoRevIndex x (n - 1) (m + 1)) < x (idx p.castSucc) := by
          refine hgap p _ ?_ ?_
          · change idx p.succ < paretoRevIndex x (n - 1) (m + 1)
            rw [hp_succ, ← heq]
            exact hmid_lt
          · change paretoRevIndex x (n - 1) (m + 1) < idx p.castSucc
            rw [hp_cast, ih']
            exact hmid_gt
        exact not_lt_of_gt h2 h1
  have hbroken : paretoBrokenCount x n = k := by
    rw [paretoBrokenCount_eq_iff_bounds_of_lt hn hk hcount]
    have hk_sub : idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩ =
        paretoRevIndex x (n - 1) (k - 1) :=
      hrev_eq ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
    have hk_last : idx (Fin.last k) = paretoRevIndex x (n - 1) k :=
      hrev_eq (Fin.last k)
    rw [← hk_sub, ← hk_last]
    exact ⟨le_of_lt hxn_lo, hxn_hi⟩
  exact ⟨hanti, hxmono, hmem_rec, hrev_eq, hcount, hbroken⟩

/-- Every index chain `t ∈ paretoIndexChains n k k` satisfying `paretoCellEvent x n k t` must
agree with the reverse-sorted record indices `p ↦ paretoRevIndex x (n - 1) (p.1 + 1)`. -/
theorem paretoCellEvent_eq_paretoRevIndex {x : ℕ → ℝ} {n k : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {t : Fin k → ℕ}
    (ht : t ∈ paretoIndexChains n k k) (he : paretoCellEvent x n k t) (p : Fin k) :
    t p = paretoRevIndex x (n - 1) (p.1 + 1) := by
  have hprop := paretoCellEvent_chain_properties hk hn ht he
  have hrev := hprop.2.2.2.1 p.succ
  simpa using hrev

/-- Uniqueness of the active cell chain: at most one `t ∈ paretoIndexChains n k k` can satisfy
`paretoCellEvent x n k t`. -/
theorem paretoCellEvent_inj_on_chains {x : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ t₁ ∈ paretoIndexChains n k k, ∀ t₂ ∈ paretoIndexChains n k k,
      paretoCellEvent x n k t₁ → paretoCellEvent x n k t₂ → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ he₁ he₂
  funext p
  exact (paretoCellEvent_eq_paretoRevIndex hk hn ht₁ he₁ p).trans
    (paretoCellEvent_eq_paretoRevIndex hk hn ht₂ he₂ p).symm

/-- The cell events indexed by `t ∈ paretoIndexChains n k k` are pairwise disjoint as subsets
of `ℕ → ℝ`. -/
theorem pairwiseDisjoint_setOf_paretoCellEvent (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (paretoIndexChains n k k : Set (Fin k → ℕ)).PairwiseDisjoint
      fun t ↦ {x : ℕ → ℝ | paretoCellEvent x n k t} := by
  intro t₁ ht₁ t₂ ht₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (paretoCellEvent_inj_on_chains hk hn t₁ ht₁ t₂ ht₂ hx₁ hx₂)

/-- The finite-tuple cell events indexed by `t ∈ paretoIndexChains n k k` are pairwise disjoint
as subsets of `Fin (n + 1) → ℝ`. -/
theorem pairwiseDisjoint_setOf_paretoCellEvent_fin (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (paretoIndexChains n k k : Set (Fin k → ℕ)).PairwiseDisjoint
      fun t ↦ {v : Fin (n + 1) → ℝ |
        paretoCellEvent (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n k t} := by
  intro t₁ ht₁ t₂ ht₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  exact hne (paretoCellEvent_inj_on_chains hk hn t₁ ht₁ t₂ ht₂
    (Set.mem_ofPred_eq.mp hv₁) (Set.mem_ofPred_eq.mp hv₂))

/-- General cell decomposition for `k ≥ 1` under injectivity on `{0, ..., n}` and `k + 1 ≤ n`:
`B_n = k ∧ R_{n - 1} ≥ k + 1` holds if and only if there exists `t ∈ paretoIndexChains n k k`
such that `paretoCellEvent x n k t` holds. -/
theorem paretoBrokenCount_eq_and_recordCount_ge_iff {x : ℕ → ℝ} {n k : ℕ}
    (hk : 1 ≤ k) (hn : k + 1 ≤ n) (hinj : Set.InjOn x (Set.Iic n)) :
    (paretoBrokenCount x n = k ∧ k + 1 ≤ paretoRecordCount x (n - 1)) ↔
      ∃ t ∈ paretoIndexChains n k k, paretoCellEvent x n k t := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨hB, hR⟩
    let t : Fin k → ℕ := fun p ↦ paretoRevIndex x (n - 1) (p.1 + 1)
    let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
    have hidx_eq : ∀ q : Fin (k + 1), idx q = paretoRevIndex x (n - 1) q.1 := by
      intro q
      cases q using Fin.cases with
      | zero => simp [idx]
      | succ p => simp [idx, t]
    have ht_chain : t ∈ paretoIndexChains n k k := by
      rw [mem_paretoIndexChains_iff]
      intro p
      have hlt_prev : t p < Fin.cases (n - 1) t p.castSucc := by
        change idx p.succ < idx p.castSucc
        rw [hidx_eq p.succ, hidx_eq p.castSucc]
        exact paretoRevIndex_strictAnti (Nat.lt_succ_self p.1) (by omega)
      have htail : ∀ d m : ℕ, m + d = k → d ≤ paretoRevIndex x (n - 1) m := by
        intro d
        induction d with
        | zero => intro _ _; exact Nat.zero_le _
        | succ d ih =>
          intro m hmd
          have hstep : paretoRevIndex x (n - 1) (m + 1) < paretoRevIndex x (n - 1) m :=
            paretoRevIndex_strictAnti (Nat.lt_succ_self m) (by omega)
          have hih := ih (m + 1) (by omega)
          omega
      exact ⟨htail (k - (p.1 + 1)) (p.1 + 1) (by omega), hlt_prev⟩
    have ht_cell : paretoCellEvent x n k t := by
      rw [paretoCellEvent_iff x hk hn1]
      change (∀ p : Fin k, x (idx p.castSucc) < x (idx p.succ)) ∧
        (∀ p : Fin k, ∀ j : ℕ, idx p.succ < j → j < idx p.castSucc →
          x j < x (idx p.castSucc)) ∧
        x (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩) < x n ∧
        x n < x (idx (Fin.last k))
      have hinj_prev : Set.InjOn x (Set.Iic (n - 1)) :=
        hinj.mono fun j hj ↦ Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hj) (Nat.sub_le n 1))
      have hbounds := (paretoBrokenCount_eq_iff_bounds_of_lt hn1 hk hR).mp hB
      have hprev_le : paretoRevIndex x (n - 1) (k - 1) ≤ n - 1 :=
        paretoRevIndex_le (by omega)
      have hne : x (paretoRevIndex x (n - 1) (k - 1)) ≠ x n :=
        hinj.ne (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
      have hxn_lo : x (paretoRevIndex x (n - 1) (k - 1)) < x n :=
        lt_of_le_of_ne hbounds.1 hne
      refine ⟨fun p ↦ ?_, fun p j hj_lo hj_hi ↦ ?_, ?_, ?_⟩
      · rw [hidx_eq p.castSucc, hidx_eq p.succ]
        exact paretoRevIndex_value_strictMono (Nat.lt_succ_self p.1) (by omega)
      · have hj_lo' : paretoRevIndex x (n - 1) (p.1 + 1) < j := by
          simpa [hidx_eq p.succ] using hj_lo
        have hj_hi' : j < paretoRevIndex x (n - 1) p.1 := by
          simpa [hidx_eq p.castSucc] using hj_hi
        simpa [hidx_eq p.castSucc] using
          paretoRevIndex_gap_lt_of_injOn hinj_prev (by omega) hj_lo' hj_hi'
      · rw [hidx_eq ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩]
        exact hxn_lo
      · rw [hidx_eq (Fin.last k)]
        exact hbounds.2
    exact ⟨t, ht_chain, ht_cell⟩
  · rintro ⟨t, ht, he⟩
    have hprop := paretoCellEvent_chain_properties hk hn1 ht he
    exact ⟨hprop.2.2.2.2.2, hprop.2.2.2.2.1⟩

end CellDecompositions

/-! ### 5. Measurability on `Fin (n + 1) → ℝ` -/

section Measurability

private lemma measurable_eval_extend (n i : ℕ) :
    Measurable fun v : Fin (n + 1) → ℝ ↦
      if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0 := by
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

private lemma measurableSet_mem_paretoRecordIndices (n m i : ℕ) :
    MeasurableSet
      {v : Fin (n + 1) → ℝ |
        i ∈ paretoRecordIndices
          (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m} := by
  by_cases him : i ≤ m
  · have heq :
        {v : Fin (n + 1) → ℝ |
          i ∈ paretoRecordIndices
            (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m} =
          ⋂ j : {j : ℕ // j ∈ Finset.Ioc i m},
            {v : Fin (n + 1) → ℝ |
              (if h : j.1 ≤ n then v ⟨j.1, Nat.lt_succ_of_le h⟩ else 0) <
                (if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0)} := by
      ext v
      simp only [Set.mem_ofPred_eq, mem_paretoRecordIndices_iff, Set.mem_iInter,
        Finset.mem_Ioc, Subtype.forall, him, true_and]
      exact ⟨fun h j hj ↦ h j hj.1 hj.2, fun h j hj₁ hj₂ ↦ h j ⟨hj₁, hj₂⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_eval_extend n j.1) (measurable_eval_extend n i)
  · have heq :
        {v : Fin (n + 1) → ℝ |
          i ∈ paretoRecordIndices
            (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, mem_paretoRecordIndices_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h
      exact (him h).elim
    rw [heq]
    exact MeasurableSet.empty

/-- Measurability of `paretoRecordCount` on finite prefixes `Fin (n + 1) → ℝ`. -/
theorem measurable_paretoRecordCount (n m : ℕ) :
    Measurable fun v : Fin (n + 1) → ℝ ↦
      paretoRecordCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m := by
  classical
  let f : ℕ → (Fin (n + 1) → ℝ) → ℕ := fun i v ↦
    if i ∈ paretoRecordIndices (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m
    then 1 else 0
  have hf_meas : ∀ i : ℕ, Measurable (f i) := fun i ↦
    Measurable.ite (measurableSet_mem_paretoRecordIndices n m i) measurable_const measurable_const
  have heq :
      (fun v : Fin (n + 1) → ℝ ↦
        paretoRecordCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m) =
      fun v ↦ ∑ i ∈ Finset.range (m + 1), f i v := by
    funext v
    rw [paretoRecordCount_eq_card_indices]
    have hsub :
        paretoRecordIndices (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m =
          (Finset.range (m + 1)).filter fun i ↦
            i ∈ paretoRecordIndices
              (fun k ↦ if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0) m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, mem_paretoRecordIndices_iff]
      tauto
    rw [hsub, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum (Finset.range (m + 1)) fun i _ ↦ hf_meas i

/-- Measurability of `paretoBrokenCount` on finite prefixes `Fin (n + 1) → ℝ`. -/
theorem measurable_paretoBrokenCount (n m : ℕ) :
    Measurable fun v : Fin (n + 1) → ℝ ↦
      paretoBrokenCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [paretoBrokenCount_zero]
    exact measurable_const
  · have heq :
        (fun v : Fin (n + 1) → ℝ ↦
          paretoBrokenCount
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m) =
        fun v ↦
          paretoRecordCount
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (m - 1) + 1 -
          paretoRecordCount
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m := by
      funext v
      have hcons := paretoRecordCount_add_paretoBrokenCount
        (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) hm
      omega
    rw [heq]
    exact ((measurable_paretoRecordCount n (m - 1)).add measurable_const).sub
      (measurable_paretoRecordCount n m)

/-- Measurability of the event `{v : Fin (n + 1) → ℝ | B_n = k}`. -/
theorem measurableSet_paretoBrokenCount_eq (n k : ℕ) :
    MeasurableSet
      {v : Fin (n + 1) → ℝ |
        paretoBrokenCount
          (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = k} :=
  (measurableSet_singleton k).preimage (measurable_paretoBrokenCount n n)

/-- Measurability of the event `{v : Fin (n + 1) → ℝ | R_m ≤ k}`. -/
theorem measurableSet_paretoRecordCount_le (n m k : ℕ) :
    MeasurableSet
      {v : Fin (n + 1) → ℝ |
        paretoRecordCount
          (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) m ≤ k} :=
  (MeasurableSet.of_discrete (s := Set.Iic k)).preimage (measurable_paretoRecordCount n m)

/-- Measurability of the cell event `{v : Fin (n + 1) → ℝ | paretoCellEvent ... n k t}`. -/
theorem measurableSet_paretoCellEvent (n k : ℕ) (t : Fin k → ℕ) :
    MeasurableSet
      {v : Fin (n + 1) → ℝ |
        paretoCellEvent
          (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n k t} := by
  by_cases hkn : 1 ≤ k ∧ 1 ≤ n
  · rcases hkn with ⟨hk, hn⟩
    let idx : Fin (k + 1) → ℕ := Fin.cases (n - 1) t
    let A : Set (Fin (n + 1) → ℝ) :=
      ⋂ p : Fin k,
        {v | (if h : idx p.castSucc ≤ n then v ⟨idx p.castSucc, Nat.lt_succ_of_le h⟩ else 0) <
             (if h : idx p.succ ≤ n then v ⟨idx p.succ, Nat.lt_succ_of_le h⟩ else 0)}
    let B : Set (Fin (n + 1) → ℝ) :=
      ⋂ p : Fin k, ⋂ j : {j : ℕ // idx p.succ < j ∧ j < idx p.castSucc},
        {v | (if h : j.1 ≤ n then v ⟨j.1, Nat.lt_succ_of_le h⟩ else 0) <
             (if h : idx p.castSucc ≤ n then v ⟨idx p.castSucc, Nat.lt_succ_of_le h⟩ else 0)}
    let C : Set (Fin (n + 1) → ℝ) :=
      {v | (if h : idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩ ≤ n
            then v ⟨idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩,
              Nat.lt_succ_of_le h⟩ else 0) <
           (if h : n ≤ n then v ⟨n, Nat.lt_succ_of_le h⟩ else 0)}
    let D : Set (Fin (n + 1) → ℝ) :=
      {v | (if h : n ≤ n then v ⟨n, Nat.lt_succ_of_le h⟩ else 0) <
           (if h : idx (Fin.last k) ≤ n
            then v ⟨idx (Fin.last k), Nat.lt_succ_of_le h⟩ else 0)}
    have heq :
        {v : Fin (n + 1) → ℝ |
          paretoCellEvent
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n k t} =
          A ∩ B ∩ C ∩ D := by
      ext v
      simp only [Set.mem_ofPred_eq, paretoCellEvent_iff _ hk hn, Set.mem_inter_iff,
        Set.mem_iInter, Subtype.forall, A, B, C, D, idx]
      tauto
    have hA : MeasurableSet A := MeasurableSet.iInter fun p ↦
      measurableSet_lt (measurable_eval_extend n (idx p.castSucc))
        (measurable_eval_extend n (idx p.succ))
    have hB : MeasurableSet B := MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_eval_extend n j.1) (measurable_eval_extend n (idx p.castSucc))
    have hC : MeasurableSet C :=
      measurableSet_lt
        (measurable_eval_extend n (idx ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩))
        (measurable_eval_extend n n)
    have hD : MeasurableSet D :=
      measurableSet_lt (measurable_eval_extend n n) (measurable_eval_extend n (idx (Fin.last k)))
    rw [heq]
    exact ((hA.inter hB).inter hC).inter hD
  · have heq :
        {v : Fin (n + 1) → ℝ |
          paretoCellEvent
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n k t} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, paretoCellEvent_def, hkn, ↓reduceDIte,
        Set.mem_empty_iff_false]
    rw [heq]
    exact MeasurableSet.empty

end Measurability

end Papers.arxiv_2210_08426
