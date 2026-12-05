module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repacking and Permutation Building Blocks for Lemma 1 (`arXiv:2202.10904v1`, §3.2)

Provides the two structural transformations used in Lemma 1 (`exists_nice_solution`): stripping
non-huge items from heavy near-exact bins (`step1_initial_partition`) and constructing an
in-class permutation moving type-1 items to `S(\psi, 1)` and type-2 items to `S(\psi, 2)` while
preserving unit-size items (`exists_perm_on_finset`).

## Main declarations

- `step1_initial_partition`: strips non-huge items from bins of size `≥ 1 + δ` and partitions
  near-exact bins into type-1 (`[1 + 2δ, 1 + Δ)`, huge only) and type-2 (`[1, 1 + 2δ)`).
- `exists_perm_on_finset`: constructs a permutation `τ : Equiv.Perm (Fin n)` supported on `H`
  mapping `U₁` monotonically downward into `S₁`, `U₂` monotonically upward into `S₂`, and
  preserving `{j | s j = 1}`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.2, proof of Lemma 1 (lines 182–184 and 194–197).
-/

public section

namespace Papers.arxiv_2202_10904

section NiceRepack

private theorem stripNonHugeBin {n : ℕ} {Δ : ℝ}
    {s : Fin n → ℝ} (hs : IsValidSizes s) {δ : ℝ}
    {B : Finset (Fin n)} (hB : IsNearExactBin Δ s B) :
    ∃ B' ⊆ B, IsNearExactBin Δ s B' ∧
      (1 + δ ≤ binSize s B' → ∀ j ∈ B', isHuge δ s j) := by
  classical
  let bad : Finset (Fin n) → Finset (Fin n) := fun C ↦ C.filter (fun j ↦ ¬ isHuge δ s j)
  suffices h : ∀ m : ℕ, ∀ C : Finset (Fin n), (bad C).card = m →
      IsNearExactBin Δ s C →
      ∃ B' ⊆ C, IsNearExactBin Δ s B' ∧ (1 + δ ≤ binSize s B' → ∀ j ∈ B', isHuge δ s j) from
    h (bad B).card B rfl hB
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro C hm_eq hC
    by_cases hcond : binSize s C < 1 + δ ∨ ∀ j ∈ C, isHuge δ s j
    · refine ⟨C, Finset.Subset.rfl, hC, fun hge ↦ hcond.elim (fun h ↦ absurd hge (not_le.mpr h)) id⟩
    · push Not at hcond
      obtain ⟨hC_ge, x, hxC, hx_nh⟩ := hcond
      have hx_lt : s x < δ := by rwa [isHuge_iff, not_le] at hx_nh
      have hx_pos : 0 < s x := (isValidSizes_iff.mp hs x).1
      have hCx_ne : IsNearExactBin Δ s (C.erase x) := by
        rw [isNearExactBin_iff, binSize_erase s hxC]
        rw [isNearExactBin_iff] at hC
        exact ⟨by linarith, by linarith⟩
      have hbad_lt : (bad (C.erase x)).card < m := by
        rw [← hm_eq, show bad (C.erase x) = (bad C).erase x by
          ext y; simp only [bad, Finset.mem_filter, Finset.mem_erase]; tauto]
        exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hxC, hx_nh⟩)
      obtain ⟨B', hB'sub, hB'ne, hB'huge⟩ := ih _ hbad_lt (C.erase x) rfl hCx_ne
      exact ⟨B', hB'sub.trans (Finset.erase_subset x C), hB'ne, hB'huge⟩

/-- Step 1 of Lemma 1 (`GRBC_arxiv.tex` lines 182–184): isolates unit-size items into singleton
bins, strips non-huge items from heavy near-exact bins, and splits near-exact bins at
`1 + 2 * δ`. -/
theorem step1_initial_partition {n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {s : Fin n → ℝ} (hs : IsValidSizes s)
    (sol : Finpartition (Finset.univ : Finset (Fin n))) :
    let δ := afptasDelta Δ
    ∃ (sol' : Finpartition (Finset.univ : Finset (Fin n))) (T₁' T₂' : Finset (Finset (Fin n))),
      Disjoint T₁' T₂' ∧
      T₁' ∪ T₂' = @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s)
        (Classical.decPred _) sol'.parts ∧
      nebcReward Δ s sol ≤ T₁'.card + T₂'.card ∧
      (∀ B ∈ T₁', 1 + 2 * δ ≤ binSize s B ∧ binSize s B < 1 + Δ ∧ ∀ j ∈ B, isHuge δ s j) ∧
      (∀ B ∈ T₂', 1 ≤ binSize s B ∧ binSize s B < 1 + 2 * δ) ∧
      (∀ j : Fin n, s j = 1 → {j} ∈ T₂') ∧
      (∀ B ∈ sol'.parts, B ∉ T₁' ∪ T₂' → ∃ j : Fin n, B = {j} ∧ s j < 1) := by
  classical
  let δ := afptasDelta Δ
  have hδpos : 0 < δ := afptasDelta_pos hΔpos hΔle
  have hδq : δ ≤ 1 / 4 := afptasDelta_le_quarter hΔpos hΔle
  let keepCond : Finset (Fin n) → Prop := fun B ↦ IsNearExactBin Δ s B ∧ ∀ j ∈ B, s j < 1
  let keepSub : Finset (Fin n) → Finset (Fin n) := fun B ↦
    if h : keepCond B then (stripNonHugeBin hs (δ := δ) h.1).choose else ∅
  have hkeepSub_eq : ∀ B (h : keepCond B),
      keepSub B = (stripNonHugeBin hs (δ := δ) h.1).choose := fun B h ↦ dite_eq_left h
  have hkeepSub_sub : ∀ B (h : keepCond B), keepSub B ⊆ B := fun B h ↦ by
    rw [hkeepSub_eq B h]; exact (stripNonHugeBin hs (δ := δ) h.1).choose_spec.1
  let col : Fin n → Sum (Finset (Fin n)) (Fin n) := fun j ↦
    if j ∈ keepSub (sol.part j) then Sum.inl (sol.part j) else Sum.inr j
  let sol' : Finpartition (Finset.univ : Finset (Fin n)) := partitionOfColoring col
  have hcol_inl : ∀ j B, col j = Sum.inl B ↔ j ∈ keepSub B ∧ sol.part j = B := fun j B ↦ by
    dsimp only [col]; by_cases hj : j ∈ keepSub (sol.part j)
    · rw [ite_eq_left hj, Sum.inl.injEq]
      exact ⟨fun heq ↦ ⟨heq ▸ hj, heq⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right hj]
      exact ⟨fun h ↦ (nomatch h), fun ⟨hjB, heq⟩ ↦ absurd (heq ▸ hjB) hj⟩
  have hcol_inr : ∀ j x, col j = Sum.inr x ↔ j ∉ keepSub (sol.part j) ∧ j = x := fun j x ↦ by
    dsimp only [col]; by_cases hj : j ∈ keepSub (sol.part j)
    · rw [ite_eq_left hj]; exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd hj h.1⟩
    · rw [ite_eq_right hj, Sum.inr.injEq]; exact ⟨fun h ↦ ⟨hj, h⟩, (·.2)⟩
  have hkeep_parts : ∀ B ∈ sol.parts, keepCond B → keepSub B ∈ sol'.parts := fun B hB hk ↦ by
    have hsp := (stripNonHugeBin hs (δ := δ) hk.1).choose_spec
    have hne : (keepSub B).Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have h1 := (isNearExactBin_iff.mp (hkeepSub_eq B hk ▸ hsp.2.1)).1
      rw [hmt, binSize_empty] at h1; linarith
    rw [mem_parts_partitionOfColoring_iff]
    refine ⟨hne, Sum.inl B, fun j ↦ ?_⟩
    rw [hcol_inl]
    exact ⟨fun hj ↦ ⟨hj, sol.part_eq_of_mem hB (hkeepSub_sub B hk hj)⟩, (·.1)⟩
  have hsing_part : ∀ j : Fin n, ¬ keepCond (sol.part j) → {j} ∈ sol'.parts := fun j hnot ↦ by
    have hmt : keepSub (sol.part j) = ∅ := by dsimp only [keepSub]; rw [dite_eq_right hnot]
    rw [mem_parts_partitionOfColoring_iff]
    refine ⟨⟨j, Finset.mem_singleton_self j⟩, Sum.inr j, fun x ↦ ?_⟩
    rw [hcol_inr, Finset.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨by rw [hmt]; exact Finset.notMem_empty _, rfl⟩, (·.2)⟩
  have hparts_cases : ∀ B' ∈ sol'.parts,
      (∃ B ∈ sol.parts, ∃ _hk : keepCond B, B' = keepSub B) ∨ (∃ j : Fin n, B' = {j}) := by
    intro B' hB'
    rw [mem_parts_partitionOfColoring_iff] at hB'
    rcases hB' with ⟨⟨j₀, hj0⟩, B | j₁, hk⟩
    · obtain ⟨hj0B, rfl⟩ := (hcol_inl j₀ B).mp ((hk j₀).mp hj0)
      have hmem := sol.part_mem.mpr (Finset.mem_univ j₀)
      have hkc : keepCond (sol.part j₀) := by
        by_contra hn; dsimp only [keepSub] at hj0B; rw [dite_eq_right hn] at hj0B
        exact Finset.notMem_empty _ hj0B
      refine Or.inl ⟨sol.part j₀, hmem, hkc, ?_⟩
      ext j; rw [hk j, hcol_inl]
      exact ⟨(·.1), fun hj ↦ ⟨hj, sol.part_eq_of_mem hmem (hkeepSub_sub _ hkc hj)⟩⟩
    · obtain ⟨hjk, rfl⟩ := (hcol_inr j₀ j₁).mp ((hk j₀).mp hj0)
      refine Or.inr ⟨j₀, ?_⟩
      ext j; rw [hk j, hcol_inr, Finset.mem_singleton]
      exact ⟨(·.2), by rintro rfl; exact ⟨hjk, rfl⟩⟩
  let good' := sol'.parts.filter (IsNearExactBin Δ s)
  let T₁' := good'.filter fun B ↦ 1 + 2 * δ ≤ binSize s B
  let T₂' := good'.filter fun B ↦ binSize s B < 1 + 2 * δ
  have hTdisj : Disjoint T₁' T₂' := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    simp only [T₁', T₂', Finset.mem_filter] at h1 h2; linarith
  have hTunion : T₁' ∪ T₂' = good' := by
    ext B; simp only [T₁', T₂', good', Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (·.1) (·.1),
      fun h ↦ if hle : 1 + 2 * δ ≤ binSize s B then Or.inl ⟨h, hle⟩ else Or.inr ⟨h, not_le.mp hle⟩⟩
  refine ⟨sol', T₁', T₂', hTdisj, hTunion, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nebcReward_def, partitionReward_def, ← Finset.card_union_of_disjoint hTdisj, hTunion]
    let goodSol := sol.parts.filter (IsNearExactBin Δ s)
    have hmap : ∀ B ∈ goodSol, ∃ B' ∈ good', B' ⊆ B := by
      intro B hB; rw [Finset.mem_filter] at hB
      by_cases hk : keepCond B
      · have hsp := (stripNonHugeBin hs (δ := δ) hk.1).choose_spec
        exact ⟨keepSub B, Finset.mem_filter.mpr
          ⟨hkeep_parts B hB.1 hk, hkeepSub_eq B hk ▸ hsp.2.1⟩, hkeepSub_sub B hk⟩
      · have hex : ∃ j ∈ B, ¬ s j < 1 := by by_contra hn; push Not at hn; exact hk ⟨hB.2, hn⟩
        rcases hex with ⟨j, hjB, hj1⟩
        have hsj : s j = 1 := le_antisymm (isValidSizes_iff.mp hs j).2 (not_lt.mp hj1)
        have hmem := hsing_part j (by rwa [sol.part_eq_of_mem hB.1 hjB])
        exact ⟨{j}, Finset.mem_filter.mpr ⟨hmem, by
          rw [isNearExactBin_iff, binSize_singleton, hsj]; exact ⟨le_rfl, by linarith⟩⟩,
          Finset.singleton_subset_iff.mpr hjB⟩
    let pick : Finset (Fin n) → Finset (Fin n) := fun B ↦
      if h : B ∈ goodSol then (hmap B h).choose else ∅
    refine Finset.card_le_card_of_injOn pick (fun B hB ↦ by
      rw [Finset.mem_coe] at hB ⊢; dsimp only [pick]; rw [dite_eq_left hB]
      exact (hmap B hB).choose_spec.1) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
    rw [Finset.mem_coe] at hB₁ hB₂
    have h1 := (hmap B₁ hB₁).choose_spec; have h2 := (hmap B₂ hB₂).choose_spec
    have hp1 : pick B₁ = (hmap B₁ hB₁).choose := dite_eq_left hB₁
    have hp2 : pick B₂ = (hmap B₂ hB₂).choose := dite_eq_left hB₂
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr
      (sol'.ne_bot (Finset.mem_filter.mp (hp1 ▸ h1.1)).1)
    exact (sol.part_eq_of_mem (Finset.mem_filter.mp hB₁).1 ((hp1 ▸ h1.2) hx)).symm.trans
      (sol.part_eq_of_mem (Finset.mem_filter.mp hB₂).1 ((hp2 ▸ h2.2) (heq ▸ hx)))
  · intro B' hB'; simp only [T₁', good', Finset.mem_filter] at hB'
    rcases hparts_cases B' hB'.1.1 with ⟨B, _, hk, rfl⟩ | ⟨j, rfl⟩
    · have hsp := (stripNonHugeBin hs (δ := δ) hk.1).choose_spec
      exact ⟨hB'.2, (isNearExactBin_iff.mp hB'.1.2).2, (hkeepSub_eq B hk ▸ hsp.2.2) (by linarith)⟩
    · rw [binSize_singleton] at hB'; have := (isValidSizes_iff.mp hs j).2; linarith
  · intro B' hB'; simp only [T₂', good', Finset.mem_filter] at hB'
    exact ⟨(isNearExactBin_iff.mp hB'.1.2).1, hB'.2⟩
  · intro j hsj
    have hnot : ¬ keepCond (sol.part j) := fun hk ↦ by
      linarith [hk.2 j (sol.mem_part (Finset.mem_univ j))]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsing_part j hnot, by
      rw [isNearExactBin_iff, binSize_singleton, hsj]; exact ⟨le_rfl, by linarith⟩⟩, by
      rw [binSize_singleton, hsj]; linarith⟩
  · intro B' hB' hnot; rw [hTunion] at hnot
    rcases hparts_cases B' hB' with ⟨B, _, hk, rfl⟩ | ⟨j, rfl⟩
    · exact absurd (Finset.mem_filter.mpr ⟨hB',
        hkeepSub_eq B hk ▸ (stripNonHugeBin hs (δ := δ) hk.1).choose_spec.2.1⟩) hnot
    · refine ⟨j, rfl, lt_of_le_of_ne (isValidSizes_iff.mp hs j).2 fun hsj ↦ hnot ?_⟩
      exact Finset.mem_filter.mpr ⟨hB', by
        rw [isNearExactBin_iff, binSize_singleton, hsj]; exact ⟨le_rfl, by linarith⟩⟩

/-- Constructs an in-class permutation `τ` moving `U₁` into `S₁` (non-increasing sizes), `U₂`
into `S₂` (non-decreasing sizes), fixing `Hᶜ`, and preserving unit-size items `{j | s j = 1}`.
-/
theorem exists_perm_on_finset {n : ℕ} {s : Fin n → ℝ} (H U₁ U₂ S₁ S₂ : Finset (Fin n))
    (hs_le : ∀ j ∈ H, s j ≤ 1)
    (hU1H : U₁ ⊆ H) (hU2H : U₂ ⊆ H) (hS1H : S₁ ⊆ H) (hS2H : S₂ ⊆ H)
    (hdjU : Disjoint U₁ U₂) (hdjS : Disjoint S₁ S₂)
    (hc1 : U₁.card ≤ S₁.card) (hc2 : U₂.card ≤ S₂.card)
    (hs1 : ∀ x ∈ S₁, ∀ y ∈ H \ S₁, s x ≤ s y)
    (hs2 : ∀ x ∈ S₂, ∀ y ∈ H \ S₂, s y ≤ s x)
    (hU1_lt : ∀ j ∈ U₁, s j < 1)
    (hU2_eq : (∃ j ∈ H \ (U₁ ∪ U₂), s j = 1) → ∀ j ∈ U₂, s j = 1) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ j ∉ H, τ j = j) ∧
      (∀ j ∈ H, τ j ∈ H) ∧
      (∀ j ∈ U₁, τ j ∈ S₁ ∧ s (τ j) ≤ s j) ∧
      (∀ j ∈ U₂, τ j ∈ S₂ ∧ s j ≤ s (τ j)) ∧
      (∀ j : Fin n, s (τ j) = 1 ↔ s j = 1) := by
  classical
  let A₁ := U₁ \ S₁; let B₁ := S₁ \ U₁
  let A₂ := U₂ \ S₂; let B₂ := S₂ \ U₂
  have hcard1 : A₁.card ≤ B₁.card := by
    have h1 := Finset.card_sdiff_add_card_inter U₁ S₁
    have h2 := Finset.card_sdiff_add_card_inter S₁ U₁
    rw [Finset.inter_comm] at h2; dsimp only [A₁, B₁]; omega
  have hcard2 : A₂.card ≤ B₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter U₂ S₂
    have h2 := Finset.card_sdiff_add_card_inter S₂ U₂
    rw [Finset.inter_comm] at h2; dsimp only [A₂, B₂]; omega
  let e1 : A₁ ↪ B₁ := (A₁.equivFin.toEmbedding).trans
    ((Fin.castLEEmb hcard1).trans B₁.equivFin.symm.toEmbedding)
  let e2 : A₂ ↪ B₂ := (A₂.equivFin.toEmbedding).trans
    ((Fin.castLEEmb hcard2).trans B₂.equivFin.symm.toEmbedding)
  let A := U₁ ∪ U₂
  have hAH : A ⊆ H := Finset.union_subset hU1H hU2H
  let f : Fin n → Fin n := fun j ↦
    if h1 : j ∈ A₁ then (e1 ⟨j, h1⟩).1 else if h2 : j ∈ A₂ then (e2 ⟨j, h2⟩).1 else j
  have hf_A1 : ∀ (j : Fin n) (h : j ∈ A₁), f j = (e1 ⟨j, h⟩).1 := fun j h ↦ by
    dsimp only [f]; rw [dite_eq_left h]
  have hf_A2 : ∀ (j : Fin n) (h1 : j ∉ A₁) (h2 : j ∈ A₂), f j = (e2 ⟨j, h2⟩).1 := fun j h1 h2 ↦ by
    dsimp only [f]; rw [dite_eq_right h1, dite_eq_left h2]
  have hf_fix : ∀ j, j ∉ A₁ → j ∉ A₂ → f j = j := fun j h1 h2 ↦ by
    dsimp only [f]; rw [dite_eq_right h1, dite_eq_right h2]
  have hf_mem1 : ∀ j ∈ U₁, f j ∈ S₁ ∧ s (f j) ≤ s j := fun j hj ↦ by
    by_cases hjs : j ∈ S₁
    · rw [hf_fix j (fun h ↦ (Finset.mem_sdiff.mp h).2 hjs)
        (fun h ↦ (Finset.disjoint_left.mp hdjU hj) (Finset.sdiff_subset h))]
      exact ⟨hjs, le_rfl⟩
    · have h1 : j ∈ A₁ := Finset.mem_sdiff.mpr ⟨hj, hjs⟩
      have hm := (e1 ⟨j, h1⟩).2; rw [hf_A1 j h1]
      exact ⟨Finset.sdiff_subset hm, hs1 _ (Finset.sdiff_subset hm) j
        (Finset.mem_sdiff.mpr ⟨hU1H hj, hjs⟩)⟩
  have hf_mem2 : ∀ j ∈ U₂, f j ∈ S₂ ∧ s j ≤ s (f j) := fun j hj ↦ by
    have hn1 : j ∉ A₁ := fun h ↦ (Finset.disjoint_right.mp hdjU hj) (Finset.sdiff_subset h)
    by_cases hjs : j ∈ S₂
    · rw [hf_fix j hn1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hjs)]; exact ⟨hjs, le_rfl⟩
    · have h2 : j ∈ A₂ := Finset.mem_sdiff.mpr ⟨hj, hjs⟩
      have hm := (e2 ⟨j, h2⟩).2; rw [hf_A2 j hn1 h2]
      exact ⟨Finset.sdiff_subset hm, hs2 _ (Finset.sdiff_subset hm) j
        (Finset.mem_sdiff.mpr ⟨hU2H hj, hjs⟩)⟩
  have hf_memH : ∀ j ∈ A, f j ∈ H := fun j hj ↦
    (Finset.mem_union.mp hj).elim (fun h ↦ hS1H (hf_mem1 j h).1) (fun h ↦ hS2H (hf_mem2 j h).1)
  have hf_inj : Set.InjOn f A := fun x hx y hy heq ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · have hnx2 : x ∉ A₂ := fun h ↦ (Finset.disjoint_left.mp hdjU hx1) (Finset.sdiff_subset h)
      have hny2 : y ∉ A₂ := fun h ↦ (Finset.disjoint_left.mp hdjU hy1) (Finset.sdiff_subset h)
      by_cases hxs : x ∈ S₁ <;> by_cases hys : y ∈ S₁
      · exact (hf_fix x (fun h ↦ (Finset.mem_sdiff.mp h).2 hxs) hnx2).symm.trans
          (heq.trans (hf_fix y (fun h ↦ (Finset.mem_sdiff.mp h).2 hys) hny2))
      · have h1 : y ∈ A₁ := Finset.mem_sdiff.mpr ⟨hy1, hys⟩
        have hfx := hf_fix x (fun h ↦ (Finset.mem_sdiff.mp h).2 hxs) hnx2
        exact absurd (hfx ▸ heq ▸ hf_A1 y h1 ▸ (e1 ⟨y, h1⟩).2)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hx1)
      · have h1 : x ∈ A₁ := Finset.mem_sdiff.mpr ⟨hx1, hxs⟩
        have hfy := hf_fix y (fun h ↦ (Finset.mem_sdiff.mp h).2 hys) hny2
        exact absurd (hfy ▸ heq ▸ hf_A1 x h1 ▸ (e1 ⟨x, h1⟩).2)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hy1)
      · have h1x : x ∈ A₁ := Finset.mem_sdiff.mpr ⟨hx1, hxs⟩
        have h1y : y ∈ A₁ := Finset.mem_sdiff.mpr ⟨hy1, hys⟩
        rw [hf_A1 x h1x, hf_A1 y h1y] at heq
        exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
    · exact absurd (heq ▸ (hf_mem1 x hx1).1) (Finset.disjoint_right.mp hdjS (hf_mem2 y hy2).1)
    · exact absurd (heq ▸ (hf_mem1 y hy1).1) (Finset.disjoint_right.mp hdjS (hf_mem2 x hx2).1)
    · have hnx1 : x ∉ A₁ := fun h ↦ (Finset.disjoint_right.mp hdjU hx2) (Finset.sdiff_subset h)
      have hny1 : y ∉ A₁ := fun h ↦ (Finset.disjoint_right.mp hdjU hy2) (Finset.sdiff_subset h)
      by_cases hxs : x ∈ S₂ <;> by_cases hys : y ∈ S₂
      · exact (hf_fix x hnx1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hxs)).symm.trans
          (heq.trans (hf_fix y hny1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hys)))
      · have h2 : y ∈ A₂ := Finset.mem_sdiff.mpr ⟨hy2, hys⟩
        have hfx := hf_fix x hnx1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hxs)
        exact absurd (hfx ▸ heq ▸ hf_A2 y hny1 h2 ▸ (e2 ⟨y, h2⟩).2)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hx2)
      · have h2 : x ∈ A₂ := Finset.mem_sdiff.mpr ⟨hx2, hxs⟩
        have hfy := hf_fix y hny1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hys)
        exact absurd (hfy ▸ heq ▸ hf_A2 x hnx1 h2 ▸ (e2 ⟨x, h2⟩).2)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hy2)
      · have h2x : x ∈ A₂ := Finset.mem_sdiff.mpr ⟨hx2, hxs⟩
        have h2y : y ∈ A₂ := Finset.mem_sdiff.mpr ⟨hy2, hys⟩
        rw [hf_A2 x hnx1 h2x, hf_A2 y hny1 h2y] at heq
        exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
  let U_unit := H.filter fun j ↦ s j = 1
  have hf_unit : ∀ j ∈ A, s (f j) = 1 ↔ s j = 1 := by
    intro j hj; rcases Finset.mem_union.mp hj with hj1 | hj2
    · have h1 := (hf_mem1 j hj1).2; have h2 := hU1_lt j hj1
      exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h (by linarith)⟩
    · by_cases hex : ∃ w ∈ H \ A, s w = 1
      · have hsj := hU2_eq hex j hj2
        exact ⟨fun _ ↦ hsj, fun _ ↦ le_antisymm (hs_le _ (hf_memH j hj)) (hsj ▸ (hf_mem2 j hj2).2)⟩
      · have hUu_sub : U_unit ⊆ U₂ := fun w hw ↦ by
          rw [Finset.mem_filter] at hw; by_contra hn
          by_cases hw1 : w ∈ U₁
          · exact absurd hw.2 (ne_of_lt (hU1_lt w hw1))
          · exact hex ⟨w, Finset.mem_sdiff.mpr ⟨hw.1,
              fun h ↦ (Finset.mem_union.mp h).elim hw1 hn⟩, hw.2⟩
        have hUu_sub_S2 : U_unit ⊆ S₂ := fun w hw ↦ by
          by_contra hn
          have hS2u : S₂ ⊆ U_unit := fun x hx ↦ Finset.mem_filter.mpr ⟨hS2H hx, le_antisymm
            (hs_le x (hS2H hx)) ((Finset.mem_filter.mp hw).2 ▸ hs2 x hx w
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hn⟩))⟩
          have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hw, hS2u⟩)
          rw [Finset.card_insert_of_notMem hn] at hcard
          have := Finset.card_le_card hUu_sub; omega
        have hn1 : j ∉ A₁ := fun h ↦ (Finset.disjoint_right.mp hdjU hj2) (Finset.sdiff_subset h)
        by_cases hjs : j ∈ S₂
        · rw [hf_fix j hn1 (fun h ↦ (Finset.mem_sdiff.mp h).2 hjs)]
        · have h2 : j ∈ A₂ := Finset.mem_sdiff.mpr ⟨hj2, hjs⟩
          have hfj_nu : s (f j) ≠ 1 := fun h ↦ (Finset.mem_sdiff.mp (hf_A2 j hn1 h2 ▸
            (e2 ⟨j, h2⟩).2)).2 (hUu_sub (Finset.mem_filter.mpr ⟨hf_memH j hj, h⟩))
          have hj_nu : s j ≠ 1 := fun h ↦ hjs (hUu_sub_S2 (Finset.mem_filter.mpr ⟨hU2H hj2, h⟩))
          exact ⟨fun h ↦ absurd h hfj_nu, fun h ↦ absurd h hj_nu⟩
  let B := A.image f
  have hBH : B ⊆ H := Finset.image_subset_iff.mpr hf_memH
  have hcard_part : ∀ (P : Fin n → Prop) [DecidablePred P],
      (∀ j ∈ A, P (f j) ↔ P j) → (H.filter P \ A).card = (H.filter P \ B).card := by
    intro P _ hP
    have hAB : (H.filter P ∩ A).card = (H.filter P ∩ B).card :=
      Finset.card_bij (fun j _ ↦ f j)
        (fun j hj ↦ by
          rw [Finset.mem_inter, Finset.mem_filter] at hj
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨hf_memH j hj.2, (hP j hj.2).mpr hj.1.2⟩, Finset.mem_image_of_mem f hj.2⟩)
        (fun x hx y hy h ↦ hf_inj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 h)
        (fun y hy ↦ by
          rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_image] at hy
          rcases hy.2 with ⟨x, hxA, rfl⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨hAH hxA, (hP x hxA).mp hy.1.2⟩, hxA⟩, rfl⟩)
    have h1 := Finset.card_sdiff_add_card_inter (H.filter P) A
    have h2 := Finset.card_sdiff_add_card_inter (H.filter P) B
    omega
  let H_nu := H.filter fun j ↦ s j ≠ 1
  let UA := U_unit \ A; let UB := U_unit \ B
  let NA := H_nu \ A; let NB := H_nu \ B
  have hcard_u : UA.card = UB.card := hcard_part (fun j ↦ s j = 1) hf_unit
  have hcard_nu : NA.card = NB.card :=
    hcard_part (fun j ↦ s j ≠ 1) fun j hj ↦ not_congr (hf_unit j hj)
  let gu : ↥UA ≃ ↥UB :=
    UA.equivFin.trans ((Equiv.cast (congrArg Fin hcard_u)).trans UB.equivFin.symm)
  let gnu : ↥NA ≃ ↥NB :=
    NA.equivFin.trans ((Equiv.cast (congrArg Fin hcard_nu)).trans NB.equivFin.symm)
  let τfun : Fin n → Fin n := fun j ↦
    if hA : j ∈ A then f j else if hu : j ∈ UA then (gu ⟨j, hu⟩).1
    else if hnu : j ∈ NA then (gnu ⟨j, hnu⟩).1 else j
  let tag : Fin n → Fin 4 := fun z ↦
    if z ∈ A then 0 else if z ∈ UA then 1 else if z ∈ NA then 2 else 3
  let imgTag : Fin n → Fin 4 := fun y ↦
    if y ∈ B then 0 else if y ∈ UB then 1 else if y ∈ NB then 2 else 3
  have hτ_cases : ∀ z, (z ∈ A ∧ tag z = 0 ∧ τfun z = f z ∧ τfun z ∈ B) ∨
      (∃ hu : z ∈ UA, tag z = 1 ∧ τfun z = (gu ⟨z, hu⟩).1 ∧ τfun z ∈ UB) ∨
      (∃ hnu : z ∈ NA, tag z = 2 ∧ τfun z = (gnu ⟨z, hnu⟩).1 ∧ τfun z ∈ NB) ∨
      (z ∉ H ∧ tag z = 3 ∧ τfun z = z) := fun z ↦ by
    by_cases hzA : z ∈ A
    · have ht : τfun z = f z := by dsimp only [τfun]; rw [dite_eq_left hzA]
      exact Or.inl ⟨hzA, by dsimp only [tag]; rw [ite_eq_left hzA], ht,
        ht ▸ Finset.mem_image_of_mem f hzA⟩
    · by_cases hzu : z ∈ UA
      · have ht : τfun z = (gu ⟨z, hzu⟩).1 := by
          dsimp only [τfun]; rw [dite_eq_right hzA, dite_eq_left hzu]
        exact Or.inr (Or.inl ⟨hzu, by
          dsimp only [tag]; rw [ite_eq_right hzA, ite_eq_left hzu],
          ht, ht ▸ (gu ⟨z, hzu⟩).2⟩)
      · by_cases hznu : z ∈ NA
        · have ht : τfun z = (gnu ⟨z, hznu⟩).1 := by
            dsimp only [τfun]; rw [dite_eq_right hzA, dite_eq_right hzu, dite_eq_left hznu]
          exact Or.inr (Or.inr (Or.inl ⟨hznu,
            by
              dsimp only [tag]
              rw [ite_eq_right hzA, ite_eq_right hzu, ite_eq_left hznu],
            ht, ht ▸ (gnu ⟨z, hznu⟩).2⟩))
        · have hzH : z ∉ H := fun hzH ↦ by
            by_cases hsz : s z = 1
            · exact hzu (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hzH, hsz⟩, hzA⟩)
            · exact hznu (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hzH, hsz⟩, hzA⟩)
          exact Or.inr (Or.inr (Or.inr ⟨hzH,
            by
              dsimp only [tag]
              rw [ite_eq_right hzA, ite_eq_right hzu, ite_eq_right hznu],
            by dsimp only [τfun]; rw [dite_eq_right hzA, dite_eq_right hzu, dite_eq_right hznu]⟩))
  have himgTag : ∀ z, imgTag (τfun z) = tag z := fun z ↦ by
    rcases hτ_cases z with ⟨_, htz, _, hzB⟩ | ⟨_, htz, _, hzUB⟩ | ⟨_, htz, _, hzNB⟩ |
        ⟨hzH, htz, hfz⟩ <;> dsimp only [imgTag] <;> rw [htz]
    · rw [ite_eq_left hzB]
    · rw [ite_eq_right (Finset.mem_sdiff.mp hzUB).2, ite_eq_left hzUB]
    · have hz_nUB : τfun z ∉ UB := fun h ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzNB).1).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      rw [ite_eq_right (Finset.mem_sdiff.mp hzNB).2, ite_eq_right hz_nUB, ite_eq_left hzNB]
    · have hz_nB : z ∉ B := fun h ↦ hzH (hBH h)
      have hz_nUB : z ∉ UB := fun h ↦ hzH (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      have hz_nNB : z ∉ NB := fun h ↦ hzH (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      rw [hfz, ite_eq_right hz_nB, ite_eq_right hz_nUB, ite_eq_right hz_nNB]
  have hτ_inj : Function.Injective τfun := fun x y hxy ↦ by
    have ht : tag x = tag y := (himgTag x).symm.trans ((congrArg imgTag hxy).trans (himgTag y))
    rcases hτ_cases x with ⟨hxA, htx, hfx, _⟩ | ⟨hxu, htx, hgx, _⟩ |
        ⟨hxnu, htx, hgnx, _⟩ | ⟨_, htx, hfx⟩ <;>
      rcases hτ_cases y with ⟨hyA, hty, hfy, _⟩ | ⟨hyu, hty, hgy, _⟩ |
        ⟨hynu, hty, hgny, _⟩ | ⟨_, hty, hfy⟩ <;>
      try (exfalso; rw [htx, hty] at ht; exact absurd ht (by decide))
    · exact hf_inj hxA hyA (hfx.symm.trans (hxy.trans hfy))
    · exact congrArg Subtype.val (gu.injective (Subtype.ext (hgx.symm.trans (hxy.trans hgy))))
    · exact congrArg Subtype.val (gnu.injective (Subtype.ext (hgnx.symm.trans (hxy.trans hgny))))
    · exact hfx.symm.trans (hxy.trans hfy)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τfun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, rfl⟩)
  have hτ_apply : ∀ j, τ j = τfun j := fun _ ↦ rfl
  refine ⟨τ, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · rcases hτ_cases j with ⟨hjA, _⟩ | ⟨hju, _⟩ | ⟨hjnu, _⟩ | ⟨_, _, hfj⟩
    · exact absurd (hAH hjA) hj
    · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hju).1).1 hj
    · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjnu).1).1 hj
    · exact (hτ_apply j).trans hfj
  · rcases hτ_cases j with ⟨hjA, _, hfj, _⟩ | ⟨_, _, _, hUB⟩ | ⟨_, _, _, hNB⟩ | ⟨hjH, _⟩
    · rw [hτ_apply, hfj]; exact hf_memH j hjA
    · rw [hτ_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUB).1).1
    · rw [hτ_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hNB).1).1
    · exact absurd hj hjH
  · rw [hτ_apply]; dsimp only [τfun]; rw [dite_eq_left (Finset.mem_union_left _ hj)]
    exact hf_mem1 j hj
  · rw [hτ_apply]; dsimp only [τfun]; rw [dite_eq_left (Finset.mem_union_right _ hj)]
    exact hf_mem2 j hj
  · rw [hτ_apply]
    rcases hτ_cases j with ⟨hjA, _, hfj, _⟩ | ⟨hju, _, _, hUB⟩ | ⟨hjnu, _, _, hNB⟩ | ⟨_, _, hfj⟩
    · rw [hfj]; exact hf_unit j hjA
    · exact ⟨fun _ ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hju).1).2,
        fun _ ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUB).1).2⟩
    · exact ⟨fun h ↦ absurd h (Finset.mem_filter.mp (Finset.mem_sdiff.mp hNB).1).2,
        fun h ↦ absurd h (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjnu).1).2⟩
    · rw [hfj]

end NiceRepack

end Papers.arxiv_2202_10904
