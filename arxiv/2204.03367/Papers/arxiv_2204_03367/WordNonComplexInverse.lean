module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v1), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.WordAlgebra
public import Papers.arxiv_2204_03367.WordW1Bridge
public import Papers.arxiv_2204_03367.WordNonComplexPerm

import Papers.arxiv_2204_03367.Singularity
import Papers.arxiv_2204_03367.InvolutionBasics
import Mathlib.Tactic

/-!
# Inverse Map and Weight Formula for Non-Complex Linear Subdigraphs

This module extracts the inverse map `(ascPairs, descInterior)` sending a non-complex permutation
`σ` to its valid ascending pair set and downward-interior gap subset, together with the mutual
inverse identities (`permOfPairs_ascPairs_descInterior`, `ascPairs_permOfPairs`,
`descInterior_permOfPairs`), the permutation weight factorization `permWeight_permOfPairs`, and the
word-subset pair-set construction `pairSetOfWordSubset` for Section 3 of Sudip Bera, *A matrix for
counting paths in acyclic colored digraphs* (`arXiv:2204.03367`), verified under standard Lean
axioms.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

section NonComplexInverse

variable {V C : Type*}

private lemma idi_min_in_Icc [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) {x : V}
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < (LinearSubdigraph.permCycleVertices σ x).length)
    (h_not_a : ∃ c, a < c ∧ ∃ _ : c ≤ b,
      (LinearSubdigraph.permCycleVertices σ x)[c]'(by omega) <
        (LinearSubdigraph.permCycleVertices σ x)[a])
    (h_not_b : (∃ c, a ≤ c ∧ ∃ _ : c < b,
        (LinearSubdigraph.permCycleVertices σ x)[c]'(by omega) <
          (LinearSubdigraph.permCycleVertices σ x)[b]) ∨
      (LinearSubdigraph.permCycleVertices σ x)[b] <
        σ ((LinearSubdigraph.permCycleVertices σ x)[b])) :
    ∃ w : V, LinearSubdigraph.IsIDICorner σ w := by
  let L := LinearSubdigraph.permCycleVertices σ x
  let f : ℕ → V := fun j ↦ L[j]?.getD (LinearSubdigraph.cycleMin σ x)
  have hf_lt : ∀ {j : ℕ} (hj : j < L.length), f j = L[j] := fun hj ↦ by
    simp [f, List.getElem?_eq_getElem hj]
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (Finset.Icc a b) f
    ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [Finset.mem_Icc] at hj0_mem
  have hj0_lt : j0 < L.length := hj0_mem.2.trans_lt hb
  obtain ⟨ca, haca, hcab, hca⟩ := h_not_a
  have hja : j0 ≠ a := fun h ↦ by
    have hm := hj0_min ca (Finset.mem_Icc.mpr ⟨haca.le, hcab⟩)
    rw [h, hf_lt (hab.trans_lt hb), hf_lt (hcab.trans_lt hb)] at hm; exact hca.not_ge hm
  have ha_lt_j0 : a < j0 := lt_of_le_of_ne hj0_mem.1 hja.symm
  let w := L[j0]
  have hw_ne_min : w ≠ LinearSubdigraph.cycleMin σ w := by
    have hw_same : σ.SameCycle x w :=
      LinearSubdigraph.mem_permCycleVertices_iff.mp (List.getElem_mem _)
    rw [LinearSubdigraph.cycleMin_congr hw_same.symm,
      ← LinearSubdigraph.getElem_permCycleVertices_zero σ x]
    intro heq
    exact absurd ((LinearSubdigraph.permCycleVertices_nodup σ x).getElem_inj_iff.mp heq) (by omega)
  have hw_lt_inv : w < σ⁻¹ w := by
    rw [LinearSubdigraph.inv_apply_getElem_permCycleVertices σ x (by omega) hj0_lt]
    have hne : w ≠ L[j0 - 1] := fun heq ↦
      absurd ((LinearSubdigraph.permCycleVertices_nodup σ x).getElem_inj_iff.mp heq) (by omega)
    have hm := hj0_min (j0 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hf_lt hj0_lt, hf_lt (by omega : j0 - 1 < L.length)] at hm
    exact lt_of_le_of_ne hm hne
  have hw_lt_app : w < σ w := by
    by_cases hjb : j0 = b
    · subst hjb
      rcases h_not_b with ⟨cb, hacb, hcbb, hcb⟩ | hlt_b
      · exfalso
        have hm := hj0_min cb (Finset.mem_Icc.mpr ⟨hacb, hcbb.le⟩)
        rw [hf_lt hb, hf_lt (Nat.lt_trans hcbb hb)] at hm; exact hcb.not_ge hm
      · exact hlt_b
    · have hj01_le : j0 + 1 ≤ b := by omega
      rw [← LinearSubdigraph.getElem_permCycleVertices_succ σ x (by omega)]
      have hne : w ≠ L[j0 + 1] := fun heq ↦
        absurd ((LinearSubdigraph.permCycleVertices_nodup σ x).getElem_inj_iff.mp heq) (by omega)
      have hm := hj0_min (j0 + 1) (Finset.mem_Icc.mpr ⟨by omega, hj01_le⟩)
      rw [hf_lt hj0_lt, hf_lt (hj01_le.trans_lt hb)] at hm
      exact lt_of_le_of_ne hm hne
  exact ⟨w, (LinearSubdigraph.isIDICorner_iff σ w).mpr ⟨hw_ne_min, hw_lt_inv, hw_lt_app⟩⟩

/-- The finite set of ascending pairs `(u, σ u)` with `u < σ u` in a permutation `σ`. -/
noncomputable def ascPairs [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    Finset (V × V) :=
  (Finset.univ.filter (fun u : V ↦ u < σ u)).image (fun u ↦ (u, σ u))

/-- Definitional equation for `ascPairs`. -/
lemma ascPairs_def [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    ascPairs σ = (Finset.univ.filter (fun u : V ↦ u < σ u)).image (fun u ↦ (u, σ u)) := rfl

/-- The finite set of descending vertices `v` (`σ v < v`) that are not right endpoints of
ascending pairs of `σ`. -/
noncomputable def descInterior [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    Finset V :=
  (Finset.univ.filter (fun v : V ↦ σ v < v)) \ ends (ascPairs σ)

/-- Definitional equation for `descInterior`. -/
lemma descInterior_def [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    descInterior σ = (Finset.univ.filter (fun v : V ↦ σ v < v)) \ ends (ascPairs σ) := rfl

/-- Membership characterization for `ascPairs`. -/
@[simp]
lemma mem_ascPairs_iff [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {p : V × V} :
    p ∈ ascPairs σ ↔ p.1 < p.2 ∧ σ p.1 = p.2 := by
  simp only [ascPairs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by subst heq; exact ⟨hu, rfl⟩,
    fun ⟨hlt, heq⟩ ↦ ⟨p.1, heq ▸ hlt, Prod.ext rfl heq⟩⟩

/-- Membership characterization for `descInterior`. -/
@[simp]
lemma mem_descInterior_iff [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {v : V} :
    v ∈ descInterior σ ↔ σ v < v ∧ ∀ u < v, ¬ σ u = v := by
  simp only [descInterior_def, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ends, mem_ascPairs_iff, not_exists, not_and]

/-- For a non-complex permutation `σ`, its ascending step set `ascPairs σ` is a valid pair set. -/
lemma isValidPairSet_ascPairs [Fintype V] [LinearOrder V] {σ : Equiv.Perm V}
    (hσ : ¬ LinearSubdigraph.IsComplex σ) : IsValidPairSet (ascPairs σ) := by
  rw [isValidPairSet_def]
  refine ⟨fun p hp ↦ (mem_ascPairs_iff.mp hp).1, fun p hp q hq hpq ↦ ?_⟩
  rw [mem_ascPairs_iff] at hp hq
  have h12 : ∀ u₁ u₂ : V, u₁ < u₂ → u₁ < σ u₁ → u₂ < σ u₂ → σ u₁ ≤ u₂ := by
    intro u₁ u₂ hu h1 h2
    by_contra hgt
    have hu2 : u₂ < σ u₁ := not_le.mp hgt
    by_cases hsame : σ.SameCycle u₁ u₂
    · let L := LinearSubdigraph.permCycleVertices σ u₁
      obtain ⟨i₁, hi₁, hL₁⟩ :=
        List.getElem_of_mem (LinearSubdigraph.mem_permCycleVertices_iff.mpr
          (Equiv.Perm.SameCycle.refl σ u₁))
      obtain ⟨i₂, hi₂, hL₂⟩ := List.getElem_of_mem
        (LinearSubdigraph.mem_permCycleVertices_iff.mpr hsame)
      rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
      · have hne1 : i₁ + 1 ≠ i₂ := fun heq ↦ by
          obtain rfl := heq.symm
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ u₁ hi₂
          rw [hL₁, hL₂] at h
          exact hu2.ne h
        have hi12 : i₁ + 1 < i₂ := lt_of_le_of_ne hi hne1
        have hσu1 : L[i₁ + 1] = σ u₁ := by
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ u₁ (hi12.trans hi₂)
          rwa [hL₁] at h
        have hinv_le : σ⁻¹ u₂ ≤ u₂ := by
          by_contra hlt
          have hlt' := not_le.mp hlt
          have hu2_ne_min : u₂ ≠ LinearSubdigraph.cycleMin σ u₂ := by
            rw [LinearSubdigraph.cycleMin_congr hsame.symm,
              ← LinearSubdigraph.getElem_permCycleVertices_zero σ u₁, ← hL₂]
            intro heq
            exact absurd ((LinearSubdigraph.permCycleVertices_nodup σ u₁).getElem_inj_iff.mp heq)
              (by omega)
          exact hσ (Or.inr ⟨u₂, (LinearSubdigraph.isIDICorner_iff σ u₂).mpr ⟨hu2_ne_min, hlt', h2⟩⟩)
        have hinv_lt : σ⁻¹ u₂ < u₂ := lt_of_le_of_ne hinv_le fun h ↦
          h2.ne (Equiv.Perm.inv_eq_iff_eq.mp h)
        have hLk : L[i₂ - 1] = σ⁻¹ u₂ := by
          rw [← hL₂, LinearSubdigraph.inv_apply_getElem_permCycleVertices σ u₁ (by omega) hi₂]
        have hk_le : i₁ + 1 ≤ i₂ - 1 := by omega
        have hk_lt : i₁ + 1 < i₂ - 1 := lt_of_le_of_ne hk_le fun h ↦
          (hinv_lt.trans hu2).ne (hLk.symm.trans ((by simp only [h] : L[i₂ - 1] =
            L[i₁ + 1]).trans hσu1))
        obtain ⟨w, hw⟩ := idi_min_in_Icc σ (x := u₁) (Nat.succ_pos i₁) hk_le (by omega)
          ⟨i₂ - 1, hk_lt, le_rfl, by rw [hσu1, hLk]; exact hinv_lt.trans hu2⟩
          (Or.inr (by rw [hLk]; simpa using hinv_lt))
        exact hσ (Or.inr ⟨w, hw⟩)
      · exact hu.ne (hL₁.symm.trans hL₂)
      · have hne2 : i₂ + 1 ≠ i₁ := fun heq ↦ by
          obtain rfl := heq.symm
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ u₁ hi₁
          rw [hL₂, hL₁] at h
          exact (hu.trans h2).ne h
        have hi21 : i₂ + 1 < i₁ := lt_of_le_of_ne hi hne2
        have hσu2 : L[i₂ + 1] = σ u₂ := by
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ u₁ (hi21.trans hi₁)
          rwa [hL₂] at h
        obtain ⟨w, hw⟩ := idi_min_in_Icc σ (x := u₁) (Nat.succ_pos i₂) hi21.le hi₁
          ⟨i₁, hi21, le_rfl, by rw [hσu2, hL₁]; exact hu.trans h2⟩
          (Or.inr (by rw [hL₁]; exact h1))
        exact hσ (Or.inr ⟨w, hw⟩)
    · exact hσ (Or.inl ⟨u₁, u₂, hsame, h2.ne',
        (LinearSubdigraph.cycleMin_le .rfl).trans_lt hu,
        hu2.trans_le (LinearSubdigraph.le_cycleMax (Equiv.Perm.sameCycle_apply_right.mpr .rfl))⟩)
  rcases ne_or_eq p.1 q.1 with hne | heq
  · rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hp.2 ▸ h12 p.1 q.1 h (hp.2.symm ▸ hp.1) (hq.2.symm ▸ hq.1))
    · exact Or.inr (hq.2 ▸ h12 q.1 p.1 h (hq.2.symm ▸ hq.1) (hp.2.symm ▸ hp.1))
  · exact (hpq (Prod.ext heq (hp.2.symm.trans (heq ▸ hq.2)))).elim

private lemma exists_upStep_of_lt_of_gt {f : ℕ → V} [LinearOrder V] {w : V} :
    ∀ {d a : ℕ}, 0 < d → f a < w → w < f (a + d) →
      (∀ k : ℕ, a ≤ k → k ≤ a + d → f k ≠ w) →
      ∃ s : ℕ, a ≤ s ∧ s < a + d ∧ f s < w ∧ w < f (s + 1)
  | 1, a, _, ha, had, _ => ⟨a, le_rfl, Nat.lt_succ_self a, ha, had⟩
  | d + 2, a, _, ha, had, hne => by
    rcases lt_or_gt_of_ne (hne (a + 1) (by omega) (by omega)) with hlt | hgt
    · obtain ⟨s, has, hsb, hs, hs1⟩ := exists_upStep_of_lt_of_gt (d := d + 1) (a := a + 1)
        (Nat.succ_pos d) hlt (by rw [show a + 1 + (d + 1) = a + (d + 2) by omega]; exact had)
        (fun k hk1 hk2 ↦ hne k (by omega) (by omega))
      exact ⟨s, by omega, by omega, hs, hs1⟩
    · exact ⟨a, le_rfl, by omega, ha, hgt⟩

/-- Every vertex in `descInterior σ` lies strictly inside some ascending pair of `σ`. -/
lemma descInterior_subset_gapSet [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    descInterior σ ⊆ gapSet (ascPairs σ) := by
  intro v hv
  rw [descInterior_def, Finset.mem_sdiff, Finset.mem_filter, mem_ends] at hv
  obtain ⟨⟨_, hv_desc⟩, hv_not_end⟩ := hv
  have hv_ne_min : v ≠ LinearSubdigraph.cycleMin σ v := fun heq ↦ by
    have hle : LinearSubdigraph.cycleMin σ v ≤ σ v :=
      LinearSubdigraph.cycleMin_le (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    rw [← heq] at hle
    exact hv_desc.not_ge hle
  have hv_lt_inv : v < σ⁻¹ v := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · exact hv_desc.ne (Equiv.Perm.inv_eq_iff_eq.mp heq).symm
    · exact hv_not_end ⟨σ⁻¹ v, mem_ascPairs_iff.mpr ⟨hlt, by simp⟩⟩
  let L := LinearSubdigraph.permCycleVertices σ v
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
    (LinearSubdigraph.mem_permCycleVertices_iff.mpr (Equiv.Perm.SameCycle.refl σ v))
  have hiL : i < L.length := hi
  have hL0 := LinearSubdigraph.getElem_permCycleVertices_zero σ v
  have hi_pos : 0 < i := by
    by_contra h0'; have hi0 : i = 0 := Nat.eq_zero_of_not_pos h0'
    subst hi0
    exact hv_ne_min (hi_eq.symm.trans hL0)
  have hL_prev : L[i - 1] = σ⁻¹ v := by
    have h := LinearSubdigraph.inv_apply_getElem_permCycleVertices σ v hi_pos hi
    rw [hi_eq] at h
    exact h.symm
  have hi_gt1 : 1 < i := by
    by_contra hle; have hi1 : i = 1 := by omega
    have hmin_lt : LinearSubdigraph.cycleMin σ v < v :=
      lt_of_le_of_ne (LinearSubdigraph.cycleMin_le .rfl) hv_ne_min.symm
    have h01 : L[0] = L[i - 1] := by congr 1; omega
    rw [hL0, hL_prev] at h01; exact hmin_lt.not_gt (h01 ▸ hv_lt_inv)
  let f : ℕ → V := fun k ↦ L[k]?.getD v
  have hf_lt : ∀ {k : ℕ} (hk : k < L.length), f k = L[k] := fun hk ↦ by
    simp [f, List.getElem?_eq_getElem hk]
  have hf0 : f 0 < v := by
    rw [hf_lt (by omega), hL0]
    exact lt_of_le_of_ne (LinearSubdigraph.cycleMin_le .rfl) hv_ne_min.symm
  have hf_prev : v < f (i - 1) := by rw [hf_lt (by omega), hL_prev]; exact hv_lt_inv
  have hf_ne : ∀ k : ℕ, 0 ≤ k → k ≤ i - 1 → f k ≠ v := fun k _ hk heq ↦ by
    rw [hf_lt (by omega)] at heq
    have heq' : L[k] = L[i] := heq.trans hi_eq.symm
    exact absurd ((LinearSubdigraph.permCycleVertices_nodup σ v).getElem_inj_iff.mp heq') (by omega)
  obtain ⟨s, _, hs_lt, hs1, hs2⟩ :=
    exists_upStep_of_lt_of_gt (a := 0) (Nat.sub_pos_of_lt hi_gt1) hf0 (by simpa using hf_prev)
      (by simpa only [zero_add] using hf_ne)
  rw [hf_lt (by omega)] at hs1
  rw [hf_lt (by omega), LinearSubdigraph.getElem_permCycleVertices_succ σ v (by omega)] at hs2
  exact mem_gapSet.mpr ⟨(L[s], σ L[s]), mem_ascPairs_iff.mpr ⟨hs1.trans hs2, rfl⟩, hs1, hs2⟩

private lemma dOut_ascPairs_descInterior [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    dOut (ascPairs σ) (descInterior σ) = Finset.univ.filter (fun v : V ↦ σ v < v) := by
  ext v
  simp only [mem_dOut, Finset.mem_filter, Finset.mem_univ, true_and, mem_ends, mem_starts,
    descInterior_def, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨u, hu⟩, hns⟩ | ⟨hlt, _⟩)
    · rw [mem_ascPairs_iff] at hu
      rcases lt_trichotomy (σ v) v with hlt | heq | hgt
      · exact hlt
      · exact (hu.1.ne (σ.injective (hu.2.trans heq.symm))).elim
      · exact (hns ⟨σ v, mem_ascPairs_iff.mpr ⟨hgt, rfl⟩⟩).elim
    · exact hlt
  · intro hlt
    by_cases hve : ∃ u, (u, v) ∈ ascPairs σ
    · refine Or.inl ⟨hve, ?_⟩
      rintro ⟨w, hw⟩; rw [mem_ascPairs_iff] at hw; exact hlt.not_gt (hw.2 ▸ hw.1)
    · exact Or.inr ⟨hlt, hve⟩

private lemma dIn_ascPairs_descInterior [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) :
    dIn (ascPairs σ) (descInterior σ) = (Finset.univ.filter (fun v : V ↦ σ v < v)).image σ := by
  ext w
  simp only [mem_dIn, mem_starts, mem_ends, descInterior_def, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (⟨⟨u, hu⟩, hne⟩ | ⟨hw_desc, hne⟩)
    · rw [mem_ascPairs_iff] at hu; dsimp only at hu
      refine ⟨σ⁻¹ w, ?_, by simp⟩
      rw [show σ (σ⁻¹ w) = w by simp]
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · exact hu.1.ne (by rw [← hu.2]; exact Equiv.Perm.inv_eq_iff_eq.mp heq)
      · exact hne ⟨σ⁻¹ w, mem_ascPairs_iff.mpr ⟨hlt, by simp⟩⟩
    · refine ⟨σ⁻¹ w, ?_, by simp⟩
      rw [show σ (σ⁻¹ w) = w by simp]
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · exact hw_desc.ne (Equiv.Perm.inv_eq_iff_eq.mp heq).symm
      · exact hne ⟨σ⁻¹ w, mem_ascPairs_iff.mpr ⟨hlt, by simp⟩⟩
  · rintro ⟨v, hv_desc, rfl⟩
    have hw_ne : ¬ ∃ u, (u, σ v) ∈ ascPairs σ := by
      rintro ⟨u, hu⟩; rw [mem_ascPairs_iff] at hu
      have : u = v := σ.injective hu.2
      subst this; exact hv_desc.not_gt hu.1
    rcases lt_trichotomy (σ v) (σ (σ v)) with hlt | heq | hgt
    · exact Or.inl ⟨⟨σ (σ v), mem_ascPairs_iff.mpr ⟨hlt, rfl⟩⟩, hw_ne⟩
    · exact (hv_desc.ne (σ.injective heq).symm).elim
    · exact Or.inr ⟨hgt, hw_ne⟩

private lemma eq_of_card_filter_lt_eq [LinearOrder V] {A : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (hcard : (A.filter (· < x)).card = (A.filter (· < y)).card) :
    x = y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hsub : A.filter (· < x) ⊂ A.filter (· < y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans h⟩,
        fun heq ↦ by
          have hmem : x ∈ A.filter (· < x) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨hx, h⟩
          exact lt_irrefl x (Finset.mem_filter.mp hmem).2⟩
    exact absurd hcard (Finset.card_lt_card hsub).ne
  · rfl
  · have hsub : A.filter (· < y) ⊂ A.filter (· < x) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans h⟩,
        fun heq ↦ by
          have hmem : y ∈ A.filter (· < y) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨hy, h⟩
          exact lt_irrefl y (Finset.mem_filter.mp hmem).2⟩
    exact absurd hcard.symm (Finset.card_lt_card hsub).ne

/-- Reconstructing a non-complex permutation from `(ascPairs σ, descInterior σ)` recovers `σ`. -/
lemma permOfPairs_ascPairs_descInterior [Fintype V] [LinearOrder V]
    {σ : Equiv.Perm V} (hσ : ¬ LinearSubdigraph.IsComplex σ) :
    permOfPairs (ascPairs σ) (descInterior σ)
      (isValidPairSet_ascPairs hσ) (descInterior_subset_gapSet σ) = σ := by
  have hS := isValidPairSet_ascPairs hσ; have hT' := descInterior_subset_gapSet σ
  have hdOut := dOut_ascPairs_descInterior σ; have hdIn := dIn_ascPairs_descInterior σ
  have hmono : ∀ v₁ v₂ : V, v₁ ∈ dOut (ascPairs σ) (descInterior σ) →
      v₂ ∈ dOut (ascPairs σ) (descInterior σ) → v₁ < v₂ → σ v₁ < σ v₂ := by
    intro v₁ v₂ hv₁ hv₂ hlt
    rw [hdOut, Finset.mem_filter] at hv₁ hv₂
    by_contra hge
    have hσ_lt : σ v₂ < σ v₁ := lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hlt.ne (σ.injective h.symm)
    by_cases hsame : σ.SameCycle v₁ v₂
    · let L := LinearSubdigraph.permCycleVertices σ v₁
      obtain ⟨i₁, hi₁, hL₁⟩ :=
        List.getElem_of_mem (LinearSubdigraph.mem_permCycleVertices_iff.mpr
          (Equiv.Perm.SameCycle.refl σ v₁))
      obtain ⟨i₂, hi₂, hL₂⟩ := List.getElem_of_mem
        (LinearSubdigraph.mem_permCycleVertices_iff.mpr hsame)
      have hL0 := LinearSubdigraph.getElem_permCycleVertices_zero σ v₁
      have hi₁_pos : 0 < i₁ := by
        by_contra h0'; have hi0 : i₁ = 0 := Nat.eq_zero_of_not_pos h0'
        subst hi0
        have hmin : LinearSubdigraph.cycleMin σ v₁ = v₁ := hL0.symm.trans hL₁
        have hle : LinearSubdigraph.cycleMin σ v₁ ≤ σ v₁ :=
          LinearSubdigraph.cycleMin_le (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
        rw [hmin] at hle
        exact hv₁.2.not_ge hle
      have hi₂_pos : 0 < i₂ := by
        by_contra h0'; have hi0 : i₂ = 0 := Nat.eq_zero_of_not_pos h0'
        subst hi0
        have hmin : LinearSubdigraph.cycleMin σ v₂ = v₂ :=
          (LinearSubdigraph.cycleMin_congr hsame.symm).trans (hL0.symm.trans hL₂)
        have hle : LinearSubdigraph.cycleMin σ v₂ ≤ σ v₂ :=
          LinearSubdigraph.cycleMin_le (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
        rw [hmin] at hle
        exact hv₂.2.not_ge hle
      rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
      · have hne1 : i₁ + 1 ≠ i₂ := fun heq ↦ by
          obtain rfl := heq.symm
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ v₁ hi₂
          rw [hL₁, hL₂] at h
          exact (hv₁.2.trans hlt).ne h.symm
        have hi12 : i₁ + 1 < i₂ := lt_of_le_of_ne hi hne1
        have hσv1 : L[i₁ + 1] = σ v₁ := by
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ v₁ (hi12.trans hi₂)
          rwa [hL₁] at h
        obtain ⟨w, hw⟩ := idi_min_in_Icc σ (x := v₁) hi₁_pos hi.le hi₂
          ⟨i₁ + 1, Nat.lt_succ_self i₁, hi12.le, by rw [hσv1, hL₁]; exact hv₁.2⟩
          (Or.inl ⟨i₁ + 1, Nat.le_succ i₁, hi12, by rw [hσv1, hL₂]; exact hv₁.2.trans hlt⟩)
        exact hσ (Or.inr ⟨w, hw⟩)
      · exact hlt.ne (hL₁.symm.trans hL₂)
      · have hne2 : i₂ + 1 ≠ i₁ := fun heq ↦ by
          obtain rfl := heq.symm
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ v₁ hi₁
          rw [hL₂, hL₁] at h
          exact (hσ_lt.trans hv₁.2).ne h.symm
        have hi21 : i₂ + 1 < i₁ := lt_of_le_of_ne hi hne2
        have hσv2 : L[i₂ + 1] = σ v₂ := by
          have h := LinearSubdigraph.getElem_permCycleVertices_succ σ v₁ (hi21.trans hi₁)
          rwa [hL₂] at h
        obtain ⟨w, hw⟩ := idi_min_in_Icc σ (x := v₁) hi₂_pos hi.le hi₁
          ⟨i₂ + 1, Nat.lt_succ_self i₂, hi21.le, by rw [hσv2, hL₂]; exact hv₂.2⟩
          (Or.inl ⟨i₂ + 1, Nat.le_succ i₂, hi21, by rw [hσv2, hL₁]; exact hσ_lt.trans hv₁.2⟩)
        exact hσ (Or.inr ⟨w, hw⟩)
    · exact hσ (Or.inl ⟨v₂, v₁, fun h ↦ hsame h.symm, hv₁.2.ne,
        (LinearSubdigraph.cycleMin_le (Equiv.Perm.sameCycle_apply_right.mpr .rfl)).trans_lt
          (hσ_lt.trans hv₁.2), hlt.trans_le (LinearSubdigraph.le_cycleMax .rfl)⟩)
  ext v
  by_cases hvs : v ∈ starts (ascPairs σ)
  · have hp := mem_starts_pairNext hS hvs
    rw [permOfPairs_apply_of_mem_starts hS hT' hvs, pairNext_spec hS hp]
    exact (mem_ascPairs_iff.mp hp).2.symm
  · by_cases hvo : v ∈ dOut (ascPairs σ) (descInterior σ)
    · have hσv_in : σ v ∈ dIn (ascPairs σ) (descInterior σ) := by
        rw [hdIn]; exact Finset.mem_image_of_mem _ (hdOut ▸ hvo)
      have hcard : ((dIn (ascPairs σ) (descInterior σ)).filter (· < σ v)).card =
          ((dIn (ascPairs σ) (descInterior σ)).filter (· < permOfPairs (ascPairs σ)
            (descInterior σ) hS hT' v)).card := by
        rw [permOfPairs_apply_of_mem_dOut hS hT' hvo,
          ← card_filter_lt_orderIso (downIso hS hT') hvo]
        symm
        refine Finset.card_bij (fun a _ ↦ σ a)
          (fun a ha ↦ by rw [Finset.mem_filter] at ha ⊢
                         exact ⟨by rw [hdIn]; exact Finset.mem_image_of_mem _ (hdOut ▸ ha.1),
                           hmono a v ha.1 hvo ha.2⟩)
          (fun _ _ _ _ h ↦ σ.injective h) (fun b hb ↦ by
            rw [Finset.mem_filter] at hb; have hb' := hb.1; rw [hdIn, Finset.mem_image] at hb'
            obtain ⟨a, ha_d, rfl⟩ := hb'; rw [← hdOut] at ha_d
            have hav : a < v := by
              rcases lt_trichotomy a v with h | rfl | h
              · exact h
              · exact (lt_irrefl _ hb.2).elim
              · exact (lt_irrefl _ (hb.2.trans (hmono v a hvo ha_d h))).elim
            exact ⟨a, Finset.mem_filter.mpr ⟨ha_d, hav⟩, rfl⟩)
      have hτv_in : permOfPairs (ascPairs σ) (descInterior σ) hS hT' v ∈
          dIn (ascPairs σ) (descInterior σ) := by
        rw [permOfPairs_apply_of_mem_dOut hS hT' hvo]
        exact (downIso hS hT' ⟨v, hvo⟩).2
      exact eq_of_card_filter_lt_eq hτv_in hσv_in hcard.symm
    · rw [permOfPairs_apply_of_notMem hS hT' hvs hvo]
      rcases lt_trichotomy v (σ v) with hlt | heq | hgt
      · exact (hvs (mem_starts.mpr ⟨σ v, mem_ascPairs_iff.mpr ⟨hlt, rfl⟩⟩)).elim
      · exact heq
      · exact (hvo (hdOut ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).elim

/-- Extracting `ascPairs` from `permOfPairs S T' hS hT'` recovers `S`. -/
lemma ascPairs_permOfPairs [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    ascPairs (permOfPairs S T' hS hT') = S := by
  ext ⟨u, v⟩; simp only [mem_ascPairs_iff]
  refine ⟨fun ⟨huv, heq⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hu := (permOfPairs_lt_iff hS hT' u).mp (heq ▸ huv)
    rw [← heq, permOfPairs_apply_of_mem_starts hS hT' hu]
    exact mem_starts_pairNext hS hu
  · have hu : u ∈ starts S := mem_starts.mpr ⟨v, hp⟩
    exact ⟨hS.1 _ hp, by rw [permOfPairs_apply_of_mem_starts hS hT' hu, pairNext_spec hS hp]⟩

/-- Extracting `descInterior` from `permOfPairs S T' hS hT'` recovers `T'`. -/
lemma descInterior_permOfPairs [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    descInterior (permOfPairs S T' hS hT') = T' := by
  ext v
  rw [descInterior_def, Finset.mem_sdiff, Finset.mem_filter,
    lt_permOfPairs_iff hS hT', ascPairs_permOfPairs hS hT', mem_dOut]
  refine ⟨fun ⟨⟨_, h⟩, hne⟩ ↦ h.elim (fun h1 ↦ (hne h1.1).elim) id, fun hv ↦ ?_⟩
  exact ⟨⟨Finset.mem_univ v, Or.inr hv⟩,
    fun h ↦ Finset.disjoint_left.mp (disjoint_ends_gapSet hS) h (hT' hv)⟩

/-- Matrix-weight factorization for `permOfPairs S T' hS hT'` in `G.coloredPathMatrix x`. -/
lemma permWeight_permOfPairs [Fintype V] [LinearOrder V] [Fintype C] {R : Type*}
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    LinearSubdigraph.permWeight (G.coloredPathMatrix x) (permOfPairs S T' hS hT') =
      (∏ v ∈ starts S,
        ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj v (pairNext S v))
          (Classical.decPred _) Finset.univ, x v c) *
      (∏ v ∈ ends S \ starts S, ∑ c : C, x v c) *
      (∏ v ∈ T', ∑ c : C, x v c) *
      (∏ v ∈ (Finset.univ \ (starts S ∪ ends S ∪ gapSet S)), (1 + ∑ c : C, x v c)) *
      (∏ v ∈ gapSet S \ T', (1 + ∑ c : C, x v c)) := by
  let σ := permOfPairs S T' hS hT'
  rw [LinearSubdigraph.permWeight_def]
  have hd_se : Disjoint (starts S) (ends S \ starts S) := disjoint_sdiff_self_right
  have hd_T : Disjoint (starts S ∪ (ends S \ starts S)) T' := by
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.disjoint_union_left.mpr
      ⟨(disjoint_starts_gapSet hS).mono_right hT', (disjoint_ends_gapSet hS).mono_right hT'⟩
  have hM_eq : starts S ∪ ends S ∪ T' = (starts S ∪ (ends S \ starts S)) ∪ T' := by
    rw [Finset.union_sdiff_self_eq_union]
  have hU : (Finset.univ : Finset V) =
      (starts S ∪ ends S ∪ T') ∪ (Finset.univ \ (starts S ∪ ends S ∪ T')) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  have hd_M : Disjoint (starts S ∪ ends S ∪ T') (Finset.univ \ (starts S ∪ ends S ∪ T')) :=
    disjoint_sdiff_self_right
  have hcomp_eq : Finset.univ \ (starts S ∪ ends S ∪ T') =
      (Finset.univ \ (starts S ∪ ends S ∪ gapSet S)) ∪ (gapSet S \ T') := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ if hg : v ∈ gapSet S then Or.inr ⟨hg, h3⟩ else Or.inl ⟨⟨h1, h2⟩,
      hg⟩,
      by rintro (⟨⟨h1, h2⟩, hg⟩ | ⟨hg, h3⟩)
         · exact ⟨⟨h1, h2⟩, fun h ↦ hg (hT' h)⟩
         · exact ⟨⟨fun h ↦ Finset.disjoint_left.mp (disjoint_starts_gapSet hS) h hg,
             fun h ↦ Finset.disjoint_left.mp (disjoint_ends_gapSet hS) h hg⟩, h3⟩⟩
  have hd_comp : Disjoint (Finset.univ \ (starts S ∪ ends S ∪ gapSet S)) (gapSet S \ T') :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1)
  conv_lhs =>
    rw [hU, Finset.prod_union hd_M, hcomp_eq, Finset.prod_union hd_comp,
      hM_eq, Finset.prod_union hd_T, Finset.prod_union hd_se]
  have hp1 : ∏ v ∈ starts S, G.coloredPathMatrix x v (σ v) = ∏ v ∈ starts S,
      ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj v (pairNext S v))
        (Classical.decPred _) Finset.univ, x v c :=
    Finset.prod_congr rfl fun v hv ↦ by
      rw [permOfPairs_apply_of_mem_starts hS hT' hv,
        G.coloredPathMatrix_apply_of_lt x (hS.1 _ (mem_starts_pairNext hS hv))]
  have hp2 : ∏ v ∈ ends S \ starts S, G.coloredPathMatrix x v (σ v) =
      ∏ v ∈ ends S \ starts S, ∑ c : C, x v c := Finset.prod_congr rfl fun _ hv ↦
    G.coloredPathMatrix_apply_of_gt x
      (permOfPairs_apply_mem_dOut_lt hS hT' (Finset.mem_union_left _ hv))
  have hp3 : ∏ v ∈ T', G.coloredPathMatrix x v (σ v) = ∏ v ∈ T', ∑ c : C, x v c :=
    Finset.prod_congr rfl fun _ hv ↦
      G.coloredPathMatrix_apply_of_gt x
        (permOfPairs_apply_mem_dOut_lt hS hT' (Finset.mem_union_right _ hv))
  have hp4 : ∏ v ∈ Finset.univ \ (starts S ∪ ends S ∪ gapSet S), G.coloredPathMatrix x v (σ v) =
      ∏ v ∈ Finset.univ \ (starts S ∪ ends S ∪ gapSet S), (1 + ∑ c : C, x v c) :=
    Finset.prod_congr rfl fun v hv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hv
      rw [permOfPairs_apply_of_notMem hS hT' hv.1.1 (by
        simp only [mem_dOut, not_or, not_and]
        exact ⟨fun h ↦ (hv.1.2 h).elim, fun h ↦ hv.2 (hT' h)⟩), G.coloredPathMatrix_apply_diag]
  have hp5 : ∏ v ∈ gapSet S \ T', G.coloredPathMatrix x v (σ v) =
      ∏ v ∈ gapSet S \ T', (1 + ∑ c : C, x v c) :=
    Finset.prod_congr rfl fun v hv ↦ by
      rw [Finset.mem_sdiff] at hv
      rw [permOfPairs_apply_of_notMem hS hT'
        (Finset.disjoint_right.mp (disjoint_starts_gapSet hS) hv.1)
        (by simp [mem_dOut, Finset.disjoint_right.mp (disjoint_ends_gapSet hS) hv.1, hv.2]),
        G.coloredPathMatrix_apply_diag]
  rw [hp1, hp2, hp3, hp4, hp5]; ring

/-- The set of consecutive vertex pairs `(w.toList[i].1, w.toList[i + 1].1)` over positions
`i ∈ I`. -/
def pairSetOfWordSubset [DecidableEq V] (w : FreeMonoid (V × C)) (I : Finset ℕ) :
    Finset (V × V) :=
  I.biUnion fun i ↦
    match w.toList[i]?, w.toList[i + 1]? with
    | some a, some b => {(a.1, b.1)} | _, _ => ∅

/-- Definitional equation for `pairSetOfWordSubset`. -/
lemma pairSetOfWordSubset_def [DecidableEq V] (w : FreeMonoid (V × C)) (I : Finset ℕ) :
    pairSetOfWordSubset w I =
      I.biUnion fun i ↦
        match w.toList[i]?, w.toList[i + 1]? with
        | some a, some b => {(a.1, b.1)} | _, _ => ∅ := rfl

/-- Membership characterization for `pairSetOfWordSubset`. -/
lemma mem_pairSetOfWordSubset [DecidableEq V] {w : FreeMonoid (V × C)} {I : Finset ℕ}
    {p : V × V} :
    p ∈ pairSetOfWordSubset w I ↔
      ∃ i ∈ I, ∃ _ : i + 1 < w.toList.length, p = (w.toList[i].1, w.toList[i + 1].1) := by
  rw [pairSetOfWordSubset_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hp⟩
    cases h1 : w.toList[i]? with
    | none => simp [h1] at hp
    | some a =>
      cases h2 : w.toList[i + 1]? with
      | none => simp [h1, h2] at hp
      | some b =>
        simp only [h1, h2, Finset.mem_singleton] at hp
        have hlt : i + 1 < w.toList.length := (List.getElem?_eq_some_iff.mp h2).1
        have ha : a = w.toList[i] := by
          have := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlt)
          rw [h1, Option.some.injEq] at this
          exact this
        have hb : b = w.toList[i + 1] := by
          have := List.getElem?_eq_getElem hlt
          rw [h2, Option.some.injEq] at this
          exact this
        exact ⟨i, hi, hlt, by rw [hp, ha, hb]⟩
  · rintro ⟨i, hi, hlt, hp⟩
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlt),
      List.getElem?_eq_getElem hlt, Finset.mem_singleton]
    exact hp

/-- For a subset `I ⊆ badPositions G w` of a nice word `w`, `pairSetOfWordSubset w I` has the
same cardinality as `I`. -/
lemma card_pairSetOfWordSubset [LinearOrder V]
    {G : ColoredDigraph V C} {w : FreeMonoid (V × C)} (hw : IsNiceWord w)
    {I : Finset ℕ} (hI : I ⊆ badPositions G w) : (pairSetOfWordSubset w I).card = I.card := by
  have heq : pairSetOfWordSubset w I = I.attach.image fun i ↦
      have _ := (mem_badPositions.mp (hI i.2)).1
      (w.toList[i.1].1, w.toList[i.1 + 1].1) := by
    ext p
    simp only [mem_pairSetOfWordSubset, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    refine ⟨fun ⟨i, hi, _, hp⟩ ↦ ⟨i, hi, hp.symm⟩, fun ⟨i, hi, hp⟩ ↦ ?_⟩
    exact ⟨i, hi, (mem_badPositions.mp (hI hi)).1, hp.symm⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq'
    dsimp only at heq'
    have hlt₁ : i₁ < w.toList.length := Nat.lt_of_succ_lt (mem_badPositions.mp (hI hi₁)).1
    have hlt₂ : i₂ < w.toList.length := Nat.lt_of_succ_lt (mem_badPositions.mp (hI hi₂)).1
    have hfst : w.toList[i₁].1 = w.toList[i₂].1 := (Prod.ext_iff.mp heq').1
    have hpw := List.isChain_iff_pairwise.mp (isNiceWord_iff.mp hw)
    by_contra hne
    have hne_nat : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne_nat with h | h
    · have hlt := (List.pairwise_iff_getElem.mp hpw) i₁ i₂
        (by rw [List.length_map]; exact hlt₁) (by rw [List.length_map]; exact hlt₂) h
      simp only [List.getElem_map] at hlt
      exact hlt.ne hfst
    · have hlt := (List.pairwise_iff_getElem.mp hpw) i₂ i₁
        (by rw [List.length_map]; exact hlt₂) (by rw [List.length_map]; exact hlt₁) h
      simp only [List.getElem_map] at hlt
      exact hlt.ne hfst.symm

/-- For a subset `I ⊆ badPositions G w` of a nice word `w`, `pairSetOfWordSubset w I` is a valid
ascending pair set. -/
lemma isValidPairSet_pairSetOfWordSubset [LinearOrder V]
    {G : ColoredDigraph V C} {w : FreeMonoid (V × C)} (hw : IsNiceWord w)
    {I : Finset ℕ} (hI : I ⊆ badPositions G w) : IsValidPairSet (pairSetOfWordSubset w I) := by
  have hpw := List.isChain_iff_pairwise.mp (isNiceWord_iff.mp hw)
  have hmem : ∀ {p : V × V}, p ∈ pairSetOfWordSubset w I →
      ∃ i ∈ I, ∃ _ : i + 1 < w.toList.length, p = (w.toList[i].1, w.toList[i + 1].1) := by
    intro p hp
    rw [pairSetOfWordSubset_def, Finset.mem_biUnion] at hp
    obtain ⟨i, hi, hp'⟩ := hp
    obtain ⟨hlt, _⟩ := mem_badPositions.mp (hI hi)
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlt),
      List.getElem?_eq_getElem hlt, Finset.mem_singleton] at hp'
    exact ⟨i, hi, hlt, hp'⟩
  have hmono : ∀ {a b : ℕ} (ha : a < w.toList.length) (hb : b < w.toList.length),
      a ≤ b → w.toList[a].1 ≤ w.toList[b].1 := fun {a b} ha hb hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ by
      have hp := (List.pairwise_iff_getElem.mp hpw) a b
        (by rw [List.length_map]; exact ha) (by rw [List.length_map]; exact hb) hlt
      simp only [List.getElem_map] at hp
      exact hp.le
  rw [isValidPairSet_def]
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · obtain ⟨i, _, hi, rfl⟩ := hmem hp
    have hlt := (List.pairwise_iff_getElem.mp hpw) i (i + 1)
      (by rw [List.length_map]; exact Nat.lt_of_succ_lt hi)
      (by rw [List.length_map]; exact hi) (Nat.lt_succ_self i)
    simpa only [List.getElem_map] using hlt
  · obtain ⟨i, _, hi, rfl⟩ := hmem hp
    obtain ⟨j, _, hj, rfl⟩ := hmem hq
    rcases lt_or_gt_of_ne (fun h ↦ hpq (by subst h; rfl) : i ≠ j) with h | h
    · exact Or.inl (hmono hi (Nat.lt_of_succ_lt hj) h)
    · exact Or.inr (hmono hj (Nat.lt_of_succ_lt hi) h)

end NonComplexInverse

end

end ColoredDigraph

end Papers.arxiv_2204_03367
