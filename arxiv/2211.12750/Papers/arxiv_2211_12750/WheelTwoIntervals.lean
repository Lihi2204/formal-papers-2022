module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.WheelBoundary

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opposite-Orientation Exchanges for Two-Interval Wheel Colorings

This module formalizes the two-interval opposite-orientation exchange theory on `wheelMatroid m`
(`3 ≤ m`) from Section 4 (Lemma 5) of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le`:
  strictly monotone opposite-orientation sequence when `wheelIntervalCount hm S = 2` and both
  `S` and `Set.univ \ S` have size at least `2`.
- `Papers.arxiv_2211_12750.singleton_boundaries`,
  `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_singleton_and_mem`,
  `Papers.arxiv_2211_12750.exists_detour_seqs_of_singleton`: boundary properties, strictly
  monotone opposite-orientation sequences, and three-step orientation-reversal detours for
  singleton red-spoke colorings `wheelColoring hm .pos {c}`.
- `Papers.arxiv_2211_12750.exists_seq_of_intervalCount_eq_two_pos`: bounded-length,
  bounded-weight opposite-orientation exchange sequence from any positive-orientation two-interval
  coloring to any negative-orientation coloring.

## Source correspondence

In `weighted.tex`:
- Section 4, Lemma 5 (, two-interval case, lines 349–386):
  `exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le`,
  `exists_isStrictlyMonotoneSeq_of_singleton_and_mem`, `exists_detour_seqs_of_singleton`,
  `exists_seq_of_intervalCount_eq_two_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Single-step orientation-reversing exchanges on two-interval colorings -/

section TwoIntervalOppositeOrientation

private lemma symmExchange_eq_wheelColoring_of_fst_eq {m : ℕ} (hm : 3 ≤ m)
    {o o' : WheelOrientation} {S S' : Set (Fin m)} {e f : Sym2 (Option (Fin m))}
    (he : e ∈ wheelTree hm o S) (hf : f ∈ wheelTree hm o (Set.univ \ S))
    (h1 : insert f (wheelTree hm o S \ {e}) = wheelTree hm o' S') :
    symmExchange (wheelColoring hm o S) e f = wheelColoring hm o' S' := by
  refine Prod.ext h1 ?_
  ext x
  simp only [symmExchange_snd, wheelColoring_snd]
  have hdj1 := disjoint_wheelTree_compl hm o S
  have hun1 := union_wheelTree_compl hm o S
  have hdj2 := disjoint_wheelTree_compl hm o' S'
  have hun2 := union_wheelTree_compl hm o' S'
  rw [← h1] at hdj2 hun2
  have hne : e ≠ f := fun h ↦ hdj1.notMem_of_mem_left he (h ▸ hf)
  constructor
  · intro hx
    have hxE : x ∈ (SimpleGraph.wheelGraph m).edgeSet := by
      rcases hx with rfl | ⟨hx2, _⟩
      · exact wheelTree_subset_edgeSet hm o S he
      · exact wheelTree_subset_edgeSet hm o _ hx2
    refine (hun2 ▸ hxE).resolve_left ?_
    rcases hx with rfl | ⟨hx2, hx_ne⟩
    · simp [hne]
    · rintro (rfl | ⟨hx1, _⟩)
      · exact hx_ne rfl
      · exact hdj1.notMem_of_mem_left hx1 hx2
  · intro hx
    have hxE : x ∈ (SimpleGraph.wheelGraph m).edgeSet := wheelTree_subset_edgeSet hm o' _ hx
    have hnot : x ∉ insert f (wheelTree hm o S \ {e}) := hdj2.notMem_of_mem_right hx
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨(hun1 ▸ hxE).resolve_left fun hxS ↦ hnot (Or.inr ⟨hxS, hxe⟩),
        fun hxf ↦ hnot (Or.inl hxf)⟩

private lemma symmExchange_pos_to_neg_db {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)} {a c : Fin m}
    (ha : a ∉ S) (hna : wheelNext hm a ∈ S) (hc : c ∈ S) (hnc : wheelNext hm c ∉ S)
    (hrim : {i : Fin m | wheelNext hm i ∉ S} = insert c ({i : Fin m | i ∉ S} \ {a})) :
    symmExchange (wheelColoring hm .pos S) (wheelRimEdge hm c) (wheelRimEdge hm a) =
      wheelColoring hm .neg S := by
  refine symmExchange_eq_wheelColoring_of_fst_eq hm
    ((wheelRimEdge_mem_wheelTree_pos_iff hm S c).mpr hnc)
    ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ S) a).mpr fun h ↦ h.2 hna) ?_
  have hnot_sp : wheelRimEdge hm c ∉ wheelSpoke m '' S := by
    rintro ⟨i, _, hi⟩; exact wheelSpoke_ne_wheelRimEdge hm i c hi
  have hrim_eq : insert a (({i : Fin m | wheelNext hm i ∉ S}) \ {c}) = {i : Fin m | i ∉ S} := by
    rw [hrim]; ext i
    simp only [mem_insert_iff, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
    · rcases h with rfl | ⟨rfl | ⟨hi, _⟩, hne⟩
      · exact ha
      · exact (hne rfl).elim
      · exact hi
    · by_cases hia : i = a
      · exact Or.inl hia
      · exact Or.inr ⟨Or.inr ⟨hi, hia⟩, fun hic ↦ hi (hic ▸ hc)⟩
  rw [wheelTree_pos, wheelTree_neg, union_sdiff_distrib,
    (disjoint_singleton_right.mpr hnot_sp).sdiff_eq_left,
    ← image_singleton, ← Set.image_sdiff (wheelRimEdge_injective hm),
    ← union_insert, ← image_insert_eq, hrim_eq]

private lemma symmExchange_pos_to_neg_da {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)} {a c : Fin m}
    (ha : a ∉ S) (hc : c ∈ S) (hnc : wheelNext hm c ∉ S)
    (hrim : {i : Fin m | wheelNext hm i ∉ S} = insert c ({i : Fin m | i ∉ S} \ {a})) :
    symmExchange (wheelColoring hm .pos S) (wheelRimEdge hm c) (wheelSpoke m a) =
      wheelColoring hm .neg (insert a S) := by
  refine symmExchange_eq_wheelColoring_of_fst_eq hm
    ((wheelRimEdge_mem_wheelTree_pos_iff hm S c).mpr hnc)
    ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ S) a).mpr ⟨trivial, ha⟩) ?_
  have hnot_sp : wheelRimEdge hm c ∉ wheelSpoke m '' S := by
    rintro ⟨i, _, hi⟩; exact wheelSpoke_ne_wheelRimEdge hm i c hi
  have hrim_eq : ({i : Fin m | wheelNext hm i ∉ S}) \ {c} = {i : Fin m | i ∉ insert a S} := by
    rw [hrim]; ext i
    simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun h' ↦ (hne h').elim)
        (fun ⟨hi, hia⟩ h' ↦ h'.elim hia hi),
      fun h ↦ ⟨Or.inr ⟨fun hi ↦ h (Or.inr hi), fun hia ↦ h (Or.inl hia)⟩,
        fun hic ↦ h (Or.inr (hic ▸ hc))⟩⟩
  rw [wheelTree_pos, wheelTree_neg, union_sdiff_distrib,
    (disjoint_singleton_right.mpr hnot_sp).sdiff_eq_left,
    ← image_singleton, ← Set.image_sdiff (wheelRimEdge_injective hm),
    ← insert_union, ← image_insert_eq, hrim_eq]

private lemma symmExchange_pos_to_neg_cb {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)} {a c : Fin m}
    (ha : a ∉ S) (hna : wheelNext hm a ∈ S) (hc : c ∈ S)
    (hrim : {i : Fin m | wheelNext hm i ∉ S} = insert c ({i : Fin m | i ∉ S} \ {a})) :
    symmExchange (wheelColoring hm .pos S) (wheelSpoke m c) (wheelRimEdge hm a) =
      wheelColoring hm .neg (S \ {c}) := by
  refine symmExchange_eq_wheelColoring_of_fst_eq hm
    ((wheelSpoke_mem_wheelTree_iff hm .pos S c).mpr hc)
    ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ S) a).mpr fun h ↦ h.2 hna) ?_
  have hnot_rim : wheelSpoke m c ∉ wheelRimEdge hm '' {i | wheelNext hm i ∉ S} := by
    rintro ⟨i, _, hi⟩; exact wheelSpoke_ne_wheelRimEdge hm c i hi.symm
  have hrim_eq : insert a {i : Fin m | wheelNext hm i ∉ S} = {i : Fin m | i ∉ S \ {c}} := by
    rw [hrim]; ext i
    simp only [mem_insert_iff, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ⟨hiS, hic⟩ ↦ h.elim (fun hia ↦ ha (hia ▸ hiS))
        (fun h' ↦ h'.elim hic (fun ⟨hi, _⟩ ↦ hi hiS)),
      fun h ↦ by
        by_cases hic : i = c
        · exact Or.inr (Or.inl hic)
        · by_cases hia : i = a
          · exact Or.inl hia
          · exact Or.inr (Or.inr ⟨fun hiS ↦ h ⟨hiS, hic⟩, hia⟩)⟩
  rw [wheelTree_pos, wheelTree_neg, union_sdiff_distrib,
    (disjoint_singleton_right.mpr hnot_rim).sdiff_eq_left,
    ← image_singleton, ← Set.image_sdiff (wheelSpoke_injective m),
    ← union_insert, ← image_insert_eq, hrim_eq]

private lemma symmExchange_pos_to_neg_ca {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)} {a c : Fin m}
    (ha : a ∉ S) (hc : c ∈ S)
    (hrim : {i : Fin m | wheelNext hm i ∉ S} = insert c ({i : Fin m | i ∉ S} \ {a})) :
    symmExchange (wheelColoring hm .pos S) (wheelSpoke m c) (wheelSpoke m a) =
      wheelColoring hm .neg (insert a (S \ {c})) := by
  refine symmExchange_eq_wheelColoring_of_fst_eq hm
    ((wheelSpoke_mem_wheelTree_iff hm .pos S c).mpr hc)
    ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ S) a).mpr ⟨trivial, ha⟩) ?_
  have hnot_rim : wheelSpoke m c ∉ wheelRimEdge hm '' {i | wheelNext hm i ∉ S} := by
    rintro ⟨i, _, hi⟩; exact wheelSpoke_ne_wheelRimEdge hm c i hi.symm
  have hrim_eq : {i : Fin m | wheelNext hm i ∉ S} = {i : Fin m | i ∉ insert a (S \ {c})} := by
    rw [hrim]; ext i
    simp only [mem_insert_iff, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h h' ↦ h.elim
        (fun hic ↦ h'.elim (fun hia ↦ ha (by subst hia; subst hic; exact hc))
          (fun ⟨_, hne⟩ ↦ hne hic))
        (fun ⟨hi, hia⟩ ↦ h'.elim hia (fun ⟨hiS, _⟩ ↦ hi hiS)),
      fun h ↦ by
        by_cases hic : i = c
        · exact Or.inl hic
        · exact Or.inr ⟨fun hiS ↦ h (Or.inr ⟨hiS, hic⟩), fun hia ↦ h (Or.inl hia)⟩⟩
  rw [wheelTree_pos, wheelTree_neg, union_sdiff_distrib,
    (disjoint_singleton_right.mpr hnot_rim).sdiff_eq_left,
    ← image_singleton, ← Set.image_sdiff (wheelSpoke_injective m),
    ← insert_union, ← image_insert_eq, hrim_eq]

private lemma monotone_step_to_neg {m : ℕ} (hm : 3 ≤ m) {S S₂ S' : Set (Fin m)}
    {e f : Sym2 (Option (Fin m))}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty)
    (hS₂ : S₂.Nonempty) (hS₂c : (Set.univ \ S₂).Nonempty)
    (hS' : S'.Nonempty) (hS'c : (Set.univ \ S').Nonempty)
    (he₁ : e ∈ (wheelColoring hm .pos S).1) (hf₁ : f ∈ (wheelColoring hm .pos S).2)
    (he₂ : e ∉ (wheelColoring hm .neg S₂).1) (hf₂ : f ∈ (wheelColoring hm .neg S₂).1)
    (hsym : symmExchange (wheelColoring hm .pos S) e f = wheelColoring hm .neg S') :
    ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm .neg S₂)
      (wheelColoring hm .pos S) seq (wheelColoring hm .neg S₂) := by
  have hP₁ := (isColoring_wheelColoring hm .pos hS hSc).isBasisPair
  have hP' := (isColoring_wheelColoring hm .neg hS' hS'c).isBasisPair
  have hf := isFeasibleExchange_of_symmExchange_eq hP₁ hP' he₁ hf₁ hsym
  obtain ⟨rest, hrest⟩ :=
    exists_isStrictlyMonotoneSeq_of_same_orientation hm .neg hS' hS'c hS₂ hS₂c
  rw [← hsym] at hrest
  exact ⟨(e, f) :: rest, .cons hP₁ hf ⟨he₁, he₂⟩ ⟨hf₁, hf₂⟩ hrest⟩

/-- When `wheelColoring hm .pos S` (`3 ≤ m`) has `2` intervals and both `S` and `Set.univ \ S`
have size at least `2`, there exists a strictly monotone exchange sequence to any
negative-orientation wheel coloring `wheelColoring hm .neg S₂`. -/
theorem exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le {m : ℕ} (hm : 3 ≤ m)
    {S S₂ : Set (Fin m)} (h2 : wheelIntervalCount hm S = 2)
    (hS_ge : 2 ≤ S.ncard) (hSc_ge : 2 ≤ (Set.univ \ S).ncard)
    (hS₂ : S₂.Nonempty) (hS₂c : (Set.univ \ S₂).Nonempty) :
    ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm .neg S₂)
      (wheelColoring hm .pos S) seq (wheelColoring hm .neg S₂) := by
  have hS : S.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hSc : (Set.univ \ S).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨a, c, ha, hna, hc, hnc, hac_ne, _, hrim⟩ := two_interval_boundaries hm hS hSc h2
  have hS_sub_c : (S \ {c}).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    rw [Set.ncard_sdiff (singleton_subset_iff.mpr hc) (Set.toFinite _), ncard_singleton]; omega
  have hSc_sub_a : ((Set.univ \ S) \ {a}).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    have ha_compl : a ∈ Set.univ \ S := ⟨trivial, ha⟩
    rw [Set.ncard_sdiff (singleton_subset_iff.mpr ha_compl) (Set.toFinite _), ncard_singleton]
    omega
  have hSc_ins_a : (Set.univ \ insert a S).Nonempty := by
    obtain ⟨j, ⟨_, hjS⟩, hja⟩ := hSc_sub_a
    exact ⟨j, trivial, fun h ↦ h.elim hja hjS⟩
  by_cases hc₂ : c ∈ S₂ <;> by_cases ha₂ : a ∈ S₂
  · refine monotone_step_to_neg hm hS hSc hS₂ hS₂c (insert_nonempty a S) hSc_ins_a
      ((wheelRimEdge_mem_wheelTree_pos_iff hm S c).mpr hnc)
      ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ S) a).mpr ⟨trivial, ha⟩) ?_
      ((wheelSpoke_mem_wheelTree_iff hm .neg S₂ a).mpr ha₂)
      (symmExchange_pos_to_neg_da hm ha hc hnc hrim)
    rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff, not_not]; exact hc₂
  · refine monotone_step_to_neg hm hS hSc hS₂ hS₂c hS hSc
      ((wheelRimEdge_mem_wheelTree_pos_iff hm S c).mpr hnc)
      ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ S) a).mpr fun h ↦ h.2 hna) ?_
      ((wheelRimEdge_mem_wheelTree_neg_iff hm S₂ a).mpr ha₂)
      (symmExchange_pos_to_neg_db hm ha hna hc hnc hrim)
    rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff, not_not]; exact hc₂
  · refine monotone_step_to_neg hm hS hSc hS₂ hS₂c
      (insert_nonempty a (S \ {c}))
      ⟨c, trivial, fun h ↦ h.elim (fun hca ↦ hac_ne hca.symm) (fun ⟨_, hcc⟩ ↦ hcc rfl)⟩
      ((wheelSpoke_mem_wheelTree_iff hm .pos S c).mpr hc)
      ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ S) a).mpr ⟨trivial, ha⟩)
      (mt (wheelSpoke_mem_wheelTree_iff hm .neg S₂ c).mp hc₂)
      ((wheelSpoke_mem_wheelTree_iff hm .neg S₂ a).mpr ha₂)
      (symmExchange_pos_to_neg_ca hm ha hc hrim)
  · refine monotone_step_to_neg hm hS hSc hS₂ hS₂c hS_sub_c
      ⟨c, trivial, fun ⟨_, hcc⟩ ↦ hcc rfl⟩
      ((wheelSpoke_mem_wheelTree_iff hm .pos S c).mpr hc)
      ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ S) a).mpr fun h ↦ h.2 hna)
      (mt (wheelSpoke_mem_wheelTree_iff hm .neg S₂ c).mp hc₂)
      ((wheelRimEdge_mem_wheelTree_neg_iff hm S₂ a).mpr ha₂)
      (symmExchange_pos_to_neg_cb hm ha hna hc hrim)

/-! ### 2. Singleton red-spoke boundaries, monotone steps, and three-step detours -/

/-- Boundary data for the singleton red-spoke set `{c}` in `Fin m` (`3 ≤ m`), with predecessor
`a = wheelPrev hm c`. -/
theorem singleton_boundaries {m : ℕ} (hm : 3 ≤ m) (c : Fin m) :
    let a := wheelPrev hm c
    (Set.univ \ ({c} : Set (Fin m))).Nonempty ∧
    ((Set.univ \ ({c} : Set (Fin m))) \ {a}).Nonempty ∧
    a ∉ ({c} : Set (Fin m)) ∧ wheelNext hm a ∈ ({c} : Set (Fin m)) ∧
    c ∈ ({c} : Set (Fin m)) ∧ wheelNext hm c ∉ ({c} : Set (Fin m)) ∧
    {i : Fin m | wheelNext hm i ∉ ({c} : Set (Fin m))} =
      insert c ({i : Fin m | i ∉ ({c} : Set (Fin m))} \ {a}) := by
  intro a
  have hac : a ≠ c := wheelPrev_ne_self hm c
  have hnc_ne_c : wheelNext hm c ≠ c := wheelNext_ne_self hm c
  have hnc_ne_a : wheelNext hm c ≠ a := wheelNext_ne_wheelPrev hm c
  refine ⟨⟨a, trivial, hac⟩, ⟨wheelNext hm c, ⟨trivial, hnc_ne_c⟩, hnc_ne_a⟩,
    hac, by simp [a], rfl, hnc_ne_c, ?_⟩
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · intro hni
    by_cases hic : i = c
    · exact Or.inl hic
    · refine Or.inr ⟨hic, fun hia ↦ hni ?_⟩
      rw [hia, wheelNext_wheelPrev]
  · rintro (rfl | ⟨hic, hia⟩)
    · exact hnc_ne_c
    · intro hni
      exact hia (by dsimp only [a]; rw [← hni, wheelPrev_wheelNext])

/-- When `wheelPrev hm c ∈ S₂ ∨ c ∈ S₂`, there is a strictly monotone exchange sequence from
`wheelColoring hm .pos {c}` to `wheelColoring hm .neg S₂`. -/
theorem exists_isStrictlyMonotoneSeq_of_singleton_and_mem {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m} {S₂ : Set (Fin m)}
    (hS₂ : S₂.Nonempty) (hS₂c : (Set.univ \ S₂).Nonempty)
    (hmem : wheelPrev hm c ∈ S₂ ∨ c ∈ S₂) :
    ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm .neg S₂)
      (wheelColoring hm .pos {c}) seq (wheelColoring hm .neg S₂) := by
  let a := wheelPrev hm c
  obtain ⟨hSc, hSc_sub_a, ha, hna, hc, hnc, hrim⟩ := singleton_boundaries hm c
  have hSc_ins_a : (Set.univ \ insert a ({c} : Set (Fin m))).Nonempty := by
    obtain ⟨j, ⟨_, hjc⟩, hja⟩ := hSc_sub_a
    exact ⟨j, trivial, fun h ↦ h.elim hja hjc⟩
  by_cases hc₂ : c ∈ S₂
  · by_cases ha₂ : a ∈ S₂
    · refine monotone_step_to_neg hm (singleton_nonempty c) hSc hS₂ hS₂c
        (insert_nonempty a {c}) hSc_ins_a
        ((wheelRimEdge_mem_wheelTree_pos_iff hm {c} c).mpr hnc)
        ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ {c}) a).mpr ⟨trivial, ha⟩) ?_
        ((wheelSpoke_mem_wheelTree_iff hm .neg S₂ a).mpr ha₂)
        (symmExchange_pos_to_neg_da hm ha hc hnc hrim)
      rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff, not_not]; exact hc₂
    · refine monotone_step_to_neg hm (singleton_nonempty c) hSc hS₂ hS₂c
        (singleton_nonempty c) hSc
        ((wheelRimEdge_mem_wheelTree_pos_iff hm {c} c).mpr hnc)
        ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ {c}) a).mpr fun h ↦ h.2 hna) ?_
        ((wheelRimEdge_mem_wheelTree_neg_iff hm S₂ a).mpr ha₂)
        (symmExchange_pos_to_neg_db hm ha hna hc hnc hrim)
      rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff, not_not]; exact hc₂
  · have ha₂ : a ∈ S₂ := hmem.resolve_right hc₂
    exact monotone_step_to_neg hm (singleton_nonempty c) hSc hS₂ hS₂c
      (insert_nonempty a ({c} \ {c}))
      ⟨c, trivial, fun h ↦ h.elim (fun hca ↦ ha hca.symm) (fun ⟨_, hcc⟩ ↦ hcc rfl)⟩
      ((wheelSpoke_mem_wheelTree_iff hm .pos {c} c).mpr hc)
      ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ {c}) a).mpr ⟨trivial, ha⟩)
      (mt (wheelSpoke_mem_wheelTree_iff hm .neg S₂ c).mp hc₂)
      ((wheelSpoke_mem_wheelTree_iff hm .neg S₂ a).mpr ha₂)
      (symmExchange_pos_to_neg_ca hm ha hc hrim)

/-- Three-step orientation-reversal detours for `wheelColoring hm .pos {c}` when both
`a := wheelPrev hm c` and `c` are absent from `S₂`: there are two sequences of length
`S₂.ncard + 2`, one using `wheelRimEdge hm c` twice (and every other edge at most once, with `0`
uses outside `symmDiff P'.1 P₂.1 ∪ {wheelRimEdge hm c}`) and one using `wheelSpoke m a` twice (and
every other edge at most once, with `0` uses outside `symmDiff P'.1 P₂.1 ∪ {wheelSpoke m a}`). -/
theorem exists_detour_seqs_of_singleton {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m} {S₂ : Set (Fin m)}
    (hS₂ : S₂.Nonempty) (hS₂c : (Set.univ \ S₂).Nonempty)
    (ha₂ : wheelPrev hm c ∉ S₂) (hc₂ : c ∉ S₂) :
    let a := wheelPrev hm c
    let P' := wheelColoring hm .pos {c}
    let P₂ := wheelColoring hm .neg S₂
    (∀ u ∈ ({wheelRimEdge hm c, wheelSpoke m a} : Set (Sym2 (Option (Fin m)))),
      ∃ seq, IsExchangeSeq (wheelMatroid m) P' seq P₂ ∧
        seq.length = S₂.ncard + 2 ∧
        elemUseCount seq u = 2 ∧
        (∀ e, e ≠ u → elemUseCount seq e ≤ 1) ∧
        (∀ e, e ∉ symmDiff P'.1 P₂.1 → e ≠ u → elemUseCount seq e = 0) ∧
        ∀ w : Sym2 (Option (Fin m)) → ℝ,
          seqWeight w seq = 2 * w u + setWeight w (symmDiff P'.1 P₂.1)) := by
  intro a P' P₂ u hu
  change a ∉ S₂ at ha₂
  have ⟨s, hs₂⟩ := hS₂
  have hsa : s ≠ a := fun h ↦ ha₂ (h ▸ hs₂)
  have hsc : s ≠ c := fun h ↦ hc₂ (h ▸ hs₂)
  obtain ⟨hSc, _, ha, hna, hc, hnc, hrim⟩ := singleton_boundaries hm c
  have hac : a ≠ c := ha
  let e_a := wheelSpoke m a
  let e_b := wheelRimEdge hm a
  let e_c := wheelSpoke m c
  let e_d := wheelRimEdge hm c
  let e_s := wheelSpoke m s
  let r_s := wheelRimEdge hm s
  let Q := wheelColoring hm .neg {s}
  have hQs_c : (Set.univ \ ({s} : Set (Fin m))).Nonempty := ⟨c, trivial, hsc.symm⟩
  obtain ⟨rest, hrest⟩ := exists_isStrictlyMonotoneSeq_of_same_orientation hm .neg
    (singleton_nonempty s) hQs_c hS₂ hS₂c
  have hQD_eq : symmDiff Q.1 P₂.1 =
      wheelSpoke m '' (S₂ \ {s}) ∪ wheelRimEdge hm '' (S₂ \ {s}) := by
    have hss : symmDiff ({s} : Set (Fin m)) S₂ = S₂ \ {s} := by
      ext i; simp only [symmDiff_def, mem_union, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨rfl, hi⟩ ↦ (hi hs₂).elim) id, Or.inr⟩
    have hphi : wheelPhiMinus hm .neg = wheelRimEdge hm := funext (wheelPhiMinus_neg hm)
    simpa [Q, P₂, hss, hphi] using symmDiff_wheelTree_same_orientation hm .neg {s} S₂
  have hrest_len : rest.length + 1 = S₂.ncard := by
    have hdj : Disjoint (wheelSpoke m '' (S₂ \ {s})) (wheelRimEdge hm '' (S₂ \ {s})) :=
      (disjoint_range_wheelSpoke_wheelRimEdge hm).mono (image_subset_range _ _)
        (image_subset_range _ _)
    have hcard : (symmDiff Q.1 P₂.1).ncard = 2 * (S₂ \ {s}).ncard := by
      rw [hQD_eq, ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (wheelSpoke_injective m),
        Set.ncard_image_of_injective _ (wheelRimEdge_injective hm), two_mul]
    have hQ_col := isColoring_wheelColoring hm .neg (singleton_nonempty s) hQs_c
    have hP₂_col := isColoring_wheelColoring hm .neg hS₂ hS₂c
    have hc_compat := hQ_col.areCompatible hP₂_col
    have hdj_cross : Disjoint (Q.1 ∩ P₂.2) (P₂.1 ∩ Q.2) :=
      hQ_col.isBasisPair.disjoint.mono inter_subset_left inter_subset_right
    rw [hc_compat.symmDiff_fst_eq hQ_col.isBasisPair hP₂_col.isBasisPair,
      ncard_union_eq hdj_cross (Set.toFinite _) (Set.toFinite _),
      inter_comm P₂.1 Q.2,
      ← hc_compat.ncard_fst_inter_snd_eq hQ_col.isBasisPair hP₂_col.isBasisPair,
      ← hc_compat.fst_sdiff_fst hQ_col.isBasisPair hP₂_col.isBasisPair,
      hc_compat.ncard_sdiff_fst_eq_rank_sub hQ_col.isBasisPair hP₂_col.isBasisPair] at hcard
    have hs_card : (S₂ \ {s}).ncard + 1 = S₂.ncard := by
      rw [Set.ncard_sdiff (singleton_subset_iff.mpr hs₂) (Set.toFinite _), ncard_singleton]
      have hpos : 0 < S₂.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hS₂
      omega
    have hl := hrest.length_eq
    omega
  have hnot_QD : ∀ x, x ∈ ({e_a, e_b, e_c, e_d, e_s, r_s} : Set (Sym2 (Option (Fin m)))) →
      x ∉ symmDiff Q.1 P₂.1 := by
    intro x hx hmem
    rw [hQD_eq] at hmem
    rcases hmem with ⟨j, ⟨hj₂, hjs⟩, heq⟩ | ⟨j, ⟨hj₂, hjs⟩, heq⟩
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₂ ((wheelSpoke_injective m heq) ▸ hj₂)
      · exact wheelSpoke_ne_wheelRimEdge hm j a heq
      · exact hc₂ ((wheelSpoke_injective m heq) ▸ hj₂)
      · exact wheelSpoke_ne_wheelRimEdge hm j c heq
      · exact hjs (wheelSpoke_injective m heq)
      · exact wheelSpoke_ne_wheelRimEdge hm j s heq
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact wheelSpoke_ne_wheelRimEdge hm a j heq.symm
      · exact ha₂ ((wheelRimEdge_injective hm heq) ▸ hj₂)
      · exact wheelSpoke_ne_wheelRimEdge hm c j heq.symm
      · exact hc₂ ((wheelRimEdge_injective hm heq) ▸ hj₂)
      · exact wheelSpoke_ne_wheelRimEdge hm s j heq.symm
      · exact hjs (wheelRimEdge_injective hm heq)
  have hrest_zero : ∀ x, x ∉ symmDiff Q.1 P₂.1 → elemUseCount rest x = 0 := by
    intro x hx
    have hQ_col := isColoring_wheelColoring hm .neg (singleton_nonempty s) hQs_c
    have hP₂_col := isColoring_wheelColoring hm .neg hS₂ hS₂c
    have hsym := (hQ_col.areCompatible hP₂_col).symmDiff_fst_eq
      hQ_col.isBasisPair hP₂_col.isBasisPair
    exact hrest.elemUseCount_eq_zero_of_notMem fun hmem ↦
      hx (hsym ▸ by simpa [inter_comm P₂.1 Q.2] using hmem)
  have hP'Q_eq : symmDiff P'.1 Q.1 = {e_c, e_s, e_b, r_s} := by
    ext e
    have hmem_E : e ∈ symmDiff P'.1 Q.1 → e ∈ (SimpleGraph.wheelGraph m).edgeSet := by
      rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact wheelTree_subset_edgeSet hm .pos {c} h1
      · exact wheelTree_subset_edgeSet hm .neg {s} h2
    constructor
    · intro he
      have hE := hmem_E he
      rw [edgeSet_wheelGraph hm] at hE
      rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [P', Q, wheelColoring_fst, symmDiff_def, mem_union, mem_sdiff,
          wheelSpoke_mem_wheelTree_iff, mem_singleton_iff] at he
        rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · simp only [P', Q, wheelColoring_fst, symmDiff_def, mem_union, mem_sdiff,
          wheelRimEdge_mem_wheelTree_pos_iff, wheelRimEdge_mem_wheelTree_neg_iff,
          mem_singleton_iff, not_not] at he
        rcases he with ⟨h1, rfl⟩ | ⟨h2, hni⟩
        · exact Or.inr (Or.inr (Or.inr rfl))
        · have hia : i = a := by dsimp only [a]; rw [← hni, wheelPrev_wheelNext]
          subst hia; exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨(wheelSpoke_mem_wheelTree_iff hm .pos {c} c).mpr rfl,
          mt (wheelSpoke_mem_wheelTree_iff hm .neg {s} c).mp hsc.symm⟩
      · exact Or.inr ⟨(wheelSpoke_mem_wheelTree_iff hm .neg {s} s).mpr rfl,
          mt (wheelSpoke_mem_wheelTree_iff hm .pos {c} s).mp hsc⟩
      · exact Or.inr ⟨(wheelRimEdge_mem_wheelTree_neg_iff hm {s} a).mpr hsa.symm,
          mt (wheelRimEdge_mem_wheelTree_pos_iff hm {c} a).mp (not_not.mpr hna)⟩
      · exact Or.inl ⟨(wheelRimEdge_mem_wheelTree_pos_iff hm {c} s).mpr
          (fun hns ↦ hsa (by dsimp only [a]; rw [← hns, wheelPrev_wheelNext])),
          mt (wheelRimEdge_mem_wheelTree_neg_iff hm {s} s).mp (not_not.mpr rfl)⟩
  have hP'P₂_eq : symmDiff P'.1 P₂.1 = {e_c, e_s, e_b, r_s} ∪ symmDiff Q.1 P₂.1 := by
    have htr : symmDiff P'.1 P₂.1 = symmDiff (symmDiff P'.1 Q.1) (symmDiff Q.1 P₂.1) := by
      ext e
      simp only [symmDiff_def, mem_union, mem_sdiff]
      by_cases h1 : e ∈ P'.1 <;> by_cases h2 : e ∈ Q.1 <;> by_cases h3 : e ∈ P₂.1 <;>
        simp [h1, h2, h3]
    have hdj : Disjoint ({e_c, e_s, e_b, r_s} : Set _) (symmDiff Q.1 P₂.1) := by
      rw [disjoint_left]
      rintro x (rfl | rfl | rfl | rfl)
      · exact hnot_QD e_c (by simp)
      · exact hnot_QD e_s (by simp)
      · exact hnot_QD e_b (by simp)
      · exact hnot_QD r_s (by simp)
    rw [htr, hP'Q_eq, symmDiff_def, hdj.sdiff_eq_left, hdj.symm.sdiff_eq_left]
  have hdist4 : e_c ≠ e_s ∧ e_c ≠ e_b ∧ e_c ≠ r_s ∧ e_s ≠ e_b ∧ e_s ≠ r_s ∧ e_b ≠ r_s :=
    ⟨fun h ↦ hsc (wheelSpoke_injective m h).symm, wheelSpoke_ne_wheelRimEdge hm c a,
      wheelSpoke_ne_wheelRimEdge hm c s, wheelSpoke_ne_wheelRimEdge hm s a,
      wheelSpoke_ne_wheelRimEdge hm s s, fun h ↦ hsa (wheelRimEdge_injective hm h).symm⟩
  have hw4 : ∀ w : Sym2 (Option (Fin m)) → ℝ,
      setWeight w (symmDiff P'.1 P₂.1) =
        w e_c + w e_s + w e_b + w r_s + setWeight w (symmDiff Q.1 P₂.1) := by
    intro w
    have hdj : Disjoint ({e_c, e_s, e_b, r_s} : Set _) (symmDiff Q.1 P₂.1) := by
      rw [disjoint_left]
      rintro x (rfl | rfl | rfl | rfl) <;> exact hnot_QD _ (by simp)
    rw [hP'P₂_eq, setWeight_union hdj (Set.toFinite _) (Set.toFinite _),
      setWeight_insert (by simp [hdist4.1, hdist4.2.1, hdist4.2.2.1]) (Set.toFinite _),
      setWeight_insert (by simp [hdist4.2.2.2.1, hdist4.2.2.2.2.1]) (Set.toFinite _),
      setWeight_insert (by simp [hdist4.2.2.2.2.2]) (Set.toFinite _),
      setWeight_singleton]
    ring
  have hP'_bp := (isColoring_wheelColoring hm .pos (singleton_nonempty c) hSc).isBasisPair
  rcases hu with rfl | rfl
  · -- Detour D (`u = e_d = wheelRimEdge hm c`): `[(e_d, e_b), (r_s, e_s), (e_c, e_d)] ++ rest`
    let pre := [(e_d, e_b), (r_s, e_s), (e_c, e_d)]
    have h1_sym := symmExchange_pos_to_neg_db hm ha hna hc hnc hrim
    have h1_feas := isFeasibleExchange_of_symmExchange_eq hP'_bp
      (isColoring_wheelColoring hm .neg (singleton_nonempty c) hSc).isBasisPair
      ((wheelRimEdge_mem_wheelTree_pos_iff hm {c} c).mpr hnc)
      ((wheelRimEdge_mem_wheelTree_pos_iff hm (Set.univ \ {c}) a).mpr fun h ↦ h.2 hna) h1_sym
    have h2_feas : IsFeasibleExchange (wheelMatroid m) (wheelColoring hm .neg {c}) r_s e_s :=
      isFeasibleExchange_wheelPhiMinus_wheelSpoke hm .neg hsc (singleton_nonempty c)
        ⟨a, ⟨trivial, hac⟩, hsa.symm⟩
    have h2_sym : symmExchange (wheelColoring hm .neg {c}) r_s e_s =
        wheelColoring hm .neg (insert s {c}) :=
      symmExchange_wheelPhiMinus_wheelSpoke hm .neg hsc
    have hsc_diff : (insert s ({c} : Set (Fin m))) \ {c} = {s} := by
      ext i; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hsc⟩⟩
    have h3_feas : IsFeasibleExchange (wheelMatroid m)
        (wheelColoring hm .neg (insert s {c})) e_c e_d :=
      isFeasibleExchange_wheelSpoke_wheelPhiMinus hm .neg (Or.inr rfl)
        (hsc_diff ▸ singleton_nonempty s)
        ⟨a, trivial, fun h ↦ h.elim hsa.symm hac⟩
    have h3_sym : symmExchange (wheelColoring hm .neg (insert s {c})) e_c e_d = Q := by
      simpa [Q, hsc_diff] using
        symmExchange_wheelSpoke_wheelPhiMinus hm .neg (S := insert s {c}) (Or.inr rfl)
    have hpre : IsExchangeSeq (wheelMatroid m) P' pre Q :=
      .cons hP'_bp h1_feas (h1_sym.symm ▸ .cons
        (isColoring_wheelColoring hm .neg (singleton_nonempty c) hSc).isBasisPair h2_feas
        (h2_sym.symm ▸ .cons
          (isColoring_wheelColoring hm .neg (insert_nonempty s {c})
            ⟨a, trivial, fun h ↦ h.elim hsa.symm hac⟩).isBasisPair
          h3_feas (h3_sym.symm ▸ .nil
            (isColoring_wheelColoring hm .neg (singleton_nonempty s) hQs_c).isBasisPair)))
    have hd_ne : e_d ≠ e_b ∧ e_d ≠ r_s ∧ e_d ≠ e_s ∧ e_d ≠ e_c :=
      ⟨fun h ↦ hac (wheelRimEdge_injective hm h).symm,
        fun h ↦ hsc (wheelRimEdge_injective hm h).symm,
        (wheelSpoke_ne_wheelRimEdge hm s c).symm,
        (wheelSpoke_ne_wheelRimEdge hm c c).symm⟩
    refine ⟨pre ++ rest, hpre.append hrest.isExchangeSeq,
      by simp [pre]; omega,
      by
        rw [elemUseCount_append, hrest_zero e_d (hnot_QD e_d (by simp)),
          elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
          elemUseCount_cons_of_ne hd_ne.2.1.symm hd_ne.2.2.1.symm,
          elemUseCount_cons_of_eq_or_eq (Or.inr rfl), elemUseCount_nil],
      fun e he_ne ↦ ?_,
      fun e he_not he_ne ↦ ?_,
      fun w ↦ ?_⟩
    · rw [elemUseCount_append]
      by_cases he_pre : e ∈ ({e_b, r_s, e_s, e_c} : Set _)
      · have h0 : elemUseCount rest e = 0 := by
          rcases he_pre with rfl | rfl | rfl | rfl <;> exact hrest_zero _ (hnot_QD _ (by simp))
        rw [h0, add_zero]
        rcases he_pre with rfl | rfl | rfl | rfl
        · rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
            elemUseCount_cons_of_ne hdist4.2.2.2.2.2.symm hdist4.2.2.2.1,
            elemUseCount_cons_of_ne hdist4.2.1 hd_ne.1, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hd_ne.2.1 hdist4.2.2.2.2.2,
            elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
            elemUseCount_cons_of_ne hdist4.2.2.1 hd_ne.2.1, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hd_ne.2.2.1 hdist4.2.2.2.1.symm,
            elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
            elemUseCount_cons_of_ne hdist4.1 hd_ne.2.2.1, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hd_ne.2.2.2 hdist4.2.1.symm,
            elemUseCount_cons_of_ne hdist4.2.2.1.symm hdist4.1.symm,
            elemUseCount_cons_of_eq_or_eq (Or.inl rfl), elemUseCount_nil]
      · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he_pre
        rw [elemUseCount_cons_of_ne (Ne.symm he_ne) (Ne.symm he_pre.1),
          elemUseCount_cons_of_ne (Ne.symm he_pre.2.1) (Ne.symm he_pre.2.2.1),
          elemUseCount_cons_of_ne (Ne.symm he_pre.2.2.2) (Ne.symm he_ne),
          elemUseCount_nil, zero_add]
        exact hrest.elemUseCount_le_one e
    · rw [hP'P₂_eq, mem_union, not_or] at he_not
      have he4 := he_not.1
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at he4
      rw [elemUseCount_append, hrest_zero e he_not.2,
        elemUseCount_cons_of_ne (Ne.symm he_ne) (Ne.symm he4.2.2.1),
        elemUseCount_cons_of_ne (Ne.symm he4.2.2.2) (Ne.symm he4.2.1),
        elemUseCount_cons_of_ne (Ne.symm he4.1) (Ne.symm he_ne), elemUseCount_nil]
    · rw [seqWeight_append, hrest.seqWeight_eq_setWeight_symmDiff w, hw4 w]
      simp only [pre, seqWeight_cons, seqWeight_nil]; ring
  · -- Detour A (`u = e_a = wheelSpoke m a`): `[(e_c, e_a), (r_s, e_s), (e_a, e_b)] ++ rest`
    let pre := [(e_c, e_a), (r_s, e_s), (e_a, e_b)]
    have hc_self : ({c} : Set (Fin m)) \ {c} = ∅ := Set.sdiff_self
    have h1_sym : symmExchange P' e_c e_a = wheelColoring hm .neg {a} := by
      simpa [P', hc_self] using symmExchange_pos_to_neg_ca hm ha hc hrim
    have hQa_c : (Set.univ \ ({a} : Set (Fin m))).Nonempty := ⟨c, trivial, hac.symm⟩
    have h1_feas := isFeasibleExchange_of_symmExchange_eq hP'_bp
      (isColoring_wheelColoring hm .neg (singleton_nonempty a) hQa_c).isBasisPair
      ((wheelSpoke_mem_wheelTree_iff hm .pos {c} c).mpr hc)
      ((wheelSpoke_mem_wheelTree_iff hm .pos (Set.univ \ {c}) a).mpr ⟨trivial, ha⟩) h1_sym
    have h2_feas : IsFeasibleExchange (wheelMatroid m) (wheelColoring hm .neg {a}) r_s e_s :=
      isFeasibleExchange_wheelPhiMinus_wheelSpoke hm .neg hsa (singleton_nonempty a)
        ⟨c, ⟨trivial, hac.symm⟩, hsc.symm⟩
    have h2_sym : symmExchange (wheelColoring hm .neg {a}) r_s e_s =
        wheelColoring hm .neg (insert s {a}) :=
      symmExchange_wheelPhiMinus_wheelSpoke hm .neg hsa
    have hsa_diff : (insert s ({a} : Set (Fin m))) \ {a} = {s} := by
      ext i; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hsa⟩⟩
    have h3_feas : IsFeasibleExchange (wheelMatroid m)
        (wheelColoring hm .neg (insert s {a})) e_a e_b :=
      isFeasibleExchange_wheelSpoke_wheelPhiMinus hm .neg (Or.inr rfl)
        (hsa_diff ▸ singleton_nonempty s)
        ⟨c, trivial, fun h ↦ h.elim hsc.symm hac.symm⟩
    have h3_sym : symmExchange (wheelColoring hm .neg (insert s {a})) e_a e_b = Q := by
      simpa [Q, hsa_diff] using
        symmExchange_wheelSpoke_wheelPhiMinus hm .neg (S := insert s {a}) (Or.inr rfl)
    have hpre : IsExchangeSeq (wheelMatroid m) P' pre Q :=
      .cons hP'_bp h1_feas (h1_sym.symm ▸ .cons
        (isColoring_wheelColoring hm .neg (singleton_nonempty a) hQa_c).isBasisPair h2_feas
        (h2_sym.symm ▸ .cons
          (isColoring_wheelColoring hm .neg (insert_nonempty s {a})
            ⟨c, trivial, fun h ↦ h.elim hsc.symm hac.symm⟩).isBasisPair
          h3_feas (h3_sym.symm ▸ .nil
            (isColoring_wheelColoring hm .neg (singleton_nonempty s) hQs_c).isBasisPair)))
    have ha_ne : e_a ≠ e_c ∧ e_a ≠ r_s ∧ e_a ≠ e_s ∧ e_a ≠ e_b :=
      ⟨fun h ↦ hac (wheelSpoke_injective m h),
        wheelSpoke_ne_wheelRimEdge hm a s,
        fun h ↦ hsa (wheelSpoke_injective m h).symm,
        wheelSpoke_ne_wheelRimEdge hm a a⟩
    refine ⟨pre ++ rest, hpre.append hrest.isExchangeSeq,
      by simp [pre]; omega,
      by
        rw [elemUseCount_append, hrest_zero e_a (hnot_QD e_a (by simp)),
          elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
          elemUseCount_cons_of_ne ha_ne.2.1.symm ha_ne.2.2.1.symm,
          elemUseCount_cons_of_eq_or_eq (Or.inl rfl), elemUseCount_nil],
      fun e he_ne ↦ ?_,
      fun e he_not he_ne ↦ ?_,
      fun w ↦ ?_⟩
    · rw [elemUseCount_append]
      by_cases he_pre : e ∈ ({e_b, r_s, e_s, e_c} : Set _)
      · have h0 : elemUseCount rest e = 0 := by
          rcases he_pre with rfl | rfl | rfl | rfl <;> exact hrest_zero _ (hnot_QD _ (by simp))
        rw [h0, add_zero]
        rcases he_pre with rfl | rfl | rfl | rfl
        · rw [elemUseCount_cons_of_ne hdist4.2.1 ha_ne.2.2.2,
            elemUseCount_cons_of_ne hdist4.2.2.2.2.2.symm hdist4.2.2.2.1,
            elemUseCount_cons_of_eq_or_eq (Or.inr rfl), elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hdist4.2.2.1 ha_ne.2.1,
            elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
            elemUseCount_cons_of_ne ha_ne.2.1 hdist4.2.2.2.2.2, elemUseCount_nil]
        · rw [elemUseCount_cons_of_ne hdist4.1 ha_ne.2.2.1,
            elemUseCount_cons_of_eq_or_eq (Or.inr rfl),
            elemUseCount_cons_of_ne ha_ne.2.2.1 hdist4.2.2.2.1.symm, elemUseCount_nil]
        · rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
            elemUseCount_cons_of_ne hdist4.2.2.1.symm hdist4.1.symm,
            elemUseCount_cons_of_ne ha_ne.1 hdist4.2.1.symm, elemUseCount_nil]
      · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he_pre
        rw [elemUseCount_cons_of_ne (Ne.symm he_pre.2.2.2) (Ne.symm he_ne),
          elemUseCount_cons_of_ne (Ne.symm he_pre.2.1) (Ne.symm he_pre.2.2.1),
          elemUseCount_cons_of_ne (Ne.symm he_ne) (Ne.symm he_pre.1),
          elemUseCount_nil, zero_add]
        exact hrest.elemUseCount_le_one e
    · rw [hP'P₂_eq, mem_union, not_or] at he_not
      have he4 := he_not.1
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at he4
      rw [elemUseCount_append, hrest_zero e he_not.2,
        elemUseCount_cons_of_ne (Ne.symm he4.1) (Ne.symm he_ne),
        elemUseCount_cons_of_ne (Ne.symm he4.2.2.2) (Ne.symm he4.2.1),
        elemUseCount_cons_of_ne (Ne.symm he_ne) (Ne.symm he4.2.2.1), elemUseCount_nil]
    · rw [seqWeight_append, hrest.seqWeight_eq_setWeight_symmDiff w, hw4 w]
      simp only [pre, seqWeight_cons, seqWeight_nil]; ring

private lemma exists_seq_of_singleton {m : ℕ} (hm : 3 ≤ m)
    {c : Fin m} {S₂ : Set (Fin m)}
    (hS₂ : S₂.Nonempty) (hS₂c : (Set.univ \ S₂).Nonempty)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos {c}) seq (wheelColoring hm .neg S₂) ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  let a := wheelPrev hm c
  let P₁ := wheelColoring hm .pos {c}
  let P₂ := wheelColoring hm .neg S₂
  by_cases hmem : a ∈ S₂ ∨ c ∈ S₂
  · obtain ⟨seq, hmono⟩ :=
      exists_isStrictlyMonotoneSeq_of_singleton_and_mem hm hS₂ hS₂c hmem
    have hP₁ := isColoring_wheelColoring hm .pos (singleton_nonempty c)
      (singleton_boundaries hm c).1
    refine ⟨seq, hmono.isExchangeSeq,
      hmono.length_le_rank.trans_eq (wheelMatroid_rank m), ?_, hmono.elemUseCount_le_two⟩
    rw [← hP₁.union_eq_ground]
    exact hmono.seqWeight_le_setWeight_union (by rwa [hP₁.union_eq_ground])
  · push Not at hmem
    obtain ⟨ha₂, hc₂⟩ := hmem
    have hdet := exists_detour_seqs_of_singleton hm hS₂ hS₂c ha₂ hc₂
    have hac : a ≠ c := wheelPrev_ne_self hm c
    have hS₂_card : S₂.ncard + 2 ≤ m := by
      have hsub : ({a, c} : Set (Fin m)) ⊆ Set.univ \ S₂ := by
        rintro x (rfl | rfl) <;> exact ⟨trivial, by assumption⟩
      have hle := ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hac] at hle
      have htot := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₂ (Set.toFinite _)
      rw [univ_inter, Set.ncard_univ, Nat.card_fin] at htot
      omega
    let e_a := wheelSpoke m a
    let e_d := wheelRimEdge hm c
    let u := if w e_d ≤ w e_a then e_d else e_a
    have hu_mem : u ∈ ({e_d, e_a} : Set _) := by
      dsimp only [u]; split_ifs <;> simp
    obtain ⟨seq, hseq, hlen, hu2, hle1, _, hw_eq⟩ := hdet u hu_mem
    refine ⟨seq, hseq, hlen.trans_le hS₂_card, ?_, fun e ↦ ?_⟩
    · rw [hw_eq w]
      let D := symmDiff P₁.1 P₂.1
      have hP₁ := isColoring_wheelColoring hm .pos (singleton_nonempty c)
        (singleton_boundaries hm c).1
      have hP₂ := isColoring_wheelColoring hm .neg hS₂ hS₂c
      have hDE : D ⊆ (wheelMatroid m).E := by
        rintro e (⟨he1, _⟩ | ⟨he2, _⟩)
        · exact hP₁.isBasisPair.subset_ground_fst he1
        · exact hP₂.isBasisPair.subset_ground_fst he2
      have hea_notD : e_a ∉ D := by
        simp only [e_a, D, P₁, P₂, wheelColoring_fst, symmDiff_def, mem_union, mem_sdiff,
          wheelSpoke_mem_wheelTree_iff, mem_singleton_iff]
        exact fun h ↦ h.elim (fun ⟨hac', _⟩ ↦ hac hac') (fun ⟨ha₂', _⟩ ↦ ha₂ ha₂')
      have hed_notD : e_d ∉ D := by
        have hnc : wheelNext hm c ≠ c := wheelNext_ne_self hm c
        have h1 : e_d ∈ P₁.1 := (wheelRimEdge_mem_wheelTree_pos_iff hm {c} c).mpr hnc
        have h2 : e_d ∈ P₂.1 := (wheelRimEdge_mem_wheelTree_neg_iff hm S₂ c).mpr hc₂
        exact fun h ↦ h.elim (fun ⟨_, hn2⟩ ↦ hn2 h2) (fun ⟨_, hn1⟩ ↦ hn1 h1)
      have hpair_sub : ({e_a, e_d} : Set _) ⊆ (wheelMatroid m).E \ D := by
        rintro e (rfl | rfl)
        · exact ⟨wheelMatroid_ground m ▸ wheelSpoke_mem_edgeSet m a, hea_notD⟩
        · exact ⟨wheelMatroid_ground m ▸ wheelRimEdge_mem_edgeSet hm c, hed_notD⟩
      have hne_ad : e_a ≠ e_d := wheelSpoke_ne_wheelRimEdge hm a c
      have hpair_le : w e_a + w e_d ≤ setWeight w ((wheelMatroid m).E \ D) := by
        have h := setWeight_mono hpair_sub (Set.toFinite _) (fun e he ↦ hw e he.1)
        rwa [setWeight_insert (mem_singleton_iff.not.mpr hne_ad) (Set.toFinite _),
          setWeight_singleton] at h
      have hsplit := setWeight_ground_sdiff_add w hDE
      have h2u : 2 * w u ≤ w e_a + w e_d := by
        dsimp only [u]; split_ifs with hle <;> linarith
      linarith
    · by_cases heu : e = u
      · rw [heu, hu2]
      · exact (hle1 e heu).trans (by omega)

/-- For any positive-orientation coloring `wheelColoring hm .pos S₁` with `2` spoke intervals and
any negative-orientation coloring `wheelColoring hm .neg S₂`, there exists a valid exchange
sequence of length at most `m`, total weight at most `setWeight w (wheelMatroid m).E`, and using
every edge at most twice. -/
theorem exists_seq_of_intervalCount_eq_two_pos {m : ℕ} (hm : 3 ≤ m)
    {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    (h2 : wheelIntervalCount hm S₁ = 2)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  by_cases hS₁_one : S₁.ncard ≤ 1
  · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hS₁
    obtain ⟨c, rfl⟩ := Set.ncard_eq_one.mp (by omega : S₁.ncard = 1)
    exact exists_seq_of_singleton hm hS₂ hSc₂ hw
  · by_cases hSc₁_one : (Set.univ \ S₁).ncard ≤ 1
    · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hSc₁
      obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp (by omega : (Set.univ \ S₁).ncard = 1)
      obtain ⟨seq, hseq, hlen, hw_le, huse⟩ :=
        exists_seq_of_singleton hm (c := c) (S₂ := Set.univ \ S₂) hSc₂
          (by rwa [show Set.univ \ (Set.univ \ S₂) = S₂ from by ext x; simp]) hw
      have hswap := hseq.swap_colors
      rw [← hc_eq, wheelColoring_swap, wheelColoring_swap,
        show Set.univ \ (Set.univ \ S₁) = S₁ from by ext x; simp,
        show Set.univ \ (Set.univ \ S₂) = S₂ from by ext x; simp] at hswap
      exact ⟨seq.map Prod.swap, hswap, by simpa using hlen, by simpa using hw_le,
        fun e ↦ by simpa using huse e⟩
    · obtain ⟨seq, hmono⟩ := exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le
        hm h2 (by omega) (by omega) hS₂ hSc₂
      have hP₁ := isColoring_wheelColoring hm .pos hS₁ hSc₁
      refine ⟨seq, hmono.isExchangeSeq,
        hmono.length_le_rank.trans_eq (wheelMatroid_rank m), ?_, hmono.elemUseCount_le_two⟩
      rw [← hP₁.union_eq_ground]
      exact hmono.seqWeight_le_setWeight_union (by rwa [hP₁.union_eq_ground])

end TwoIntervalOppositeOrientation

end Papers.arxiv_2211_12750
