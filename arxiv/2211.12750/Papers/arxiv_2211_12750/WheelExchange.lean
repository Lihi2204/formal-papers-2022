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

public import Papers.arxiv_2211_12750.WheelStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wheel Exchange Sequences, Same-Orientation Monotonicity, and Counterexamples

This module formalizes the spoke-to-rim exchange maps `wheelPhiMinus`/`wheelPhiPlus`, the
orientation-reversal interval constraint (`wheelIntervalCount_eq_two_of_orientation_ne`), Lemma 3
(same-orientation strictly monotone exchange sequences and the three-coloring corollary), Remark 4 /
Figure 2 (arbitrarily large unweighted exchange-distance gap over `r - |R₁ ∩ R₂|`), and Section 6 /
Figure 5 (the `K₄` two-weight counterexample) of Kristóf Bérczi, Bence Mátravölgyi, and Tamás
Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2211_12750.wheelPhiMinus`, `Papers.arxiv_2211_12750.wheelPhiPlus`,
  `Papers.arxiv_2211_12750.symmExchange_wheelSpoke_wheelPhiMinus`,
  `Papers.arxiv_2211_12750.symmExchange_wheelPhiMinus_wheelSpoke`,
  `Papers.arxiv_2211_12750.ncard_symmDiff_wheelRedSpokes_eq_one_of_orientation_eq`,
  `Papers.arxiv_2211_12750.wheelIntervalCount_eq_two_of_orientation_ne`: spoke-to-rim
  bijections, single-step orientation-preserving spoke exchanges, and proof that reversing
  orientation in one step requires `wheelIntervalCount = 2`.
- `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_same_orientation`,
  `Papers.arxiv_2211_12750.HaveSameWheelOrientation`,
  `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation`,
  `Papers.arxiv_2211_12750.exists_isStrictlyMonotoneSeq_of_three_colorings`: same-orientation
  strictly monotone exchange sequences and the three-coloring pigeonhole corollary.
- `Papers.arxiv_2211_12750.wheelGapSpokes`, `Papers.arxiv_2211_12750.wheelGapColoringPos`,
  `Papers.arxiv_2211_12750.wheelGapColoringNeg`,
  `Papers.arxiv_2211_12750.wheelGap_rank_sub_inter_and_exchangeDist_ge`: arbitrarily large gap
  `exchangeDist ≥ k = r / 4` when `r - |R₁ ∩ R₂| = 2`.
- `Papers.arxiv_2211_12750.k4Coloring1`, `Papers.arxiv_2211_12750.k4Coloring2`,
  `Papers.arxiv_2211_12750.k4_elemUseCount_ge_two`,
  `Papers.arxiv_2211_12750.k4_two_weight_counterexample`: the `K₄` (`wheelMatroid 3`) two-weight
  counterexample forcing one of two shared edges to be used at least twice.

## Source correspondence

In `weighted.tex`:
- Section 2 (`\paragraph{Wheels}`, lines 176–204): `wheelPhiMinus`, `wheelPhiPlus`,
  `symmExchange_wheelSpoke_wheelPhiMinus`, `symmExchange_wheelPhiMinus_wheelSpoke`,
  `ncard_symmDiff_wheelRedSpokes_eq_one_of_orientation_eq`,
  `wheelIntervalCount_eq_two_of_orientation_ne`.
- Section 4, Lemma 3 (, lines 318–323) and Section 1 / Remark 11 three-coloring
  property (lines 146, 700): `exists_isStrictlyMonotoneSeq_of_same_orientation`,
  `HaveSameWheelOrientation`, `exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation`,
  `exists_isStrictlyMonotoneSeq_of_three_colorings`.
- Section 4, Remark 4 and Figure 2 (, lines 325–345): `wheelGapSpokes`,
  `wheelGapColoringPos`, `wheelGapColoringNeg`, `wheelGap_rank_sub_inter_and_exchangeDist_ge`.
- Section 6, Figure 5 (, lines 713–731): `k4Coloring1`, `k4Coloring2`,
  `k4_elemUseCount_ge_two`, `k4_two_weight_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Spoke-to-rim bijections and orientation-flip constraints -/

section WheelExchanges

/-- Spoke-to-rim bijection `φ_{P,-}` sending spoke index `i` to the incident rim edge in the
direction opposite to `o`. -/
def wheelPhiMinus {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (i : Fin m) :
    Sym2 (Option (Fin m)) :=
  match o with
  | .pos => wheelRimEdge hm (wheelPrev hm i)
  | .neg => wheelRimEdge hm i

/-- Spoke-to-rim bijection `φ_{P,+}` sending spoke index `i` to the incident rim edge in the
direction of `o`. -/
def wheelPhiPlus {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (i : Fin m) :
    Sym2 (Option (Fin m)) :=
  match o with
  | .pos => wheelRimEdge hm i
  | .neg => wheelRimEdge hm (wheelPrev hm i)

@[simp] theorem wheelPhiMinus_pos {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPhiMinus hm .pos i = wheelRimEdge hm (wheelPrev hm i) := rfl
@[simp] theorem wheelPhiMinus_neg {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPhiMinus hm .neg i = wheelRimEdge hm i := rfl
@[simp] theorem wheelPhiPlus_pos {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPhiPlus hm .pos i = wheelRimEdge hm i := rfl
@[simp] theorem wheelPhiPlus_neg {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPhiPlus hm .neg i = wheelRimEdge hm (wheelPrev hm i) := rfl
@[simp] theorem wheelPhiMinus_flip {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (i : Fin m) :
    wheelPhiMinus hm o.flip i = wheelPhiPlus hm o i := by cases o <;> rfl
@[simp] theorem wheelPhiPlus_flip {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (i : Fin m) :
    wheelPhiPlus hm o.flip i = wheelPhiMinus hm o i := by cases o <;> rfl

theorem wheelPhiMinus_injective {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) :
    Function.Injective (wheelPhiMinus hm o) := by
  cases o
  · exact (wheelRimEdge_injective hm).comp (wheelPrev_injective hm)
  · exact wheelRimEdge_injective hm

theorem wheelPhiPlus_injective {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) :
    Function.Injective (wheelPhiPlus hm o) := by
  have heq : wheelPhiPlus hm o = wheelPhiMinus hm o.flip :=
    funext fun i ↦ (wheelPhiMinus_flip hm o i).symm
  rw [heq]; exact wheelPhiMinus_injective hm o.flip

@[simp] theorem wheelPhiMinus_mem_wheelTree_iff {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    (S : Set (Fin m)) (i : Fin m) :
    wheelPhiMinus hm o i ∈ wheelTree hm o S ↔ i ∉ S := by
  cases o <;> simp [wheelPhiMinus]

/-- Exchanging red spoke `wheelSpoke m i` (`i ∈ S`) with `wheelPhiMinus hm o i` produces
`wheelColoring hm o (S \ {i})`. -/
theorem symmExchange_wheelSpoke_wheelPhiMinus {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S : Set (Fin m)} {i : Fin m} (hi : i ∈ S) :
    symmExchange (wheelColoring hm o S) (wheelSpoke m i) (wheelPhiMinus hm o i) =
      wheelColoring hm o (S \ {i}) := by
  have h1 : insert (wheelPhiMinus hm o i) (wheelTree hm o S \ {wheelSpoke m i}) =
      wheelTree hm o (S \ {i}) := by
    ext e
    have hE_iff : ∀ X : Set (Sym2 (Option (Fin m))),
        X ⊆ (SimpleGraph.wheelGraph m).edgeSet → e ∈ X →
        (∃ j, e = wheelSpoke m j) ∨ (∃ j, e = wheelRimEdge hm j) := by
      intro X hX he
      have hE := hX he; rw [edgeSet_wheelGraph hm] at hE
      rcases hE with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    constructor
    · intro he
      have hsub : insert (wheelPhiMinus hm o i) (wheelTree hm o S \ {wheelSpoke m i}) ⊆
          (SimpleGraph.wheelGraph m).edgeSet := by
        refine insert_subset ?_ (sdiff_subset.trans (wheelTree_subset_edgeSet hm o S))
        cases o <;> exact wheelRimEdge_mem_edgeSet hm _
      rcases hE_iff _ hsub he with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, wheelSpoke_inj,
          wheelSpoke_mem_wheelTree_iff,
          (show wheelSpoke m j ≠ wheelPhiMinus hm o i by
            cases o <;> exact wheelSpoke_ne_wheelRimEdge hm _ _), false_or] at he
        exact (wheelSpoke_mem_wheelTree_iff hm o _ j).mpr he
      · cases o with
        | pos =>
          simp only [wheelPhiMinus_pos, mem_insert_iff, mem_sdiff, mem_singleton_iff,
            wheelRimEdge_inj hm, wheelRimEdge_mem_wheelTree_pos_iff,
            (wheelSpoke_ne_wheelRimEdge hm i j).symm, not_false_eq_true, and_true] at he ⊢
          rcases he with rfl | hn
          · simp
          · exact fun h ↦ hn h.1
        | neg =>
          simp only [wheelPhiMinus_neg, mem_insert_iff, mem_sdiff, mem_singleton_iff,
            wheelRimEdge_inj hm, wheelRimEdge_mem_wheelTree_neg_iff,
            (wheelSpoke_ne_wheelRimEdge hm i j).symm, not_false_eq_true, and_true] at he ⊢
          rcases he with rfl | hn
          · simp
          · exact fun h ↦ hn h.1
    · intro he
      rcases hE_iff _ (wheelTree_subset_edgeSet hm o _) he with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [wheelSpoke_mem_wheelTree_iff] at he
        exact Or.inr ⟨(wheelSpoke_mem_wheelTree_iff hm o S j).mpr he.1,
          fun h ↦ he.2 (wheelSpoke_injective m h)⟩
      · cases o with
        | pos =>
          rw [wheelRimEdge_mem_wheelTree_pos_iff] at he
          by_cases hji : wheelNext hm j = i
          · left; rw [wheelPhiMinus_pos, ← hji, wheelPrev_wheelNext]
          · right; exact ⟨(wheelRimEdge_mem_wheelTree_pos_iff hm S j).mpr
              (fun hS' ↦ he ⟨hS', hji⟩), (wheelSpoke_ne_wheelRimEdge hm i j).symm⟩
        | neg =>
          rw [wheelRimEdge_mem_wheelTree_neg_iff] at he
          by_cases hji : j = i
          · left; simp [hji]
          · right; exact ⟨(wheelRimEdge_mem_wheelTree_neg_iff hm S j).mpr
              (fun hS' ↦ he ⟨hS', hji⟩), (wheelSpoke_ne_wheelRimEdge hm i j).symm⟩
  refine Prod.ext h1 ?_
  ext e
  simp only [symmExchange_snd, wheelColoring_snd]
  have hdj1 := disjoint_wheelTree_compl hm o S
  have hun1 := union_wheelTree_compl hm o S
  have hdj2 := disjoint_wheelTree_compl hm o (S \ {i})
  have hun2 := union_wheelTree_compl hm o (S \ {i})
  rw [← h1] at hdj2 hun2
  have hne : wheelSpoke m i ≠ wheelPhiMinus hm o i := by
    cases o <;> exact wheelSpoke_ne_wheelRimEdge hm _ _
  constructor
  · intro he
    have heE : e ∈ (SimpleGraph.wheelGraph m).edgeSet := by
      rcases he with rfl | ⟨he2, _⟩
      · exact wheelSpoke_mem_edgeSet m i
      · exact wheelTree_subset_edgeSet hm o _ he2
    refine (hun2 ▸ heE).resolve_left ?_
    rcases he with rfl | ⟨he2, he_ne⟩
    · simp [hne]
    · rintro (rfl | ⟨he1, _⟩)
      · exact he_ne rfl
      · exact hdj1.notMem_of_mem_left he1 he2
  · intro he
    have heE : e ∈ (SimpleGraph.wheelGraph m).edgeSet := wheelTree_subset_edgeSet hm o _ he
    have hnot : e ∉ insert (wheelPhiMinus hm o i) (wheelTree hm o S \ {wheelSpoke m i}) :=
      hdj2.notMem_of_mem_right he
    by_cases he_sp : e = wheelSpoke m i
    · exact Or.inl he_sp
    · right
      refine ⟨(hun1 ▸ heE).resolve_left fun heS ↦ hnot (Or.inr ⟨heS, he_sp⟩), ?_⟩
      intro he_phi; exact hnot (Or.inl he_phi)

/-- Whenever `i ∈ S`, `(S \ {i}).Nonempty`, and `(Set.univ \ S).Nonempty`, exchanging
`wheelSpoke m i` with `wheelPhiMinus hm o i` is feasible on `wheelColoring hm o S`. -/
theorem isFeasibleExchange_wheelSpoke_wheelPhiMinus {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S : Set (Fin m)} {i : Fin m} (hi : i ∈ S) (hS' : (S \ {i}).Nonempty)
    (hSc : (Set.univ \ S).Nonempty) :
    IsFeasibleExchange (wheelMatroid m) (wheelColoring hm o S)
      (wheelSpoke m i) (wheelPhiMinus hm o i) := by
  have hSc' : (Set.univ \ (S \ {i})).Nonempty := by
    obtain ⟨j, _, hj⟩ := hSc
    exact ⟨j, trivial, fun h ↦ hj h.1⟩
  exact isFeasibleExchange_of_symmExchange_eq
    (isColoring_wheelColoring hm o ⟨i, hi⟩ hSc).isBasisPair
    (isColoring_wheelColoring hm o hS' hSc').isBasisPair
    ((wheelSpoke_mem_wheelTree_iff hm o S i).mpr hi)
    ((wheelPhiMinus_mem_wheelTree_iff hm o (Set.univ \ S) i).mpr (by simp [hi]))
    (symmExchange_wheelSpoke_wheelPhiMinus hm o hi)

/-- Exchanging `wheelPhiMinus hm o i` (`i ∉ S`) with `wheelSpoke m i` produces
`wheelColoring hm o (insert i S)`. -/
theorem symmExchange_wheelPhiMinus_wheelSpoke {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S : Set (Fin m)} {i : Fin m} (hi : i ∉ S) :
    symmExchange (wheelColoring hm o S) (wheelPhiMinus hm o i) (wheelSpoke m i) =
      wheelColoring hm o (insert i S) := by
  have h1 := symmExchange_wheelSpoke_wheelPhiMinus hm o (S := Set.univ \ S) (i := i) ⟨trivial, hi⟩
  have h2 : (Set.univ \ S) \ {i} = Set.univ \ insert i S := by
    ext x; simp only [mem_sdiff, mem_univ, mem_singleton_iff, mem_insert_iff, true_and]; tauto
  have h3 : Set.univ \ (Set.univ \ S) = S := by ext x; simp
  have h4 : Set.univ \ (Set.univ \ insert i S) = insert i S := by ext x; simp
  rw [h2] at h1
  simpa [symmExchange_def, wheelColoring_def, h3, h4] using congrArg Prod.swap h1

/-- Whenever `i ∉ S`, `S.Nonempty`, and `((Set.univ \ S) \ {i}).Nonempty`, exchanging
`wheelPhiMinus hm o i` with `wheelSpoke m i` is feasible on `wheelColoring hm o S`. -/
theorem isFeasibleExchange_wheelPhiMinus_wheelSpoke {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S : Set (Fin m)} {i : Fin m} (hi : i ∉ S) (hS : S.Nonempty)
    (hSc' : ((Set.univ \ S) \ {i}).Nonempty) :
    IsFeasibleExchange (wheelMatroid m) (wheelColoring hm o S)
      (wheelPhiMinus hm o i) (wheelSpoke m i) := by
  have hSc : (Set.univ \ S).Nonempty := hSc'.mono sdiff_subset
  have hSc_ins : (Set.univ \ insert i S).Nonempty := by
    obtain ⟨j, hj1, hj2⟩ := hSc'
    refine ⟨j, trivial, fun h ↦ ?_⟩
    rcases h with rfl | hS'
    · exact hj2 rfl
    · exact hj1.2 hS'
  exact isFeasibleExchange_of_symmExchange_eq
    (isColoring_wheelColoring hm o hS hSc).isBasisPair
    (isColoring_wheelColoring hm o (insert_nonempty i S) hSc_ins).isBasisPair
    ((wheelPhiMinus_mem_wheelTree_iff hm o S i).mpr hi)
    ((wheelSpoke_mem_wheelTree_iff hm o (Set.univ \ S) i).mpr ⟨trivial, hi⟩)
    (symmExchange_wheelPhiMinus_wheelSpoke hm o hi)

private lemma ncard_symmDiff_symmExchange_fst {α : Type*}
    {P : Set α × Set α} {e f : α} (he : e ∈ P.1) (hf : f ∉ P.1) :
    (symmDiff P.1 (symmExchange P e f).1).ncard = 2 := by
  have hne : e ≠ f := fun h ↦ hf (h ▸ he)
  have heq : symmDiff P.1 (insert f (P.1 \ {e})) = {e, f} := by
    ext x
    simp only [symmDiff_def, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    grind
  rw [symmExchange_fst, heq, Set.ncard_pair hne]

private lemma ncard_symmDiff_wheelTree_split {m : ℕ} (hm : 3 ≤ m)
    (S₁ S₂ R₁ R₂ : Set (Fin m)) :
    (symmDiff (wheelSpoke m '' S₁ ∪ wheelRimEdge hm '' R₁)
      (wheelSpoke m '' S₂ ∪ wheelRimEdge hm '' R₂)).ncard =
      (symmDiff S₁ S₂).ncard + (symmDiff R₁ R₂).ncard := by
  have hsplit : symmDiff (wheelSpoke m '' S₁ ∪ wheelRimEdge hm '' R₁)
      (wheelSpoke m '' S₂ ∪ wheelRimEdge hm '' R₂) =
      wheelSpoke m '' symmDiff S₁ S₂ ∪ wheelRimEdge hm '' symmDiff R₁ R₂ := by
    ext x
    simp only [symmDiff_def, mem_union, mem_sdiff, mem_image]
    constructor
    · rintro (⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hnot⟩ | ⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hnot⟩)
      · exact Or.inl ⟨i, Or.inl ⟨hi, fun h2 ↦ hnot (Or.inl ⟨i, h2, rfl⟩)⟩, rfl⟩
      · exact Or.inr ⟨i, Or.inl ⟨hi, fun h2 ↦ hnot (Or.inr ⟨i, h2, rfl⟩)⟩, rfl⟩
      · exact Or.inl ⟨i, Or.inr ⟨hi, fun h1 ↦ hnot (Or.inl ⟨i, h1, rfl⟩)⟩, rfl⟩
      · exact Or.inr ⟨i, Or.inr ⟨hi, fun h1 ↦ hnot (Or.inr ⟨i, h1, rfl⟩)⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · rcases hi with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · refine Or.inl ⟨Or.inl ⟨i, h1, rfl⟩, ?_⟩
          rintro (⟨j, hj, hj_eq⟩ | ⟨j, _, hj_eq⟩)
          · exact h2 ((wheelSpoke_injective m hj_eq) ▸ hj)
          · exact wheelSpoke_ne_wheelRimEdge hm i j hj_eq.symm
        · refine Or.inr ⟨Or.inl ⟨i, h2, rfl⟩, ?_⟩
          rintro (⟨j, hj, hj_eq⟩ | ⟨j, _, hj_eq⟩)
          · exact h1 ((wheelSpoke_injective m hj_eq) ▸ hj)
          · exact wheelSpoke_ne_wheelRimEdge hm i j hj_eq.symm
      · rcases hi with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · refine Or.inl ⟨Or.inr ⟨i, h1, rfl⟩, ?_⟩
          rintro (⟨j, _, hj_eq⟩ | ⟨j, hj, hj_eq⟩)
          · exact wheelSpoke_ne_wheelRimEdge hm j i hj_eq
          · exact h2 ((wheelRimEdge_injective hm hj_eq) ▸ hj)
        · refine Or.inr ⟨Or.inr ⟨i, h2, rfl⟩, ?_⟩
          rintro (⟨j, _, hj_eq⟩ | ⟨j, hj, hj_eq⟩)
          · exact wheelSpoke_ne_wheelRimEdge hm j i hj_eq
          · exact h1 ((wheelRimEdge_injective hm hj_eq) ▸ hj)
  rw [hsplit, ncard_union_eq
    ((disjoint_range_wheelSpoke_wheelRimEdge hm).mono
      (image_subset_range _ _) (image_subset_range _ _))
    (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (wheelSpoke_injective m),
    Set.ncard_image_of_injective _ (wheelRimEdge_injective hm)]

/-- Every orientation-preserving feasible exchange on `wheelMatroid m` changes the red spoke set
by symmetric difference of cardinality `1`. -/
theorem ncard_symmDiff_wheelRedSpokes_eq_one_of_orientation_eq {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    {e f : Sym2 (Option (Fin m))}
    (hP : IsColoring (wheelMatroid m) P) (hf : IsFeasibleExchange (wheelMatroid m) P e f)
    (ho : wheelOrientationOf hm (hf.isColoring_symmExchange hP) = wheelOrientationOf hm hP) :
    (symmDiff (wheelRedSpokes m P) (wheelRedSpokes m (symmExchange P e f))).ncard = 1 := by
  let o := wheelOrientationOf hm hP
  let S := wheelRedSpokes m P
  let S' := wheelRedSpokes m (symmExchange P e f)
  have hP_eq : P = wheelColoring hm o S := (wheelColoring_wheelOrientationOf hm hP).symm
  have hP'_eq : symmExchange P e f = wheelColoring hm o S' := by
    have h := (wheelColoring_wheelOrientationOf hm (hf.isColoring_symmExchange hP)).symm
    rwa [ho] at h
  have hcard2 : (symmDiff P.1 (symmExchange P e f).1).ncard = 2 :=
    ncard_symmDiff_symmExchange_fst hf.mem_fst hf.notMem_fst
  rw [congrArg Prod.fst hP_eq, congrArg Prod.fst hP'_eq] at hcard2
  cases ho_case : o with
  | pos =>
    rw [ho_case, wheelColoring_fst, wheelColoring_fst, wheelTree_pos, wheelTree_pos,
      ncard_symmDiff_wheelTree_split hm] at hcard2
    have hrim : symmDiff {i : Fin m | wheelNext hm i ∉ S} {i : Fin m | wheelNext hm i ∉ S'} =
        (wheelNextEquiv hm).symm '' symmDiff S S' := by
      ext i
      simp only [symmDiff_def, mem_union, mem_sdiff, mem_ofPred_eq, mem_image,
        wheelNextEquiv_symm_apply]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨wheelNext hm i, Or.inr ⟨not_not.mp h2, h1⟩, wheelPrev_wheelNext hm i⟩
        · exact ⟨wheelNext hm i, Or.inl ⟨not_not.mp h2, h1⟩, wheelPrev_wheelNext hm i⟩
      · rintro ⟨j, hj, rfl⟩
        rw [wheelNext_wheelPrev]; tauto
    rw [hrim, Set.ncard_image_of_injective _ (wheelNextEquiv hm).symm.injective] at hcard2
    change (symmDiff S S').ncard = 1
    omega
  | neg =>
    rw [ho_case, wheelColoring_fst, wheelColoring_fst, wheelTree_neg, wheelTree_neg,
      ncard_symmDiff_wheelTree_split hm] at hcard2
    have hrim : symmDiff {i : Fin m | i ∉ S} {i : Fin m | i ∉ S'} = symmDiff S S' := by
      ext i
      simp only [symmDiff_def, mem_union, mem_sdiff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨not_not.mp h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨not_not.mp h2, h1⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, fun hn ↦ hn h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, fun hn ↦ hn h1⟩)⟩
    rw [hrim] at hcard2
    change (symmDiff S S').ncard = 1
    omega

/-- If a single feasible exchange on a coloring `P` of `wheelMatroid m` (`3 ≤ m`) reverses its
orientation, then `P` has exactly `2` intervals (`wheelIntervalCount hm (wheelRedSpokes m P) = 2`).
-/
theorem wheelIntervalCount_eq_two_of_orientation_ne {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    {e f : Sym2 (Option (Fin m))}
    (hP : IsColoring (wheelMatroid m) P) (hf : IsFeasibleExchange (wheelMatroid m) P e f)
    (hne : wheelOrientationOf hm (hf.isColoring_symmExchange hP) ≠ wheelOrientationOf hm hP) :
    wheelIntervalCount hm (wheelRedSpokes m P) = 2 := by
  let o := wheelOrientationOf hm hP
  let S := wheelRedSpokes m P
  let S' := wheelRedSpokes m (symmExchange P e f)
  have ho' : wheelOrientationOf hm (hf.isColoring_symmExchange hP) = o.flip :=
    WheelOrientation.eq_flip_of_ne hne
  have hP_eq : P = wheelColoring hm o S := (wheelColoring_wheelOrientationOf hm hP).symm
  have hP'_eq : symmExchange P e f = wheelColoring hm o.flip S' := by
    have h := (wheelColoring_wheelOrientationOf hm (hf.isColoring_symmExchange hP)).symm
    rwa [ho'] at h
  have hcard2 : (symmDiff P.1 (symmExchange P e f).1).ncard = 2 :=
    ncard_symmDiff_symmExchange_fst hf.mem_fst hf.notMem_fst
  rw [congrArg Prod.fst hP_eq, congrArg Prod.fst hP'_eq] at hcard2
  refine le_antisymm ?_
    (two_le_wheelIntervalCount hm (hP.wheelRedSpokes_nonempty hm)
      (hP.compl_wheelRedSpokes_nonempty hm))
  rw [wheelIntervalCount_def, wheelBoundaryIndices_eq_symmDiff]
  cases ho_case : o with
  | pos =>
    rw [ho_case, WheelOrientation.flip_pos, wheelColoring_fst, wheelColoring_fst,
      wheelTree_pos, wheelTree_neg, ncard_symmDiff_wheelTree_split hm] at hcard2
    have hsub : symmDiff S ((wheelNext hm) ⁻¹' S) ⊆
        symmDiff S S' ∪ symmDiff {i : Fin m | wheelNext hm i ∉ S} {i : Fin m | i ∉ S'} := by
      intro i hi
      simp only [symmDiff_def, mem_union, mem_sdiff, mem_preimage, mem_ofPred_eq] at hi ⊢
      by_cases hiS' : i ∈ S' <;> tauto
    have hle := (ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_union_le _ _)
    exact hle.trans (by omega)
  | neg =>
    rw [ho_case, WheelOrientation.flip_neg, wheelColoring_fst, wheelColoring_fst,
      wheelTree_neg, wheelTree_pos, ncard_symmDiff_wheelTree_split hm] at hcard2
    have hsub : symmDiff S ((wheelNext hm) ⁻¹' S) ⊆
        symmDiff {i : Fin m | i ∉ S} {i : Fin m | wheelNext hm i ∉ S'} ∪
          (wheelNextEquiv hm).symm '' symmDiff S S' := by
      intro i hi
      simp only [symmDiff_def, mem_union, mem_sdiff, mem_preimage, mem_ofPred_eq, mem_image,
        wheelNextEquiv_symm_apply] at hi ⊢
      by_cases hniS' : wheelNext hm i ∈ S'
      · rcases hi with ⟨_, hniS⟩ | ⟨_, hiS⟩
        · right
          exact ⟨wheelNext hm i, Or.inr ⟨hniS', hniS⟩, wheelPrev_wheelNext hm i⟩
        · left
          exact Or.inl ⟨hiS, fun h ↦ h hniS'⟩
      · rcases hi with ⟨hiS, _⟩ | ⟨hniS, _⟩
        · left
          exact Or.inr ⟨hniS', fun h ↦ h hiS⟩
        · right
          exact ⟨wheelNext hm i, Or.inl ⟨hniS, hniS'⟩, wheelPrev_wheelNext hm i⟩
    have hle := (ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ (wheelNextEquiv hm).symm.injective] at hle
    exact hle.trans (by omega)

end WheelExchanges

/-! ### 2. Same-orientation strictly monotone exchange sequences (Lemma 3) -/

section SameOrientationMonotone

private lemma ncard_symmDiff_sdiff_singleton {α : Type*} [Finite α] {S₁ S₂ : Set α} {i : α}
    (hi₁ : i ∈ S₁) (hi₂ : i ∉ S₂) :
    (symmDiff (S₁ \ {i}) S₂).ncard + 1 = (symmDiff S₁ S₂).ncard := by
  have hnot : i ∉ symmDiff (S₁ \ {i}) S₂ := by
    simp [symmDiff_def, hi₂]
  have heq : insert i (symmDiff (S₁ \ {i}) S₂) = symmDiff S₁ S₂ := by
    ext x; simp only [mem_insert_iff, symmDiff_def, mem_union, mem_sdiff, mem_singleton_iff]
    grind
  rw [← heq, ncard_insert_of_notMem hnot (Set.toFinite _)]

private lemma ncard_symmDiff_insert {α : Type*} [Finite α] {S₁ S₂ : Set α} {i : α}
    (hi₁ : i ∉ S₁) (hi₂ : i ∈ S₂) :
    (symmDiff (insert i S₁) S₂).ncard + 1 = (symmDiff S₁ S₂).ncard := by
  have hnot : i ∉ symmDiff (insert i S₁) S₂ := by
    simp [symmDiff_def, hi₂]
  have heq : insert i (symmDiff (insert i S₁) S₂) = symmDiff S₁ S₂ := by
    ext x; simp only [mem_insert_iff, symmDiff_def, mem_union, mem_sdiff, mem_insert_iff]
    grind
  rw [← heq, ncard_insert_of_notMem hnot (Set.toFinite _)]

private lemma isStrictlyMonotoneSeq_of_same_orientation_aux {m : ℕ} (hm : 3 ≤ m)
    (o : WheelOrientation) :
    ∀ k : ℕ, ∀ S₁ S₂ : Set (Fin m),
      S₁.Nonempty → (Set.univ \ S₁).Nonempty →
      S₂.Nonempty → (Set.univ \ S₂).Nonempty →
      (symmDiff S₁ S₂).ncard = k →
      ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm o S₂)
        (wheelColoring hm o S₁) seq (wheelColoring hm o S₂)
  | 0, S₁, S₂, hS₁, hSc₁, _, _, hcard => by
    rw [Set.ncard_eq_zero (Set.toFinite _), symmDiff_eq_empty] at hcard
    subst hcard
    exact ⟨[], .nil (isColoring_wheelColoring hm o hS₁ hSc₁).isBasisPair⟩
  | k + 1, S₁, S₂, hS₁, hSc₁, hS₂, hSc₂, hcard => by
    have hP₁ := isColoring_wheelColoring hm o hS₁ hSc₁
    have hstep_remove : ∀ i, i ∈ S₁ → i ∉ S₂ → (S₁ \ {i}).Nonempty →
        ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm o S₂)
          (wheelColoring hm o S₁) seq (wheelColoring hm o S₂) := by
      intro i hi₁ hi₂ hS₁'
      have hSc₁' : (Set.univ \ (S₁ \ {i})).Nonempty := by
        obtain ⟨j, _, hj⟩ := hSc₁; exact ⟨j, trivial, fun h ↦ hj h.1⟩
      have hcard' : (symmDiff (S₁ \ {i}) S₂).ncard = k := by
        have h := ncard_symmDiff_sdiff_singleton hi₁ hi₂; omega
      obtain ⟨rest, hrest⟩ := isStrictlyMonotoneSeq_of_same_orientation_aux hm o k (S₁ \ {i}) S₂
        hS₁' hSc₁' hS₂ hSc₂ hcard'
      have hf := isFeasibleExchange_wheelSpoke_wheelPhiMinus hm o hi₁ hS₁' hSc₁
      have he_mem : wheelSpoke m i ∈ (wheelColoring hm o S₁).1 \ (wheelColoring hm o S₂).1 := by
        simp [hi₁, hi₂]
      have hf_mem : wheelPhiMinus hm o i ∈ (wheelColoring hm o S₁).2 ∩ (wheelColoring hm o S₂).1 :=
        ⟨(wheelPhiMinus_mem_wheelTree_iff hm o (Set.univ \ S₁) i).mpr (by simp [hi₁]),
          (wheelPhiMinus_mem_wheelTree_iff hm o S₂ i).mpr hi₂⟩
      rw [← symmExchange_wheelSpoke_wheelPhiMinus hm o hi₁] at hrest
      exact ⟨(wheelSpoke m i, wheelPhiMinus hm o i) :: rest,
        .cons hP₁.isBasisPair hf he_mem hf_mem hrest⟩
    have hstep_insert : ∀ i, i ∉ S₁ → i ∈ S₂ → ((Set.univ \ S₁) \ {i}).Nonempty →
        ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm o S₂)
          (wheelColoring hm o S₁) seq (wheelColoring hm o S₂) := by
      intro i hi₁ hi₂ hSc₁'
      have hSc_ins : (Set.univ \ insert i S₁).Nonempty := by
        obtain ⟨j, hj1, hj2⟩ := hSc₁'
        refine ⟨j, trivial, fun h ↦ ?_⟩
        rcases h with rfl | hjS₁
        · exact hj2 rfl
        · exact hj1.2 hjS₁
      have hcard' : (symmDiff (insert i S₁) S₂).ncard = k := by
        have h := ncard_symmDiff_insert hi₁ hi₂; omega
      obtain ⟨rest, hrest⟩ := isStrictlyMonotoneSeq_of_same_orientation_aux hm o k (insert i S₁) S₂
        (insert_nonempty i S₁) hSc_ins hS₂ hSc₂ hcard'
      have hf := isFeasibleExchange_wheelPhiMinus_wheelSpoke hm o hi₁ hS₁ hSc₁'
      have he_mem : wheelPhiMinus hm o i ∈ (wheelColoring hm o S₁).1 \ (wheelColoring hm o S₂).1 :=
        ⟨(wheelPhiMinus_mem_wheelTree_iff hm o S₁ i).mpr hi₁,
          (wheelPhiMinus_mem_wheelTree_iff hm o S₂ i).not.mpr (not_not.mpr hi₂)⟩
      have hf_mem : wheelSpoke m i ∈ (wheelColoring hm o S₁).2 ∩ (wheelColoring hm o S₂).1 := by
        simp [hi₁, hi₂]
      rw [← symmExchange_wheelPhiMinus_wheelSpoke hm o hi₁] at hrest
      exact ⟨(wheelPhiMinus hm o i, wheelSpoke m i) :: rest,
        .cons hP₁.isBasisPair hf he_mem hf_mem hrest⟩
    by_cases hA : ∃ i, i ∈ S₁ ∧ i ∉ S₂ ∧ (S₁ \ {i}).Nonempty
    · obtain ⟨i, hi₁, hi₂, hS₁'⟩ := hA; exact hstep_remove i hi₁ hi₂ hS₁'
    · by_cases hB : ∃ i, i ∉ S₁ ∧ i ∈ S₂ ∧ ((Set.univ \ S₁) \ {i}).Nonempty
      · obtain ⟨i, hi₁, hi₂, hSc₁'⟩ := hB; exact hstep_insert i hi₁ hi₂ hSc₁'
      · exfalso
        by_cases h12 : (S₁ \ S₂).Nonempty
        · obtain ⟨i, hi₁, hi₂⟩ := h12
          have hS₁_sub : S₁ ⊆ {i} := fun j hj ↦ by
            by_contra hne
            exact hA ⟨i, hi₁, hi₂, j, hj, hne⟩
          have hS₁_eq : S₁ = {i} := Subset.antisymm hS₁_sub (singleton_subset_iff.mpr hi₁)
          have hSc₁_card : 1 + (Set.univ \ S₁).ncard = m := by
            have hd :=
              ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₁ (Set.toFinite _)
            have hS₁_c : S₁.ncard = 1 := by rw [hS₁_eq, ncard_singleton]
            rwa [univ_inter, Set.ncard_univ, Nat.card_fin, hS₁_c] at hd
          obtain ⟨j, hj₂⟩ := hS₂
          have hj₁ : j ∉ S₁ := fun hjS₁ ↦ hi₂ ((hS₁_sub hjS₁) ▸ hj₂)
          have hSc₁' : ((Set.univ \ S₁) \ {j}).Nonempty := by
            by_contra hne
            rw [Set.not_nonempty_iff_eq_empty] at hne
            have hsub : Set.univ \ S₁ ⊆ {j} := fun x hx ↦ by
              by_contra hxne
              have : x ∈ (Set.univ \ S₁) \ {j} := ⟨hx, hxne⟩
              simp [hne] at this
            have hle := ncard_le_ncard hsub (Set.toFinite _)
            rw [ncard_singleton] at hle
            omega
          exact hB ⟨j, hj₁, hj₂, hSc₁'⟩
        · have h21 : (S₂ \ S₁).Nonempty := by
            by_contra h21
            rw [Set.not_nonempty_iff_eq_empty] at h12 h21
            have hsym : symmDiff S₁ S₂ = ∅ := by rw [symmDiff_def, h12, h21, union_empty]
            simp [hsym] at hcard
          obtain ⟨j, hj₂, hj₁⟩ := h21
          have hSc₁_sub : Set.univ \ S₁ ⊆ {j} := fun x hx ↦ by
            by_contra hne
            exact hB ⟨j, hj₁, hj₂, x, hx, hne⟩
          obtain ⟨z, _, hz₂⟩ := hSc₂
          have hz₁ : z ∉ S₁ := fun hzS₁ ↦ hz₂ (by
            by_contra hnot
            exact h12 ⟨z, hzS₁, hnot⟩)
          have hzj := hSc₁_sub ⟨trivial, hz₁⟩
          exact hz₂ (hzj ▸ hj₂)

/-- If two canonical wheel colorings `wheelColoring hm o S₁` and `wheelColoring hm o S₂` (`3 ≤ m`)
have the same orientation, then there exists a strictly monotone exchange sequence from the first
to the second. -/
theorem exists_isStrictlyMonotoneSeq_of_same_orientation {m : ℕ} (hm : 3 ≤ m)
    (o : WheelOrientation) {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty) :
    ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm o S₂)
      (wheelColoring hm o S₁) seq (wheelColoring hm o S₂) :=
  isStrictlyMonotoneSeq_of_same_orientation_aux hm o (symmDiff S₁ S₂).ncard S₁ S₂
    hS₁ hSc₁ hS₂ hSc₂ rfl

/-- Two colorings `P₁` and `P₂` of `wheelMatroid m` (`3 ≤ m`) have the same orientation. -/
def HaveSameWheelOrientation {m : ℕ} (hm : 3 ≤ m)
    (P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))) : Prop :=
  ∃ (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂),
    wheelOrientationOf hm h₁ = wheelOrientationOf hm h₂

lemma haveSameWheelOrientation_def {m : ℕ} (hm : 3 ≤ m)
    (P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))) :
    HaveSameWheelOrientation hm P₁ P₂ =
      (∃ (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂),
        wheelOrientationOf hm h₁ = wheelOrientationOf hm h₂) := rfl

lemma haveSameWheelOrientation_iff {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂) :
    HaveSameWheelOrientation hm P₁ P₂ ↔ wheelOrientationOf hm h₁ = wheelOrientationOf hm h₂ :=
  ⟨fun ⟨_, _, hEq⟩ ↦ hEq, fun hEq ↦ ⟨h₁, h₂, hEq⟩⟩

/-- Any two colorings of `wheelMatroid m` (`3 ≤ m`) with the same orientation admit a strictly
monotone exchange sequence connecting them. -/
theorem exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hsame : HaveSameWheelOrientation hm P₁ P₂) :
    ∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) P₂ P₁ seq P₂ := by
  obtain ⟨h₁, h₂, ho⟩ := hsame
  obtain ⟨seq, hseq⟩ := exists_isStrictlyMonotoneSeq_of_same_orientation hm
    (wheelOrientationOf hm h₁) (h₁.wheelRedSpokes_nonempty hm)
    (h₁.compl_wheelRedSpokes_nonempty hm) (h₂.wheelRedSpokes_nonempty hm)
    (h₂.compl_wheelRedSpokes_nonempty hm)
  rw [wheelColoring_wheelOrientationOf hm h₁, ho, wheelColoring_wheelOrientationOf hm h₂] at hseq
  exact ⟨seq, hseq⟩

/-- Three-coloring pigeonhole property on `wheelMatroid m` (`3 ≤ m`): among any three colorings
`P₁`, `P₂`, `P₃`, at least two admit a strictly monotone exchange sequence between them. -/
theorem exists_isStrictlyMonotoneSeq_of_three_colorings {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ P₃ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂)
    (h₃ : IsColoring (wheelMatroid m) P₃) :
    (∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) P₂ P₁ seq P₂) ∨
      (∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) P₃ P₁ seq P₃) ∨
      (∃ seq, IsStrictlyMonotoneSeq (wheelMatroid m) P₃ P₂ seq P₃) := by
  cases ho1 : wheelOrientationOf hm h₁ <;> cases ho2 : wheelOrientationOf hm h₂ <;>
  cases ho3 : wheelOrientationOf hm h₃
  all_goals first
    | exact Or.inl (exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation hm
        ⟨h₁, h₂, ho1.trans ho2.symm⟩)
    | exact Or.inr (Or.inl (exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation hm
        ⟨h₁, h₃, ho1.trans ho3.symm⟩))
    | exact Or.inr (Or.inr (exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation hm
        ⟨h₂, h₃, ho2.trans ho3.symm⟩))

end SameOrientationMonotone

/-! ### 3. Arbitrarily large exchange-distance gap over `r - |R₁ ∩ R₂|` (Remark 4 / Figure 2) -/

section WheelGapConstruction

/-- Four-interval spoke-index subset `[0, k) ∪ [2 * k, 3 * k)` on `Fin (4 * k)` realizing an
arbitrarily large unweighted exchange-distance gap (`r - |R₁ ∩ R₂| = 2` and `exchangeDist ≥ k`). -/
def wheelGapSpokes (k : ℕ) : Set (Fin (4 * k)) :=
  {i : Fin (4 * k) | i.val < k ∨ (2 * k ≤ i.val ∧ i.val < 3 * k)}

/-- Positive-orientation coloring `P₁` on `wheelMatroid (4 * k)` (`k ≥ 1`) with `wheelGapSpokes k`.
-/
def wheelGapColoringPos {k : ℕ} (hk : 1 ≤ k) :
    Set (Sym2 (Option (Fin (4 * k)))) × Set (Sym2 (Option (Fin (4 * k)))) :=
  wheelColoring (by omega : 3 ≤ 4 * k) .pos (wheelGapSpokes k)

/-- Negative-orientation coloring `P₂` on `wheelMatroid (4 * k)` (`k ≥ 1`) with `wheelGapSpokes k`.
-/
def wheelGapColoringNeg {k : ℕ} (hk : 1 ≤ k) :
    Set (Sym2 (Option (Fin (4 * k)))) × Set (Sym2 (Option (Fin (4 * k)))) :=
  wheelColoring (by omega : 3 ≤ 4 * k) .neg (wheelGapSpokes k)

private lemma wheelGapSpokes_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (wheelGapSpokes k).Nonempty :=
  ⟨⟨0, by omega⟩, Or.inl hk⟩

private lemma compl_wheelGapSpokes_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (Set.univ \ wheelGapSpokes k).Nonempty :=
  ⟨⟨k, by omega⟩, trivial, by simp [wheelGapSpokes]; omega⟩

theorem isColoring_wheelGapColoringPos {k : ℕ} (hk : 1 ≤ k) :
    IsColoring (wheelMatroid (4 * k)) (wheelGapColoringPos hk) :=
  isColoring_wheelColoring (by omega) .pos (wheelGapSpokes_nonempty hk)
    (compl_wheelGapSpokes_nonempty hk)

theorem isColoring_wheelGapColoringNeg {k : ℕ} (hk : 1 ≤ k) :
    IsColoring (wheelMatroid (4 * k)) (wheelGapColoringNeg hk) :=
  isColoring_wheelColoring (by omega) .neg (wheelGapSpokes_nonempty hk)
    (compl_wheelGapSpokes_nonempty hk)

theorem wheelBoundaryIndices_wheelGapSpokes {k : ℕ} (hk : 1 ≤ k) :
    wheelBoundaryIndices (by omega : 3 ≤ 4 * k) (wheelGapSpokes k) =
      {⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩, ⟨3 * k - 1, by omega⟩, ⟨4 * k - 1, by omega⟩} := by
  have hm : 3 ≤ 4 * k := by omega
  ext i
  have hvn : (wheelNext hm i).val = (i.val + 1) % (4 * k) := rfl
  change ¬ (i ∈ wheelGapSpokes k ↔ wheelNext hm i ∈ wheelGapSpokes k) ↔ _
  simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff, wheelGapSpokes, mem_ofPred_eq, hvn]
  by_cases hi : i.val + 1 < 4 * k
  · rw [Nat.mod_eq_of_lt hi]
    constructor
    · intro h
      by_cases h1 : i.val + 1 = k
      · exact Or.inl (by omega)
      · by_cases h2 : i.val + 1 = 2 * k
        · exact Or.inr (Or.inl (by omega))
        · by_cases h3 : i.val + 1 = 3 * k
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exfalso; apply h; omega
    · rintro (h | h | h | h) <;> omega
  · have hlast : i.val = 4 * k - 1 := by omega
    rw [show i.val + 1 = 4 * k by omega, Nat.mod_self]
    exact iff_of_true (by omega) (Or.inr (Or.inr (Or.inr hlast)))

theorem wheelIntervalCount_wheelGapSpokes {k : ℕ} (hk : 1 ≤ k) :
    wheelIntervalCount (by omega : 3 ≤ 4 * k) (wheelGapSpokes k) = 4 := by
  rw [wheelIntervalCount_def, wheelBoundaryIndices_wheelGapSpokes hk]
  have h1 : (⟨k - 1, by omega⟩ : Fin (4 * k)) ∉
      ({⟨2 * k - 1, by omega⟩, ⟨3 * k - 1, by omega⟩, ⟨4 * k - 1, by omega⟩} :
        Set (Fin (4 * k))) := by
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]; omega
  have h2 : (⟨2 * k - 1, by omega⟩ : Fin (4 * k)) ∉
      ({⟨3 * k - 1, by omega⟩, ⟨4 * k - 1, by omega⟩} : Set (Fin (4 * k))) := by
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]; omega
  have h3 : (⟨3 * k - 1, by omega⟩ : Fin (4 * k)) ≠ ⟨4 * k - 1, by omega⟩ := by
    simp only [Ne, Fin.ext_iff]; omega
  rw [ncard_insert_of_notMem h1 (Set.toFinite _), ncard_insert_of_notMem h2 (Set.toFinite _),
    Set.ncard_pair h3]

private lemma ncard_symmDiff_wheelGap_eq_four {k : ℕ} (hk : 1 ≤ k) :
    (symmDiff (wheelGapColoringPos hk).1 (wheelGapColoringNeg hk).1).ncard = 4 := by
  have hm : 3 ≤ 4 * k := by omega
  rw [wheelGapColoringPos, wheelGapColoringNeg, wheelColoring_fst, wheelColoring_fst,
    wheelTree_pos, wheelTree_neg, ncard_symmDiff_wheelTree_split hm, symmDiff_self,
    bot_eq_empty, ncard_empty, zero_add]
  have heq : symmDiff {i : Fin (4 * k) | wheelNext hm i ∉ wheelGapSpokes k}
      {i : Fin (4 * k) | i ∉ wheelGapSpokes k} = wheelBoundaryIndices hm (wheelGapSpokes k) := by
    rw [wheelBoundaryIndices_eq_symmDiff]
    ext i
    simp only [symmDiff_def, mem_union, mem_sdiff, mem_ofPred_eq, mem_preimage]
    by_cases h1 : i ∈ wheelGapSpokes k <;> by_cases h2 : wheelNext hm i ∈ wheelGapSpokes k <;>
      simp [h1, h2]
  rw [heq, ← wheelIntervalCount_def, wheelIntervalCount_wheelGapSpokes hk]

private lemma exists_boundary_in_range {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    {a b : Fin m} (hlt : a.val < b.val) (hflip : ¬ (a ∈ S ↔ b ∈ S)) :
    ∃ x ∈ wheelBoundaryIndices hm S, a.val ≤ x.val ∧ x.val < b.val := by
  have hex : ∀ (d : ℕ) (hd : a.val + d < m),
      ¬ (a ∈ S ↔ (⟨a.val + d, hd⟩ : Fin m) ∈ S) →
      ∃ x ∈ wheelBoundaryIndices hm S, a.val ≤ x.val ∧ x.val < a.val + d := by
    intro d
    induction d with
    | zero => intro _ h; exact (h Iff.rfl).elim
    | succ d ih =>
      intro hlt_m hfl
      let mid : Fin m := ⟨a.val + d, by omega⟩
      have hmid_val : mid.val = a.val + d := rfl
      by_cases hmid : a ∈ S ↔ mid ∈ S
      · refine ⟨mid, ?_, by omega, by omega⟩
        change ¬ (mid ∈ S ↔ wheelNext hm mid ∈ S)
        have hnext : wheelNext hm mid = ⟨a.val + (d + 1), hlt_m⟩ :=
          Fin.ext (show (mid.val + 1) % m = a.val + (d + 1) by
            simp [mid, Nat.mod_eq_of_lt hlt_m, Nat.add_assoc])
        rw [hnext]
        exact fun h ↦ hfl (hmid.trans h)
      · obtain ⟨x, hx, hax, hxb⟩ := ih (by omega) hmid
        exact ⟨x, hx, hax, by omega⟩
  have hba : a.val + (b.val - a.val) < m := by omega
  have hb_eq : (⟨a.val + (b.val - a.val), hba⟩ : Fin m) = b :=
    Fin.ext (by dsimp only; omega)
  obtain ⟨x, hx, hax, hxb⟩ := hex (b.val - a.val) hba (hb_eq.symm ▸ hflip)
  exact ⟨x, hx, hax, by omega⟩

private lemma exists_boundary_wrap {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    {a b : Fin m} (hflip : ¬ (b ∈ S ↔ a ∈ S)) :
    ∃ x ∈ wheelBoundaryIndices hm S, b.val ≤ x.val ∨ x.val < a.val := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let zero : Fin m := ⟨0, by omega⟩
  by_cases h1 : b ∈ S ↔ last ∈ S
  · by_cases h2 : last ∈ S ↔ zero ∈ S
    · have hza : ¬ (zero ∈ S ↔ a ∈ S) := fun h ↦ hflip ((h1.trans h2).trans h)
      have ha_pos : 0 < a.val := by
        by_contra h0
        have ha0 : a = zero := Fin.ext (by simp [zero]; omega)
        exact hza (ha0 ▸ Iff.rfl)
      obtain ⟨x, hx, _, hxa⟩ := exists_boundary_in_range hm (a := zero) (b := a) ha_pos hza
      exact ⟨x, hx, Or.inr hxa⟩
    · refine ⟨last, ?_, Or.inl (by simp [last]; omega)⟩
      change ¬ (last ∈ S ↔ wheelNext hm last ∈ S)
      have hnext : wheelNext hm last = zero :=
        Fin.ext (show (last.val + 1) % m = 0 by simp [last, show m - 1 + 1 = m by omega])
      rwa [hnext]
  · have hlt : b.val < last.val := by
      simp only [last]
      by_contra hge
      have hbeq : b = last := Fin.ext (by simp [last]; omega)
      exact h1 (hbeq ▸ Iff.rfl)
    obtain ⟨x, hx, hbx, _⟩ := exists_boundary_in_range hm hlt h1
    exact ⟨x, hx, Or.inl hbx⟩

private lemma k_le_ncard_symmDiff_of_intervalCount_eq_two {k : ℕ} (hk : 1 ≤ k)
    {S : Set (Fin (4 * k))}
    (hcnt : wheelIntervalCount (by omega : 3 ≤ 4 * k) S = 2) :
    k ≤ (symmDiff (wheelGapSpokes k) S).ncard := by
  have hm : 3 ≤ 4 * k := by omega
  by_contra! hlt
  have hblock : ∀ r : Fin 4,
      ∃ x : Fin (4 * k), r.val * k ≤ x.val ∧ x.val < r.val * k + k ∧
        x ∉ symmDiff (wheelGapSpokes k) S := by
    intro r
    let B : Set (Fin (4 * k)) := {x | r.val * k ≤ x.val ∧ x.val < r.val * k + k}
    have hB_card : B.ncard = k := by
      let g : Fin k → Fin (4 * k) := fun j ↦
        ⟨r.val * k + j.val, by have := r.isLt; nlinarith [j.isLt]⟩
      have hg_inj : Function.Injective g := fun a b h ↦ by
        have hv := congrArg Fin.val h; dsimp [g] at hv; exact Fin.ext (by omega)
      have hg_range : Set.range g = B := by
        ext x; simp only [mem_range, B, mem_ofPred_eq]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x.val - r.val * k, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩
      rw [← hg_range, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
    have hnot_sub : ¬ B ⊆ symmDiff (wheelGapSpokes k) S := fun hsub ↦ by
      have hle := ncard_le_ncard hsub (Set.toFinite _)
      omega
    obtain ⟨x, hxB, hxnot⟩ := Set.not_subset.mp hnot_sub
    exact ⟨x, hxB.1, hxB.2, hxnot⟩
  have hiff_of_notMem : ∀ x, x ∉ symmDiff (wheelGapSpokes k) S →
      (x ∈ wheelGapSpokes k ↔ x ∈ S) := fun x hx ↦ by
    simp only [symmDiff_def, mem_union, mem_sdiff] at hx
    exact ⟨fun hg ↦ by by_contra hs; exact hx (Or.inl ⟨hg, hs⟩),
      fun hs ↦ by by_contra hg; exact hx (Or.inr ⟨hs, hg⟩)⟩
  obtain ⟨x₀, hx₀_lo, hx₀_hi, hx₀_n⟩ := hblock ⟨0, by omega⟩
  obtain ⟨x₁, hx₁_lo, hx₁_hi, hx₁_n⟩ := hblock ⟨1, by omega⟩
  obtain ⟨x₂, hx₂_lo, hx₂_hi, hx₂_n⟩ := hblock ⟨2, by omega⟩
  obtain ⟨x₃, hx₃_lo, hx₃_hi, hx₃_n⟩ := hblock ⟨3, by omega⟩
  simp only [zero_mul, zero_add, one_mul] at hx₀_lo hx₀_hi hx₁_lo hx₁_hi hx₂_lo hx₂_hi hx₃_lo hx₃_hi
  have hx₀S : x₀ ∈ S := (hiff_of_notMem x₀ hx₀_n).mp (Or.inl hx₀_hi)
  have hx₁S : x₁ ∉ S := fun h ↦ by
    have hg := (hiff_of_notMem x₁ hx₁_n).mpr h
    simp only [wheelGapSpokes, mem_ofPred_eq] at hg; omega
  have hx₂S : x₂ ∈ S := (hiff_of_notMem x₂ hx₂_n).mp (Or.inr ⟨hx₂_lo, by omega⟩)
  have hx₃S : x₃ ∉ S := fun h ↦ by
    have hg := (hiff_of_notMem x₃ hx₃_n).mpr h
    simp only [wheelGapSpokes, mem_ofPred_eq] at hg; omega
  obtain ⟨b₀, hb₀, hb₀_lo, hb₀_hi⟩ := exists_boundary_in_range hm (S := S)
    (a := x₀) (b := x₁) (by omega) (by tauto)
  obtain ⟨b₁, hb₁, hb₁_lo, hb₁_hi⟩ := exists_boundary_in_range hm (S := S)
    (a := x₁) (b := x₂) (by omega) (by tauto)
  obtain ⟨b₂, hb₂, hb₂_lo, hb₂_hi⟩ := exists_boundary_in_range hm (S := S)
    (a := x₂) (b := x₃) (by omega) (by tauto)
  obtain ⟨b₃, hb₃, hb₃_wrap⟩ := exists_boundary_wrap hm (S := S)
    (a := x₀) (b := x₃) (by tauto)
  have hsub4 : ({b₀, b₁, b₂, b₃} : Set (Fin (4 * k))) ⊆ wheelBoundaryIndices hm S := by
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have hn0 : b₀ ∉ ({b₁, b₂, b₃} : Set (Fin (4 * k))) := by
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]; omega
  have hn1 : b₁ ∉ ({b₂, b₃} : Set (Fin (4 * k))) := by
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]; omega
  have hn2 : b₂ ≠ b₃ := by simp only [Ne, Fin.ext_iff]; omega
  have hcard4 : ({b₀, b₁, b₂, b₃} : Set (Fin (4 * k))).ncard = 4 := by
    rw [ncard_insert_of_notMem hn0 (Set.toFinite _), ncard_insert_of_notMem hn1 (Set.toFinite _),
      Set.ncard_pair hn2]
  have hle4 := ncard_le_ncard hsub4 (Set.toFinite _)
  rw [hcard4, ← wheelIntervalCount_def, hcnt] at hle4
  omega

private lemma wheelGap_seq_length_ge {k : ℕ} (hk : 1 ≤ k)
    {P Q : Set (Sym2 (Option (Fin (4 * k)))) × Set (Sym2 (Option (Fin (4 * k))))}
    {seq : List (Sym2 (Option (Fin (4 * k))) × Sym2 (Option (Fin (4 * k))))}
    (hseq : IsExchangeSeq (wheelMatroid (4 * k)) P seq Q)
    (hQ : Q = wheelGapColoringNeg hk)
    (hP : IsColoring (wheelMatroid (4 * k)) P)
    (ho : wheelOrientationOf (by omega : 3 ≤ 4 * k) hP = .pos) :
    k ≤ (symmDiff (wheelGapSpokes k) (wheelRedSpokes (4 * k) P)).ncard + seq.length := by
  induction hseq with
  | nil _ =>
    subst hQ
    have ho2 : wheelOrientationOf (by omega : 3 ≤ 4 * k) hP = .neg :=
      wheelOrientationOf_wheelColoring (by omega) .neg
        (wheelGapSpokes_nonempty hk) (compl_wheelGapSpokes_nonempty hk) hP
    exact absurd (ho.symm.trans ho2) (by decide)
  | @cons P' Q' e f rest _ hf _ ih =>
    have hm : 3 ≤ 4 * k := by omega
    have hmid := hf.isColoring_symmExchange hP
    by_cases hmid_pos : wheelOrientationOf hm hmid = .pos
    · have h1 := ncard_symmDiff_wheelRedSpokes_eq_one_of_orientation_eq hm hP hf
        (hmid_pos.trans ho.symm)
      have hih := ih hQ hmid hmid_pos
      have htri : symmDiff (wheelGapSpokes k) (wheelRedSpokes (4 * k) (symmExchange P' e f)) ⊆
          symmDiff (wheelGapSpokes k) (wheelRedSpokes (4 * k) P') ∪
            symmDiff (wheelRedSpokes (4 * k) P')
              (wheelRedSpokes (4 * k) (symmExchange P' e f)) := by
        intro i hi
        simp only [symmDiff_def, mem_union, mem_sdiff] at hi ⊢
        by_cases hiP : i ∈ wheelRedSpokes (4 * k) P' <;> tauto
      have hle := (ncard_le_ncard htri (Set.toFinite _)).trans (ncard_union_le _ _)
      simp only [List.length_cons] at hih ⊢
      omega
    · have hne : wheelOrientationOf hm hmid ≠ wheelOrientationOf hm hP := by
        rw [ho]; exact hmid_pos
      have hcnt := wheelIntervalCount_eq_two_of_orientation_ne hm hP hf hne
      have hk_le := k_le_ncard_symmDiff_of_intervalCount_eq_two hk hcnt
      simp only [List.length_cons]
      omega

/-- For every `k ≥ 1`, on `wheelMatroid (4 * k)` of rank `r = 4 * k`, the positive and negative
colorings `P₁ = wheelGapColoringPos hk` and `P₂ = wheelGapColoringNeg hk` satisfy
`r - |R₁ ∩ R₂| = 2`, while their unweighted exchange distance is at least `k = r / 4`. -/
theorem wheelGap_rank_sub_inter_and_exchangeDist_ge {k : ℕ} (hk : 1 ≤ k) :
    (wheelMatroid (4 * k)).rank -
        ((wheelGapColoringPos hk).1 ∩ (wheelGapColoringNeg hk).1).ncard = 2 ∧
      (k : ℕ∞) ≤
        exchangeDist (wheelMatroid (4 * k)) (wheelGapColoringPos hk) (wheelGapColoringNeg hk) := by
  have hm : 3 ≤ 4 * k := by omega
  have h1 := isColoring_wheelGapColoringPos hk
  have h2 := isColoring_wheelGapColoringNeg hk
  have hc := h1.areCompatible h2
  refine ⟨?_, ?_⟩
  · have hsym := ncard_symmDiff_wheelGap_eq_four hk
    have hdj : Disjoint ((wheelGapColoringPos hk).1 ∩ (wheelGapColoringNeg hk).2)
        ((wheelGapColoringNeg hk).1 ∩ (wheelGapColoringPos hk).2) :=
      h1.isBasisPair.disjoint.mono inter_subset_left inter_subset_right
    rw [hc.symmDiff_fst_eq h1.isBasisPair h2.isBasisPair,
      ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
      inter_comm (wheelGapColoringNeg hk).1,
      ← hc.ncard_fst_inter_snd_eq h1.isBasisPair h2.isBasisPair,
      ← hc.fst_sdiff_fst h1.isBasisPair h2.isBasisPair,
      hc.ncard_sdiff_fst_eq_rank_sub h1.isBasisPair h2.isBasisPair] at hsym
    omega
  · refine le_iInf₂ fun seq hseq ↦ ?_
    have ho1 : wheelOrientationOf hm h1 = .pos :=
      wheelOrientationOf_wheelColoring hm .pos (wheelGapSpokes_nonempty hk)
        (compl_wheelGapSpokes_nonempty hk)
    have hlb := wheelGap_seq_length_ge hk hseq rfl h1 ho1
    simp only [wheelGapColoringPos, wheelRedSpokes_wheelColoring, symmDiff_self,
      bot_eq_empty, ncard_empty, zero_add] at hlb
    exact_mod_cast hlb

end WheelGapConstruction

/-! ### 4. Two-weight counterexample on `K₄` (`wheelMatroid 3`, Section 6 / Figure 5) -/

section K4TwoWeightCounterexample

/-- First coloring `P₁ = (R₁, B₁)` of `K₄` (`wheelMatroid 3`), with positive orientation and red
spoke `{0}` (`R₁ = {s₀, r₀, r₁}`, `B₁ = {s₁, s₂, r₂}`). -/
def k4Coloring1 :
    Set (Sym2 (Option (Fin 3))) × Set (Sym2 (Option (Fin 3))) :=
  wheelColoring (by decide : 3 ≤ 3) .pos {(0 : Fin 3)}

/-- Second coloring `P₂ = (R₂, B₂)` of `K₄` (`wheelMatroid 3`), with negative orientation and red
spoke `{1}` (`R₂ = {s₁, r₀, r₂}`, `B₂ = {s₀, s₂, r₁}`). -/
def k4Coloring2 :
    Set (Sym2 (Option (Fin 3))) × Set (Sym2 (Option (Fin 3))) :=
  wheelColoring (by decide : 3 ≤ 3) .neg {(1 : Fin 3)}

/-- Unique shared red edge `wheelRimEdge _ 0 ∈ R₁ ∩ R₂` of `k4Coloring1` and `k4Coloring2`. -/
def k4SharedRedEdge : Sym2 (Option (Fin 3)) := wheelRimEdge (by decide : 3 ≤ 3) 0

/-- Unique shared blue edge `wheelSpoke 3 2 ∈ B₁ ∩ B₂` (opposite `k4SharedRedEdge`) of
`k4Coloring1` and `k4Coloring2`. -/
def k4SharedBlueEdge : Sym2 (Option (Fin 3)) := wheelSpoke 3 2

/-- Indicator weight `w₁` on `K₄` assigning `1` to `k4SharedRedEdge` and `0` elsewhere. -/
def k4Weight1 (x : Sym2 (Option (Fin 3))) : ℝ :=
  if x = k4SharedRedEdge then 1 else 0

/-- Indicator weight `w₂` on `K₄` assigning `1` to `k4SharedBlueEdge` and `0` elsewhere. -/
def k4Weight2 (x : Sym2 (Option (Fin 3))) : ℝ :=
  if x = k4SharedBlueEdge then 1 else 0

theorem isColoring_k4Coloring1 : IsColoring (wheelMatroid 3) k4Coloring1 :=
  isColoring_wheelColoring (by decide) .pos ⟨0, rfl⟩ ⟨1, trivial, by decide⟩

theorem isColoring_k4Coloring2 : IsColoring (wheelMatroid 3) k4Coloring2 :=
  isColoring_wheelColoring (by decide) .neg ⟨1, rfl⟩ ⟨0, trivial, by decide⟩

theorem k4SharedRedEdge_mem_inter : k4SharedRedEdge ∈ k4Coloring1.1 ∩ k4Coloring2.1 := by
  refine ⟨?_, ?_⟩
  · change wheelRimEdge (by decide) 0 ∈ wheelTree (by decide) .pos {(0 : Fin 3)}
    rw [wheelRimEdge_mem_wheelTree_pos_iff]
    decide
  · change wheelRimEdge (by decide) 0 ∈ wheelTree (by decide) .neg {(1 : Fin 3)}
    rw [wheelRimEdge_mem_wheelTree_neg_iff]
    decide

theorem k4SharedBlueEdge_mem_inter : k4SharedBlueEdge ∈ k4Coloring1.2 ∩ k4Coloring2.2 := by
  refine ⟨?_, ?_⟩
  · change wheelSpoke 3 2 ∈ wheelTree (by decide) .pos (Set.univ \ {(0 : Fin 3)})
    rw [wheelSpoke_mem_wheelTree_iff]; simp
  · change wheelSpoke 3 2 ∈ wheelTree (by decide) .neg (Set.univ \ {(1 : Fin 3)})
    rw [wheelSpoke_mem_wheelTree_iff]; simp

private lemma k4_first_step_uses_shared
    {x y : Sym2 (Option (Fin 3))}
    (hf : IsFeasibleExchange (wheelMatroid 3) k4Coloring1 x y) :
    (x = k4SharedRedEdge ∨ y = k4SharedRedEdge) ∨
      (x = k4SharedBlueEdge ∨ y = k4SharedBlueEdge) := by
  by_contra! hnot
  have hm : 3 ≤ 3 := by decide
  let P' := symmExchange k4Coloring1 x y
  have hP' : IsColoring (wheelMatroid 3) P' := hf.isColoring_symmExchange isColoring_k4Coloring1
  have hcard2 : (symmDiff k4Coloring1.1 P'.1).ncard = 2 :=
    ncard_symmDiff_symmExchange_fst hf.mem_fst hf.notMem_fst
  have hr₀_P' : k4SharedRedEdge ∈ P'.1 :=
    Or.inr ⟨k4SharedRedEdge_mem_inter.1, fun h ↦ hnot.1.1 (mem_singleton_iff.mp h).symm⟩
  have hs₂_P'2 : k4SharedBlueEdge ∈ P'.2 :=
    Or.inr ⟨k4SharedBlueEdge_mem_inter.1, fun h ↦ hnot.2.2 (mem_singleton_iff.mp h).symm⟩
  have hs₂_not1 : k4SharedBlueEdge ∉ P'.1 :=
    hP'.isBasisPair.disjoint.notMem_of_mem_right hs₂_P'2
  let o' := wheelOrientationOf hm hP'
  let S' := wheelRedSpokes 3 P'
  have hP'_eq : P' = wheelColoring hm o' S' := (wheelColoring_wheelOrientationOf hm hP').symm
  have hS'_ne : S'.Nonempty := hP'.wheelRedSpokes_nonempty hm
  have h2_not : (2 : Fin 3) ∉ S' := hs₂_not1
  cases ho' : o' with
  | pos =>
    have h1_not : (1 : Fin 3) ∉ S' := by
      have hm_rim : wheelRimEdge hm 0 ∈ (wheelColoring hm .pos S').1 := by
        simpa [← ho', ← hP'_eq, k4SharedRedEdge] using hr₀_P'
      rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_pos_iff] at hm_rim
      exact hm_rim
    have hS'_eq : S' = {(0 : Fin 3)} := by
      obtain ⟨j, hj⟩ := hS'_ne
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hj)
      fin_cases z <;> simp_all
    have hsame : P'.1 = k4Coloring1.1 := by
      rw [hP'_eq, ho', hS'_eq, k4Coloring1]
    rw [hsame, symmDiff_self, bot_eq_empty, ncard_empty] at hcard2
    omega
  | neg =>
    have h0_not : (0 : Fin 3) ∉ S' := by
      have hm_rim : wheelRimEdge hm 0 ∈ (wheelColoring hm .neg S').1 := by
        simpa [← ho', ← hP'_eq, k4SharedRedEdge] using hr₀_P'
      rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff] at hm_rim
      exact hm_rim
    have hS'_eq : S' = {(1 : Fin 3)} := by
      obtain ⟨j, hj⟩ := hS'_ne
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hj)
      fin_cases z <;> simp_all
    have hsame : P'.1 = k4Coloring2.1 := by
      rw [hP'_eq, ho', hS'_eq, k4Coloring2]
    rw [hsame, k4Coloring1, k4Coloring2, wheelColoring_fst, wheelColoring_fst,
      wheelTree_pos, wheelTree_neg, ncard_symmDiff_wheelTree_split hm] at hcard2
    have hsp_pair :
        symmDiff ({(0 : Fin 3)} : Set (Fin 3)) {(1 : Fin 3)} = {(0 : Fin 3), (1 : Fin 3)} := by
      ext z; simp only [symmDiff_def, mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff]
      fin_cases z <;> decide
    rw [hsp_pair, Set.ncard_pair (by decide)] at hcard2
    have h1_rim : (1 : Fin 3) ∈
        symmDiff {i : Fin 3 | wheelNext hm i ∉ ({(0 : Fin 3)} : Set (Fin 3))}
          {i : Fin 3 | i ∉ ({(1 : Fin 3)} : Set (Fin 3))} := by
      left
      have hvn1 : (wheelNext hm 1).val = 2 := rfl
      exact ⟨fun h ↦ absurd (congrArg Fin.val (mem_singleton_iff.mp h)) (by rw [hvn1]; decide),
        by decide⟩
    have hrim_ge1 : 1 ≤ (symmDiff {i : Fin 3 | wheelNext hm i ∉ ({(0 : Fin 3)} : Set (Fin 3))}
        {i : Fin 3 | i ∉ ({(1 : Fin 3)} : Set (Fin 3))}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, h1_rim⟩
    omega

/-- Any valid exchange sequence transforming `k4Coloring1` into `k4Coloring2` on `wheelMatroid 3`
(`K₄`) uses at least one of the two shared edges `k4SharedRedEdge` or `k4SharedBlueEdge` at least
twice. -/
theorem k4_elemUseCount_ge_two
    {seq : List (Sym2 (Option (Fin 3)) × Sym2 (Option (Fin 3)))}
    (hseq : IsExchangeSeq (wheelMatroid 3) k4Coloring1 seq k4Coloring2) :
    2 ≤ elemUseCount seq k4SharedRedEdge ∨ 2 ≤ elemUseCount seq k4SharedBlueEdge := by
  have hfull := hseq
  generalize hQ1 : k4Coloring1 = Q1 at hseq
  generalize hQ2 : k4Coloring2 = Q2 at hseq
  cases hseq with
  | nil =>
    exfalso
    have heq : k4Coloring1 = k4Coloring2 := hQ1.trans hQ2.symm
    have hs₀_1 : wheelSpoke 3 0 ∈ k4Coloring1.1 := by simp [k4Coloring1]
    have hs₀_2 : wheelSpoke 3 0 ∉ k4Coloring2.1 := by simp [k4Coloring2]
    exact hs₀_2 (heq ▸ hs₀_1)
  | @cons _ _ x y rest _ hf _ =>
    subst hQ1; subst hQ2
    rcases k4_first_step_uses_shared hf with hred | hblue
    · left
      refine hfull.two_le_elemUseCount_of_pos (Or.inl k4SharedRedEdge_mem_inter) ?_
      rw [elemUseCount_cons_of_eq_or_eq hred]; omega
    · right
      refine hfull.two_le_elemUseCount_of_pos (Or.inr k4SharedBlueEdge_mem_inter) ?_
      rw [elemUseCount_cons_of_eq_or_eq hblue]; omega

private lemma setWeight_indicator_eq_one {e₀ : Sym2 (Option (Fin 3))}
    (he₀ : e₀ ∈ (wheelMatroid 3).E) :
    setWeight (fun x ↦ if x = e₀ then (1 : ℝ) else 0) (wheelMatroid 3).E = 1 := by
  rw [setWeight_def, ← finsum_mem_add_sdiff (singleton_subset_iff.mpr he₀) (Set.toFinite _)]
  have hzero : (∑ᶠ x ∈ (wheelMatroid 3).E \ {e₀}, (if x = e₀ then (1 : ℝ) else 0)) = 0 :=
    (finsum_mem_congr rfl fun x (hx : x ∈ (wheelMatroid 3).E \ {e₀}) ↦ by
      have hne : x ≠ e₀ := hx.2
      split_ifs with h
      · exact (hne h).elim
      · rfl).trans (finsum_mem_zero _)
  rw [hzero, add_zero, finsum_mem_singleton]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma seqWeight_indicator_eq_elemUseCount {e₀ : Sym2 (Option (Fin 3))}
    (he₀ : e₀ ∈ (wheelMatroid 3).E)
    {seq : List (Sym2 (Option (Fin 3)) × Sym2 (Option (Fin 3)))}
    (hseq : IsExchangeSeq (wheelMatroid 3) k4Coloring1 seq k4Coloring2) :
    seqWeight (fun x ↦ if x = e₀ then (1 : ℝ) else 0) seq = elemUseCount seq e₀ := by
  rw [seqWeight_eq_finsum_elemUseCount _ hseq, isColoring_k4Coloring1.union_eq_ground,
    ← finsum_mem_add_sdiff (singleton_subset_iff.mpr he₀) (Set.toFinite _)]
  have hzero : (∑ᶠ x ∈ (wheelMatroid 3).E \ {e₀},
      (elemUseCount seq x : ℝ) * (if x = e₀ then 1 else 0)) = 0 :=
    (finsum_mem_congr rfl fun x (hx : x ∈ (wheelMatroid 3).E \ {e₀}) ↦ by
      have hne : x ≠ e₀ := hx.2
      split_ifs with h
      · exact (hne h).elim
      · simp).trans (finsum_mem_zero _)
  rw [hzero, add_zero, finsum_mem_singleton]
  split_ifs with h
  · simp
  · exact (h rfl).elim

/-- On `K₄` (`wheelMatroid 3`), `k4Coloring1` and `k4Coloring2` are colorings and `k4Weight1`,
`k4Weight2` are nonnegative weight functions of total ground weight `1` such that every valid
exchange sequence `seq` from `k4Coloring1` to `k4Coloring2` satisfies
`2 * setWeight k4Weight1 (wheelMatroid 3).E ≤ seqWeight k4Weight1 seq` or
`2 * setWeight k4Weight2 (wheelMatroid 3).E ≤ seqWeight k4Weight2 seq` (violating the multi-weight
analogue of the weighted exchange bound for at least one of the two weights). -/
theorem k4_two_weight_counterexample :
    IsColoring (wheelMatroid 3) k4Coloring1 ∧
      IsColoring (wheelMatroid 3) k4Coloring2 ∧
      (∀ x ∈ (wheelMatroid 3).E, 0 ≤ k4Weight1 x) ∧
      (∀ x ∈ (wheelMatroid 3).E, 0 ≤ k4Weight2 x) ∧
      setWeight k4Weight1 (wheelMatroid 3).E = 1 ∧
      setWeight k4Weight2 (wheelMatroid 3).E = 1 ∧
      ∀ seq, IsExchangeSeq (wheelMatroid 3) k4Coloring1 seq k4Coloring2 →
        2 * setWeight k4Weight1 (wheelMatroid 3).E ≤ seqWeight k4Weight1 seq ∨
          2 * setWeight k4Weight2 (wheelMatroid 3).E ≤ seqWeight k4Weight2 seq := by
  have hbE : k4SharedRedEdge ∈ (wheelMatroid 3).E :=
    isColoring_k4Coloring1.isBasisPair.subset_ground_fst k4SharedRedEdge_mem_inter.1
  have heE : k4SharedBlueEdge ∈ (wheelMatroid 3).E :=
    isColoring_k4Coloring1.isBasisPair.subset_ground_snd k4SharedBlueEdge_mem_inter.1
  have hw1 : setWeight k4Weight1 (wheelMatroid 3).E = 1 := setWeight_indicator_eq_one hbE
  have hw2 : setWeight k4Weight2 (wheelMatroid 3).E = 1 := setWeight_indicator_eq_one heE
  refine ⟨isColoring_k4Coloring1, isColoring_k4Coloring2,
    fun x _ ↦ by simp only [k4Weight1]; split_ifs <;> norm_num,
    fun x _ ↦ by simp only [k4Weight2]; split_ifs <;> norm_num,
    hw1, hw2, fun seq hseq ↦ ?_⟩
  simp only [hw1, hw2, mul_one]
  rcases k4_elemUseCount_ge_two hseq with h1 | h2
  · left
    have hsw : seqWeight k4Weight1 seq = elemUseCount seq k4SharedRedEdge :=
      seqWeight_indicator_eq_elemUseCount hbE hseq
    rw [hsw]; exact_mod_cast h1
  · right
    have hsw : seqWeight k4Weight2 seq = elemUseCount seq k4SharedBlueEdge :=
      seqWeight_indicator_eq_elemUseCount heE hseq
    rw [hsw]; exact_mod_cast h2

end K4TwoWeightCounterexample

end Papers.arxiv_2211_12750
