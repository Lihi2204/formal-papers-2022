module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. H. Molena, "Take-Away Impartial
   Combinatorial Games on Hypergraphs and Other Related Geometric and Discrete Structures",
   arXiv:2203.09696, https://arxiv.org/abs/2203.09696. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09696.Defs

import Mathlib.Tactic.FinCases

/-!
# Structural Classification Lemmas for Special Hypergraphs

This module formalizes all structural lemmas and the group classification of special hypergraphs
under standard Lean axioms, building on `Papers.arxiv_2203_09696.Defs`. It proves the valid
structural bounds, formalizes concrete finite refutations of the two faulty source claims (which
overlooked Group VI), establishes the sharp repaired statements, proves pairwise disjointness of
all six groups, and constructs finite non-vacuity witnesses for Groups I through VI.

## Main declarations

- `Papers.arxiv_2203_09696.lemma1`, `lemma2`, `lemma3`, `lemma5`: valid structural bounds and
  cardinality identities for special hypergraphs.
- `Papers.arxiv_2203_09696.lemma4_refuted`, `lemma4_repaired`: refutation of the claim ruling
  out mixed subcategory `B`/`C` special hypergraphs (using `groupVIWitnessFinFive`) and its
  sharp repair (`|E(CatY)| = |B|` and `3 ≤ |E(CatY)|` when `A = ∅`).
- `Papers.arxiv_2203_09696.lemma6_refuted`, `lemma6_repaired`: refutation of the five-group
  classification claim and the exact six-group classification (`IsGroupI` .. `IsGroupVI`).
- `Papers.arxiv_2203_09696.groups_pairwise_disjoint`: pairwise disjointness of Groups I–VI.
- `Papers.arxiv_2203_09696.exists_groupI_witness` .. `exists_groupVI_witness`: concrete finite
  non-vacuity witnesses inhabiting `IsSpecialHypergraph` and each of the six groups.

## Source correspondence

- `research.tex`: Section 2, Lemmas 1–6 (lines 253–376), and
  Figure 3 examples (lines 193–229).

## Formalization Notes

- Lemma 4 (`research.tex:320-337`) and Lemma 6 (`research.tex:362-376`) erroneously omit Group VI
  (`A = ∅`, `B ≠ ∅`, `C ≠ ∅`); see `lemma4_refuted`, `lemma6_refuted`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_09696

open Set
open scoped Hypergraph

section StructuralLemmas

variable {V : Type*}

/-- In any special hypergraph, not all vertices of `catXVerts H` can belong to subcategory
`C`. -/
theorem lemma1 {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    ¬ (catXVerts H ⊆ subcatC H) := by
  intro hC
  have hdisj := subcat_pairwise_disjoint H
  rcases hH.subcatA_nonempty_or_subcatB_nonempty with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Set.disjoint_left.mp hdisj.2.1 hv (hC (subcatA_subset_catXVerts H hv))
  · exact Set.disjoint_left.mp hdisj.2.2 hv (hC (subcatB_subset_catXVerts H hv))

/-- In any special hypergraph whose `catXVerts H` vertices all belong to subcategory `B`, the
number of Category Y hyperedges equals `|(catXVerts H)|`. -/
theorem lemma2 {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hB : catXVerts H ⊆ subcatB H) :
    (catYEdges H).ncard = (catXVerts H).ncard := by
  obtain ⟨hA, -, hC⟩ := (isGroupII_def H).mp ((isGroupII_iff_catXVerts_subset_subcatB hH).mpr hB)
  have hA0 : (subcatA H).ncard = 0 := by rw [hA, Set.ncard_empty]
  have hC0 : (subcatC H).ncard = 0 := by rw [hC, Set.ncard_empty]
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  have hsum := hH.catXVerts_ncard_eq_subcat_sum
  omega

/-- Every special hypergraph whose `catXVerts H` vertices all belong to subcategory `B` has at
least `4` Category Y hyperedges. -/
theorem lemma3 {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hB : catXVerts H ⊆ subcatB H) :
    4 ≤ (catYEdges H).ncard := by
  by_contra hlt
  push Not at hlt
  have heq : (catYEdges H).ncard = (catXVerts H).ncard := lemma2 hH hB
  have heven : Even (catYEdges H).ncard := by
    rw [heq]
    exact hH.even_catXVerts_ncard
  have hpos : 0 < (catYEdges H).ncard := hH.catYEdges_ncard_pos
  obtain ⟨k, hk⟩ := heven
  have h2 : (catYEdges H).ncard = 2 := by omega
  have hX2 : (catXVerts H).ncard = 2 := by omega
  obtain ⟨e₁, e₂, hne, hY⟩ := Set.ncard_eq_two.mp h2
  have he₁Y : e₁ ∈ catYEdges H := by rw [hY]; exact Or.inl rfl
  have he₂Y : e₂ ∈ catYEdges H := by rw [hY]; exact Or.inr rfl
  have h1 : e₁ ∩ catXVerts H = catXVerts H :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [hH.catY_inter_catXVerts_ncard e₁ he₁Y, hX2]) hH.finite_catXVerts
  have h2_int : e₂ ∩ catXVerts H = catXVerts H :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [hH.catY_inter_catXVerts_ncard e₂ he₂Y, hX2]) hH.finite_catXVerts
  have he₁_eq : e₁ = catXVerts H ∪ {hH.specialVertex} := by
    rw [← Set.inter_union_sdiff e₁ (catXVerts H), h1,
      hH.catYEdge_sdiff_catXVerts_eq_singleton he₁Y]
  have he₂_eq : e₂ = catXVerts H ∪ {hH.specialVertex} := by
    rw [← Set.inter_union_sdiff e₂ (catXVerts H), h2_int,
      hH.catYEdge_sdiff_catXVerts_eq_singleton he₂Y]
  exact hne (he₁_eq.trans he₂_eq.symm)

/-- Refutation of the claim that no special hypergraph has `catXVerts H ⊆ subcatB H ∪ subcatC H`
with both `subcatB H` and `subcatC H` nonempty, witnessed by `groupVIWitnessFinFive`. -/
theorem lemma4_refuted :
    ¬ ∀ (V : Type) (H : Hypergraph V), IsSpecialHypergraph H →
      ¬ (catXVerts H ⊆ subcatB H ∪ subcatC H ∧
        (subcatB H).Nonempty ∧ (subcatC H).Nonempty) := by
  intro h
  have hnot := h (Fin 5) groupVIWitnessFinFive groupVIWitnessFinFive_isSpecial
  obtain ⟨hA0, hBne, hCne⟩ := (isGroupVI_def _).mp groupVIWitnessFinFive_isGroupVI
  have hsub : catXVerts groupVIWitnessFinFive ⊆
      subcatB groupVIWitnessFinFive ∪ subcatC groupVIWitnessFinFive := by
    rw [groupVIWitnessFinFive_isSpecial.catXVerts_eq_subcatA_union_subcatB_union_subcatC,
      hA0, Set.empty_union]
  exact hnot ⟨hsub, hBne, hCne⟩

/-- Sharp repair of the mixed subcategory `B`/`C` structural property: whenever `subcatA H = ∅`
in a special hypergraph, `|(catYEdges H)| = |(subcatB H)|`, and if `subcatB H` is nonempty then
`3 ≤ |(catYEdges H)|`. -/
theorem lemma4_repaired {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hA0 : subcatA H = ∅) :
    (catYEdges H).ncard = (subcatB H).ncard ∧
      ((subcatB H).Nonempty → 3 ≤ (catYEdges H).ncard) := by
  have hA_card : (subcatA H).ncard = 0 := by rw [hA0, Set.ncard_empty]
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  have hcard : (catYEdges H).ncard = (subcatB H).ncard := by omega
  refine ⟨hcard, fun _ ↦ ?_⟩
  have hB_fin : (subcatB H).Finite :=
    hH.finite_catXVerts.subset (subcatB_subset_catXVerts H)
  have hsub_B : ∀ e ∈ catYEdges H, e ∩ catXVerts H ⊆ subcatB H := by
    intro e he v ⟨hve, hvX⟩
    have hpos : 0 < catYDegree H v := by
      rw [catYDegree_def]
      exact (Set.ncard_pos (hH.finite_catYIncEdges v)).mpr ⟨e, mem_catYIncEdges_iff.mpr ⟨he, hve⟩⟩
    have hle : catYDegree H v ≤ 2 := hH.catYDegree_le_two v hvX
    have hne1 : catYDegree H v ≠ 1 := fun h1 ↦ by
      have hmem : v ∈ subcatA H := mem_subcatA_iff.mpr ⟨hvX, h1⟩
      rw [hA0] at hmem
      exact hmem
    exact mem_subcatB_iff.mpr ⟨hvX, by omega⟩
  have htwo_le_B : 2 ≤ (subcatB H).ncard := by
    obtain ⟨e, he⟩ := hH.catYEdges_nonempty
    calc
      2 = (e ∩ catXVerts H).ncard := (hH.catY_inter_catXVerts_ncard e he).symm
      _ ≤ (subcatB H).ncard := Set.ncard_le_ncard (hsub_B e he) hB_fin
  by_contra hlt
  push Not at hlt
  have h2 : (catYEdges H).ncard = 2 := by omega
  have hB2 : (subcatB H).ncard = 2 := by omega
  obtain ⟨e₁, e₂, hne, hY⟩ := Set.ncard_eq_two.mp h2
  have he₁Y : e₁ ∈ catYEdges H := by rw [hY]; exact Or.inl rfl
  have he₂Y : e₂ ∈ catYEdges H := by rw [hY]; exact Or.inr rfl
  have h1_int : e₁ ∩ catXVerts H = subcatB H :=
    Set.eq_of_subset_of_ncard_le (hsub_B e₁ he₁Y)
      (by rw [hH.catY_inter_catXVerts_ncard e₁ he₁Y, hB2]) hB_fin
  have h2_int : e₂ ∩ catXVerts H = subcatB H :=
    Set.eq_of_subset_of_ncard_le (hsub_B e₂ he₂Y)
      (by rw [hH.catY_inter_catXVerts_ncard e₂ he₂Y, hB2]) hB_fin
  have he₁_eq : e₁ = subcatB H ∪ {hH.specialVertex} := by
    rw [← Set.inter_union_sdiff e₁ (catXVerts H), h1_int,
      hH.catYEdge_sdiff_catXVerts_eq_singleton he₁Y]
  have he₂_eq : e₂ = subcatB H ∪ {hH.specialVertex} := by
    rw [← Set.inter_union_sdiff e₂ (catXVerts H), h2_int,
      hH.catYEdge_sdiff_catXVerts_eq_singleton he₂Y]
  exact hne (he₁_eq.trans he₂_eq.symm)

/-- Every special hypergraph belonging to Group III has at least `3` Category Y hyperedges. -/
theorem lemma5 {H : Hypergraph V} (hH : IsSpecialHypergraph H) (hG : IsGroupIII H) :
    3 ≤ (catYEdges H).ncard := by
  obtain ⟨hAne, hBne, hC0⟩ := (isGroupIII_def H).mp hG
  have hA_fin : (subcatA H).Finite :=
    hH.finite_catXVerts.subset (subcatA_subset_catXVerts H)
  have hB_fin : (subcatB H).Finite :=
    hH.finite_catXVerts.subset (subcatB_subset_catXVerts H)
  have hA_pos : 0 < (subcatA H).ncard := (Set.ncard_pos hA_fin).mpr hAne
  have hB_pos : 0 < (subcatB H).ncard := (Set.ncard_pos hB_fin).mpr hBne
  obtain ⟨a, ha⟩ := hH.even_subcatA_ncard
  have hsum := hH.catXVerts_ncard_eq_subcat_sum
  have hC_card : (subcatC H).ncard = 0 := by rw [hC0, Set.ncard_empty]
  obtain ⟨x, hx⟩ := hH.even_catXVerts_ncard
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  omega

/-- Refutation of the five-group classification claim, witnessed by `groupVIWitnessFinFive`. -/
theorem lemma6_refuted :
    ¬ ∀ (V : Type) (H : Hypergraph V), IsSpecialHypergraph H →
      (IsGroupI H ∨ IsGroupII H ∨ IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H) ∧
      (¬ IsGroupII H → (subcatA H).Nonempty) := by
  intro h
  have h5 := h (Fin 5) groupVIWitnessFinFive groupVIWitnessFinFive_isSpecial
  obtain ⟨hA0, -, hCne⟩ := (isGroupVI_def _).mp groupVIWitnessFinFive_isGroupVI
  rcases h5.1 with hI | hII | hIII | hIV | hV
  · exact ((isGroupI_def _).mp hI).1.ne_empty hA0
  · exact hCne.ne_empty ((isGroupII_def _).mp hII).2.2
  · exact ((isGroupIII_def _).mp hIII).1.ne_empty hA0
  · exact ((isGroupIV_def _).mp hIV).1.ne_empty hA0
  · exact ((isGroupV_def _).mp hV).1.ne_empty hA0

/-- Exact six-group classification of special hypergraphs, together with the corrected conditions
guaranteeing nonemptiness of subcategory `A` and of subcategory `B` or `C`. -/
theorem lemma6_repaired {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (IsGroupI H ∨ IsGroupII H ∨ IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H ∨ IsGroupVI H) ∧
    (¬ IsGroupII H ∧ ¬ IsGroupVI H → (subcatA H).Nonempty) ∧
    (IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H ∨ IsGroupVI H →
      (subcatB H).Nonempty ∨ (subcatC H).Nonempty) := by
  refine ⟨isSpecialHypergraph_mem_six_groups hH, fun ⟨hnII, hnVI⟩ ↦ ?_, ?_⟩
  · rcases isSpecialHypergraph_mem_six_groups hH with hI | hII | hIII | hIV | hV | hVI
    · exact ((isGroupI_def H).mp hI).1
    · exact False.elim (hnII hII)
    · exact ((isGroupIII_def H).mp hIII).1
    · exact ((isGroupIV_def H).mp hIV).1
    · exact ((isGroupV_def H).mp hV).1
    · exact False.elim (hnVI hVI)
  · rintro (hIII | hIV | hV | hVI)
    · exact Or.inl ((isGroupIII_def H).mp hIII).2.1
    · exact Or.inr ((isGroupIV_def H).mp hIV).2.2
    · exact Or.inl ((isGroupV_def H).mp hV).2.1
    · exact Or.inl ((isGroupVI_def H).mp hVI).2.1

/-- The six groups `IsGroupI` .. `IsGroupVI` are pairwise disjoint for every hypergraph. -/
theorem groups_pairwise_disjoint (H : Hypergraph V) :
    ¬ (IsGroupI H ∧ IsGroupII H) ∧ ¬ (IsGroupI H ∧ IsGroupIII H) ∧
    ¬ (IsGroupI H ∧ IsGroupIV H) ∧ ¬ (IsGroupI H ∧ IsGroupV H) ∧
    ¬ (IsGroupI H ∧ IsGroupVI H) ∧ ¬ (IsGroupII H ∧ IsGroupIII H) ∧
    ¬ (IsGroupII H ∧ IsGroupIV H) ∧ ¬ (IsGroupII H ∧ IsGroupV H) ∧
    ¬ (IsGroupII H ∧ IsGroupVI H) ∧ ¬ (IsGroupIII H ∧ IsGroupIV H) ∧
    ¬ (IsGroupIII H ∧ IsGroupV H) ∧ ¬ (IsGroupIII H ∧ IsGroupVI H) ∧
    ¬ (IsGroupIV H ∧ IsGroupV H) ∧ ¬ (IsGroupIV H ∧ IsGroupVI H) ∧
    ¬ (IsGroupV H ∧ IsGroupVI H) := by
  simp only [isGroupI_def, isGroupII_def, isGroupIII_def, isGroupIV_def, isGroupV_def,
    isGroupVI_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro ⟨h1, h2⟩
  · exact h1.1.ne_empty h2.1
  · exact h2.2.1.ne_empty h1.2.1
  · exact h2.2.2.ne_empty h1.2.2
  · exact h2.2.1.ne_empty h1.2.1
  · exact h1.1.ne_empty h2.1
  · exact h2.1.ne_empty h1.1
  · exact h2.1.ne_empty h1.1
  · exact h2.1.ne_empty h1.1
  · exact h2.2.2.ne_empty h1.2.2
  · exact h1.2.1.ne_empty h2.2.1
  · exact h2.2.2.ne_empty h1.2.2
  · exact h1.1.ne_empty h2.1
  · exact h2.2.1.ne_empty h1.2.1
  · exact h1.1.ne_empty h2.1
  · exact h1.1.ne_empty h2.1

end StructuralLemmas

section GroupWitnesses

private def mkCatHypergraph {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := insert (X : Set (Fin n)) (SetLike.coe '' (Y : Set (Finset (Fin n))))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mkCatHypergraph_catXEdges {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    catXEdges (mkCatHypergraph X Y) = {(X : Set (Fin n))} := by
  ext e
  simp only [mem_catXEdges_iff, mkCatHypergraph, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | ⟨t, ht, rfl⟩, -, hev⟩
    · rfl
    · rw [Set.ncard_coe_finset, hY_card t ht] at hev
      obtain ⟨k, hk⟩ := hev
      omega
  · rintro rfl
    refine ⟨Or.inl rfl, Finset.finite_toSet X, X.card / 2, ?_⟩
    rw [Set.ncard_coe_finset]
    omega

private lemma mkCatHypergraph_catYEdges {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    catYEdges (mkCatHypergraph X Y) = SetLike.coe '' (Y : Set (Finset (Fin n))) := by
  ext e
  simp only [mem_catYEdges_iff, mkCatHypergraph, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨rfl | ⟨t, ht, rfl⟩, -, hc⟩
    · rw [Set.ncard_coe_finset] at hc
      omega
    · exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Or.inr ⟨t, ht, rfl⟩, Finset.finite_toSet t, ?_⟩
    rw [Set.ncard_coe_finset, hY_card t ht]

private lemma mkCatHypergraph_catXVerts {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    catXVerts (mkCatHypergraph X Y) = (X : Set (Fin n)) := by
  ext v
  simp [mkCatHypergraph_catXEdges X Y hX_even hY_card]

private lemma mkCatHypergraph_catYDegree {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) (v : Fin n) :
    catYDegree (mkCatHypergraph X Y) v = (Y.filter (v ∈ ·)).card := by
  have heq : catYIncEdges (mkCatHypergraph X Y) v =
      SetLike.coe '' ((Y.filter (v ∈ ·) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext e
    simp only [mem_catYIncEdges_iff, mkCatHypergraph_catYEdges X Y hX_even hY_card,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hve⟩
      exact ⟨t, ⟨ht, hve⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hvt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hvt⟩
  rw [catYDegree_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

private lemma mkCatHypergraph_subcatA {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    subcatA (mkCatHypergraph X Y) =
      ((X.filter fun v ↦ (Y.filter (v ∈ ·)).card = 1 : Finset (Fin n)) : Set (Fin n)) := by
  ext v
  simp [mem_subcatA_iff, mkCatHypergraph_catXVerts X Y hX_even hY_card,
    mkCatHypergraph_catYDegree X Y hX_even hY_card]

private lemma mkCatHypergraph_subcatB {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    subcatB (mkCatHypergraph X Y) =
      ((X.filter fun v ↦ (Y.filter (v ∈ ·)).card = 2 : Finset (Fin n)) : Set (Fin n)) := by
  ext v
  simp [mem_subcatB_iff, mkCatHypergraph_catXVerts X Y hX_even hY_card,
    mkCatHypergraph_catYDegree X Y hX_even hY_card]

private lemma mkCatHypergraph_subcatC {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (hX_even : X.card % 2 = 0)
    (hY_card : ∀ t ∈ Y, t.card = 3) :
    subcatC (mkCatHypergraph X Y) =
      ((X.filter fun v ↦ (Y.filter (v ∈ ·)).card = 0 : Finset (Fin n)) : Set (Fin n)) := by
  ext v
  simp [mem_subcatC_iff, mkCatHypergraph_catXVerts X Y hX_even hY_card,
    mkCatHypergraph_catYDegree X Y hX_even hY_card]

private lemma mkCatHypergraph_isSpecial {n : ℕ} (X : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) (S : Fin n)
    (hX_even : X.card % 2 = 0) (hX_ge2 : 2 ≤ X.card)
    (hY_ne : Y.Nonempty) (hY_card : ∀ t ∈ Y, t.card = 3)
    (hV_cover : ∀ v : Fin n, v ∈ X ∨ v = S)
    (hDeg : ∀ v ∈ X, (Y.filter (v ∈ ·)).card ≤ 2)
    (hInter : ∀ t ∈ Y, (t ∩ X).card = 2)
    (hS_notMem : S ∉ X) (hS_mem : ∀ t ∈ Y, S ∈ t) :
    IsSpecialHypergraph (mkCatHypergraph X Y) := by
  refine
    { finite_vertexSet := Set.toFinite _
      mem_edge_two_le_ncard := fun v _ ↦ ?_
      edge_mem_catX_or_catY := fun e he ↦ ?_
      catXEdges_ncard_eq_one := ?_
      catYEdges_ncard_pos := ?_
      catYDegree_le_two := fun v hv ↦ ?_
      catY_inter_catXVerts_ncard := fun e he ↦ ?_
      exists_specialVertex := ?_ }
  · rcases hV_cover v with hvX | rfl
    · refine ⟨(X : Set (Fin n)), Or.inl rfl, hvX, ?_⟩
      rw [Set.ncard_coe_finset]
      exact hX_ge2
    · obtain ⟨t, ht⟩ := hY_ne
      refine ⟨(t : Set (Fin n)), Or.inr ⟨t, ht, rfl⟩, hS_mem t ht, ?_⟩
      rw [Set.ncard_coe_finset, hY_card t ht]
      omega
  · rcases he with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl (by rw [mkCatHypergraph_catXEdges X Y hX_even hY_card]; rfl)
    · exact Or.inr (by rw [mkCatHypergraph_catYEdges X Y hX_even hY_card]; exact ⟨t, ht, rfl⟩)
  · rw [mkCatHypergraph_catXEdges X Y hX_even hY_card, Set.ncard_singleton]
  · rw [mkCatHypergraph_catYEdges X Y hX_even hY_card,
      Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    exact Finset.Nonempty.card_pos hY_ne
  · rw [mkCatHypergraph_catXVerts X Y hX_even hY_card] at hv
    rw [mkCatHypergraph_catYDegree X Y hX_even hY_card]
    exact hDeg v hv
  · rw [mkCatHypergraph_catYEdges X Y hX_even hY_card] at he
    obtain ⟨t, ht, rfl⟩ := he
    rw [mkCatHypergraph_catXVerts X Y hX_even hY_card, ← Finset.coe_inter,
      Set.ncard_coe_finset]
    exact hInter t ht
  · refine ⟨S, ?_, fun e he ↦ ?_⟩
    · rw [mkCatHypergraph_catXVerts X Y hX_even hY_card]
      exact hS_notMem
    · rw [mkCatHypergraph_catYEdges X Y hX_even hY_card] at he
      obtain ⟨t, ht, rfl⟩ := he
      exact hS_mem t ht

/-- Concrete `Fin 3` witness inhabiting `IsSpecialHypergraph` and `IsGroupI`. -/
theorem exists_groupI_witness :
    ∃ H : Hypergraph (Fin 3), IsSpecialHypergraph H ∧ IsGroupI H := by
  let X : Finset (Fin 3) := {0, 1}
  let Y : Finset (Finset (Fin 3)) := {{2, 0, 1}}
  refine ⟨mkCatHypergraph X Y,
    mkCatHypergraph_isSpecial X Y 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [isGroupI_def,
    mkCatHypergraph_subcatA X Y (by decide) (by decide),
    mkCatHypergraph_subcatB X Y (by decide) (by decide),
    mkCatHypergraph_subcatC X Y (by decide) (by decide),
    Finset.coe_nonempty, Finset.coe_eq_empty, Finset.coe_eq_empty]
  decide

/-- Concrete `Fin 5` witness inhabiting `IsSpecialHypergraph` and `IsGroupII`. -/
theorem exists_groupII_witness :
    ∃ H : Hypergraph (Fin 5), IsSpecialHypergraph H ∧ IsGroupII H := by
  let X : Finset (Fin 5) := {0, 1, 2, 3}
  let Y : Finset (Finset (Fin 5)) := {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}, {4, 3, 0}}
  refine ⟨mkCatHypergraph X Y,
    mkCatHypergraph_isSpecial X Y 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [isGroupII_def,
    mkCatHypergraph_subcatA X Y (by decide) (by decide),
    mkCatHypergraph_subcatB X Y (by decide) (by decide),
    mkCatHypergraph_subcatC X Y (by decide) (by decide),
    Finset.coe_eq_empty, Finset.coe_nonempty, Finset.coe_eq_empty]
  decide

/-- Concrete `Fin 5` witness inhabiting `IsSpecialHypergraph` and `IsGroupIII`. -/
theorem exists_groupIII_witness :
    ∃ H : Hypergraph (Fin 5), IsSpecialHypergraph H ∧ IsGroupIII H := by
  let X : Finset (Fin 5) := {0, 1, 2, 3}
  let Y : Finset (Finset (Fin 5)) := {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}}
  refine ⟨mkCatHypergraph X Y,
    mkCatHypergraph_isSpecial X Y 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [isGroupIII_def,
    mkCatHypergraph_subcatA X Y (by decide) (by decide),
    mkCatHypergraph_subcatB X Y (by decide) (by decide),
    mkCatHypergraph_subcatC X Y (by decide) (by decide),
    Finset.coe_nonempty, Finset.coe_nonempty, Finset.coe_eq_empty]
  decide

/-- Concrete `Fin 5` witness inhabiting `IsSpecialHypergraph` and `IsGroupIV`. -/
theorem exists_groupIV_witness :
    ∃ H : Hypergraph (Fin 5), IsSpecialHypergraph H ∧ IsGroupIV H := by
  let X : Finset (Fin 5) := {0, 1, 2, 3}
  let Y : Finset (Finset (Fin 5)) := {{4, 0, 1}}
  refine ⟨mkCatHypergraph X Y,
    mkCatHypergraph_isSpecial X Y 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [isGroupIV_def,
    mkCatHypergraph_subcatA X Y (by decide) (by decide),
    mkCatHypergraph_subcatB X Y (by decide) (by decide),
    mkCatHypergraph_subcatC X Y (by decide) (by decide),
    Finset.coe_nonempty, Finset.coe_eq_empty, Finset.coe_nonempty]
  decide

/-- Concrete `Fin 5` witness inhabiting `IsSpecialHypergraph` and `IsGroupV`. -/
theorem exists_groupV_witness :
    ∃ H : Hypergraph (Fin 5), IsSpecialHypergraph H ∧ IsGroupV H := by
  let X : Finset (Fin 5) := {0, 1, 2, 3}
  let Y : Finset (Finset (Fin 5)) := {{4, 0, 1}, {4, 1, 2}}
  refine ⟨mkCatHypergraph X Y,
    mkCatHypergraph_isSpecial X Y 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [isGroupV_def,
    mkCatHypergraph_subcatA X Y (by decide) (by decide),
    mkCatHypergraph_subcatB X Y (by decide) (by decide),
    mkCatHypergraph_subcatC X Y (by decide) (by decide),
    Finset.coe_nonempty, Finset.coe_nonempty, Finset.coe_nonempty]
  decide

/-- Concrete `Fin 5` witness inhabiting `IsSpecialHypergraph` and `IsGroupVI`. -/
theorem exists_groupVI_witness :
    ∃ H : Hypergraph (Fin 5), IsSpecialHypergraph H ∧ IsGroupVI H :=
  ⟨groupVIWitnessFinFive, groupVIWitnessFinFive_isSpecial, groupVIWitnessFinFive_isGroupVI⟩

end GroupWitnesses

end Papers.arxiv_2203_09696
